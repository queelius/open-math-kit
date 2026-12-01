"""Deterministic Zenodo archival packet builder, SHA-256 verifier, and HTML math escaper.

Addresses two recurring release-engineering hazards in math archival:
1. **Reproducible archives**: ZIP bundles use sorted paths, normalized POSIX
   permissions (``0o644``), fixed UTC timestamps, and an embedded
   ``MANIFEST.json`` recording byte lengths and SHA-256 digests for every entry.
2. **Zenodo HTML sanitizer bug**: Zenodo descriptions accept a subset of HTML,
   so bare mathematical inequalities like ``0 < τ < 1`` or ``x < y`` can be
   misinterpreted as malformed HTML tags and silently stripped.
   ``escape_zenodo_html_math`` escapes non-tag ``<`` / ``>`` while preserving
   allowlisted HTML markup tags.
"""

from __future__ import annotations

import hashlib
import json
import re
import zipfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Mapping

DEFAULT_ZIP_EPOCH: tuple[int, int, int, int, int, int] = (2026, 1, 1, 0, 0, 0)

SAFE_ZENODO_HTML_TAGS: frozenset[str] = frozenset(
    {
        "a",
        "abbr",
        "b",
        "blockquote",
        "br",
        "code",
        "dd",
        "del",
        "div",
        "dl",
        "dt",
        "em",
        "h1",
        "h2",
        "h3",
        "h4",
        "h5",
        "h6",
        "hr",
        "i",
        "li",
        "ol",
        "p",
        "pre",
        "span",
        "strong",
        "sub",
        "sup",
        "table",
        "tbody",
        "td",
        "th",
        "thead",
        "tr",
        "ul",
    }
)


@dataclass(frozen=True)
class ManifestVerificationResult:
    """Outcome of verifying a deterministic archive against its ``MANIFEST.json``."""

    ok: bool
    checked_files: int
    missing_files: tuple[str, ...] = ()
    extra_files: tuple[str, ...] = ()
    mismatched_files: tuple[str, ...] = ()
    error: str = ""


def sha256_bytes(data: bytes) -> str:
    """Return the lowercase hexadecimal SHA-256 digest of ``data``."""
    return hashlib.sha256(data).hexdigest()


def build_deterministic_zip(
    entries: Mapping[str, bytes | Path],
    output_zip: Path,
    *,
    root_prefix: str = "",
    epoch: tuple[int, int, int, int, int, int] = DEFAULT_ZIP_EPOCH,
    include_manifest: bool = True,
    manifest_name: str = "MANIFEST.json",
) -> tuple[Path, str, dict[str, dict[str, int | str]]]:
    """Create a byte-for-byte deterministic ZIP archive with ``MANIFEST.json``.

    Parameters
    ----------
    entries:
        Mapping from archive-relative POSIX path (e.g. ``"proofs/thm.lean"``)
        to raw ``bytes`` or a local ``Path`` to read.
    output_zip:
        Destination ``.zip`` path.
    root_prefix:
        Optional top-level folder prefix inside the ZIP (e.g. ``"bundle-v1.0/"``).
    epoch:
        Fixed 6-tuple UTC timestamp stored on every ``ZipInfo`` entry.
    include_manifest:
        When True, writes ``MANIFEST.json`` listing byte size and SHA-256 for
        every non-manifest entry.

    Returns
    -------
    (zip_path, zip_sha256, manifest)
    """
    prefix = root_prefix.strip("/")
    if prefix:
        prefix = prefix + "/"

    materialized: dict[str, bytes] = {}
    for rel, val in entries.items():
        clean_rel = rel.lstrip("/")
        if not clean_rel or ".." in Path(clean_rel).parts:
            raise ValueError(f"Unsafe archive entry path: {rel!r}")
        if clean_rel == manifest_name:
            raise ValueError(f"Reserved manifest path cannot be supplied directly: {manifest_name}")
        raw = val.read_bytes() if isinstance(val, Path) else bytes(val)
        materialized[clean_rel] = raw

    manifest: dict[str, dict[str, int | str]] = {
        rel: {"bytes": len(raw), "sha256": sha256_bytes(raw)}
        for rel, raw in sorted(materialized.items())
    }

    if include_manifest:
        materialized[manifest_name] = (
            json.dumps(manifest, indent=2, sort_keys=True) + "\n"
        ).encode("utf-8")

    out_path = Path(output_zip)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(out_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for rel in sorted(materialized):
            info = zipfile.ZipInfo(filename=prefix + rel, date_time=epoch)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            info.create_system = 3  # Unix
            zf.writestr(info, materialized[rel])

    digest = sha256_bytes(out_path.read_bytes())
    return out_path, digest, manifest


def verify_zip_manifest(
    zip_path: Path,
    *,
    manifest_name: str = "MANIFEST.json",
) -> ManifestVerificationResult:
    """Verify every file in a deterministic ZIP archive against ``MANIFEST.json``."""
    path = Path(zip_path)
    if not path.is_file():
        return ManifestVerificationResult(
            ok=False, checked_files=0, error=f"archive not found: {path}"
        )

    with zipfile.ZipFile(path, "r") as zf:
        names = [n for n in zf.namelist() if not n.endswith("/")]
        manifest_candidates = [
            n for n in names if n == manifest_name or n.endswith("/" + manifest_name)
        ]
        if len(manifest_candidates) != 1:
            return ManifestVerificationResult(
                ok=False,
                checked_files=0,
                error=f"expected exactly 1 {manifest_name}, found {len(manifest_candidates)}",
            )

        manifest_arc = manifest_candidates[0]
        prefix = manifest_arc[: -len(manifest_name)]
        try:
            manifest = json.loads(zf.read(manifest_arc).decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            return ManifestVerificationResult(
                ok=False, checked_files=0, error=f"invalid {manifest_name}: {exc}"
            )

        actual_rel_to_arc: dict[str, str] = {}
        for arc in names:
            if arc == manifest_arc:
                continue
            if prefix and not arc.startswith(prefix):
                return ManifestVerificationResult(
                    ok=False,
                    checked_files=0,
                    error=f"entry '{arc}' outside archive root prefix '{prefix}'",
                )
            rel = arc[len(prefix) :]
            actual_rel_to_arc[rel] = arc

        expected_keys = set(manifest.keys())
        actual_keys = set(actual_rel_to_arc.keys())
        missing = tuple(sorted(expected_keys - actual_keys))
        extra = tuple(sorted(actual_keys - expected_keys))
        mismatched: list[str] = []

        for rel in sorted(expected_keys & actual_keys):
            raw = zf.read(actual_rel_to_arc[rel])
            spec = manifest[rel]
            if len(raw) != spec.get("bytes") or sha256_bytes(raw) != spec.get("sha256"):
                mismatched.append(rel)

        ok = not missing and not extra and not mismatched
        return ManifestVerificationResult(
            ok=ok,
            checked_files=len(expected_keys & actual_keys),
            missing_files=missing,
            extra_files=extra,
            mismatched_files=tuple(mismatched),
            error="" if ok else "manifest verification failed",
        )


_HTML_TAG_RE = re.compile(
    r"</?(?P<tag>[A-Za-z][A-Za-z0-9]*)(?:\s+[^<>]*?)?\s*/?>"
)


def escape_zenodo_html_math(
    text: str,
    *,
    allowed_tags: frozenset[str] = SAFE_ZENODO_HTML_TAGS,
) -> str:
    """Escape math ``<`` and ``>`` so Zenodo's HTML sanitizer does not swallow them.

    Preserves legitimate allowlisted HTML tags (e.g., ``<p>``, ``<code>``,
    ``<a href="...">``), while converting math comparisons such as
    ``0 < τ < 1``, ``x<=y``, or ``<tau>`` into ``&lt;`` / ``&gt;``.
    """
    out: list[str] = []
    pos = 0
    for m in _HTML_TAG_RE.finditer(text):
        # Escape any stray < or > before this candidate tag
        before = text[pos : m.start()]
        out.append(before.replace("<", "&lt;").replace(">", "&gt;"))

        tag_name = m.group("tag").lower()
        raw_match = m.group(0)
        if tag_name in allowed_tags:
            out.append(raw_match)
        else:
            out.append(raw_match.replace("<", "&lt;").replace(">", "&gt;"))
        pos = m.end()

    tail = text[pos:]
    out.append(tail.replace("<", "&lt;").replace(">", "&gt;"))
    return "".join(out)
