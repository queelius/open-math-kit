"""open_math_kit: stdlib-only toolkit for AI-assisted formal mathematics."""

from open_math_kit.axioms import (
    STANDARD_AXIOMS,
    AxiomCheckResult,
    BatchVerificationReport,
    FileVerificationResult,
    build_lean4checker_cmd,
    check_axiom_set,
    parse_print_axioms,
    verify_lean_batch,
    verify_lean_file,
    verify_olean_with_lean4checker,
)
from open_math_kit.cadical import CadicalPortfolio, SolveResult, SolveStatus, find_cadical
from open_math_kit.cluster import (
    CacheConfig,
    JobRequirements,
    NodeInfo,
    detect_local_node,
    parse_clab_status,
    select_node,
)
from open_math_kit.cnf import CNF, parse_dimacs_model, verify_model
from open_math_kit.hygiene import (
    LEFTTOSOLVE_PRESET,
    PEQUALNP_PRESET,
    STRICT_PRESET,
    HygieneFinding,
    HygienePolicy,
    HygieneReport,
    check_lean_file,
    check_lean_source,
    scan_repo_hygiene,
    strip_lean_comments,
)
from open_math_kit.zenodo import (
    ManifestVerificationResult,
    build_deterministic_zip,
    escape_zenodo_html_math,
    verify_zip_manifest,
)

__version__ = "0.1.0"

__all__ = [
    "__version__",
    "STANDARD_AXIOMS",
    "AxiomCheckResult",
    "BatchVerificationReport",
    "FileVerificationResult",
    "build_lean4checker_cmd",
    "check_axiom_set",
    "parse_print_axioms",
    "verify_lean_batch",
    "verify_lean_file",
    "verify_olean_with_lean4checker",
    "CadicalPortfolio",
    "SolveResult",
    "SolveStatus",
    "find_cadical",
    "CacheConfig",
    "JobRequirements",
    "NodeInfo",
    "detect_local_node",
    "parse_clab_status",
    "select_node",
    "CNF",
    "parse_dimacs_model",
    "verify_model",
    "LEFTTOSOLVE_PRESET",
    "PEQUALNP_PRESET",
    "STRICT_PRESET",
    "HygieneFinding",
    "HygienePolicy",
    "HygieneReport",
    "check_lean_file",
    "check_lean_source",
    "scan_repo_hygiene",
    "strip_lean_comments",
    "ManifestVerificationResult",
    "build_deterministic_zip",
    "escape_zenodo_html_math",
    "verify_zip_manifest",
]
