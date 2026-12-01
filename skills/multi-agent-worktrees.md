---
name: multi-agent-worktrees
description: Isolate concurrent AI coding agents using git worktrees, disjoint file ownership, and non-polluting local excludes so parallel proofs never collide on leases, branches, or git locks.
---

# Skill: Multi-Agent Git Worktrees & Disjoint Ownership

Running two or more AI coding agents inside the same git checkout guarantees corrupted leases, dirty `git status` failures at submission time, and `index.lock` races.

## 1. One Worktree Per Agent

Create a dedicated worktree from `upstream/main` for each concurrent agent:

```bash
git -C upstream-repo worktree add ../wt-agent-1 upstream/main
git -C upstream-repo worktree add ../wt-agent-2 upstream/main
```

Why this works:
- Each agent gets its own working tree, `.pnp/` or `.oma/` lease metadata directory, and staging index.
- All worktrees share the underlying `.git/objects` store (cheap disk usage, instant branch creation).
- Submission tools that refuse to run on dirty trees or switch branches never disturb sibling agents.

## 2. Keep Agent Playbooks Invisible to `git status`

Submission wrappers routinely fail if untracked `AGENTS.md`, `CLAUDE.md`, or `GEMINI.md` files appear in `git status`. Add them to the worktree-local git exclude file instead of editing tracked `.gitignore`:

```bash
EXCLUDE="$(git -C ../wt-agent-1 rev-parse --git-path info/exclude)"
printf 'AGENTS.md\nCLAUDE.md\nGEMINI.md\n' >> "$EXCLUDE"
```

## 3. Enforce Disjoint Ownership & Single Source of Truth

- **Never keep two writable copies of the same ledger or tool tree** (e.g., duplicating a repo via `git subtree` while continuing to commit to both). One repository is canonical; everything else consumes it read-only or as a versioned dependency.
- **Never store secrets or private scratch spaces inside a public git checkout** — not even inside `.gitignore`d directories like `.private/`. Keep credentials in `~/.config/<tool>/` or `~/.local/share/<tool>/` with `0600` permissions.
- **Clean up merged worktrees promptly** (`git worktree remove ../wt-agent-1 && git worktree prune`) so branches and stale leases do not accumulate.
