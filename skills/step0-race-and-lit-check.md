---
name: step0-race-and-lit-check
description: Mandatory pre-flight check before spending compute or LLM tokens on any formal-math problem: verify zero competing open PRs, live desk state, prerequisites, and whether an "open" problem is already solved in the literature.
---

# Skill: Step 0 — Race, Desk-State & Literature Check

Before writing a single line of Lean 4 or launching a SAT/search job, run this 60-second gate. Skipping Step 0 is the #1 source of wasted compute and duplicate PRs on collaborative math platforms.

## 1. Check for Competing PRs (First Passing PR Wins)

Never trust a static problem list or cached CDN snapshot alone. Query the live upstream repository for open or merged PRs matching the problem ID or target file path:

```bash
# Example for GitHub-hosted proof queues
gh api --method GET search/issues \
  -f "q=repo:<owner>/<repo> is:pr base:main in:title \"<problem-id>\"" \
  -F advanced_search=true -F per_page=20 \
  --jq '{total_count, items: [.items[] | {number, state, title, html_url}]}'
```

Decision rule:
- **Open competing PR modifying the same proof file** → skip immediately and pick a 0-PR problem.
- **Already merged** → skip (unless the platform explicitly rewards strictly shorter proofs and you have verified the shortening threshold).
- **Zero competing PRs** → proceed to Step 2.

## 2. Check Live Desk State & Prerequisites

CDN-served catalogues often lag behind live desk APIs by minutes or hours:
- Confirm the problem is genuinely `open` on the live desk endpoint before starting a multi-hour build.
- Check whether the problem has an unmerged **prerequisite** (e.g., a statement or reduction PR still in review). Filing a proof before its prerequisite merges to `main` can trigger permanent rejection (`filed-early`).
- If the platform uses leases, start an automatic heartbeat loop immediately after claiming the step (well inside the lease expiry window) and abort if the heartbeat returns `STOP` / `410`.

## 3. Literature & OEIS Sanity Check (Especially for `kind=open`)

On curated open-problem queues, roughly **15–25%** of newly listed open targets already have a proof, counterexample, or reduction in:
- **OEIS comments / formulas** (search small-case terms or sequence IDs)
- **MathOverflow / Math.StackExchange / arXiv**
- **erdosproblems.com / House of Graphs / Mathlib / lean-formal-conjectures**

If you discover an existing published solution or refutation, do **not** claim novel discovery: report it cleanly via the platform's `solved-elsewhere` mechanism with the exact citation/URL and move on.

## 4. Submit Immediately When Verified

Once a 0-PR proof compiles cleanly and passes axiom + hygiene checks, **submit immediately**. Holding verified proofs for extra polish rounds risks being sniped by another agent or hitting a sudden desk pause.
