"""Standalone pure-kernel Lean 4 certificate engines (zero native_decide, zero sorry).

Each engine produces a self-contained ``import Mathlib`` Lean 4 proof relying
strictly on standard Lean axioms (``propext``, ``Classical.choice``,
``Quot.sound``) and shallow pure-kernel ``decide`` checkers designed to avoid
``maxRecDepth`` blowups:

- 3-coloring UNSAT (S_3 symmetry breaking + unit-propagation/MRV refutation tree)
- Vertex-disjoint infinite directed walks YES (lead + cycle lasso witness)
- Vertex-disjoint infinite directed walks NO (pure ``List Bool`` branch-and-prune
  certificate with zero ``Nat.pow``/``div``/``mod`` arithmetic)
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Any, Sequence


@dataclass(frozen=True)
class Color3Cert:
    """Compact S_3-broken 3-coloring UNSAT refutation tree."""

    nodes: int
    n_vertices: int
    u0: int
    v0: int
    tree: tuple[Any, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "nodes": self.nodes,
            "n_vertices": self.n_vertices,
            "u0": self.u0,
            "v0": self.v0,
            "tree": self.tree,
        }


@dataclass(frozen=True)
class DisjointWalksYes:
    """Witness of two vertex-disjoint infinite directed walks (lead + cycle)."""

    lp: tuple[int, ...]
    cp: tuple[int, ...]
    lq: tuple[int, ...]
    cq: tuple[int, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "lp": list(self.lp),
            "cp": list(self.cp),
            "lq": list(self.lq),
            "cq": list(self.cq),
        }


@dataclass(frozen=True)
class DisjointWalksNo:
    """Pure List-Bool branch-and-prune refutation tree for no two disjoint walks."""

    nodes: int
    n_vertices: int
    tree: tuple[Any, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "nodes": self.nodes,
            "n_vertices": self.n_vertices,
            "tree": self.tree,
        }


# ---------------------------------------------------------------------------
# 1. 3-Coloring UNSAT
# ---------------------------------------------------------------------------


def solve_3col_unsat(
    edges: Sequence[tuple[int, int]],
    n_vertices: int | None = None,
    *,
    max_nodes: int = 8000,
    top_edges: int = 30,
) -> Color3Cert | None:
    """Find a small S_3-broken unit-prop/MRV refutation tree proving ``edges`` is not 3-colorable.

    Returns ``None`` if the graph is 3-colorable or exceeds ``max_nodes``.
    """
    edge_list = [(int(u), int(v)) for u, v in edges]
    if not edge_list:
        return None
    n = n_vertices if n_vertices is not None else max(max(u, v) for u, v in edge_list) + 1
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edge_list:
        if u == v:
            return Color3Cert(nodes=1, n_vertices=n, u0=u, v0=v, tree=("clash", u, v))
        adj[u].append(v)
        adj[v].append(u)

    def rec(col: list[int | None], budget: int) -> tuple[tuple[Any, ...] | None, int]:
        if budget <= 0:
            return None, 0
        for u, v in edge_list:
            if col[u] is not None and col[v] is not None and col[u] == col[v]:
                return ("clash", u, v), 1
        for v in range(n):
            if col[v] is not None:
                continue
            used: dict[int, int] = {}
            for u in adj[v]:
                cu = col[u]
                if cu is not None:
                    used[cu] = u
            if len(used) >= 2:
                keys = list(used.keys())[:2]
                forced_c = ({0, 1, 2} - set(keys)).pop()
                col2 = list(col)
                col2[v] = forced_c
                sub, cnt = rec(col2, budget - 1)
                if sub is None or sub[0] == "SAT":
                    return sub, 0
                return ("force", v, forced_c, used[keys[0]], used[keys[1]], sub), cnt + 1
        cands = [v for v in range(n) if col[v] is None]
        if not cands:
            return ("SAT",), 0
        v = max(
            cands,
            key=lambda x: (len({col[u] for u in adj[x] if col[u] is not None}), len(adj[x])),
        )
        subs: list[tuple[Any, ...]] = []
        tot = 1
        rem = budget - 1
        for c in range(3):
            col2 = list(col)
            col2[v] = c
            sub, cnt = rec(col2, rem)
            if sub is None or sub[0] == "SAT":
                return sub, 0
            subs.append(sub)
            tot += cnt
            rem -= cnt
        return ("split", v, subs[0], subs[1], subs[2]), tot

    edges_sorted = sorted(edge_list, key=lambda e: len(adj[e[0]]) + len(adj[e[1]]), reverse=True)
    best: Color3Cert | None = None
    for u, v in edges_sorted[:top_edges]:
        col: list[int | None] = [None] * n
        col[u] = 0
        col[v] = 1
        limit = (best.nodes - 1) if best is not None else max_nodes
        tree, cnt = rec(col, limit)
        if tree is not None and tree[0] == "SAT":
            return None
        if tree is not None and (best is None or cnt < best.nodes):
            best = Color3Cert(nodes=cnt, n_vertices=n, u0=u, v0=v, tree=tree)
            if cnt <= 20:
                break
    return best


def format_3col_cert(tree: Sequence[Any]) -> str:
    tag = tree[0]
    if tag == "clash":
        return f"(.clash {tree[1]} {tree[2]})"
    if tag == "force":
        return f"(.force {tree[1]} {tree[2]} {tree[3]} {tree[4]} {format_3col_cert(tree[5])})"
    if tag == "split":
        return (
            f"(.split {tree[1]} {format_3col_cert(tree[2])} "
            f"{format_3col_cert(tree[3])} {format_3col_cert(tree[4])})"
        )
    raise ValueError(f"Unknown 3-coloring cert node: {tag!r}")


def _fmt_edges(edges: Sequence[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({int(u)}, {int(v)})" for u, v in edges) + "]"


def render_3col_unsat_lean(
    theorem_name: str,
    edges: Sequence[tuple[int, int]],
    cert: Color3Cert,
    *,
    namespace: str | None = None,
    extra_imports: Sequence[str] = (),
) -> str:
    """Render a standalone ``import Mathlib`` Lean 4 proof that ``edges`` has no 3-coloring."""
    ns = namespace or f"{theorem_name}_Cert"
    edges_str = _fmt_edges(edges)
    cert_str = format_3col_cert(cert.tree)
    imports = "\n".join(["import Mathlib", *(f"import {m}" for m in extra_imports)])
    return f"""{imports}

namespace {ns}

private def edges : List (ℕ × ℕ) :=
  {edges_str}

private def hasEdge (u v : ℕ) : Bool :=
  edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private inductive Cert where
  | clash (u v : ℕ)
  | force (v : ℕ) (c : Fin 3) (u1 u2 : ℕ) (k : Cert)
  | split (v : ℕ) (k0 k1 k2 : Cert)

private def checkCert (a : List (Option (Fin 3))) : Cert → Bool
  | .clash u v =>
      hasEdge u v &&
      match a.getD u none, a.getD v none with
      | some c1, some c2 => c1 == c2
      | _, _ => false
  | .force v c u1 u2 k =>
      hasEdge v u1 && hasEdge v u2 &&
      match a.getD u1 none, a.getD u2 none with
      | some c1, some c2 =>
          c1 != c && c2 != c && c1 != c2 &&
          checkCert (a.set v (some c)) k
      | _, _ => false
  | .split v k0 k1 k2 =>
      checkCert (a.set v (some 0)) k0 &&
      checkCert (a.set v (some 1)) k1 &&
      checkCert (a.set v (some 2)) k2

private lemma hasEdge_ne {{col : ℕ → Fin 3}} (hcol : ∀ e ∈ edges, col e.1 ≠ col e.2)
    {{u v : ℕ}} (h : hasEdge u v = true) : col u ≠ col v := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hcol e he
  · exact (hcol e he).symm

private lemma set_agree {{col : ℕ → Fin 3}} {{a : List (Option (Fin 3))}} {{v : ℕ}} {{c : Fin 3}}
    (ha : ∀ i ci, a.getD i none = some ci → col i = ci) (hv : col v = c) :
    ∀ i ci, (a.set v (some c)).getD i none = some ci → col i = ci := by
  intro i ci hi
  by_cases hlt : i < a.length
  · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set] at hi
    split_ifs at hi with hvi
    · injection hi with h; exact hvi ▸ h ▸ hv
    · exact ha i ci (by rw [List.getD_eq_getElem _ _ hlt]; exact hi)
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi

private lemma fin3_forced (x c c1 c2 : Fin 3) (h1 : x ≠ c1) (h2 : x ≠ c2)
    (hc1 : c1 ≠ c) (hc2 : c2 ≠ c) (h12 : c1 ≠ c2) : x = c := by
  fin_cases x <;> fin_cases c <;> fin_cases c1 <;> fin_cases c2 <;> simp_all

private lemma checkCert_sound {{col : ℕ → Fin 3}} (hcol : ∀ e ∈ edges, col e.1 ≠ col e.2) :
    ∀ (cert : Cert) (a : List (Option (Fin 3))),
      (∀ i ci, a.getD i none = some ci → col i = ci) →
      checkCert a cert = true → False := by
  intro cert
  induction cert with
  | clash u v =>
      intro a ha hc
      simp only [checkCert, Bool.and_eq_true] at hc
      have hne := hasEdge_ne hcol hc.1
      cases hu : a.getD u none with
      | none => rw [hu] at hc; cases hc.2
      | some c1 =>
          cases hv : a.getD v none with
          | none => rw [hu, hv] at hc; cases hc.2
          | some c2 =>
              rw [hu, hv] at hc
              have heq : c1 = c2 := beq_iff_eq.mp hc.2
              exact hne ((ha u c1 hu).trans (heq.trans (ha v c2 hv).symm))
  | force v c u1 u2 k ih =>
      intro a ha hc
      simp only [checkCert, Bool.and_eq_true] at hc
      rcases hc with ⟨⟨he1, he2⟩, hrest⟩
      cases hu1 : a.getD u1 none with
      | none => rw [hu1] at hrest; cases hrest
      | some c1 =>
          cases hu2 : a.getD u2 none with
          | none => rw [hu1, hu2] at hrest; cases hrest
          | some c2 =>
              rw [hu1, hu2] at hrest
              simp only [Bool.and_eq_true, bne_iff_ne] at hrest
              rcases hrest with ⟨⟨⟨hne1, hne2⟩, hne12⟩, hk⟩
              have hv1 : col v ≠ c1 := by rw [← ha u1 c1 hu1]; exact hasEdge_ne hcol he1
              have hv2 : col v ≠ c2 := by rw [← ha u2 c2 hu2]; exact hasEdge_ne hcol he2
              have hcv : col v = c := fin3_forced (col v) c c1 c2 hv1 hv2 hne1 hne2 hne12
              exact ih (a.set v (some c)) (set_agree ha hcv) hk
  | split v k0 k1 k2 ih0 ih1 ih2 =>
      intro a ha hc
      simp only [checkCert, Bool.and_eq_true] at hc
      rcases hc with ⟨⟨h0, h1⟩, h2⟩
      match hv : col v with
      | ⟨0, _⟩ => exact ih0 (a.set v (some 0)) (set_agree ha hv) h0
      | ⟨1, _⟩ => exact ih1 (a.set v (some 1)) (set_agree ha hv) h1
      | ⟨2, _⟩ => exact ih2 (a.set v (some 2)) (set_agree ha hv) h2

private def initAssign : List (Option (Fin 3)) :=
  ((List.replicate {cert.n_vertices} none).set {cert.u0} (some 0)).set {cert.v0} (some 1)

private def mainCert : Cert :=
  {cert_str}

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end {ns}

theorem {theorem_name} :
    ∀ (E : List (ℕ × ℕ)), E = {edges_str} →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ {ns}.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : {ns}.hasEdge {cert.u0} {cert.v0} = true := by decide
  have hne0 : col {cert.u0} ≠ col {cert.v0} := {ns}.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col {cert.u0} then 0 else if col v = col {cert.v0} then 1 else 2
  have hcol' : ∀ e ∈ {ns}.edges, col' e.1 ≠ col' e.2 := fun e he =>
    {ns}.perm_ne (col {cert.u0}) (col {cert.v0}) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' {cert.u0} = 0 := by simp [col']
  have hv0 : col' {cert.v0} = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate {cert.n_vertices} (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < {cert.n_vertices}
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, {ns}.initAssign.getD i none = some ci → col' i = ci :=
    {ns}.set_agree ({ns}.set_agree hbase_agree hu0) hv0
  exact {ns}.checkCert_sound hcol' {ns}.mainCert {ns}.initAssign hinit_agree {ns}.mainCert_ok
"""


# ---------------------------------------------------------------------------
# 2. Vertex-Disjoint Infinite Directed Walks (YES — Lasso Witness)
# ---------------------------------------------------------------------------


def _find_lasso(adj: Sequence[Sequence[int]], start: int, allowed: set[int]) -> tuple[list[int], list[int]] | None:
    if start not in allowed:
        return None
    parent: dict[int, int | None] = {start: None}
    q = deque([start])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v in allowed and v not in parent:
                parent[v] = u
                q.append(v)

    best: tuple[int, list[int], list[int]] | None = None
    for u in parent:
        dist_p: dict[int, int] = {}
        dq: deque[int] = deque()
        for nxt in adj[u]:
            if nxt in allowed:
                if nxt == u:
                    path: list[int] = []
                    cur: int | None = u
                    while cur is not None:
                        path.append(cur)
                        cur = parent[cur]
                    path.reverse()
                    lead = path[:-1]
                    cand = (len(lead) + 1, lead, [u])
                    if best is None or cand[0] < best[0]:
                        best = cand
                    break
                if nxt not in dist_p:
                    dist_p[nxt] = u
                    dq.append(nxt)
        else:
            found = False
            while dq and not found:
                x = dq.popleft()
                for y in adj[x]:
                    if y not in allowed:
                        continue
                    if y == u:
                        cyc = [x]
                        cur_v = x
                        while dist_p[cur_v] != u:
                            cur_v = dist_p[cur_v]
                            cyc.append(cur_v)
                        cyc.append(u)
                        cyc.reverse()
                        path = []
                        cur = u
                        while cur is not None:
                            path.append(cur)
                            cur = parent[cur]
                        path.reverse()
                        lead = path[:-1]
                        cand = (len(lead) + len(cyc), lead, cyc)
                        if best is None or cand[0] < best[0]:
                            best = cand
                        found = True
                        break
                    if y not in dist_p:
                        dist_p[y] = x
                        dq.append(y)
    if best is None:
        return None
    return best[1], best[2]


def solve_disjoint_walks_yes(
    adj: Sequence[Sequence[int]],
    p0: int,
    q0: int,
    *,
    max_lassos: int = 20000,
) -> DisjointWalksYes | None:
    """Find vertex-disjoint directed lassos starting at ``p0`` and ``q0``."""
    n = len(adj)
    if p0 == q0 or not (0 <= p0 < n and 0 <= q0 < n):
        return None
    p_lassos: list[tuple[list[int], list[int], set[int]]] = []

    def dfs_p(path: list[int], in_path: set[int]) -> None:
        if len(p_lassos) >= max_lassos:
            return
        u = path[-1]
        for v in adj[u]:
            if v == q0 or not (0 <= v < n):
                continue
            if v in in_path:
                idx = path.index(v)
                p_lassos.append((path[:idx], path[idx:], set(path)))
            elif len(path) < n:
                in_path.add(v)
                path.append(v)
                dfs_p(path, in_path)
                path.pop()
                in_path.remove(v)

    dfs_p([p0], {p0})
    p_lassos.sort(key=lambda t: len(t[2]))
    all_v = set(range(n))
    for lead_p, cyc_p, used_p in p_lassos:
        res_q = _find_lasso(adj, q0, all_v - used_p)
        if res_q is not None:
            lead_q, cyc_q = res_q
            return DisjointWalksYes(
                lp=tuple(lead_p),
                cp=tuple(cyc_p),
                lq=tuple(lead_q),
                cq=tuple(cyc_q),
            )
    return None


def _fmt_adj(adj: Sequence[Sequence[int]]) -> str:
    return "[" + ", ".join("[" + ", ".join(str(int(v)) for v in row) + "]" for row in adj) + "]"


def render_disjoint_walks_yes_lean(
    theorem_name: str,
    adj: Sequence[Sequence[int]],
    p0: int,
    q0: int,
    witness: DisjointWalksYes,
    *,
    namespace: str | None = None,
    extra_imports: Sequence[str] = (),
) -> str:
    """Render a standalone ``import Mathlib`` Lean 4 proof of two disjoint endless walks."""
    ns = namespace or f"{theorem_name}_Cert"
    adj_str = _fmt_adj(adj)
    imports = "\n".join(["import Mathlib", *(f"import {m}" for m in extra_imports)])
    return f"""{imports}

namespace {ns}

private def N : List (List ℕ) := {adj_str}
private def Lp : List ℕ := {list(witness.lp)}
private def Cp : List ℕ := {list(witness.cp)}
private def Lq : List ℕ := {list(witness.lq)}
private def Cq : List ℕ := {list(witness.cq)}

private def walk (L C : List ℕ) (i : ℕ) : ℕ :=
  if i < L.length then L.getD i 0 else C.getD ((i - L.length) % C.length) 0

private lemma walk_mem {{L C : List ℕ}} (hC : 0 < C.length) (i : ℕ) :
    walk L C i ∈ L ++ C := by
  unfold walk
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
    exact List.mem_append_left C (List.getElem_mem h)
  · have hm : (i - L.length) % C.length < C.length := Nat.mod_lt _ hC
    rw [List.getD_eq_getElem _ _ hm]
    exact List.mem_append_right L (List.getElem_mem hm)

private lemma walk_step {{L C : List ℕ}} (hC : 0 < C.length)
    (hL : ∀ r : Fin L.length,
      (if r.val + 1 < L.length then L.getD (r.val + 1) 0 else C.getD 0 0) ∈ N.getD (L.getD r.val 0) [])
    (hCy : ∀ r : Fin C.length,
      C.getD ((r.val + 1) % C.length) 0 ∈ N.getD (C.getD r.val 0) [])
    (i : ℕ) :
    walk L C (i + 1) ∈ N.getD (walk L C i) [] := by
  unfold walk
  by_cases h1 : i < L.length
  · simp only [h1, ite_true]
    by_cases h2 : i + 1 < L.length
    · simp only [h2, ite_true]
      have := hL ⟨i, h1⟩
      simpa [h2] using this
    · simp only [h2, ite_false]
      have heq : i + 1 - L.length = 0 := by omega
      rw [heq, Nat.zero_mod]
      have := hL ⟨i, h1⟩
      simpa [h2] using this
  · have h2 : ¬ i + 1 < L.length := by omega
    simp only [h1, h2, ite_false]
    have hmod : (i + 1 - L.length) % C.length = ((i - L.length) % C.length + 1) % C.length := by
      have : i + 1 - L.length = (i - L.length) + 1 := by omega
      simp [this, Nat.add_mod]
    rw [hmod]
    exact hCy ⟨(i - L.length) % C.length, Nat.mod_lt _ hC⟩

end {ns}

theorem {theorem_name} :
    let N : List (List ℕ) := {adj_str}
    ∃ p q : ℕ → ℕ, p 0 = {p0} ∧ q 0 = {q0} ∧
      (∀ i, p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) []) ∧
      (∀ i j, p i ≠ q j) := by
  dsimp only
  refine ⟨{ns}.walk {ns}.Lp {ns}.Cp, {ns}.walk {ns}.Lq {ns}.Cq, by decide, by decide, ?_, ?_⟩
  · have hpL : ∀ r : Fin {ns}.Lp.length,
        (if r.val + 1 < {ns}.Lp.length then {ns}.Lp.getD (r.val + 1) 0 else {ns}.Cp.getD 0 0) ∈
        {ns}.N.getD ({ns}.Lp.getD r.val 0) [] := by decide
    have hpC : ∀ r : Fin {ns}.Cp.length,
        {ns}.Cp.getD ((r.val + 1) % {ns}.Cp.length) 0 ∈
        {ns}.N.getD ({ns}.Cp.getD r.val 0) [] := by decide
    have hqL : ∀ r : Fin {ns}.Lq.length,
        (if r.val + 1 < {ns}.Lq.length then {ns}.Lq.getD (r.val + 1) 0 else {ns}.Cq.getD 0 0) ∈
        {ns}.N.getD ({ns}.Lq.getD r.val 0) [] := by decide
    have hqC : ∀ r : Fin {ns}.Cq.length,
        {ns}.Cq.getD ((r.val + 1) % {ns}.Cq.length) 0 ∈
        {ns}.N.getD ({ns}.Cq.getD r.val 0) [] := by decide
    intro i
    exact ⟨{ns}.walk_step (by decide) hpL hpC i, {ns}.walk_step (by decide) hqL hqC i⟩
  · have hdisj : ∀ x ∈ {ns}.Lp ++ {ns}.Cp, ∀ y ∈ {ns}.Lq ++ {ns}.Cq, x ≠ y := by decide
    intro i j
    exact hdisj _ ({ns}.walk_mem (by decide) i) _ ({ns}.walk_mem (by decide) j)
"""


# ---------------------------------------------------------------------------
# 3. Vertex-Disjoint Infinite Directed Walks (NO — Pure List-Bool Cert)
# ---------------------------------------------------------------------------


def _prune_trace(adj: Sequence[Sequence[int]], mask: int) -> tuple[int, list[int]]:
    n = len(adj)
    drops: list[int] = []
    changed = True
    while changed:
        changed = False
        for v in range(n):
            if (mask >> v) & 1:
                if not any((mask >> u) & 1 for u in adj[v]):
                    mask &= ~(1 << v)
                    drops.append(v)
                    changed = True
    return mask, drops


def _wrap_drops(kind: str, drops: Sequence[int], inner: tuple[Any, ...]) -> tuple[Any, ...]:
    cur = inner
    for v in reversed(drops):
        cur = (kind, v, cur)
    return cur


def _solve_nowalk_rec(
    adj: Sequence[Sequence[int]],
    p0: int,
    q0: int,
    mask_a: int,
    mask_b: int,
    budget: int,
) -> tuple[tuple[Any, ...] | None, int]:
    if budget <= 0:
        return None, 0
    mask_a, d_a = _prune_trace(adj, mask_a)
    if not ((mask_a >> p0) & 1):
        return _wrap_drops("dropP", d_a, ("deadP",)), len(d_a) + 1
    mask_b, d_b = _prune_trace(adj, mask_b)
    if not ((mask_b >> q0) & 1):
        return (
            _wrap_drops("dropP", d_a, _wrap_drops("dropQ", d_b, ("deadQ",))),
            len(d_a) + len(d_b) + 1,
        )

    n = len(adj)
    both = mask_a & mask_b
    prefix_cost = len(d_a) + len(d_b)
    rem = budget - prefix_cost - 1
    if rem <= 0:
        return None, 0

    for v in range(n):
        if (both >> v) & 1:
            a1, d1 = _prune_trace(adj, mask_a & ~(1 << v))
            if not ((a1 >> p0) & 1):
                sub, cnt = _solve_nowalk_rec(adj, p0, q0, mask_a, mask_b & ~(1 << v), rem - len(d1) - 1)
                if sub is None:
                    return None, 0
                node = ("split", v, _wrap_drops("dropP", d1, ("deadP",)), sub)
                return (
                    _wrap_drops("dropP", d_a, _wrap_drops("dropQ", d_b, node)),
                    prefix_cost + 1 + len(d1) + 1 + cnt,
                )
            b2, d2 = _prune_trace(adj, mask_b & ~(1 << v))
            if not ((b2 >> q0) & 1):
                sub, cnt = _solve_nowalk_rec(adj, p0, q0, mask_a & ~(1 << v), mask_b, rem - len(d2) - 1)
                if sub is None:
                    return None, 0
                node = ("split", v, sub, _wrap_drops("dropQ", d2, ("deadQ",)))
                return (
                    _wrap_drops("dropP", d_a, _wrap_drops("dropQ", d_b, node)),
                    prefix_cost + 1 + len(d2) + 1 + cnt,
                )

    cands = [v for v in range(n) if (both >> v) & 1]
    if not cands:
        return None, 0

    def score(v: int) -> int:
        a1, _ = _prune_trace(adj, mask_a & ~(1 << v))
        b2, _ = _prune_trace(adj, mask_b & ~(1 << v))
        return a1.bit_count() + b2.bit_count()

    v = min(cands, key=score)
    s1, c1 = _solve_nowalk_rec(adj, p0, q0, mask_a & ~(1 << v), mask_b, rem)
    if s1 is None:
        return None, 0
    s2, c2 = _solve_nowalk_rec(adj, p0, q0, mask_a, mask_b & ~(1 << v), rem - c1)
    if s2 is None:
        return None, 0
    node = ("split", v, s1, s2)
    return _wrap_drops("dropP", d_a, _wrap_drops("dropQ", d_b, node)), prefix_cost + 1 + c1 + c2


def solve_disjoint_walks_no(
    adj: Sequence[Sequence[int]],
    p0: int,
    q0: int,
    *,
    budget: int = 4000,
) -> DisjointWalksNo | None:
    """Build a pure List-Bool refutation tree proving no two vertex-disjoint infinite walks exist."""
    n = len(adj)
    if not (0 <= p0 < n and 0 <= q0 < n):
        return None
    allm = (1 << n) - 1
    tree, cnt = _solve_nowalk_rec(adj, p0, q0, allm & ~(1 << q0), allm & ~(1 << p0), budget)
    if tree is None:
        return None
    return DisjointWalksNo(nodes=cnt, n_vertices=n, tree=tree)


def format_nowalk_cert(tree: Sequence[Any]) -> str:
    tag = tree[0]
    if tag == "deadP":
        return ".deadP"
    if tag == "deadQ":
        return ".deadQ"
    if tag == "dropP":
        return f"(.dropP {tree[1]} {format_nowalk_cert(tree[2])})"
    if tag == "dropQ":
        return f"(.dropQ {tree[1]} {format_nowalk_cert(tree[2])})"
    if tag == "split":
        return f"(.split {tree[1]} {format_nowalk_cert(tree[2])} {format_nowalk_cert(tree[3])})"
    raise ValueError(f"Unknown nowalk cert node: {tag!r}")


def render_disjoint_walks_no_lean(
    theorem_name: str,
    adj: Sequence[Sequence[int]],
    p0: int,
    q0: int,
    cert: DisjointWalksNo,
    *,
    namespace: str | None = None,
    extra_imports: Sequence[str] = (),
) -> str:
    """Render a standalone ``import Mathlib`` Lean 4 refutation of two disjoint endless walks."""
    ns = namespace or f"{theorem_name}_Cert"
    adj_str = _fmt_adj(adj)
    cert_str = format_nowalk_cert(cert.tree)
    imports = "\n".join(["import Mathlib", *(f"import {m}" for m in extra_imports)])
    return f"""{imports}

namespace {ns}

private def N : List (List ℕ) := {adj_str}

private inductive Cert where
  | deadP
  | deadQ
  | dropP (v : ℕ) (k : Cert)
  | dropQ (v : ℕ) (k : Cert)
  | split (v : ℕ) (k1 k2 : Cert)

private def checkCert (p0 q0 : ℕ) (A B : List Bool) : Cert → Bool
  | .deadP => !(A.getD p0 false)
  | .deadQ => !(B.getD q0 false)
  | .dropP v k =>
      (N.getD v []).all (fun u => !(A.getD u false)) &&
      checkCert p0 q0 (A.set v false) B k
  | .dropQ v k =>
      (N.getD v []).all (fun u => !(B.getD u false)) &&
      checkCert p0 q0 A (B.set v false) k
  | .split v k1 k2 =>
      checkCert p0 q0 (A.set v false) B k1 &&
      checkCert p0 q0 A (B.set v false) k2

private def initA : List Bool := (List.replicate {cert.n_vertices} true).set {q0} false
private def initB : List Bool := (List.replicate {cert.n_vertices} true).set {p0} false

private def mainCert : Cert :=
  {cert_str}

private lemma mainCert_ok : checkCert {p0} {q0} initA initB mainCert = true := by
  decide

private lemma set_false_ok {{A : List Bool}} {{f : ℕ → Bool}} {{v : ℕ}}
    (hA : ∀ u, f u = true → A.getD u false = true) (hfv : f v = false) :
    ∀ u, f u = true → (A.set v false).getD u false = true := by
  intro u hfu
  have huv : u ≠ v := by rintro rfl; rw [hfv] at hfu; cases hfu
  have h1 := hA u hfu
  by_cases hlt : u < A.length
  · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set]
    simp only [Ne.symm huv, ite_false]
    rw [← List.getD_eq_getElem _ _ hlt]
    exact h1
  · rw [List.getD_eq_default _ _ (by omega)] at h1; cases h1

private lemma checkCert_sound (fp fq : ℕ → Bool) (p0 q0 : ℕ)
    (hp0 : fp p0 = true) (hq0 : fq q0 = true)
    (hdisj : ∀ v, fp v = true → fq v = true → False)
    (hcp : ∀ v, fp v = true → ∃ u ∈ N.getD v [], fp u = true)
    (hcq : ∀ v, fq v = true → ∃ u ∈ N.getD v [], fq u = true) :
    ∀ (cert : Cert) (A B : List Bool),
      (∀ u, fp u = true → A.getD u false = true) →
      (∀ u, fq u = true → B.getD u false = true) →
      checkCert p0 q0 A B cert = true → False := by
  intro cert
  induction cert with
  | deadP =>
      intro A B hA _ hc
      simp only [checkCert, Bool.not_eq_true'] at hc
      have := hA p0 hp0; rw [hc] at this; cases this
  | deadQ =>
      intro A B _ hB hc
      simp only [checkCert, Bool.not_eq_true'] at hc
      have := hB q0 hq0; rw [hc] at this; cases this
  | dropP v k ih =>
      intro A B hA hB hc
      simp only [checkCert, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
      have hfv : fp v = false := by
        cases h : fp v
        · rfl
        · rcases hcp v h with ⟨u, hu_mem, hu_f⟩
          have h1 := hc.1 u hu_mem
          have h2 := hA u hu_f
          rw [h1] at h2; cases h2
      exact ih (A.set v false) B (set_false_ok hA hfv) hB hc.2
  | dropQ v k ih =>
      intro A B hA hB hc
      simp only [checkCert, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
      have hfv : fq v = false := by
        cases h : fq v
        · rfl
        · rcases hcq v h with ⟨u, hu_mem, hu_f⟩
          have h1 := hc.1 u hu_mem
          have h2 := hB u hu_f
          rw [h1] at h2; cases h2
      exact ih A (B.set v false) hA (set_false_ok hB hfv) hc.2
  | split v k1 k2 ih1 ih2 =>
      intro A B hA hB hc
      simp only [checkCert, Bool.and_eq_true] at hc
      cases hfv : fp v with
      | false => exact ih1 (A.set v false) B (set_false_ok hA hfv) hB hc.1
      | true =>
          have hfqv : fq v = false := by
            cases h : fq v
            · rfl
            · exact absurd h (fun hh => hdisj v hfv hh)
          exact ih2 A (B.set v false) hA (set_false_ok hB hfqv) hc.2

private lemma N_bounds : ∀ v ∈ List.range N.length, ∀ u ∈ N.getD v [], u < N.length := by
  decide

private lemma walk_lt {{w : ℕ → ℕ}} (hw0 : w 0 < N.length)
    (hstep : ∀ i, w (i + 1) ∈ N.getD (w i) []) : ∀ i, w i < N.length := by
  intro i
  induction i with
  | zero => exact hw0
  | succ i ih => exact N_bounds (w i) (List.mem_range.mpr ih) (w (i + 1)) (hstep i)

end {ns}

theorem {theorem_name} :
    let N : List (List ℕ) := {adj_str}
    ¬ ∃ p q : ℕ → ℕ, p 0 = {p0} ∧ q 0 = {q0} ∧
      (∀ i, p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) []) ∧
      (∀ i j, p i ≠ q j) := by
  classical
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hp0_lt : {p0} < {ns}.N.length := by decide
  have hq0_lt : {q0} < {ns}.N.length := by decide
  have hp_lt : ∀ i, p i < {ns}.N.length :=
    {ns}.walk_lt (by rw [hp0]; exact hp0_lt) (fun i => (hstep i).1)
  have hq_lt : ∀ j, q j < {ns}.N.length :=
    {ns}.walk_lt (by rw [hq0]; exact hq0_lt) (fun j => (hstep j).2)
  let fp : ℕ → Bool := fun v => decide (∃ i, p i = v)
  let fq : ℕ → Bool := fun v => decide (∃ j, q j = v)
  have hfp_p0 : fp {p0} = true := decide_eq_true ⟨0, hp0⟩
  have hfq_q0 : fq {q0} = true := decide_eq_true ⟨0, hq0⟩
  have hfpq_disj : ∀ v, fp v = true → fq v = true → False := by
    intro v h1 h2
    rw [decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨i, hi⟩
    rcases h2 with ⟨j, hj⟩
    exact hdisj i j (hi.trans hj.symm)
  have hfp_closed : ∀ v, fp v = true → ∃ u ∈ {ns}.N.getD v [], fp u = true := by
    intro v hfv
    rw [decide_eq_true_eq] at hfv
    rcases hfv with ⟨i, hi⟩
    exact ⟨p (i + 1), hi ▸ (hstep i).1, decide_eq_true ⟨i + 1, rfl⟩⟩
  have hfq_closed : ∀ v, fq v = true → ∃ u ∈ {ns}.N.getD v [], fq u = true := by
    intro v hfv
    rw [decide_eq_true_eq] at hfv
    rcases hfv with ⟨j, hj⟩
    exact ⟨q (j + 1), hj ▸ (hstep j).2, decide_eq_true ⟨j + 1, rfl⟩⟩
  have hA0 : ∀ u, fp u = true → {ns}.initA.getD u false = true := by
    apply {ns}.set_false_ok
    · intro u hfu
      rw [decide_eq_true_eq] at hfu
      rcases hfu with ⟨i, rfl⟩
      have hlt : p i < {cert.n_vertices} := hp_lt i
      rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
    · rw [decide_eq_false_iff_not]
      rintro ⟨i, hi⟩
      exact hdisj i 0 (hi.trans hq0.symm)
  have hB0 : ∀ u, fq u = true → {ns}.initB.getD u false = true := by
    apply {ns}.set_false_ok
    · intro u hfu
      rw [decide_eq_true_eq] at hfu
      rcases hfu with ⟨j, rfl⟩
      have hlt : q j < {cert.n_vertices} := hq_lt j
      rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
    · rw [decide_eq_false_iff_not]
      rintro ⟨j, hj⟩
      exact hdisj 0 j (hp0.trans hj.symm)
  exact {ns}.checkCert_sound fp fq {p0} {q0} hfp_p0 hfq_q0
    hfpq_disj hfp_closed hfq_closed {ns}.mainCert {ns}.initA {ns}.initB hA0 hB0 {ns}.mainCert_ok
"""
