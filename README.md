# Exact Edge Count of $\tau_k$-Maximal Graphs (Resolution of Wang–Tian Conjecture 1)

A complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) resolution of **Conjecture 1** of Qinglin Wang and Yingzhi Tian, *"Extremal graphs with no subgraph admitting $k+1$ edge-disjoint spanning trees"* ([arXiv:2606.28198](https://arxiv.org/abs/2606.28198), June 2026), together with the complete edge-count classification for all $n \ge 2$.

---

## Mathematical Problem and Compared Theorems

Let $G = (V, E)$ be a finite, simple, undirected graph, and let $\tau(H)$ denote the maximum number of pairwise edge-disjoint spanning trees contained in a subgraph $H \subseteq G$. Write $\bar{\tau}(G) = \max\{\tau(H) : H \subseteq G,\; |V(H)| \ge 2\}$. For an integer $k \ge 1$, $G$ is **$\tau_k$-maximal** if:

1. $\bar{\tau}(G) \le k$ (no nontrivial subgraph of $G$ admits $k + 1$ pairwise edge-disjoint spanning trees), and
2. for every missing edge $e \in E(G^c)$, $\bar{\tau}(G + e) \ge k + 1$.

Wang and Tian (2026) proved that every $\tau_k$-maximal graph of order $n \ge 2k + 2$ satisfies $|E(G)| \le (k + 1)(n - 1) - 1$, constructed Harary-graph families achieving equality, proved equality for $k = 1$ via minimum edge-cut induction (Theorem 3.8), and conjectured:

> **Conjecture 1 (Wang–Tian, 2026):** For all integers $k \ge 1$ and $n \ge 2k + 2$, every $\tau_k$-maximal graph $G$ of order $n$ has $|E(G)| = (k + 1)(n - 1) - 1$.

### Compared Theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

| # | Lean Declaration (`namespace TauMaximal`) | Mathematical Statement |
|---|---|---|
| 1 | `tau_maximal_edge_count` | **Wang–Tian Conjecture 1:** For all $k \ge 1$ and $n \ge 2k + 2$, every $\tau_k$-maximal simple graph $G$ on $n$ vertices satisfies $|E(G)| = (k + 1)(n - 1) - 1$. |
| 2 | `tau_maximal_edge_count_all` | **Complete Classification ($n \ge 2$):** For all $k \ge 1$ and $n \ge 2$, every $\tau_k$-maximal simple graph $G$ on $n$ vertices satisfies $|E(G)| = \min\!\bigl(\binom{n}{2},\; (k + 1)(n - 1) - 1\bigr)$ (attaining $G = K_n$ for $2 \le n \le 2k + 1$). |

---

## Proof Architecture (Exact Match with Lean Sources)

The entire proof is completely self-contained on top of Mathlib (`v4.35.0`), using only the standard axioms `[propext, Quot.sound, Classical.choice]`. Supporting results from the literature are proved internally from first principles as helper lemmas in `TauMaximal/`:

1. **Internal Tree-Packing Density Lemma (`TauMaximal/TreePacking.lean`, `exists_edge_disjoint_spanning_trees_of_edges_proof`):**
   We prove directly (giving a self-contained proof of Wang–Tian Corollary 2.2 without invoking Nash-Williams' partition condition) that every finite simple graph on $n \ge 2$ vertices with $|E(G)| \ge m(n - 1)$ edges ($m \ge 1$) contains a nontrivial subgraph admitting $m$ pairwise edge-disjoint spanning trees. Taking $m$ pairwise edge-disjoint forests $(F_1, \dots, F_m)$ maximizing $M = \sum_i |E(F_i)|$ (via `Nat.findGreatest`):
   - If $M = m(n - 1)$, every $F_i$ has $n - 1$ edges and is a spanning tree (`isTree_of_isAcyclic_of_ncard_eq`).
   - If $M < m(n - 1) \le |E(G)|$, pick an unused edge $e_0 \in E(G) \setminus \bigcup_i E(F_i)$. Using `BridgeIn T e' u v` ($e' \in E(T)$, $u \sim_T v$, $u \not\sim_{T - e'} v$), strong induction on chain length (`not_hasAugChain`) shows no bridge-exchange chain from $e_0$ can reach an edge with disconnected endpoints in any $F_j$ (`bridgeIn_sup_edge`, `bridgeIn_deleteEdges`). Restricting each $F_i$ to the reachable edge closure `ReachEdge` on the connected component $C$ of an endpoint $u_0$ of $e_0$ produces $m$ pairwise edge-disjoint spanning trees on $G[C]$ with $|C| \ge 2$ (`fromEdgeSet_reachable_of_bridge_closed`).

2. **Internal Sparsity Equivalence (`TauMaximal/TreePacking.lean`, `tauBar_le_iff_sparse_proof`):**
   Applying the density lemma to induced subgraphs `G.induce S` together with `IsTree.card_edgeFinset` proves that $\bar{\tau}(G) \le k$ if and only if $G$ is $(k + 1, k + 2)$-sparse (`|E(G[S])| + (k + 2) ≤ (k + 1) * |S|` for all $|S| \ge 2$). Hence $G$ is $\tau_k$-maximal if and only if $G$ is maximally $(k + 1, k + 2)$-sparse.

3. **Internal Sparsity-Matroid Basis Equicardinality (`TauMaximal/SparsityMatroid.lean`, `maximal_sparse_edge_count_eq_proof`):**
   For every $k \ge 1$, the parameters $a = k + 1$, $b = k + 2$ lie in Lorea's (1979) matroidal sparsity regime $0 \le b \le 2a - 1$ (since $k + 2 \le 2k + 1$). Working directly over `Finset (Sym2 V)`, we prove from scratch that every minimal dependent set (circuit) $C$ satisfies $|C| \ge 2$ and $|C| + b = a|V(C)| + 1$ (`circuit_card_eq`), prove the Circuit Elimination Axiom via inclusion-exclusion (`circuit_elimination`), and conclude by strong induction on $|B_1 \setminus B_2|$ (`maxSparseSet_card_le`) that any two maximal $(a, b)$-sparse edge sets have the same cardinality.

4. **Explicit Tight Family & Main Theorems (`TauMaximal/SparsityMatroid.lean` & `TauMaximal/TreePacking.lean`):**
   For $n \ge 2k + 2$, the explicit graph `tightGraph k n` on `Fin n` — $K_{2k+2} - \{0, 1\}$ on $\{0, \dots, 2k+1\}$ plus each remaining vertex $j \ge 2k + 2$ adjacent to $\{0, \dots, k\}$ — is maximally $(k + 1, k + 2)$-sparse with exact edge count $(k + 1)(n - 1) - 1$. Transporting via `Fintype.equivFin V` and applying basis equicardinality proves `tau_maximal_edge_count`. For $2 \le n \le 2k + 1$, $K_n$ itself is $(k + 1, k + 2)$-sparse (`top_isSparse_of_card_le`), forcing $G = K_n$ with $\binom{n}{2}$ edges and yielding `tau_maximal_edge_count_all`.

---

## Definitions, Scope, and Fidelity Notes

- **Nontrivial subgraphs (`2 ≤ S.card`):** Following Wang and Tian (2026, Lemma 2.1, Corollary 2.2, and Section 1), $\bar{\tau}(G)$ ranges over nontrivial subgraphs of order at least $2$ (a $1$-vertex graph has no edges and would trivially admit arbitrarily many empty spanning trees).
- **Arbitrary vs. induced subgraphs:** `HasEdgeDisjointSpanningTrees G m` asks for a vertex subset $S$ with $|S| \ge 2$ and $m$ pairwise edge-disjoint trees on $S$ whose edges belong to $G$; this is equivalent to the existence of a (not necessarily induced) subgraph $H \subseteq G$ on $S$ admitting $m$ edge-disjoint spanning trees.
- **No `ℕ`-subtraction underflow:** Since `k ≥ 1` and `Fintype.card V ≥ 2`, `(k + 1) * (Fintype.card V - 1) ≥ 2`, so `(k + 1) * (Fintype.card V - 1) - 1` never underflows.

---

## Repository Structure

- `Challenge.lean` (69 lines, Mathlib-only imports, `module` header) — exact problem definitions and the 2 compared theorem statements.
- `Solution.lean` (31 lines) — re-exports both proved theorems matching `Challenge.lean`.
- `TauMaximal/Defs.lean` (51 lines) — shared exposed definitions (including internal sparsity predicates).
- `TauMaximal/SparsityMatroid.lean` (1,046 lines) — Circuit Elimination, basis equicardinality, explicit tight graph `tightGraph k n`, and $K_n$ sparsity.
- `TauMaximal/TreePacking.lean` (935 lines) — augmenting bridge-chain proof of tree-packing density, sparsity equivalence, and proofs of both main theorems.
- `comparator.json` — Palomar Comparator configuration for the 2 compared theorems.
- `formalization.yaml` — structured metadata (`v0.4`).

---

## Local Verification

```bash
lake build
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```

Pre-checked locally prior to submission with Lean `v4.35.0` + Mathlib (`lake build` with 0 errors and 0 warnings; `#print axioms` on both compared theorems strictly `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `native_decide`; local `lake comparator` check passing). Palomar's own recorded mechanical verification is run separately upon submission.

---

## Authorship, AI Disclosure, and Licence

- **Author & Maintainer:** Marisha Sahay.
- **AI Assistance:** Proof discovery and Lean 4 formalization were carried out interactively with the Antigravity AI coding assistant under human direction.
- **Licence:** `Apache-2.0` (see `LICENSE`).
