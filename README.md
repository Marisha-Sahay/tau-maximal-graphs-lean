# Exact Edge Count of $\tau_k$-Maximal Graphs (Resolution of Wang–Tian Conjecture 1)

A complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) resolution of **Conjecture 1** of Qinglin Wang and Yingzhi Tian, *"Extremal graphs with no subgraph admitting $k+1$ edge-disjoint spanning trees"* ([arXiv:2606.28198](https://arxiv.org/abs/2606.28198), June 2026), together with the complete edge-count classification for all $n \ge 2$ and self-contained formalizations of the underlying tree-packing density theorem and $(a, b)$-sparsity matroid basis equicardinality theorem.

---

## Mathematical Problem and Main Results

Let $G = (V, E)$ be a finite, simple, undirected graph, and let $\tau(H)$ denote the maximum number of pairwise edge-disjoint spanning trees contained in a subgraph $H \subseteq G$. Write $\bar{\tau}(G) = \max\{\tau(H) : H \subseteq G,\; |V(H)| \ge 2\}$. For an integer $k \ge 1$, $G$ is **$\tau_k$-maximal** if:

1. $\bar{\tau}(G) \le k$ (no nontrivial subgraph of $G$ admits $k + 1$ pairwise edge-disjoint spanning trees), and
2. for every missing edge $e \in E(G^c)$, $\bar{\tau}(G + e) \ge k + 1$.

Wang and Tian (2026) proved that every $\tau_k$-maximal graph of order $n \ge 2k + 2$ satisfies $|E(G)| \le (k + 1)(n - 1) - 1$, constructed Harary-graph families achieving equality, proved equality for $k = 1$ via minimum edge-cut induction (Theorem 3.8), and conjectured:

> **Conjecture 1 (Wang–Tian, 2026):** For all integers $k \ge 1$ and $n \ge 2k + 2$, every $\tau_k$-maximal graph $G$ of order $n$ has $|E(G)| = (k + 1)(n - 1) - 1$.

We resolve this conjecture completely for **all $k \ge 1$ and all $n \ge 2k + 2$**, and classify all $n \ge 2$.

### Compared Theorems (`Challenge.lean` / `Solution.lean`)

| # | Lean Declaration (`namespace TauMaximal`) | Mathematical Statement | Provenance |
|---|---|---|---|
| 1 | `exists_edge_disjoint_spanning_trees_of_edges` | If $G$ has $n \ge 2$ vertices and $|E(G)| \ge m(n - 1)$ ($m \ge 1$), then some nontrivial subgraph $H \subseteq G$ admits $m$ pairwise edge-disjoint spanning trees. | Self-contained augmenting-chain proof of Wang–Tian Corollary 2.2 |
| 2 | `tauBar_le_iff_sparse` | For all $k \ge 1$, $\bar{\tau}(G) \le k$ if and only if $G$ is $(k + 1, k + 2)$-sparse: $|E(G[S])| + (k + 2) \le (k + 1)|S|$ for all $S \subseteq V$ with $|S| \ge 2$. | Exact sparsity characterization |
| 3 | `maximal_sparse_edge_count_eq` | For all $a \ge 1$ and $0 \le b \le 2a - 1$, any two inclusion-maximal $(a, b)$-sparse simple graphs on the same finite vertex set have the exact same number of edges. | Self-contained proof of Lorea (1979) / Lee–Streinu (2008) basis equicardinality |
| 4 | `tau_maximal_edge_count` | **Wang–Tian Conjecture 1:** For all $k \ge 1$ and $n \ge 2k + 2$, every $\tau_k$-maximal simple graph $G$ on $n$ vertices satisfies $|E(G)| = (k + 1)(n - 1) - 1$. | **Original resolution of Wang–Tian Conjecture 1** |
| 5 | `tau_maximal_edge_count_all` | For all $k \ge 1$ and $n \ge 2$, every $\tau_k$-maximal simple graph $G$ on $n$ vertices satisfies $|E(G)| = \min\!\bigl(\binom{n}{2},\; (k + 1)(n - 1) - 1\bigr)$ (with $G = K_n$ for $2 \le n \le 2k + 1$). | **Original complete classification for all $n \ge 2$** |

---

## Proof Architecture (Exact Match with Lean Sources)

The entire proof is completely self-contained on top of Mathlib (`v4.35.0`), using only the standard axioms `[propext, Quot.sound, Classical.choice]`:

1. **Self-Contained Tree-Packing Density (`TauMaximal/TreePacking.lean`, Theorem 1):**
   Instead of formalizing Nash-Williams' partition condition, we take a tuple of $m$ pairwise edge-disjoint forests $(F_1, \dots, F_m)$ in $G$ maximizing total edge count $M = \sum_i |E(F_i)|$ (via `Nat.findGreatest` bounded by $m(n - 1)$).
   - If $M = m(n - 1)$, each forest has $n - 1$ edges and is therefore a spanning tree of $G$ (`isTree_of_isAcyclic_of_ncard_eq`).
   - If $M < m(n - 1) \le |E(G)|$, there exists an unused edge $e_0 \in E(G) \setminus \bigcup_i E(F_i)$. Using the bridge relation `BridgeIn T e' u v` ($e' \in E(T)$, $u \sim_T v$, and $u \not\sim_{T - e'} v$), we define the directed edge-exchange relation and prove by strong induction on chain length (`not_hasAugChain`) that no chain from $e_0$ can reach an edge whose endpoints are disconnected in some $F_j$ (swapping the final edge from $F_i$ to $F_j$ strictly shortens the chain while preserving all earlier bridge steps via `bridgeIn_sup_edge` and `bridgeIn_deleteEdges`).
   - Taking the reachable edge closure `ReachEdge` from $e_0$ and the connected component $C$ of an endpoint $u_0$ of $e_0$ in `H_all` gives $|C| \ge 2$, and restricting each $F_i$ to `ReachEdge` on $C$ yields $m$ pairwise edge-disjoint spanning trees of $G[C]$ (`fromEdgeSet_reachable_of_bridge_closed`).

2. **Sparsity Equivalence (`TauMaximal/TreePacking.lean`, Theorem 2):**
   Theorem 1 applied to induced subgraphs `G.induce S` shows that $\bar{\tau}(G) \le k$ implies $|E(G[S])| \le (k + 1)(|S| - 1) - 1 = (k + 1)|S| - (k + 2)$ for all $|S| \ge 2$. Conversely, $k + 1$ edge-disjoint spanning trees on $S$ require at least $(k + 1)(|S| - 1)$ edges (`IsTree.card_edgeFinset`), directly contradicting $(k + 1, k + 2)$-sparsity. Consequently, $G$ is $\tau_k$-maximal if and only if $G$ is maximally $(k + 1, k + 2)$-sparse.

3. **Matroidal Sparsity Basis Equicardinality (`TauMaximal/SparsityMatroid.lean`, Theorem 3):**
   For every $k \ge 1$, the parameters $a = k + 1$, $b = k + 2$ satisfy Lorea's matroidal condition $0 \le b \le 2a - 1$ (since $k + 2 \le 2k + 1$). Working directly over `Finset (Sym2 V)`:
   - Every minimal dependent set (circuit) $C$ satisfies $|C| \ge 2$ and exact count $|C| + b = a|V(C)| + 1$ (`circuit_card_eq`).
   - For distinct circuits $C_1 \neq C_2$ sharing an edge $e \in C_1 \cap C_2$, Finset inclusion-exclusion on edges and incident vertices establishes **Circuit Elimination** (`circuit_elimination`): $(C_1 \cup C_2) \setminus \{e\}$ is dependent.
   - Strong induction on $|B_1 \setminus B_2|$ (`maxSparseSet_card_le`) yields $|B_1| = |B_2|$ for any two inclusion-maximal $(a, b)$-sparse edge sets.

4. **Explicit Tight Family & Full Resolution (`TauMaximal/SparsityMatroid.lean` & `TauMaximal/TreePacking.lean`, Theorems 4–5):**
   For $n \ge 2k + 2$, the explicit graph `tightGraph k n` on `Fin n` — consisting of $K_{2k+2} - \{0, 1\}$ on $\{0, \dots, 2k+1\}$ plus each remaining vertex $j \ge 2k + 2$ connected to $\{0, \dots, k\}$ — is proved directly to be maximally $(k + 1, k + 2)$-sparse with exact edge count $(k + 1)(n - 1) - 1$. Transporting along `Fintype.equivFin V` and applying Theorem 3 resolves Wang–Tian Conjecture 1 for all $k \ge 1$ and $n \ge 2k + 2$ (Theorem 4). For $2 \le n \le 2k + 1$, $K_n$ itself is $(k + 1, k + 2)$-sparse (`top_isSparse_of_card_le`), forcing every $\tau_k$-maximal graph to equal $K_n$ with $\binom{n}{2}$ edges (Theorem 5).

---

## Definitions, Scope, and Fidelity Notes

- **Nontrivial subgraphs (`2 ≤ S.card`):** Following Wang and Tian (2026, Lemma 2.1, Corollary 2.2, and Section 1), $\bar{\tau}(G)$ ranges over nontrivial subgraphs of order at least $2$ (a $1$-vertex graph has no edges and would trivially admit arbitrarily many empty spanning trees).
- **Arbitrary vs. induced subgraphs:** `HasEdgeDisjointSpanningTrees G m` asks for a vertex subset $S$ with $|S| \ge 2$ and $m$ pairwise edge-disjoint trees on $S$ whose edges belong to $G$; this is equivalent to the existence of a (not necessarily induced) subgraph $H \subseteq G$ on $S$ admitting $m$ edge-disjoint spanning trees.
- **No `ℕ`-subtraction truncation:** `IsSparse G a b` is stated as `inducedEdgeCount G S + b ≤ a * S.card`. In Theorems 4 and 5, `k ≥ 1` and `Fintype.card V ≥ 2` ensure `(k + 1) * (Fintype.card V - 1) ≥ 2`, so `(k + 1) * (Fintype.card V - 1) - 1` never underflows.

---

## Repository Structure

- `Challenge.lean` (114 lines, Mathlib-only imports, `module` header) — exact problem definitions and 5 theorem statements.
- `Solution.lean` (55 lines) — re-exports all 5 proved theorems matching `Challenge.lean`.
- `TauMaximal/Defs.lean` (51 lines) — shared exposed definitions.
- `TauMaximal/SparsityMatroid.lean` (1,046 lines) — Circuit Elimination, basis equicardinality (Theorem 3), explicit tight graph `tightGraph k n`, and $K_n$ sparsity.
- `TauMaximal/TreePacking.lean` (935 lines) — self-contained augmenting bridge-chain proof (Theorem 1), sparsity equivalence (Theorem 2), and complete resolution of Wang–Tian Conjecture 1 (Theorems 4–5).
- `comparator.json` — Palomar Comparator configuration for all 5 theorems.
- `formalization.yaml` — structured metadata (`v0.4`).

---

## Verification

```bash
lake build
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```

Verified with Lean `v4.35.0` + Mathlib:
- `lake build`: **0 errors, 0 warnings**, 0 `sorry`, 0 `native_decide`.
- `#print axioms` on all 5 theorems: strictly `[propext, Classical.choice, Quot.sound]`.
- `lake comparator --config comparator.json --paranoid`: accepted by all 6 independent kernels (**Lean default**, **Lean paranoid**, **lean4lean**, **nanoda**, **con-leche**, **con-ron**).

---

## Authorship, AI Disclosure, and Licence

- **Author & Maintainer:** Marisha Sahay.
- **AI Assistance:** Proof discovery and Lean 4 formalization were carried out interactively with the Antigravity AI coding assistant under human direction and verified mechanically by six independent proof checkers.
- **Licence:** `Apache-2.0` (see `LICENSE`).
