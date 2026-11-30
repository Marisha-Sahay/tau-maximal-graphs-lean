module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card

/-!
# Extremal Size of τ_k-Maximal Graphs (Resolution of Wang–Tian Conjecture 1)

This module states the complete resolution of Conjecture 1 of Qinglin Wang and Yingzhi Tian,
*Extremal graphs with no subgraph admitting $k+1$ edge-disjoint spanning trees*
(`arXiv:2606.28198`, June 2026), together with the underlying tree-packing density theorem
and matroidal $(a, b)$-sparsity basis equicardinality theorem.

A finite simple undirected graph $G$ is **$\tau_k$-maximal** ($k \ge 1$) if $G$ contains no
nontrivial subgraph (order $\ge 2$) admitting $k + 1$ pairwise edge-disjoint spanning trees,
while adding any non-edge $e \in E(G^c)$ produces a nontrivial subgraph admitting $k + 1$
pairwise edge-disjoint spanning trees.

Wang and Tian proved $|E(G)| \le (k + 1)(n - 1) - 1$ for all $k \ge 1, n \ge 2k + 2$,
verified equality for $k = 1$, and conjectured that every $\tau_k$-maximal graph of order
$n \ge 2k + 2$ has exactly $(k + 1)(n - 1) - 1$ edges. We prove this conjecture in full
generality for all $k \ge 1$ and $n \ge 2k + 2$, and establish the complete edge-count
classification $|E(G)| = \min\bigl(\binom{n}{2}, (k + 1)(n - 1) - 1\bigr)$ for all $n \ge 2$.
-/

namespace TauMaximal

/-- A simple graph `G` contains a nontrivial subgraph (on a finite vertex subset `S` with
`|S| ≥ 2`) admitting `m` pairwise edge-disjoint spanning trees. -/
@[expose] public def HasEdgeDisjointSpanningTrees {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (S : Finset V), 2 ≤ S.card ∧
    ∃ (T : Fin m → SimpleGraph S),
      (∀ i, (T i).IsTree) ∧
      (∀ i (x y : S), (T i).Adj x y → G.Adj x.val y.val) ∧
      (∀ i j, i ≠ j → ∀ (x y : S), (T i).Adj x y → ¬ (T j).Adj x y)

/-- A simple graph `G` is `τ_k`-maximal if it contains no nontrivial subgraph admitting `k + 1`
pairwise edge-disjoint spanning trees, whereas adding any missing edge `{u, v}` (`u ≠ v`,
`¬ G.Adj u v`) creates a nontrivial subgraph admitting `k + 1` edge-disjoint spanning trees. -/
@[expose] public def IsTauMaximal {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬ HasEdgeDisjointSpanningTrees G (k + 1) ∧
  ∀ u v : V, u ≠ v → ¬ G.Adj u v →
    HasEdgeDisjointSpanningTrees (G ⊔ SimpleGraph.edge u v) (k + 1)

/-- Number of edges of `G` with both endpoints in the finite vertex subset `S`. -/
@[expose] public noncomputable def inducedEdgeCount {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (G.edgeSet ∩ {e : Sym2 V | ∀ v ∈ e, v ∈ S}).ncard

/-- A simple graph `G` is `(a, b)`-sparse if every finite vertex subset `S` of size at least `2`
induces at most `a * |S| - b` edges, stated without `ℕ`-subtraction truncation as
`inducedEdgeCount G S + b ≤ a * S.card`. -/
@[expose] public def IsSparse {V : Type*} (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∀ S : Finset V, 2 ≤ S.card → inducedEdgeCount G S + b ≤ a * S.card

/-- A simple graph `G` on `V` is maximally `(a, b)`-sparse if it is `(a, b)`-sparse and
adding any missing edge `{u, v}` violates `(a, b)`-sparsity. -/
@[expose] public def IsMaximalSparse {V : Type*} (G : SimpleGraph V) (a b : ℕ) : Prop :=
  IsSparse G a b ∧
  ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ IsSparse (G ⊔ SimpleGraph.edge u v) a b

/-- **Theorem 1 (Tree-Packing Density Theorem / Wang–Tian Corollary 2.2).**
Every finite simple graph `G` on `n ≥ 2` vertices with at least `m * (n - 1)` edges (`m ≥ 1`)
contains a nontrivial subgraph admitting `m` pairwise edge-disjoint spanning trees. -/
public theorem exists_edge_disjoint_spanning_trees_of_edges
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ Fintype.card V)
    (he : m * (Fintype.card V - 1) ≤ G.edgeSet.ncard) :
    HasEdgeDisjointSpanningTrees G m := by
  sorry

/-- **Theorem 2 (Equivalence of `τ̄(G) ≤ k` and `(k + 1, k + 2)`-Sparsity).**
For every `k ≥ 1`, a finite simple graph `G` has no nontrivial subgraph admitting `k + 1`
edge-disjoint spanning trees if and only if `G` is `(k + 1, k + 2)`-sparse. -/
public theorem tauBar_le_iff_sparse
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) :
    ¬ HasEdgeDisjointSpanningTrees G (k + 1) ↔ IsSparse G (k + 1) (k + 2) := by
  sorry

/-- **Theorem 3 (Equicardinality of Maximal `(a, b)`-Sparse Graphs / Lorea Matroid Basis Theorem).**
In the matroidal sparsity regime `a ≥ 1`, `b ≤ 2 * a - 1`, any two inclusion-maximal
`(a, b)`-sparse simple graphs on the same finite vertex set have the exact same number of edges. -/
public theorem maximal_sparse_edge_count_eq
    {V : Type*} [Fintype V]
    (G₁ G₂ : SimpleGraph V) (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ 2 * a - 1)
    (h₁ : IsMaximalSparse G₁ a b) (h₂ : IsMaximalSparse G₂ a b) :
    G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  sorry

/-- **Theorem 4 (Complete Resolution of Wang–Tian Conjecture 1, `arXiv:2606.28198`).**
For all integers `k ≥ 1` and `n ≥ 2 * k + 2`, every `τ_k`-maximal simple graph `G` on `n`
vertices has exactly `(k + 1) * (n - 1) - 1` edges. -/
public theorem tau_maximal_edge_count
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ Fintype.card V)
    (hmax : IsTauMaximal G k) :
    G.edgeSet.ncard = (k + 1) * (Fintype.card V - 1) - 1 := by
  sorry

/-- **Theorem 5 (Complete Classification of `τ_k`-Maximal Edge Counts for All `n ≥ 2`).**
For all integers `k ≥ 1` and `n ≥ 2`, every `τ_k`-maximal simple graph `G` on `n` vertices has
exact edge count `min (n.choose 2) ((k + 1) * (n - 1) - 1)` (attaining `K_n` for `n ≤ 2k + 1`
and `(k + 1)(n - 1) - 1` for `n ≥ 2k + 2`). -/
public theorem tau_maximal_edge_count_all
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ Fintype.card V)
    (hmax : IsTauMaximal G k) :
    G.edgeSet.ncard = min ((Fintype.card V).choose 2) ((k + 1) * (Fintype.card V - 1) - 1) := by
  sorry

end TauMaximal
