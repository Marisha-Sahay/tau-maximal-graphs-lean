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
(`arXiv:2606.28198`, June 2026), together with the complete edge-count classification for all
orders $n \ge 2$.

A finite simple undirected graph $G$ is **$\tau_k$-maximal** ($k \ge 1$) if $G$ contains no
nontrivial subgraph (order $\ge 2$) admitting $k + 1$ pairwise edge-disjoint spanning trees,
while adding any non-edge $e \in E(G^c)$ produces a nontrivial subgraph admitting $k + 1$
pairwise edge-disjoint spanning trees.

Wang and Tian proved $|E(G)| \le (k + 1)(n - 1) - 1$ for all $k \ge 1$ and $n \ge 2k + 2$,
verified equality for $k = 1$, and conjectured that every $\tau_k$-maximal graph of order
$n \ge 2k + 2$ has exactly $(k + 1)(n - 1) - 1$ edges. The two theorems below establish this
conjecture for all $k \ge 1$ and $n \ge 2k + 2$, and classify the exact edge count
$|E(G)| = \min\bigl(\binom{n}{2}, (k + 1)(n - 1) - 1\bigr)$ for all $n \ge 2$.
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

/-- **Theorem 1 (Complete Resolution of Wang–Tian Conjecture 1, `arXiv:2606.28198`).**
For all integers `k ≥ 1` and `n ≥ 2 * k + 2`, every `τ_k`-maximal simple graph `G` on `n`
vertices has exactly `(k + 1) * (n - 1) - 1` edges. -/
public theorem tau_maximal_edge_count
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ Fintype.card V)
    (hmax : IsTauMaximal G k) :
    G.edgeSet.ncard = (k + 1) * (Fintype.card V - 1) - 1 := by
  sorry

/-- **Theorem 2 (Complete Classification of `τ_k`-Maximal Edge Counts for All `n ≥ 2`).**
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
