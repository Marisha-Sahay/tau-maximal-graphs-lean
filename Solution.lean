module

public import TauMaximal.Defs
import TauMaximal.SparsityMatroid
import TauMaximal.TreePacking

/-!
# Solution Module for Extremal Size of τ_k-Maximal Graphs

Re-exports all five compared theorems in namespace `TauMaximal`, matching `Challenge.lean`
with zero `sorry`, zero custom axioms, and standard Lean/Mathlib axioms only.
-/

namespace TauMaximal

/-- **Theorem 1 (Tree-Packing Density Theorem / Wang–Tian Corollary 2.2).** -/
public theorem exists_edge_disjoint_spanning_trees_of_edges
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ Fintype.card V)
    (he : m * (Fintype.card V - 1) ≤ G.edgeSet.ncard) :
    HasEdgeDisjointSpanningTrees G m :=
  exists_edge_disjoint_spanning_trees_of_edges_proof G m hm hn he

/-- **Theorem 2 (Equivalence of `τ̄(G) ≤ k` and `(k + 1, k + 2)`-Sparsity).** -/
public theorem tauBar_le_iff_sparse
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) :
    ¬ HasEdgeDisjointSpanningTrees G (k + 1) ↔ IsSparse G (k + 1) (k + 2) :=
  tauBar_le_iff_sparse_proof G k hk

/-- **Theorem 3 (Equicardinality of Maximal `(a, b)`-Sparse Graphs / Lorea Matroid Basis Theorem).** -/
public theorem maximal_sparse_edge_count_eq
    {V : Type*} [Fintype V]
    (G₁ G₂ : SimpleGraph V) (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ 2 * a - 1)
    (h₁ : IsMaximalSparse G₁ a b) (h₂ : IsMaximalSparse G₂ a b) :
    G₁.edgeSet.ncard = G₂.edgeSet.ncard :=
  maximal_sparse_edge_count_eq_proof G₁ G₂ a b ha hb h₁ h₂

/-- **Theorem 4 (Complete Resolution of Wang–Tian Conjecture 1, `arXiv:2606.28198`).** -/
public theorem tau_maximal_edge_count
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ Fintype.card V)
    (hmax : IsTauMaximal G k) :
    G.edgeSet.ncard = (k + 1) * (Fintype.card V - 1) - 1 :=
  tau_maximal_edge_count_proof G k hk hn hmax

/-- **Theorem 5 (Complete Classification of `τ_k`-Maximal Edge Counts for All `n ≥ 2`).** -/
public theorem tau_maximal_edge_count_all
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ Fintype.card V)
    (hmax : IsTauMaximal G k) :
    G.edgeSet.ncard = min ((Fintype.card V).choose 2) ((k + 1) * (Fintype.card V - 1) - 1) :=
  tau_maximal_edge_count_all_proof G k hk hn hmax

end TauMaximal
