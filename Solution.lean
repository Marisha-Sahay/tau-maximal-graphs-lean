module

public import TauMaximal.Defs
import TauMaximal.TreePacking

/-!
# Solution Module for Extremal Size of τ_k-Maximal Graphs

Re-exports the two compared theorems in namespace `TauMaximal`, matching `Challenge.lean`
with zero `sorry`, zero custom axioms, and standard Lean/Mathlib axioms only.
-/

namespace TauMaximal

/-- **Theorem 1 (Complete Resolution of Wang–Tian Conjecture 1, `arXiv:2606.28198`).** -/
public theorem tau_maximal_edge_count
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ Fintype.card V)
    (hmax : IsTauMaximal G k) :
    G.edgeSet.ncard = (k + 1) * (Fintype.card V - 1) - 1 :=
  tau_maximal_edge_count_proof G k hk hn hmax

/-- **Theorem 2 (Complete Classification of `τ_k`-Maximal Edge Counts for All `n ≥ 2`).** -/
public theorem tau_maximal_edge_count_all
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ Fintype.card V)
    (hmax : IsTauMaximal G k) :
    G.edgeSet.ncard = min ((Fintype.card V).choose 2) ((k + 1) * (Fintype.card V - 1) - 1) :=
  tau_maximal_edge_count_all_proof G k hk hn hmax

end TauMaximal
