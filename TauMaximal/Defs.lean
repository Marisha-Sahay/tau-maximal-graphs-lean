module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card

/-!
# Core Definitions for τ_k-Maximal Graphs and `(a, b)`-Sparsity

Mirrors the public definitions of `Challenge.lean` identically so that `Solution.lean`
and all proof modules share exact definitional equality with `Challenge.lean`.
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

end TauMaximal
