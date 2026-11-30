module

public import TauMaximal.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Sparsity Matroid Basis Equicardinality and Tight Construction

Proves:
1. `maximal_sparse_edge_count_eq_proof` (Theorem 3): For `a ≥ 1` and `b ≤ 2 * a - 1`,
   any two inclusion-maximal `(a, b)`-sparse simple graphs on the same finite vertex set
   have the exact same number of edges (Lorea 1979 / Lee–Streinu 2008 sparsity matroid,
   proved from first principles via Circuit Elimination and strong basis exchange).
2. `exists_maximal_sparse_tight`: For `k ≥ 1` and `2 * k + 2 ≤ Fintype.card V`, there
   exists a maximally `(k + 1, k + 2)`-sparse graph on `V` with exact edge count
   `(k + 1) * (Fintype.card V - 1) - 1`.
3. `top_edgeSet_ncard` and `top_isSparse_of_card_le`: Exact edge count and sparsity of
   the complete graph `⊤` for `n ≤ 2 * k + 1`.
-/

namespace TauMaximal

section EdgeFinsetHelpers

variable {V : Type*} [Fintype V]

/-- Finite set of all non-diagonal unordered pairs (edges of the complete graph `K_V`). -/
def allEdges (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

lemma mem_allEdges_iff [DecidableEq V] {e : Sym2 V} : e ∈ allEdges V ↔ ¬ e.IsDiag := by
  simp [allEdges]

/-- Finite edge set of a graph using classical decidability. -/
public noncomputable def edgesOf (G : SimpleGraph V) : Finset (Sym2 V) :=
  letI := Classical.decRel G.Adj
  G.edgeFinset

public lemma mem_edgesOf_iff (G : SimpleGraph V) (e : Sym2 V) :
    e ∈ edgesOf G ↔ e ∈ G.edgeSet := by
  classical
  simp [edgesOf]

lemma coe_edgesOf (G : SimpleGraph V) : (edgesOf G : Set (Sym2 V)) = G.edgeSet := by
  ext e
  exact mem_edgesOf_iff G e

lemma edgesOf_subset_allEdges [DecidableEq V] (G : SimpleGraph V) : edgesOf G ⊆ allEdges V := by
  intro e he
  rw [mem_edgesOf_iff] at he
  exact mem_allEdges_iff.mpr (G.not_isDiag_of_mem_edgeSet he)

public lemma edgeSet_ncard_eq_edgesOf_card (G : SimpleGraph V) :
    G.edgeSet.ncard = (edgesOf G).card := by
  rw [← coe_edgesOf, Set.ncard_coe_finset]

public lemma inducedEdgeCount_eq_filter_card [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    [DecidablePred (fun e : Sym2 V => ∀ v ∈ e, v ∈ S)] :
    inducedEdgeCount G S = ((edgesOf G).filter (fun e => ∀ v ∈ e, v ∈ S)).card := by
  unfold inducedEdgeCount
  have hset : G.edgeSet ∩ {e : Sym2 V | ∀ v ∈ e, v ∈ S} =
      (((edgesOf G).filter (fun e => ∀ v ∈ e, v ∈ S)) : Set (Sym2 V)) := by
    ext e
    simp [mem_edgesOf_iff]
  rw [hset, Set.ncard_coe_finset]

/-- Vertices incident to at least one edge in `F`. -/
def vertsOf [DecidableEq V] (F : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ F, v ∈ e)

lemma mem_vertsOf_iff [DecidableEq V] {F : Finset (Sym2 V)} {v : V} :
    v ∈ vertsOf F ↔ ∃ e ∈ F, v ∈ e := by
  simp [vertsOf]

lemma vertsOf_mono [DecidableEq V] {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) :
    vertsOf F₁ ⊆ vertsOf F₂ := by
  intro v hv
  rw [mem_vertsOf_iff] at hv ⊢
  rcases hv with ⟨e, he, hve⟩
  exact ⟨e, h he, hve⟩

lemma vertsOf_union [DecidableEq V] (F₁ F₂ : Finset (Sym2 V)) :
    vertsOf (F₁ ∪ F₂) = vertsOf F₁ ∪ vertsOf F₂ := by
  ext v
  simp only [mem_vertsOf_iff, Finset.mem_union]
  constructor
  · rintro ⟨e, he | he, hve⟩
    · exact Or.inl ⟨e, he, hve⟩
    · exact Or.inr ⟨e, he, hve⟩
  · rintro (⟨e, he, hve⟩ | ⟨e, he, hve⟩)
    · exact ⟨e, Or.inl he, hve⟩
    · exact ⟨e, Or.inr he, hve⟩

lemma vertsOf_inter_subset [DecidableEq V] (F₁ F₂ : Finset (Sym2 V)) :
    vertsOf (F₁ ∩ F₂) ⊆ vertsOf F₁ ∩ vertsOf F₂ := by
  intro v hv
  rw [Finset.mem_inter, mem_vertsOf_iff, mem_vertsOf_iff]
  rw [mem_vertsOf_iff] at hv
  rcases hv with ⟨e, he, hve⟩
  rw [Finset.mem_inter] at he
  exact ⟨⟨e, he.1, hve⟩, ⟨e, he.2, hve⟩⟩

lemma card_vertsOf_singleton [DecidableEq V] {e : Sym2 V} (he : ¬ e.IsDiag) :
    (vertsOf {e}).card = 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa using he
    have hset : vertsOf ({s(u, v)} : Finset (Sym2 V)) = {u, v} := by
      ext w
      simp [mem_vertsOf_iff, Sym2.mem_iff]
    rw [hset, Finset.card_pair huv]

lemma two_le_card_vertsOf [DecidableEq V] {F : Finset (Sym2 V)}
    (hF : F ⊆ allEdges V) (hne : F.Nonempty) :
    2 ≤ (vertsOf F).card := by
  rcases hne with ⟨e, he⟩
  have hdiag : ¬ e.IsDiag := mem_allEdges_iff.mp (hF he)
  have hsub : vertsOf {e} ⊆ vertsOf F := vertsOf_mono (Finset.singleton_subset_iff.mpr he)
  have hcard := Finset.card_le_card hsub
  rw [card_vertsOf_singleton hdiag] at hcard
  exact hcard

/-- Edge-set formulation of `(a, b)`-sparsity on subsets of `allEdges V`. -/
def SparseSet [DecidableEq V] (a b : ℕ) (I : Finset (Sym2 V)) : Prop :=
  I ⊆ allEdges V ∧ ∀ F ⊆ I, F.Nonempty → F.card + b ≤ a * (vertsOf F).card

lemma sparseSet_empty [DecidableEq V] (a b : ℕ) : SparseSet (V := V) a b ∅ := by
  refine ⟨Finset.empty_subset _, ?_⟩
  intro F hF hne
  exact (hne.ne_empty (Finset.subset_empty.mp hF)).elim

lemma sparseSet_mono [DecidableEq V] {a b : ℕ} {I J : Finset (Sym2 V)}
    (hIJ : I ⊆ J) (hJ : SparseSet a b J) : SparseSet a b I :=
  ⟨hIJ.trans hJ.1, fun F hFI hne => hJ.2 F (hFI.trans hIJ) hne⟩

lemma sparseSet_singleton [DecidableEq V] {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2 * a - 1)
    {e : Sym2 V} (he : e ∈ allEdges V) : SparseSet a b {e} := by
  refine ⟨Finset.singleton_subset_iff.mpr he, ?_⟩
  intro F hF hne
  have hFeq : F = {e} := (Finset.subset_singleton_iff.mp hF).resolve_left hne.ne_empty
  subst hFeq
  rw [Finset.card_singleton, card_vertsOf_singleton (mem_allEdges_iff.mp he)]
  omega

lemma isSparse_iff_sparseSet [DecidableEq V] (G : SimpleGraph V) {a b : ℕ} (hb : b ≤ 2 * a) :
    IsSparse G a b ↔ SparseSet a b (edgesOf G) := by
  classical
  constructor
  · intro hG
    refine ⟨edgesOf_subset_allEdges G, ?_⟩
    intro F hF hne
    have hS2 : 2 ≤ (vertsOf F).card := two_le_card_vertsOf (hF.trans (edgesOf_subset_allEdges G)) hne
    have hfilt : F ⊆ (edgesOf G).filter (fun e => ∀ v ∈ e, v ∈ vertsOf F) := by
      intro e he
      rw [Finset.mem_filter]
      exact ⟨hF he, fun v hve => mem_vertsOf_iff.mpr ⟨e, he, hve⟩⟩
    have hle := Finset.card_le_card hfilt
    have hsp := hG (vertsOf F) hS2
    rw [inducedEdgeCount_eq_filter_card] at hsp
    omega
  · rintro ⟨_, hsp⟩ S hS2
    rw [inducedEdgeCount_eq_filter_card]
    set F := (edgesOf G).filter (fun e => ∀ v ∈ e, v ∈ S)
    by_cases hne : F.Nonempty
    · have hFsub : F ⊆ edgesOf G := Finset.filter_subset _ _
      have hvsub : vertsOf F ⊆ S := by
        intro v hv
        rw [mem_vertsOf_iff] at hv
        rcases hv with ⟨e, he, hve⟩
        exact (Finset.mem_filter.mp he).2 v hve
      have hcard := Finset.card_le_card hvsub
      have hbound := hsp F hFsub hne
      calc F.card + b ≤ a * (vertsOf F).card := hbound
        _ ≤ a * S.card := Nat.mul_le_mul_left a hcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, zero_add]
      calc b ≤ 2 * a := hb
        _ = a * 2 := Nat.mul_comm 2 a
        _ ≤ a * S.card := Nat.mul_le_mul_left a hS2

lemma edgesOf_sup_edge [DecidableEq V] (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    edgesOf (G ⊔ SimpleGraph.edge u v) = insert s(u, v) (edgesOf G) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgesOf_iff, Finset.mem_insert, SimpleGraph.mem_edgeSet,
      SimpleGraph.sup_adj, SimpleGraph.edge_adj, Sym2.eq_iff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr ⟨h, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm⟩
      · exact Or.inl h

lemma isMaximalSparse_iff_maximal_sparseSet [DecidableEq V] (G : SimpleGraph V)
    {a b : ℕ} (hb : b ≤ 2 * a) :
    IsMaximalSparse G a b ↔
      SparseSet a b (edgesOf G) ∧
      ∀ e ∈ allEdges V, e ∉ edgesOf G → ¬ SparseSet a b (insert e (edgesOf G)) := by
  constructor
  · rintro ⟨hsp, hmax⟩
    refine ⟨(isSparse_iff_sparseSet G hb).mp hsp, ?_⟩
    intro e he hnot
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [mem_allEdges_iff] using he
      have hnadj : ¬ G.Adj u v := by
        intro hadj
        exact hnot ((mem_edgesOf_iff G s(u, v)).mpr hadj)
      have hnotsp := hmax u v huv hnadj
      rw [isSparse_iff_sparseSet _ hb, edgesOf_sup_edge G huv] at hnotsp
      exact hnotsp
  · rintro ⟨hsp, hmax⟩
    refine ⟨(isSparse_iff_sparseSet G hb).mpr hsp, ?_⟩
    intro u v huv hnadj
    rw [isSparse_iff_sparseSet _ hb, edgesOf_sup_edge G huv]
    refine hmax s(u, v) ?_ ?_
    · simpa [mem_allEdges_iff] using huv
    · intro hmem
      exact hnadj ((mem_edgesOf_iff G s(u, v)).mp hmem)

end EdgeFinsetHelpers

section CircuitElimination

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A circuit of the `(a, b)`-sparsity matroid is a minimal dependent subset of `allEdges V`. -/
def IsCircuit (a b : ℕ) (C : Finset (Sym2 V)) : Prop :=
  C ⊆ allEdges V ∧ ¬ SparseSet a b C ∧ ∀ D ⊂ C, SparseSet a b D

/-- Every dependent subset of `allEdges V` contains a circuit (by minimal cardinality). -/
lemma exists_circuit_subset {a b : ℕ} {I : Finset (Sym2 V)}
    (hI : I ⊆ allEdges V) (hdep : ¬ SparseSet a b I) :
    ∃ C ⊆ I, IsCircuit a b C := by
  classical
  have hne : (I.powerset.filter (fun D => ¬ SparseSet a b D)).Nonempty :=
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, hdep⟩⟩
  obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hCmem
  refine ⟨C, hCmem.1, hCmem.1.trans hI, hCmem.2, ?_⟩
  intro D hDC
  by_contra hDdep
  have hDmem : D ∈ I.powerset.filter (fun D => ¬ SparseSet a b D) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hDC.subset.trans hCmem.1), hDdep⟩
  have hle := hCmin D hDmem
  have hlt := Finset.card_lt_card hDC
  omega

/-- Exact edge count of a circuit: `|C| + b = a * |V(C)| + 1`. -/
lemma circuit_card_eq {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2 * a - 1) {C : Finset (Sym2 V)}
    (hC : IsCircuit a b C) :
    2 ≤ C.card ∧ C.card + b = a * (vertsOf C).card + 1 := by
  have hCne : C.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    exact hC.2.1 (sparseSet_empty a b)
  have hC2 : 2 ≤ C.card := by
    by_contra hlt
    have hcard1 : C.card = 1 := by
      have := hCne.card_pos
      omega
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard1
    exact hC.2.1 (sparseSet_singleton ha hb (hC.1 (Finset.mem_singleton_self e)))
  have hgt : a * (vertsOf C).card < C.card + b := by
    by_contra hle
    push Not at hle
    apply hC.2.1
    refine ⟨hC.1, ?_⟩
    intro F hFC hFne
    by_cases hFeq : F = C
    · subst hFeq; exact hle
    · exact (hC.2.2 F (Finset.ssubset_iff_subset_ne.mpr ⟨hFC, hFeq⟩)).2 F (Finset.Subset.refl F) hFne
  rcases hCne with ⟨e, heC⟩
  have herase_ssub : C.erase e ⊂ C := Finset.erase_ssubset heC
  have herase_ne : (C.erase e).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem heC]
    omega
  have herase_sp := (hC.2.2 (C.erase e) herase_ssub).2 (C.erase e) (Finset.Subset.refl _) herase_ne
  have hvle : (vertsOf (C.erase e)).card ≤ (vertsOf C).card :=
    Finset.card_le_card (vertsOf_mono (Finset.erase_subset e C))
  rw [Finset.card_erase_of_mem heC] at herase_sp
  have hmul : a * (vertsOf (C.erase e)).card ≤ a * (vertsOf C).card := Nat.mul_le_mul_left a hvle
  omega

/-- **Circuit Elimination Axiom** for `(a, b)`-sparsity when `b ≤ 2 * a - 1`:
for any two distinct circuits `C₁ ≠ C₂` sharing an edge `e ∈ C₁ ∩ C₂`, the set
`(C₁ ∪ C₂).erase e` is dependent. -/
lemma circuit_elimination {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2 * a - 1)
    {C₁ C₂ : Finset (Sym2 V)} (hC₁ : IsCircuit a b C₁) (hC₂ : IsCircuit a b C₂)
    (hne : C₁ ≠ C₂) {e : Sym2 V} (he₁ : e ∈ C₁) (he₂ : e ∈ C₂) :
    ¬ SparseSet a b ((C₁ ∪ C₂).erase e) := by
  have ⟨h1_ge2, h1_eq⟩ := circuit_card_eq ha hb hC₁
  have ⟨_, h2_eq⟩ := circuit_card_eq ha hb hC₂
  have hinter_ne : (C₁ ∩ C₂).Nonempty := ⟨e, Finset.mem_inter.mpr ⟨he₁, he₂⟩⟩
  have hinter_ssub : C₁ ∩ C₂ ⊂ C₁ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
    intro heq
    have hsub : C₁ ⊆ C₂ := by
      rw [← heq]
      exact Finset.inter_subset_right
    have hssub : C₁ ⊂ C₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    exact hC₁.2.1 (hC₂.2.2 C₁ hssub)
  have hinter_sp := (hC₁.2.2 (C₁ ∩ C₂) hinter_ssub).2 (C₁ ∩ C₂) (Finset.Subset.refl _) hinter_ne
  have hv_inter : (vertsOf (C₁ ∩ C₂)).card ≤ (vertsOf C₁ ∩ vertsOf C₂).card :=
    Finset.card_le_card (vertsOf_inter_subset C₁ C₂)
  have hinter_bound : (C₁ ∩ C₂).card + b ≤ a * (vertsOf C₁ ∩ vertsOf C₂).card := by
    calc (C₁ ∩ C₂).card + b ≤ a * (vertsOf (C₁ ∩ C₂)).card := hinter_sp
      _ ≤ a * (vertsOf C₁ ∩ vertsOf C₂).card := Nat.mul_le_mul_left a hv_inter
  have hcard_union : (C₁ ∪ C₂).card + (C₁ ∩ C₂).card = C₁.card + C₂.card :=
    Finset.card_union_add_card_inter C₁ C₂
  have hv_union : (vertsOf C₁ ∪ vertsOf C₂).card + (vertsOf C₁ ∩ vertsOf C₂).card =
      (vertsOf C₁).card + (vertsOf C₂).card :=
    Finset.card_union_add_card_inter (vertsOf C₁) (vertsOf C₂)
  set D := (C₁ ∪ C₂).erase e
  have he_union : e ∈ C₁ ∪ C₂ := Finset.mem_union_left C₂ he₁
  have hD_card : D.card + 1 = (C₁ ∪ C₂).card := by
    rw [Finset.card_erase_of_mem he_union]
    have hpos : 1 ≤ (C₁ ∪ C₂).card := Finset.card_pos.mpr ⟨e, he_union⟩
    omega
  have hD_ne : D.Nonempty := by
    have : 2 ≤ (C₁ ∪ C₂).card := le_trans h1_ge2 (Finset.card_le_card Finset.subset_union_left)
    rw [← Finset.card_pos]
    omega
  have hv_D : (vertsOf D).card ≤ (vertsOf C₁ ∪ vertsOf C₂).card := by
    rw [← vertsOf_union]
    exact Finset.card_le_card (vertsOf_mono (Finset.erase_subset e (C₁ ∪ C₂)))
  intro hD_sp
  have hD_bound := hD_sp.2 D (Finset.Subset.refl D) hD_ne
  have hmul_D : a * (vertsOf D).card ≤ a * (vertsOf C₁ ∪ vertsOf C₂).card :=
    Nat.mul_le_mul_left a hv_D
  have hmul_sum : a * (vertsOf C₁ ∪ vertsOf C₂).card + a * (vertsOf C₁ ∩ vertsOf C₂).card =
      a * (vertsOf C₁).card + a * (vertsOf C₂).card := by
    rw [← Nat.mul_add, hv_union, Nat.mul_add]
  omega

/-- Maximal `(a, b)`-sparse edge sets. -/
def IsMaxSparseSet (a b : ℕ) (B : Finset (Sym2 V)) : Prop :=
  SparseSet a b B ∧ ∀ e ∈ allEdges V, e ∉ B → ¬ SparseSet a b (insert e B)

/-- Every `(a, b)`-sparse edge set extends to a maximal `(a, b)`-sparse edge set. -/
lemma exists_maxSparseSet_superset {a b : ℕ} {I : Finset (Sym2 V)} (hI : SparseSet a b I) :
    ∃ B, I ⊆ B ∧ IsMaxSparseSet a b B := by
  classical
  have hne : ((allEdges V).powerset.filter (fun B => I ⊆ B ∧ SparseSet a b B)).Nonempty :=
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI.1, Finset.Subset.refl I, hI⟩⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hBmem
  refine ⟨B, hBmem.2.1, hBmem.2.2, ?_⟩
  intro e he hnot hins
  have hins_mem : insert e B ∈ (allEdges V).powerset.filter (fun B => I ⊆ B ∧ SparseSet a b B) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins.1, ?_, hins⟩
    exact hBmem.2.1.trans (Finset.subset_insert e B)
  have hle := hBmax (insert e B) hins_mem
  rw [Finset.card_insert_of_notMem hnot] at hle
  omega

/-- **Basis Exchange Inequality:** Any two maximal `(a, b)`-sparse edge sets satisfy
`B₂.card ≤ B₁.card`, proved by strong induction on `(B₁ \ B₂).card` using Circuit Elimination. -/
lemma maxSparseSet_card_le {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2 * a - 1) :
    ∀ d : ℕ, ∀ B₁ B₂ : Finset (Sym2 V),
      IsMaxSparseSet a b B₁ → IsMaxSparseSet a b B₂ →
      (B₁ \ B₂).card = d → B₂.card ≤ B₁.card := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro B₁ B₂ hB₁ hB₂ hd
    by_cases h0 : d = 0
    · rw [h0, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hd
      have hB2sub : B₂ ⊆ B₁ := by
        intro e heB₂
        by_contra hnot
        exact hB₁.2 e (hB₂.1.1 heB₂) hnot (sparseSet_mono (Finset.insert_subset heB₂ hd) hB₂.1)
      exact Finset.card_le_card hB2sub
    · have hsdiff_ne : (B₁ \ B₂).Nonempty := by
        rw [← Finset.card_pos, hd]
        omega
      rcases hsdiff_ne with ⟨e, he_sdiff⟩
      rw [Finset.mem_sdiff] at he_sdiff
      rcases he_sdiff with ⟨heB₁, heNotB₂⟩
      have heAll : e ∈ allEdges V := hB₁.1.1 heB₁
      have hins_dep : ¬ SparseSet a b (insert e B₂) := hB₂.2 e heAll heNotB₂
      have hins_sub : insert e B₂ ⊆ allEdges V := Finset.insert_subset heAll hB₂.1.1
      obtain ⟨C, hCsub, hCcirc⟩ := exists_circuit_subset hins_sub hins_dep
      have heC : e ∈ C := by
        by_contra hnot
        have hCB2 : C ⊆ B₂ := by
          intro x hx
          rcases Finset.mem_insert.mp (hCsub hx) with rfl | hxB₂
          · exact (hnot hx).elim
          · exact hxB₂
        exact hCcirc.2.1 (sparseSet_mono hCB2 hB₂.1)
      have hCnotB1 : ¬ C ⊆ B₁ := fun hsub => hCcirc.2.1 (sparseSet_mono hsub hB₁.1)
      obtain ⟨f, hfC, hfNotB₁⟩ := Finset.not_subset.mp hCnotB1
      have hfe : f ≠ e := fun h => hfNotB₁ (h ▸ heB₁)
      have hfB₂ : f ∈ B₂ := by
        rcases Finset.mem_insert.mp (hCsub hfC) with rfl | hfB₂
        · exact (hfe rfl).elim
        · exact hfB₂
      set B₂' := insert e (B₂.erase f)
      have hB₂'_sp : SparseSet a b B₂' := by
        by_contra hdep'
        have hsub' : B₂' ⊆ allEdges V :=
          Finset.insert_subset heAll ((Finset.erase_subset f B₂).trans hB₂.1.1)
        obtain ⟨C', hC'sub, hC'circ⟩ := exists_circuit_subset hsub' hdep'
        have heC' : e ∈ C' := by
          by_contra hnot
          have hC'B2 : C' ⊆ B₂ := by
            intro x hx
            rcases Finset.mem_insert.mp (hC'sub hx) with rfl | hx'
            · exact (hnot hx).elim
            · exact Finset.mem_of_mem_erase hx'
          exact hC'circ.2.1 (sparseSet_mono hC'B2 hB₂.1)
        have hCne : C ≠ C' := by
          intro heq
          subst heq
          rcases Finset.mem_insert.mp (hC'sub hfC) with h | h
          · exact hfe h
          · exact (Finset.notMem_erase f B₂) h
        have helim := circuit_elimination ha hb hCcirc hC'circ hCne heC heC'
        have hunion_sub : (C ∪ C').erase e ⊆ B₂ := by
          intro x hx
          have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
          have hx_u := (Finset.mem_erase.mp hx).2
          rcases Finset.mem_union.mp hx_u with hxC | hxC'
          · rcases Finset.mem_insert.mp (hCsub hxC) with rfl | hxB₂
            · exact (hxe rfl).elim
            · exact hxB₂
          · rcases Finset.mem_insert.mp (hC'sub hxC') with rfl | hx'
            · exact (hxe rfl).elim
            · exact Finset.mem_of_mem_erase hx'
        exact helim (sparseSet_mono hunion_sub hB₂.1)
      obtain ⟨B₂star, hB₂'_sub, hB₂star_max⟩ := exists_maxSparseSet_superset hB₂'_sp
      have hcard_B₂' : B₂'.card = B₂.card := by
        have heNotErase : e ∉ B₂.erase f := fun h => heNotB₂ (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem heNotErase, Finset.card_erase_of_mem hfB₂]
        have hpos : 1 ≤ B₂.card := Finset.card_pos.mpr ⟨f, hfB₂⟩
        omega
      have hsdiff_ssub : B₁ \ B₂star ⊂ B₁ \ B₂ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hx.1, ?_⟩
          intro hxB₂
          by_cases hxf : x = f
          · exact hfNotB₁ (hxf ▸ hx.1)
          · have hxB₂' : x ∈ B₂' :=
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxf, hxB₂⟩)
            exact hx.2 (hB₂'_sub hxB₂')
        · intro heq
          have he_in : e ∈ B₁ \ B₂star := by
            rw [heq]
            exact Finset.mem_sdiff.mpr ⟨heB₁, heNotB₂⟩
          have he_star : e ∈ B₂star := hB₂'_sub (Finset.mem_insert_self e _)
          exact (Finset.mem_sdiff.mp he_in).2 he_star
      have hlt : (B₁ \ B₂star).card < d := by
        rw [← hd]
        exact Finset.card_lt_card hsdiff_ssub
      have hih := ih (B₁ \ B₂star).card hlt B₁ B₂star hB₁ hB₂star_max rfl
      have hle_star : B₂.card ≤ B₂star.card := by
        rw [← hcard_B₂']
        exact Finset.card_le_card hB₂'_sub
      exact le_trans hle_star hih

/-- **Proof of Theorem 3 (`maximal_sparse_edge_count_eq`).** -/
public theorem maximal_sparse_edge_count_eq_proof
    {V : Type*} [Fintype V]
    (G₁ G₂ : SimpleGraph V) (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ 2 * a - 1)
    (h₁ : IsMaximalSparse G₁ a b) (h₂ : IsMaximalSparse G₂ a b) :
    G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  classical
  have hb2 : b ≤ 2 * a := by omega
  have hm₁ : IsMaxSparseSet a b (edgesOf G₁) :=
    (isMaximalSparse_iff_maximal_sparseSet G₁ hb2).mp h₁
  have hm₂ : IsMaxSparseSet a b (edgesOf G₂) :=
    (isMaximalSparse_iff_maximal_sparseSet G₂ hb2).mp h₂
  rw [edgeSet_ncard_eq_edgesOf_card, edgeSet_ncard_eq_edgesOf_card]
  exact le_antisymm
    (maxSparseSet_card_le ha hb _ _ _ hm₂ hm₁ rfl)
    (maxSparseSet_card_le ha hb _ _ _ hm₁ hm₂ rfl)

end CircuitElimination

section TightConstruction

/-- Explicit `(k + 1, k + 2)`-tight simple graph on `Fin n` (for `n ≥ 2 * k + 2`):
`K_{2k+2} - {0, 1}` on `{0, ..., 2k+1}`, plus each vertex `j ≥ 2k+2` adjacent to `{0, ..., k}`. -/
def tightGraph (k n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
    ((u.val < 2 * k + 2 ∧ v.val < 2 * k + 2 ∧
        ¬ (u.val = 0 ∧ v.val = 1) ∧ ¬ (u.val = 1 ∧ v.val = 0)) ∨
     (2 * k + 2 ≤ u.val ∧ v.val < k + 1) ∨
     (2 * k + 2 ≤ v.val ∧ u.val < k + 1))
  symm := ⟨by
    rintro u v ⟨hne, h1 | h2 | h3⟩
    · exact ⟨hne.symm, Or.inl ⟨h1.2.1, h1.1, fun ⟨hv0, hu1⟩ => h1.2.2.2 ⟨hu1, hv0⟩, fun ⟨hv1, hu0⟩ => h1.2.2.1 ⟨hu0, hv1⟩⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h2)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h3)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Count of edges of `G` inside `S` via ordered pairs `(u, v) ∈ S × S` with `u.val < v.val`. -/
lemma inducedEdgeCount_eq_lt_pairs {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    [DecidablePred (fun p : Fin n × Fin n => p.1.val < p.2.val ∧ G.Adj p.1 p.2)] :
    inducedEdgeCount G S =
      ((S ×ˢ S).filter (fun p => p.1.val < p.2.val ∧ G.Adj p.1 p.2)).card := by
  classical
  rw [inducedEdgeCount_eq_filter_card]
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    simp only [Finset.mem_filter, mem_edgesOf_iff]
    refine ⟨hp.2.2, ?_⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hp.1.1
    · exact hp.1.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have : p₁.1.val < p₁.2.val := hp₁.2.1
      have : p₂.1.val < p₂.2.val := hp₂.2.1
      rw [h1, h2] at *
      omega
  · intro e he
    simp only [Finset.mem_filter, mem_edgesOf_iff] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he.1
      have huv : u ≠ v := G.ne_of_adj hadj
      have huS : u ∈ S := he.2 u (Sym2.mem_mk_left u v)
      have hvS : v ∈ S := he.2 v (Sym2.mem_mk_right u v)
      by_cases hlt : u.val < v.val
      · refine ⟨(u, v), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨huS, hvS⟩, hlt, hadj⟩
      · have hgt : v.val < u.val := by
          have : u.val ≠ v.val := fun h => huv (Fin.ext h)
          omega
        refine ⟨(v, u), ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hvS, huS⟩, hgt, hadj.symm⟩

/-- Exact cardinality of ordered increasing pairs in a finite set of `Fin n`. -/
lemma card_lt_pairs {n : ℕ} (A : Finset (Fin n)) :
    ((A ×ˢ A).filter (fun p => p.1.val < p.2.val)).card = A.card.choose 2 := by
  classical
  have hdisj : Disjoint
      ((A ×ˢ A).filter (fun p => p.1.val < p.2.val))
      ((A ×ˢ A).filter (fun p => p.2.val < p.1.val)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; omega
  have hbij : ((A ×ˢ A).filter (fun p => p.1.val < p.2.val)).card =
      ((A ×ˢ A).filter (fun p => p.2.val < p.1.val)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      cases heq; rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have hdiag : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext heq (h1.symm.trans (heq.trans h2))
    · intro a ha
      exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
  have hunion : (A ×ˢ A).filter (fun p => p.1.val < p.2.val) ∪
      (A ×ˢ A).filter (fun p => p.2.val < p.1.val) ∪
      (A ×ˢ A).filter (fun p => p.1 = p.2) = A ×ˢ A := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hp
      rcases lt_trichotomy p.1.val p.2.val with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, Fin.ext h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
  have hdisj2 : Disjoint
      ((A ×ˢ A).filter (fun p => p.1.val < p.2.val) ∪
        (A ×ˢ A).filter (fun p => p.2.val < p.1.val))
      ((A ×ˢ A).filter (fun p => p.1 = p.2)) := by
    rw [Finset.disjoint_union_left]
    constructor <;> rw [Finset.disjoint_filter]
    · intro p _ hlt heq; rw [heq] at hlt; exact lt_irrefl _ hlt
    · intro p _ hlt heq; rw [heq] at hlt; exact lt_irrefl _ hlt
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj,
    Finset.card_product, hdiag, ← hbij] at htot
  rw [Nat.choose_two_right]
  have h2 : A.card * A.card = A.card * (A.card - 1) + A.card := by
    cases h : A.card with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

lemma card_fin_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun u : Fin n => u.val < m)).card = m := by
  trans (Finset.univ : Finset (Fin m)).card
  · refine Finset.card_bij (fun (u : Fin n) hu => (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin m)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ h; exact Fin.ext (congrArg (Fin.val (n := m)) h)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  · exact Finset.card_fin m

lemma card_fin_ge {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun u : Fin n => m ≤ u.val)).card = n - m := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun u : Fin n => u.val < m))
      (Finset.univ.filter (fun u : Fin n => m ≤ u.val)) := by
    rw [Finset.disjoint_filter]; intro u _ h1 h2; omega
  have hunion : Finset.univ.filter (fun u : Fin n => u.val < m) ∪
      Finset.univ.filter (fun u : Fin n => m ≤ u.val) = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have h := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_fin, card_fin_lt hm] at h
  omega

lemma choose_two_double_succ (k : ℕ) : (2 * k + 2).choose 2 = (k + 1) * (2 * k + 1) := by
  rw [Nat.choose_two_right]
  have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
  rw [hsub]
  have hmul : (2 * k + 2) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) := by ring
  rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]

/-- Every `tightGraph k n` (`k ≥ 1`, `n ≥ 2k + 2`) is `(k + 1, k + 2)`-sparse. -/
lemma tightGraph_isSparse (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    IsSparse (tightGraph k n) (k + 1) (k + 2) := by
  classical
  intro S hS2
  rw [inducedEdgeCount_eq_lt_pairs]
  set S₀ := S.filter (fun u => u.val < 2 * k + 2)
  set S₁ := S.filter (fun u => 2 * k + 2 ≤ u.val)
  have hScard : S₀.card + S₁.card = S.card := by
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_filter]
      intro u _ h1 h2; omega
    have hunion : S₀ ∪ S₁ = S := by
      ext u
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu
        by_cases hlt : u.val < 2 * k + 2
        · exact Or.inl ⟨hu, hlt⟩
        · exact Or.inr ⟨hu, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  set E₀ := (S₀ ×ˢ S₀).filter (fun p => p.1.val < p.2.val ∧ (tightGraph k n).Adj p.1 p.2)
  set E₁ := (S₀.filter (fun u => u.val < k + 1)) ×ˢ S₁
  have hsub : (S ×ˢ S).filter (fun p => p.1.val < p.2.val ∧ (tightGraph k n).Adj p.1 p.2) ⊆
      E₀ ∪ E₁ := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hlt, _, h1 | h2 | h3⟩
    · apply Finset.mem_union_left
      simp only [E₀, S₀, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hp1, h1.1⟩, ⟨hp2, h1.2.1⟩⟩, hlt, ⟨Fin.ne_of_lt hlt, Or.inl h1⟩⟩
    · omega
    · apply Finset.mem_union_right
      simp only [E₁, S₀, S₁, Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨⟨hp1, by omega⟩, h3.2⟩, ⟨hp2, h3.1⟩⟩
  have hcard_le : ((S ×ˢ S).filter (fun p => p.1.val < p.2.val ∧ (tightGraph k n).Adj p.1 p.2)).card ≤
      E₀.card + E₁.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le E₀ E₁)
  have hS0small_le1 : (S₀.filter (fun u => u.val < k + 1)).card ≤ k + 1 := by
    have hsubf : S₀.filter (fun u => u.val < k + 1) ⊆
        Finset.univ.filter (fun u : Fin n => u.val < k + 1) :=
      fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
    have hle := Finset.card_le_card hsubf
    rw [card_fin_lt (by omega)] at hle
    exact hle
  have hS0small_le2 : (S₀.filter (fun u => u.val < k + 1)).card ≤ S₀.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hE1_card : E₁.card = (S₀.filter (fun u => u.val < k + 1)).card * S₁.card :=
    Finset.card_product _ _
  have hS0_sub_all : S₀ ⊆ Finset.univ.filter (fun u : Fin n => u.val < 2 * k + 2) :=
    fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
  have hS0_le : S₀.card ≤ 2 * k + 2 := by
    have hle := Finset.card_le_card hS0_sub_all
    rw [card_fin_lt hn] at hle
    exact hle
  have hE0_le_choose : E₀.card ≤ S₀.card.choose 2 := by
    rw [← card_lt_pairs S₀]
    exact Finset.card_le_card (fun p hp => by
      simp only [E₀, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩)
  by_cases h0 : S₀.card = 0
  · have hE0 : E₀.card = 0 := by rw [h0] at hE0_le_choose; simpa using hE0_le_choose
    have hE1 : E₁.card = 0 := by
      rw [hE1_card]
      have hcz : (S₀.filter (fun u => u.val < k + 1)).card = 0 := by omega
      rw [hcz, zero_mul]
    have hmul : 2 * (k + 1) ≤ (k + 1) * S.card := by nlinarith
    omega
  · by_cases h1 : S₀.card = 1
    · have hE0 : E₀.card = 0 := by rw [h1] at hE0_le_choose; simpa using hE0_le_choose
      have hE1 : E₁.card ≤ S₁.card := by
        rw [hE1_card]
        calc (S₀.filter (fun u => u.val < k + 1)).card * S₁.card ≤ 1 * S₁.card :=
              Nat.mul_le_mul_right _ (by omega)
          _ = S₁.card := one_mul _
      have hmul : S.card + (k + 1) ≤ (k + 1) * S.card := by nlinarith
      omega
    · by_cases htop : S₀.card = 2 * k + 2
      · have hS0_eq : S₀ = Finset.univ.filter (fun u : Fin n => u.val < 2 * k + 2) :=
          Finset.eq_of_subset_of_card_le hS0_sub_all (by rw [card_fin_lt hn, htop])
        let v0 : Fin n := ⟨0, by omega⟩
        let v1 : Fin n := ⟨1, by omega⟩
        have hv0 : v0 ∈ S₀ := by rw [hS0_eq]; simp [v0]
        have hv1 : v1 ∈ S₀ := by rw [hS0_eq]; simp [v1]
        have hpair_in : (v0, v1) ∈ (S₀ ×ˢ S₀).filter (fun p => p.1.val < p.2.val) := by
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hv0, hv1⟩, by simp [v0, v1]⟩
        have hpair_not : (v0, v1) ∉ E₀ := by
          intro hmem
          simp only [E₀, Finset.mem_filter] at hmem
          rcases hmem.2.2 with ⟨_, hA | hB | hC⟩
          · exact hA.2.2.1 ⟨rfl, rfl⟩
          · simp [v0] at hB
          · simp [v1] at hC
        have hssub : E₀ ⊂ (S₀ ×ˢ S₀).filter (fun p => p.1.val < p.2.val) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro p hp; simp only [E₀, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
          · intro heq; exact hpair_not (heq ▸ hpair_in)
        have hE0_lt : E₀.card < (2 * k + 2).choose 2 := by
          have := Finset.card_lt_card hssub
          rw [card_lt_pairs, htop] at this
          exact this
        have hchoose_top := choose_two_double_succ k
        have hE1 : E₁.card ≤ (k + 1) * S₁.card := by
          rw [hE1_card]; exact Nat.mul_le_mul_right _ hS0small_le1
        nlinarith
      · have hE1 : E₁.card ≤ (k + 1) * S₁.card := by
          rw [hE1_card]; exact Nat.mul_le_mul_right _ hS0small_le1
        have hchoose : 2 * S₀.card.choose 2 = S₀.card * (S₀.card - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel']
          exact (Nat.even_mul_pred_self S₀.card).two_dvd
        have hquad : S₀.card.choose 2 + (k + 2) ≤ (k + 1) * S₀.card := by
          have hm2 : 2 ≤ S₀.card := by omega
          have hmtop : S₀.card ≤ 2 * k + 1 := by omega
          have hsub : (S₀.card - 1) + 1 = S₀.card := by omega
          have h2 : S₀.card * (S₀.card - 1) + 2 * (k + 2) ≤ 2 * ((k + 1) * S₀.card) := by
            nlinarith
          omega
        nlinarith

/-- Exact edge count of `tightGraph k n`: `(k + 1) * (n - 1) - 1`. -/
lemma tightGraph_edge_count (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    (tightGraph k n).edgeSet.ncard = (k + 1) * (n - 1) - 1 := by
  classical
  have huniv : (tightGraph k n).edgeSet.ncard = inducedEdgeCount (tightGraph k n) Finset.univ := by
    unfold inducedEdgeCount
    congr 1
    ext e
    simp
  rw [huniv, inducedEdgeCount_eq_lt_pairs]
  set A := Finset.univ.filter (fun u : Fin n => u.val < 2 * k + 2)
  set B := Finset.univ.filter (fun u : Fin n => 2 * k + 2 ≤ u.val)
  set C := Finset.univ.filter (fun u : Fin n => u.val < k + 1)
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  set P₀ := ((A ×ˢ A).filter (fun p => p.1.val < p.2.val)).erase (v0, v1)
  set P₁ := C ×ˢ B
  have hdisj : Disjoint P₀ P₁ := by
    rw [Finset.disjoint_left]
    intro p hp₀ hp₁
    have hmemA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp₀)).1
    have h2A : p.2.val < 2 * k + 2 := (Finset.mem_filter.mp (Finset.mem_product.mp hmemA).2).2
    have h2B : 2 * k + 2 ≤ p.2.val := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
    omega
  have heq_set : (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin n × Fin n => p.1.val < p.2.val ∧ (tightGraph k n).Adj p.1 p.2) = P₀ ∪ P₁ := by
    ext ⟨u, v⟩
    simp only [P₀, P₁, A, B, C, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hadj⟩
      rcases hadj with ⟨_, h1 | h2 | h3⟩
      · left
        refine ⟨?_, ⟨h1.1, h1.2.1⟩, hlt⟩
        intro heq
        rcases Prod.mk.inj heq with ⟨hu0, hv1⟩
        exact h1.2.2.1 ⟨congrArg Fin.val hu0, congrArg Fin.val hv1⟩
      · omega
      · right
        exact ⟨h3.2, h3.1⟩
    · rintro (⟨hne01, ⟨hu, hv⟩, hlt⟩ | ⟨hu, hv⟩)
      · refine ⟨hlt, Fin.ne_of_lt hlt, Or.inl ⟨hu, hv, ?_, ?_⟩⟩
        · rintro ⟨h0, h1⟩
          exact hne01 (Prod.ext (Fin.ext h0) (Fin.ext h1))
        · omega
      · refine ⟨by omega, ?_, Or.inr (Or.inr ⟨hv, hu⟩)⟩
        intro h; rw [h] at hu; omega
  rw [heq_set, Finset.card_union_of_disjoint hdisj]
  have hv01_mem : (v0, v1) ∈ (A ×ˢ A).filter (fun p => p.1.val < p.2.val) := by
    simp [A, v0, v1]
  have hP0_card : P₀.card = (2 * k + 2).choose 2 - 1 := by
    rw [Finset.card_erase_of_mem hv01_mem, card_lt_pairs, card_fin_lt hn]
  have hP1_card : P₁.card = (k + 1) * (n - (2 * k + 2)) := by
    rw [Finset.card_product, card_fin_lt (by omega), card_fin_ge hn]
  rw [hP0_card, hP1_card, choose_two_double_succ]
  have h1 : (k + 1) * (2 * k + 1) + (k + 1) * (n - (2 * k + 2)) = (k + 1) * (n - 1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have h2 : 1 ≤ (k + 1) * (2 * k + 1) := by nlinarith
  omega

/-- `tightGraph k n` is maximally `(k + 1, k + 2)`-sparse for all `k ≥ 1`, `n ≥ 2k + 2`. -/
lemma tightGraph_isMaximalSparse (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    IsMaximalSparse (tightGraph k n) (k + 1) (k + 2) := by
  classical
  refine ⟨tightGraph_isSparse k n hk hn, ?_⟩
  intro u v huv hnadj hsp
  have hbound := hsp Finset.univ (by rw [Finset.card_fin]; omega)
  rw [inducedEdgeCount_eq_filter_card] at hbound
  have hfilt : (edgesOf (tightGraph k n ⊔ SimpleGraph.edge u v)).filter
      (fun e => ∀ w ∈ e, w ∈ (Finset.univ : Finset (Fin n))) =
      insert s(u, v) (edgesOf (tightGraph k n)) := by
    rw [edgesOf_sup_edge _ huv]
    ext e; simp
  rw [hfilt] at hbound
  have hnotmem : s(u, v) ∉ edgesOf (tightGraph k n) := by
    rw [mem_edgesOf_iff]; exact hnadj
  rw [Finset.card_insert_of_notMem hnotmem, ← edgeSet_ncard_eq_edgesOf_card,
    tightGraph_edge_count k n hk hn, Finset.card_fin] at hbound
  have hpos : 1 ≤ (k + 1) * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hmul : (k + 1) * (n - 1) + (k + 1) = (k + 1) * n := by
    have : n - 1 + 1 = n := by omega
    calc (k + 1) * (n - 1) + (k + 1) = (k + 1) * (n - 1 + 1) := by ring
      _ = (k + 1) * n := by rw [this]
  omega

/-- Transport a graph along an equivalence of vertex sets preserves edge count and maximal sparsity. -/
lemma exists_maximal_sparse_tight {V : Type*} [Fintype V]
    (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ Fintype.card V) :
    ∃ G : SimpleGraph V,
      IsMaximalSparse G (k + 1) (k + 2) ∧
      G.edgeSet.ncard = (k + 1) * (Fintype.card V - 1) - 1 := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G0 := tightGraph k (Fintype.card V)
  let G : SimpleGraph V := G0.comap e
  have hadj_iff : ∀ u v : V, G.Adj u v ↔ G0.Adj (e u) (e v) := fun _ _ => Iff.rfl
  have hcount : ∀ S : Finset V, inducedEdgeCount G S = inducedEdgeCount G0 (S.map e.toEmbedding) := by
    intro S
    rw [inducedEdgeCount_eq_filter_card, inducedEdgeCount_eq_filter_card]
    refine Finset.card_bij (fun x _ => Sym2.map e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, mem_edgesOf_iff] at hx ⊢
      induction x using Sym2.ind with
      | _ u v =>
        refine ⟨hx.1, ?_⟩
        intro w hw
        simp only [Sym2.map_mk, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_map.mpr ⟨u, hx.2 u (Sym2.mem_mk_left u v), rfl⟩
        · exact Finset.mem_map.mpr ⟨v, hx.2 v (Sym2.mem_mk_right u v), rfl⟩
    · intro x₁ _ x₂ _ heq
      exact Sym2.map.injective e.injective heq
    · intro y hy
      simp only [Finset.mem_filter, mem_edgesOf_iff] at hy
      induction y using Sym2.ind with
      | _ a b =>
        refine ⟨s(e.symm a, e.symm b), ?_, by simp⟩
        simp only [Finset.mem_filter, mem_edgesOf_iff]
        refine ⟨by simpa [hadj_iff] using hy.1, ?_⟩
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · obtain ⟨u, huS, hua⟩ := Finset.mem_map.mp (hy.2 a (Sym2.mem_mk_left a b))
          simpa [← hua] using huS
        · obtain ⟨v, hvS, hvb⟩ := Finset.mem_map.mp (hy.2 b (Sym2.mem_mk_right a b))
          simpa [← hvb] using hvS
  have hmax0 := tightGraph_isMaximalSparse k (Fintype.card V) hk hn
  have hG_sp : IsSparse G (k + 1) (k + 2) := by
    intro S hS2
    rw [hcount S, ← Finset.card_map e.toEmbedding]
    exact hmax0.1 (S.map e.toEmbedding) (by simpa using hS2)
  have hG_ncard : G.edgeSet.ncard = (k + 1) * (Fintype.card V - 1) - 1 := by
    have hunivG : G.edgeSet.ncard = inducedEdgeCount G Finset.univ := by
      unfold inducedEdgeCount; congr 1; ext x; simp
    have huniv0 : G0.edgeSet.ncard = inducedEdgeCount G0 Finset.univ := by
      unfold inducedEdgeCount; congr 1; ext x; simp
    have hmap_univ : (Finset.univ : Finset V).map e.toEmbedding = Finset.univ := by
      ext a; simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
      exact ⟨e.symm a, e.apply_symm_apply a⟩
    rw [hunivG, hcount, hmap_univ, ← huniv0]
    exact tightGraph_edge_count k (Fintype.card V) hk hn
  refine ⟨G, ⟨hG_sp, ?_⟩, hG_ncard⟩
  intro u v huv hnadj hsp
  have hbound := hsp Finset.univ (by rw [Finset.card_univ]; omega)
  rw [inducedEdgeCount_eq_filter_card] at hbound
  have hfilt : (edgesOf (G ⊔ SimpleGraph.edge u v)).filter
      (fun x => ∀ w ∈ x, w ∈ (Finset.univ : Finset V)) =
      insert s(u, v) (edgesOf G) := by
    rw [edgesOf_sup_edge _ huv]
    ext x; simp
  rw [hfilt] at hbound
  have hnotmem : s(u, v) ∉ edgesOf G := by rw [mem_edgesOf_iff]; exact hnadj
  rw [Finset.card_insert_of_notMem hnotmem, ← edgeSet_ncard_eq_edgesOf_card, hG_ncard,
    Finset.card_univ] at hbound
  have hpos : 1 ≤ (k + 1) * (Fintype.card V - 1) := Nat.mul_pos (by omega) (by omega)
  have hmul : (k + 1) * (Fintype.card V - 1) + (k + 1) = (k + 1) * Fintype.card V := by
    have : Fintype.card V - 1 + 1 = Fintype.card V := by omega
    calc (k + 1) * (Fintype.card V - 1) + (k + 1) = (k + 1) * (Fintype.card V - 1 + 1) := by ring
      _ = (k + 1) * Fintype.card V := by rw [this]
  omega

/-- Exact edge count of the complete graph `⊤` on any finite type `V`: `(Fintype.card V).choose 2`. -/
public lemma top_edgeSet_ncard {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).edgeSet.ncard = (Fintype.card V).choose 2 := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hbij : (⊤ : SimpleGraph V).edgeSet.ncard =
      (⊤ : SimpleGraph (Fin (Fintype.card V))).edgeSet.ncard := by
    rw [edgeSet_ncard_eq_edgesOf_card, edgeSet_ncard_eq_edgesOf_card]
    refine Finset.card_bij (fun x _ => Sym2.map e x) ?_ ?_ ?_
    · intro x hx
      rw [mem_edgesOf_iff] at hx ⊢
      induction x using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, Sym2.map_mk] at hx ⊢
        exact e.injective.ne hx
    · intro x₁ _ x₂ _ h; exact Sym2.map.injective e.injective h
    · intro y hy
      rw [mem_edgesOf_iff] at hy
      induction y using Sym2.ind with
      | _ a b =>
        refine ⟨s(e.symm a, e.symm b), ?_, by simp⟩
        rw [mem_edgesOf_iff]
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hy ⊢
        exact e.symm.injective.ne hy
  rw [hbij]
  have huniv : (⊤ : SimpleGraph (Fin (Fintype.card V))).edgeSet.ncard =
      inducedEdgeCount (⊤ : SimpleGraph (Fin (Fintype.card V))) Finset.univ := by
    unfold inducedEdgeCount; congr 1; ext x; simp
  rw [huniv, inducedEdgeCount_eq_lt_pairs]
  have hcard_eq : ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin (Fintype.card V) × Fin (Fintype.card V) =>
        p.1.val < p.2.val ∧ (⊤ : SimpleGraph (Fin (Fintype.card V))).Adj p.1 p.2)).card =
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (Fintype.card V) × Fin (Fintype.card V) => p.1.val < p.2.val)).card := by
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, SimpleGraph.top_adj]
    exact ⟨fun h => h.1, fun h => ⟨h, Fin.ne_of_lt h⟩⟩
  rw [hcard_eq, card_lt_pairs, Finset.card_univ, Fintype.card_fin]

/-- For `k ≥ 1` and `|V| ≤ 2 * k + 1`, the complete graph `⊤` is `(k + 1, k + 2)`-sparse. -/
public lemma top_isSparse_of_card_le {V : Type*} [Fintype V]
    (k : ℕ) (hk : 1 ≤ k) (hle : Fintype.card V ≤ 2 * k + 1) :
    IsSparse (⊤ : SimpleGraph V) (k + 1) (k + 2) := by
  classical
  intro S hS2
  have hS_le : S.card ≤ 2 * k + 1 := le_trans (Finset.card_le_univ S) hle
  have hcard_ind : inducedEdgeCount (⊤ : SimpleGraph V) S = S.card.choose 2 := by
    let eS : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
    rw [inducedEdgeCount_eq_filter_card]
    have hbij : ((edgesOf (⊤ : SimpleGraph V)).filter (fun x => ∀ v ∈ x, v ∈ S)).card =
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin S.card × Fin S.card => p.1.val < p.2.val)).card := by
      symm
      refine Finset.card_bij (fun p _ => s((eS.symm p.1).val, (eS.symm p.2).val)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter] at hp
        simp only [Finset.mem_filter, mem_edgesOf_iff]
        refine ⟨?_, ?_⟩
        · simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
          intro heq
          have := eS.symm.injective (Subtype.ext heq)
          rw [this] at hp
          exact lt_irrefl _ hp.2
        · intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact (eS.symm p.1).property
          · exact (eS.symm p.2).property
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter] at hp₁ hp₂
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (eS.symm.injective (Subtype.ext h1)) (eS.symm.injective (Subtype.ext h2))
        · exfalso
          have h1' := eS.symm.injective (Subtype.ext h1)
          have h2' := eS.symm.injective (Subtype.ext h2)
          rw [h1', h2'] at hp₁
          omega
      · intro x hx
        simp only [Finset.mem_filter, mem_edgesOf_iff] at hx
        induction x using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa using hx.1
          have huS : u ∈ S := hx.2 u (Sym2.mem_mk_left u v)
          have hvS : v ∈ S := hx.2 v (Sym2.mem_mk_right u v)
          let a := eS ⟨u, huS⟩
          let b := eS ⟨v, hvS⟩
          have hab : a ≠ b := fun h => huv (congrArg Subtype.val (eS.injective h))
          by_cases hlt : a.val < b.val
          · refine ⟨(a, b), ?_, by simp [a, b]⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact hlt
          · have hgt : b.val < a.val := by
              have : a.val ≠ b.val := fun h => hab (Fin.ext h)
              omega
            refine ⟨(b, a), ?_, by simp [a, b, Sym2.eq_swap]⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact hgt
    rw [hbij, card_lt_pairs, Finset.card_univ, Fintype.card_fin]
  rw [hcard_ind]
  have hchoose : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact (Nat.even_mul_pred_self S.card).two_dvd
  have hsub : (S.card - 1) + 1 = S.card := by omega
  have h2 : S.card * (S.card - 1) + 2 * (k + 2) ≤ 2 * ((k + 1) * S.card) := by nlinarith
  omega

/-- Any maximally `(k + 1, k + 2)`-sparse graph on `n ≥ 2k + 2` vertices has exact edge count
`(k + 1) * (n - 1) - 1`. -/
public theorem maximal_sparse_tau_edge_count
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ Fintype.card V)
    (hmax : IsMaximalSparse G (k + 1) (k + 2)) :
    G.edgeSet.ncard = (k + 1) * (Fintype.card V - 1) - 1 := by
  obtain ⟨G₀, hG₀max, hG₀card⟩ := exists_maximal_sparse_tight (V := V) k hk hn
  have heq := maximal_sparse_edge_count_eq_proof G G₀ (k + 1) (k + 2) (by omega) (by omega) hmax hG₀max
  exact heq.trans hG₀card

end TightConstruction

end TauMaximal
