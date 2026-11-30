module

public import TauMaximal.Defs
import TauMaximal.SparsityMatroid
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Self-Contained Tree-Packing Density Theorem & Resolution of Wang–Tian Conjecture 1

Proves from first principles (without assuming Nash-Williams' partition theorem):
1. `exists_edge_disjoint_spanning_trees_of_edges_proof` (Theorem 1 / Wang–Tian Corollary 2.2):
   Any finite simple graph `G` on `n ≥ 2` vertices with at least `m * (n - 1)` edges (`m ≥ 1`)
   contains a nontrivial subgraph admitting `m` pairwise edge-disjoint spanning trees, proved
   via a direct augmenting-chain forest-exchange argument using the bridge relation in forests.
2. `tauBar_le_iff_sparse_proof` (Theorem 2):
   `¬ HasEdgeDisjointSpanningTrees G (k + 1) ↔ IsSparse G (k + 1) (k + 2)`.
3. `tau_maximal_edge_count_proof` (Theorem 4 / Wang–Tian Conjecture 1):
   For all `k ≥ 1` and `n ≥ 2 * k + 2`, every `τ_k`-maximal graph on `n` vertices has
   exact edge count `(k + 1) * (n - 1) - 1`.
4. `tau_maximal_edge_count_all_proof` (Theorem 5):
   Complete classification `|E(G)| = min (n.choose 2) ((k + 1) * (n - 1) - 1)` for all `n ≥ 2`.
-/

namespace TauMaximal

section ForestHelpers

variable {V : Type*}

/-- Every finite tree `T` on `V` has `T.edgeSet.ncard = Fintype.card V - 1`. -/
lemma isTree_edgeSet_ncard [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.edgeSet.ncard = Fintype.card V - 1 := by
  classical
  have h := hT.card_edgeFinset
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h
  omega

/-- Every acyclic graph on a finite nonempty vertex set has at most `|V| - 1` edges. -/
lemma isAcyclic_edgeSet_ncard_le [Fintype V] [Nonempty V] {F : SimpleGraph V} (hF : F.IsAcyclic) :
    F.edgeSet.ncard ≤ Fintype.card V - 1 := by
  obtain ⟨T, hTle, _, hT⟩ :=
    SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic (le_top : F ≤ ⊤) hF
  have hsub : F.edgeSet ⊆ T.edgeSet := SimpleGraph.edgeSet_mono hTle
  have hle := Set.ncard_le_ncard hsub (Set.toFinite T.edgeSet)
  rwa [isTree_edgeSet_ncard hT] at hle

/-- An acyclic graph on a finite nonempty vertex set with `|V| - 1` edges is a tree. -/
lemma isTree_of_isAcyclic_of_ncard_eq [Fintype V] [Nonempty V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (hcard : F.edgeSet.ncard = Fintype.card V - 1) :
    F.IsTree := by
  obtain ⟨T, hTle, _, hT⟩ :=
    SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic (le_top : F ≤ ⊤) hF
  have hsub : F.edgeSet ⊆ T.edgeSet := SimpleGraph.edgeSet_mono hTle
  have heq_card : F.edgeSet.ncard = T.edgeSet.ncard := by
    rw [hcard, isTree_edgeSet_ncard hT]
  have heq_set : F.edgeSet = T.edgeSet :=
    Set.eq_of_subset_of_ncard_le hsub (le_of_eq heq_card.symm) (Set.toFinite T.edgeSet)
  have heq : F = T := SimpleGraph.edgeSet_inj.mp heq_set
  rwa [heq]

/-- Reachability after adding a single edge `s(a, b)` to a graph `H`. -/
lemma reachable_sup_edge_iff {H : SimpleGraph V} {a b u v : V} :
    (H ⊔ SimpleGraph.edge a b).Reachable u v ↔
      H.Reachable u v ∨
      (H.Reachable u a ∧ H.Reachable b v) ∨
      (H.Reachable u b ∧ H.Reachable a v) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl .rfl
    | @cons x y z hadj w ih =>
      rcases hadj with hH | hedge
      · have hxy : H.Reachable x y := SimpleGraph.Adj.reachable hH
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hxy.trans h)
        · exact Or.inr (Or.inl ⟨hxy.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hxy.trans h1, h2⟩)
      · rw [SimpleGraph.edge_adj] at hedge
        rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨.rfl, h⟩)
          · exact Or.inr (Or.inl ⟨.rfl, h2⟩)
          · exact Or.inl h2
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨.rfl, h⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨.rfl, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono le_sup_left
    · by_cases hab : a = b
      · subst hab; exact (h1.trans h2).mono le_sup_left
      · have hedge : (H ⊔ SimpleGraph.edge a b).Adj a b :=
          Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)
        exact (h1.mono le_sup_left).trans (hedge.reachable.trans (h2.mono le_sup_left))
    · by_cases hab : a = b
      · subst hab; exact (h1.trans h2).mono le_sup_left
      · have hedge : (H ⊔ SimpleGraph.edge a b).Adj b a :=
          Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inr ⟨rfl, rfl⟩, fun h => hab h.symm⟩)
        exact (h1.mono le_sup_left).trans (hedge.reachable.trans (h2.mono le_sup_left))

/-- Bridge relation in a forest `T`: `e ∈ T.edgeSet` separates `u` and `v` in `T`. -/
def BridgeIn (T : SimpleGraph V) (e : Sym2 V) (u v : V) : Prop :=
  e ∈ T.edgeSet ∧ T.Reachable u v ∧ ¬ (T.deleteEdges {e}).Reachable u v

lemma bridgeIn_symm {T : SimpleGraph V} {e : Sym2 V} {u v : V} :
    BridgeIn T e u v ↔ BridgeIn T e v u := by
  unfold BridgeIn
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, fun h => h3 h.symm⟩,
         fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, fun h => h3 h.symm⟩⟩

/-- Symmetric lift of `BridgeIn` to pairs of edges `e, e' : Sym2 V`. -/
def EdgeBridgeIn (T : SimpleGraph V) (e e' : Sym2 V) : Prop :=
  ∀ u v : V, e = s(u, v) → BridgeIn T e' u v

lemma edgeBridgeIn_mk_iff {T : SimpleGraph V} {u v : V} {e' : Sym2 V} :
    EdgeBridgeIn T s(u, v) e' ↔ BridgeIn T e' u v := by
  constructor
  · intro h; exact h u v rfl
  · intro h x y hxy
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact bridgeIn_symm.mp h

lemma deleteEdges_sup_edge_of_ne {T : SimpleGraph V} {a b : V} {e' : Sym2 V}
    (hne : s(a, b) ≠ e') :
    (T ⊔ SimpleGraph.edge a b).deleteEdges {e'} = (T.deleteEdges {e'}) ⊔ SimpleGraph.edge a b := by
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hT | hE, hne'⟩
    · exact Or.inl ⟨hT, hne'⟩
    · exact Or.inr hE
  · rintro (⟨hT, hne'⟩ | hE)
    · exact ⟨Or.inl hT, hne'⟩
    · refine ⟨Or.inr hE, ?_⟩
      intro heq
      rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne heq
      · exact hne (Sym2.eq_swap.trans heq)

/-- Adding an edge between distinct components of `T` preserves all existing `BridgeIn` relations. -/
lemma bridgeIn_sup_edge {T : SimpleGraph V} {a b u v : V} {e' : Sym2 V}
    (hbr : BridgeIn T e' u v) (hnot : ¬ T.Reachable a b) :
    BridgeIn (T ⊔ SimpleGraph.edge a b) e' u v := by
  have hne : s(a, b) ≠ e' := by
    intro heq
    rw [← heq] at hbr
    exact hnot (SimpleGraph.Adj.reachable hbr.1)
  refine ⟨SimpleGraph.edgeSet_mono le_sup_left hbr.1, hbr.2.1.mono le_sup_left, ?_⟩
  rw [deleteEdges_sup_edge_of_ne hne, reachable_sup_edge_iff]
  rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hbr.2.2 h
  · have h1' : T.Reachable u a := h1.mono (SimpleGraph.deleteEdges_le _)
    have h2' : T.Reachable b v := h2.mono (SimpleGraph.deleteEdges_le _)
    exact hnot (h1'.symm.trans (hbr.2.1.trans h2'.symm))
  · have h1' : T.Reachable u b := h1.mono (SimpleGraph.deleteEdges_le _)
    have h2' : T.Reachable a v := h2.mono (SimpleGraph.deleteEdges_le _)
    exact hnot (h2'.trans (hbr.2.1.symm.trans h1'))

/-- Deleting an edge `e_r ≠ e'` that does not disconnect `u` and `v` preserves `BridgeIn T e' u v`. -/
lemma bridgeIn_deleteEdges {T : SimpleGraph V} {e_r e' : Sym2 V} {u v : V}
    (hbr : BridgeIn T e' u v) (hne : e' ≠ e_r)
    (hreach : (T.deleteEdges {e_r}).Reachable u v) :
    BridgeIn (T.deleteEdges {e_r}) e' u v := by
  refine ⟨?_, hreach, ?_⟩
  · rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨hbr.1, hne⟩
  · intro h
    have hle : (T.deleteEdges {e_r}).deleteEdges {e'} ≤ T.deleteEdges {e'} := by
      intro x y hxy
      rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
      exact ⟨(SimpleGraph.deleteEdges_adj ..).mp hxy.1 |>.1, hxy.2⟩
    exact hbr.2.2 (h.mono hle)

/-- Lifting a walk whose edges all lie in `B ⊆ T.edgeSet` into `SimpleGraph.fromEdgeSet B`. -/
lemma fromEdgeSet_reachable_of_walk {T : SimpleGraph V} {B : Set (Sym2 V)}
    {u v : V} (w : T.Walk u v) (hw : ∀ e ∈ w.edges, e ∈ B) :
    (SimpleGraph.fromEdgeSet B).Reachable u v := by
  induction w with
  | nil => exact .rfl
  | @cons x y z hadj w' ih =>
    have hxyB : s(x, y) ∈ B := hw s(x, y) (by simp)
    have hxy_adj : (SimpleGraph.fromEdgeSet B).Adj x y := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨hxyB, T.ne_of_adj hadj⟩
    have hw' : ∀ e ∈ w'.edges, e ∈ B := fun e he => hw e (by simp [he])
    exact hxy_adj.reachable.trans (ih hw')

/-- If `T` is acyclic, `T.Reachable u v`, and `B ⊆ T.edgeSet` contains every bridge between `u`
and `v`, then `u` and `v` are reachable using only edges in `B`. -/
lemma fromEdgeSet_reachable_of_bridge_closed {T : SimpleGraph V} (hacyc : T.IsAcyclic)
    {B : Set (Sym2 V)} {u v : V} (hreach : T.Reachable u v)
    (hclosed : ∀ e' ∈ T.edgeSet, ¬ (T.deleteEdges {e'}).Reachable u v → e' ∈ B) :
    (SimpleGraph.fromEdgeSet B).Reachable u v := by
  classical
  obtain ⟨w⟩ := hreach
  let p : T.Path u v := w.toPath
  refine fromEdgeSet_reachable_of_walk p.1 ?_
  intro e' he'
  have he'T : e' ∈ T.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p.1 he'
  refine hclosed e' he'T ?_
  intro hdel
  obtain ⟨w'⟩ := hdel
  let q_del := w'.toPath
  let q : T.Path u v :=
    ⟨q_del.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)),
     q_del.2.map (fun _ _ h => h)⟩
  have hpq : p = q := (hacyc.subsingleton_path u v).elim p q
  have he'_in_q : e' ∈ q.1.edges := by rw [← hpq]; exact he'
  have he'_in_del : e' ∈ q_del.1.edges := by
    simpa [q, SimpleGraph.Walk.edges_map] using he'_in_q
  have he'_edge : e' ∈ (T.deleteEdges {e'}).edgeSet :=
    SimpleGraph.Walk.edges_subset_edgeSet q_del.1 he'_in_del
  rw [SimpleGraph.edgeSet_deleteEdges] at he'_edge
  exact he'_edge.2 rfl

end ForestHelpers

section AugmentingChain

variable {V : Type*}

/-- A tuple of `m` pairwise edge-disjoint acyclic subgraphs of `G`. -/
structure ForestTuple (G : SimpleGraph V) (m : ℕ) where
  F : Fin m → SimpleGraph V
  acyclic : ∀ i, (F i).IsAcyclic
  le_G : ∀ i, F i ≤ G
  disj : ∀ i j, i ≠ j → ∀ u v, (F i).Adj u v → ¬ (F j).Adj u v

/-- Total number of edges across all `m` forests. -/
noncomputable def ForestTuple.totalEdges {G : SimpleGraph V} {m : ℕ}
    (ft : ForestTuple G m) : ℕ :=
  ∑ i : Fin m, (ft.F i).edgeSet.ncard

lemma ForestTuple.totalEdges_le [Fintype V] [Nonempty V] {G : SimpleGraph V} {m : ℕ}
    (ft : ForestTuple G m) :
    ft.totalEdges ≤ m * (Fintype.card V - 1) := by
  calc ft.totalEdges = ∑ i : Fin m, (ft.F i).edgeSet.ncard := rfl
    _ ≤ ∑ _i : Fin m, (Fintype.card V - 1) :=
        Finset.sum_le_sum (fun i _ => isAcyclic_edgeSet_ncard_le (ft.acyclic i))
    _ = m * (Fintype.card V - 1) := by simp

/-- Empty tuple of `m` edge-disjoint forests in `G`. -/
def emptyForestTuple (G : SimpleGraph V) (m : ℕ) : ForestTuple G m where
  F := fun _ => ⊥
  acyclic := fun _ => SimpleGraph.isAcyclic_bot
  le_G := fun _ => bot_le
  disj := fun _ _ _ _ _ h => h.elim

lemma ForestTuple.edgeSet_ncard_add_edge [Fintype V] {T : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (hnot : ¬ T.Adj a b) :
    (T ⊔ SimpleGraph.edge a b).edgeSet.ncard = T.edgeSet.ncard + 1 := by
  have heq : (T ⊔ SimpleGraph.edge a b).edgeSet = insert s(a, b) T.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
        Set.mem_insert_iff, Sym2.eq_iff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr ⟨h, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm⟩
        · exact Or.inl h
  rw [heq, Set.ncard_insert_of_notMem (by simpa using hnot) (Set.toFinite T.edgeSet)]

lemma ForestTuple.edgeSet_ncard_delete_edge [Fintype V] {T : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ T.edgeSet) :
    (T.deleteEdges {e}).edgeSet.ncard + 1 = T.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_add_one he (Set.toFinite T.edgeSet)

/-- Existence of an augmenting bridge chain of length `r` starting from an unused edge `e₀`
in some max-size forest tuple of total size `M`. -/
def HasAugChain (G : SimpleGraph V) (m M r : ℕ) : Prop :=
  ∃ (ft : ForestTuple G m) (e₀ : Sym2 V) (c : Fin (r + 1) → Sym2 V) (j : Fin m),
    ft.totalEdges = M ∧
    e₀ ∈ G.edgeSet ∧
    (∀ i, e₀ ∉ (ft.F i).edgeSet) ∧
    c 0 = e₀ ∧
    (∀ t : Fin r, ∃ i : Fin m, EdgeBridgeIn (ft.F i) (c t.castSucc) (c t.succ)) ∧
    (∃ u v : V, c (Fin.last r) = s(u, v) ∧ ¬ (ft.F j).Reachable u v)

/-- **Core Augmentation Lemma (Claim A):** If `M` is the maximum total edge count over all
`ForestTuple G m`, then no augmenting chain of any length `r` exists. -/
lemma not_hasAugChain [Fintype V] {G : SimpleGraph V} {m M : ℕ}
    (hMmax : ∀ ft : ForestTuple G m, ft.totalEdges ≤ M) :
    ∀ r : ℕ, ¬ HasAugChain G m M r := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rintro ⟨ft, e₀, c, j, htot, he₀G, he₀_unused, hc0, hstep, u_last, v_last, hclast, hnot_reach⟩
    cases r with
    | zero =>
      have he0_eq : e₀ = s(u_last, v_last) := by
        have h0 : (0 : Fin 1) = Fin.last 0 := rfl
        rw [← hc0, h0, hclast]
      have huv_ne : u_last ≠ v_last := by
        intro heq; subst heq; exact hnot_reach .rfl
      have huv_G : G.Adj u_last v_last := by
        rw [← SimpleGraph.mem_edgeSet, ← he0_eq]; exact he₀G
      let ft' : ForestTuple G m := {
        F := Function.update ft.F j (ft.F j ⊔ SimpleGraph.edge u_last v_last)
        acyclic := fun t => by
          by_cases htj : t = j
          · subst htj; simp only [Function.update_self]
            exact (ft.acyclic t).sup_edge_of_not_reachable hnot_reach
          · simp only [Function.update_of_ne htj]; exact ft.acyclic t
        le_G := fun t => by
          by_cases htj : t = j
          · subst htj; simp only [Function.update_self]
            refine sup_le (ft.le_G t) ?_
            intro x y hxy
            rw [SimpleGraph.edge_adj] at hxy
            rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huv_G
            · exact huv_G.symm
          · simp only [Function.update_of_ne htj]; exact ft.le_G t
        disj := fun t₁ t₂ hne x y h1 h2 => by
          by_cases h1j : t₁ = j
          · subst h1j
            simp only [Function.update_self, Function.update_of_ne hne.symm] at h1 h2
            rcases h1 with h1old | hedge
            · exact ft.disj t₁ t₂ hne x y h1old h2
            · rw [SimpleGraph.edge_adj] at hedge
              have hxy_eq : s(x, y) = e₀ := by
                rw [he0_eq]
                rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · exact Sym2.eq_swap
              exact he₀_unused t₂ (hxy_eq ▸ h2)
          · by_cases h2j : t₂ = j
            · subst h2j
              simp only [Function.update_self, Function.update_of_ne h1j] at h1 h2
              rcases h2 with h2old | hedge
              · exact ft.disj t₁ t₂ hne x y h1 h2old
              · rw [SimpleGraph.edge_adj] at hedge
                have hxy_eq : s(x, y) = e₀ := by
                  rw [he0_eq]
                  rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact Sym2.eq_swap
                exact he₀_unused t₁ (hxy_eq ▸ h1)
            · simp only [Function.update_of_ne h1j, Function.update_of_ne h2j] at h1 h2
              exact ft.disj t₁ t₂ hne x y h1 h2
      }
      have htot' : ft'.totalEdges = M + 1 := by
        unfold ForestTuple.totalEdges at htot ⊢
        have hsum := (Finset.add_sum_erase Finset.univ
          (fun t : Fin m => (ft'.F t).edgeSet.ncard) (Finset.mem_univ j)).symm
        have hsum0 := (Finset.add_sum_erase Finset.univ
          (fun t : Fin m => (ft.F t).edgeSet.ncard) (Finset.mem_univ j)).symm
        have hrest : ∑ x ∈ Finset.univ.erase j, (ft'.F x).edgeSet.ncard =
            ∑ x ∈ Finset.univ.erase j, (ft.F x).edgeSet.ncard := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
          simp [ft', Function.update_of_ne hxj]
        have hnotadj : ¬ (ft.F j).Adj u_last v_last :=
          fun h => hnot_reach h.reachable
        have hjcard : (ft'.F j).edgeSet.ncard = (ft.F j).edgeSet.ncard + 1 := by
          simp only [ft', Function.update_self]
          exact ForestTuple.edgeSet_ncard_add_edge huv_ne hnotadj
        omega
      have hle := hMmax ft'
      omega
    | succ r' =>
      let t_last : Fin (r' + 1) := Fin.last r'
      obtain ⟨i, hi_step⟩ := hstep t_last
      have h_last_succ : t_last.succ = Fin.last (r' + 1) := by ext; simp [t_last]
      rw [h_last_succ, hclast] at hi_step
      have hprev_eq : ∃ a b : V, c t_last.castSucc = s(a, b) :=
        Sym2.ind (fun a b => ⟨a, b, rfl⟩) (c t_last.castSucc)
      obtain ⟨a_prev, b_prev, hcprev⟩ := hprev_eq
      have hbr_last : BridgeIn (ft.F i) s(u_last, v_last) a_prev b_prev :=
        edgeBridgeIn_mk_iff.mp (hcprev ▸ hi_step)
      have he_in_i : s(u_last, v_last) ∈ (ft.F i).edgeSet := hbr_last.1
      have huv_ne : u_last ≠ v_last := (ft.F i).ne_of_adj he_in_i
      have huv_G : G.Adj u_last v_last := ft.le_G i he_in_i
      have hij : i ≠ j := by
        intro heq; subst heq
        exact hnot_reach (SimpleGraph.Adj.reachable he_in_i)
      have he_ne_e0 : s(u_last, v_last) ≠ e₀ := by
        intro heq; exact he₀_unused i (heq ▸ he_in_i)
      let F' : Fin m → SimpleGraph V := fun t =>
        if t = i then (ft.F i).deleteEdges {s(u_last, v_last)}
        else if t = j then ft.F j ⊔ SimpleGraph.edge u_last v_last
        else ft.F t
      have hFi : F' i = (ft.F i).deleteEdges {s(u_last, v_last)} := by simp [F']
      have hFj : F' j = ft.F j ⊔ SimpleGraph.edge u_last v_last := by simp [F', hij.symm]
      have hFother : ∀ t, t ≠ i → t ≠ j → F' t = ft.F t := fun t hti htj => by
        simp [F', hti, htj]
      let ft' : ForestTuple G m := {
        F := F'
        acyclic := fun t => by
          by_cases hti : t = i
          · subst hti; rw [hFi]; exact (ft.acyclic t).anti (SimpleGraph.deleteEdges_le _)
          · by_cases htj : t = j
            · subst htj; rw [hFj]; exact (ft.acyclic t).sup_edge_of_not_reachable hnot_reach
            · rw [hFother t hti htj]; exact ft.acyclic t
        le_G := fun t => by
          by_cases hti : t = i
          · subst hti; rw [hFi]; exact le_trans (SimpleGraph.deleteEdges_le _) (ft.le_G t)
          · by_cases htj : t = j
            · subst htj; rw [hFj]
              refine sup_le (ft.le_G t) ?_
              intro x y hxy
              rw [SimpleGraph.edge_adj] at hxy
              rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact huv_G
              · exact huv_G.symm
            · rw [hFother t hti htj]; exact ft.le_G t
        disj := fun t₁ t₂ hne x y h1 h2 => by
          by_cases h1i : t₁ = i
          · subst h1i; rw [hFi, SimpleGraph.deleteEdges_adj] at h1
            by_cases h2j : t₂ = j
            · subst h2j; rw [hFj] at h2
              rcases h2 with h2old | hedge
              · exact ft.disj t₁ t₂ hne x y h1.1 h2old
              · rw [SimpleGraph.edge_adj] at hedge
                rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact h1.2 rfl
                · exact h1.2 Sym2.eq_swap
            · rw [hFother t₂ hne.symm h2j] at h2
              exact ft.disj t₁ t₂ hne x y h1.1 h2
          · by_cases h1j : t₁ = j
            · subst h1j; rw [hFj] at h1
              by_cases h2i : t₂ = i
              · subst h2i; rw [hFi, SimpleGraph.deleteEdges_adj] at h2
                rcases h1 with h1old | hedge
                · exact ft.disj t₁ t₂ hne x y h1old h2.1
                · rw [SimpleGraph.edge_adj] at hedge
                  rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact h2.2 rfl
                  · exact h2.2 Sym2.eq_swap
              · rw [hFother t₂ h2i hne.symm] at h2
                rcases h1 with h1old | hedge
                · exact ft.disj t₁ t₂ hne x y h1old h2
                · rw [SimpleGraph.edge_adj] at hedge
                  have hxy_i : (ft.F i).Adj x y := by
                    rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact he_in_i
                    · exact he_in_i.symm
                  exact ft.disj i t₂ (fun h => h2i h.symm) x y hxy_i h2
            · rw [hFother t₁ h1i h1j] at h1
              by_cases h2i : t₂ = i
              · subst h2i; rw [hFi, SimpleGraph.deleteEdges_adj] at h2
                exact ft.disj t₁ t₂ hne x y h1 h2.1
              · by_cases h2j : t₂ = j
                · subst h2j; rw [hFj] at h2
                  rcases h2 with h2old | hedge
                  · exact ft.disj t₁ t₂ hne x y h1 h2old
                  · rw [SimpleGraph.edge_adj] at hedge
                    have hxy_i : (ft.F i).Adj x y := by
                      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact he_in_i
                      · exact he_in_i.symm
                    exact ft.disj i t₁ (fun h => h1i h.symm) x y hxy_i h1
                · rw [hFother t₂ h2i h2j] at h2
                  exact ft.disj t₁ t₂ hne x y h1 h2
      }
      have htot' : ft'.totalEdges = M := by
        unfold ForestTuple.totalEdges at htot ⊢
        have hi_card : (ft'.F i).edgeSet.ncard + 1 = (ft.F i).edgeSet.ncard := by
          change (F' i).edgeSet.ncard + 1 = _; rw [hFi]
          exact ForestTuple.edgeSet_ncard_delete_edge he_in_i
        have hnotadj : ¬ (ft.F j).Adj u_last v_last := fun h => hnot_reach h.reachable
        have hj_card : (ft'.F j).edgeSet.ncard = (ft.F j).edgeSet.ncard + 1 := by
          change (F' j).edgeSet.ncard = _; rw [hFj]
          exact ForestTuple.edgeSet_ncard_add_edge huv_ne hnotadj
        have hsum' := (Finset.add_sum_erase Finset.univ
          (fun t : Fin m => (ft'.F t).edgeSet.ncard) (Finset.mem_univ i)).symm
        have hsum0 := (Finset.add_sum_erase Finset.univ
          (fun t : Fin m => (ft.F t).edgeSet.ncard) (Finset.mem_univ i)).symm
        have hj_mem : j ∈ (Finset.univ : Finset (Fin m)).erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        have hsum'2 := (Finset.add_sum_erase _
          (fun t : Fin m => (ft'.F t).edgeSet.ncard) hj_mem).symm
        have hsum02 := (Finset.add_sum_erase _
          (fun t : Fin m => (ft.F t).edgeSet.ncard) hj_mem).symm
        have hrest : ∑ x ∈ (Finset.univ.erase i).erase j, (ft'.F x).edgeSet.ncard =
            ∑ x ∈ (Finset.univ.erase i).erase j, (ft.F x).edgeSet.ncard := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
          have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
          change (F' x).edgeSet.ncard = _
          rw [hFother x hxi hxj]
        omega
      have he₀_unused' : ∀ t, e₀ ∉ (ft'.F t).edgeSet := by
        intro t ht
        change e₀ ∈ (F' t).edgeSet at ht
        by_cases hti : t = i
        · subst hti; rw [hFi, SimpleGraph.edgeSet_deleteEdges] at ht
          exact he₀_unused t ht.1
        · by_cases htj : t = j
          · subst htj; rw [hFj, SimpleGraph.edgeSet_sup] at ht
            rcases ht with htold | htedge
            · exact he₀_unused t htold
            · rw [SimpleGraph.edgeSet_edge] at htedge
              exact he_ne_e0 htedge.1.symm
          · rw [hFother t hti htj] at ht
            exact he₀_unused t ht
      let c' : Fin (r' + 1) → Sym2 V := fun t => c t.castSucc
      have hhas_shorter : HasAugChain G m M r' := by
        refine ⟨ft', e₀, c', i, htot', he₀G, he₀_unused', hc0, ?_, a_prev, b_prev, ?_, ?_⟩
        · intro t
          obtain ⟨k, hk_step⟩ := hstep t.castSucc
          refine ⟨k, ?_⟩
          intro x y hxy
          have hxy' : c t.castSucc.castSucc = s(x, y) := hxy
          have hbr_k : BridgeIn (ft.F k) (c t.castSucc.succ) x y := hk_step x y hxy'
          have hc_eq : c' t.succ = c t.castSucc.succ := by
            dsimp only [c']; rfl
          rw [hc_eq]
          have hne_last : c t.castSucc.succ ≠ s(u_last, v_last) := by
            intro heq
            have hlt : t.val + 1 < r' + 1 := by omega
            refine ih (t.val + 1) hlt ⟨ft, e₀,
              fun s : Fin (t.val + 2) => c ⟨s.val, by omega⟩, j,
              htot, he₀G, he₀_unused, hc0, ?_, u_last, v_last, ?_, hnot_reach⟩
            · intro s
              exact hstep ⟨s.val, by omega⟩
            · exact heq
          by_cases hki : k = i
          · subst hki
            change BridgeIn (F' k) _ x y
            rw [hFi]
            have hreach_del : ((ft.F k).deleteEdges {s(u_last, v_last)}).Reachable x y := by
              by_contra hnot_del
              have hbr_short : EdgeBridgeIn (ft.F k) (c t.castSucc.castSucc) s(u_last, v_last) := by
                rw [hxy']
                exact edgeBridgeIn_mk_iff.mpr ⟨he_in_i, hbr_k.2.1, hnot_del⟩
              have hlt : t.val + 1 < r' + 1 := by omega
              let c_short : Fin (t.val + 2) → Sym2 V := fun s =>
                if h : s.val ≤ t.val then c ⟨s.val, by omega⟩ else s(u_last, v_last)
              refine ih (t.val + 1) hlt ⟨ft, e₀, c_short, j,
                htot, he₀G, he₀_unused, ?_, ?_, u_last, v_last, ?_, hnot_reach⟩
              · simp [c_short, hc0]
              · intro s
                by_cases hs : s.val < t.val
                · have h1 : c_short s.castSucc = c ⟨s.val, by omega⟩ := by
                    simp [c_short, Nat.le_of_lt hs]
                  have h2 : c_short s.succ = c ⟨s.val + 1, by omega⟩ := by
                    simp [c_short, Nat.succ_le_of_lt hs]
                  rw [h1, h2]
                  exact hstep ⟨s.val, by omega⟩
                · have hseq : s.val = t.val := by omega
                  have h1 : c_short s.castSucc = c t.castSucc.castSucc := by
                    simp only [c_short, Fin.val_castSucc, hseq, le_refl, ↓reduceDIte]
                    congr 1
                  have h2 : c_short s.succ = s(u_last, v_last) := by
                    simp [c_short, show ¬ (s.val + 1 ≤ t.val) by omega]
                  rw [h1, h2]
                  exact ⟨k, hbr_short⟩
              · simp [c_short]
            exact bridgeIn_deleteEdges hbr_k hne_last hreach_del
          · by_cases hkj : k = j
            · subst hkj
              change BridgeIn (F' k) _ x y
              rw [hFj]
              exact bridgeIn_sup_edge hbr_k hnot_reach
            · change BridgeIn (F' k) _ x y
              rw [hFother k hki hkj]
              exact hbr_k
        · exact hcprev
        · change ¬ (F' i).Reachable a_prev b_prev
          rw [hFi]
          exact hbr_last.2.2
      exact ih r' (Nat.lt_succ_self r') hhas_shorter

/-- **Proof of Theorem 1 (`exists_edge_disjoint_spanning_trees_of_edges`).** -/
public theorem exists_edge_disjoint_spanning_trees_of_edges_proof
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) (_hm : 1 ≤ m) (hn : 2 ≤ Fintype.card V)
    (he : m * (Fintype.card V - 1) ≤ G.edgeSet.ncard) :
    HasEdgeDisjointSpanningTrees G m := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let B := m * (Fintype.card V - 1)
  let P : ℕ → Prop := fun k => ∃ ft : ForestTuple G m, ft.totalEdges = k
  let M := Nat.findGreatest P B
  have hP0 : P 0 := ⟨emptyForestTuple G m, by simp [ForestTuple.totalEdges, emptyForestTuple]⟩
  have hPM : P M := Nat.findGreatest_spec (m := 0) (Nat.zero_le B) hP0
  have hMleB : M ≤ B := Nat.findGreatest_le B
  have hMmax : ∀ ft : ForestTuple G m, ft.totalEdges ≤ M := fun ft =>
    Nat.le_findGreatest (ft.totalEdges_le) ⟨ft, rfl⟩
  obtain ⟨ft₀, hft₀⟩ := hPM
  by_cases hfull : M = B
  · have htree : ∀ i : Fin m, (ft₀.F i).IsTree := by
      intro i
      refine isTree_of_isAcyclic_of_ncard_eq (ft₀.acyclic i) ?_
      have hle_all : ∀ t : Fin m, (ft₀.F t).edgeSet.ncard ≤ Fintype.card V - 1 :=
        fun t => isAcyclic_edgeSet_ncard_le (ft₀.acyclic t)
      by_contra hne
      have hlt : (ft₀.F i).edgeSet.ncard < Fintype.card V - 1 := lt_of_le_of_ne (hle_all i) hne
      have hsum_lt : ∑ t : Fin m, (ft₀.F t).edgeSet.ncard <
          ∑ _t : Fin m, (Fintype.card V - 1) :=
        Finset.sum_lt_sum (fun t _ => hle_all t) ⟨i, Finset.mem_univ i, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      change ft₀.totalEdges < B at hsum_lt
      omega
    refine ⟨Finset.univ, by simpa using hn,
      fun i => (ft₀.F i).induce ((Finset.univ : Finset V) : Set V), ?_, ?_, ?_⟩
    · intro i
      exact (SimpleGraph.Iso.isTree_iff
        (G := (ft₀.F i).induce ((Finset.univ : Finset V) : Set V)) (G' := ft₀.F i)
        { toEquiv := {
            toFun := Subtype.val
            invFun := fun v => ⟨v, Finset.mem_univ v⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
          }
          map_rel_iff' := Iff.rfl }).mpr (htree i)
    · intro i x y hxy
      exact ft₀.le_G i hxy
    · intro i j hij x y h1 h2
      exact ft₀.disj i j hij x.val y.val h1 h2
  · have hMlt : M < G.edgeSet.ncard := by omega
    let used : Finset (Sym2 V) := Finset.univ.biUnion (fun i : Fin m => edgesOf (ft₀.F i))
    have hused_card : used.card ≤ M := by
      calc used.card ≤ ∑ i : Fin m, (edgesOf (ft₀.F i)).card := Finset.card_biUnion_le
        _ = ∑ i : Fin m, (ft₀.F i).edgeSet.ncard := by
            refine Finset.sum_congr rfl (fun i _ => (edgeSet_ncard_eq_edgesOf_card _).symm)
        _ = M := hft₀
    have hnot_sub : ¬ edgesOf G ⊆ used := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [← edgeSet_ncard_eq_edgesOf_card] at hle
      omega
    obtain ⟨e₀, he₀_in, he₀_not_used⟩ := Finset.not_subset.mp hnot_sub
    have he₀G : e₀ ∈ G.edgeSet := (mem_edgesOf_iff G e₀).mp he₀_in
    have he₀_unused : ∀ i : Fin m, e₀ ∉ (ft₀.F i).edgeSet := by
      intro i hi
      apply he₀_not_used
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (mem_edgesOf_iff _ e₀).mpr hi⟩
    let step : Sym2 V → Sym2 V → Prop := fun x y => ∃ i : Fin m, EdgeBridgeIn (ft₀.F i) x y
    let ReachEdge : Sym2 V → Prop := Relation.ReflTransGen step e₀
    have hreach_all : ∀ e : Sym2 V, ReachEdge e → ∀ u v : V, e = s(u, v) →
        ∀ j : Fin m, (ft₀.F j).Reachable u v := by
      intro e hre u v heuv j
      by_contra hnot
      have hchain : ∀ x : Sym2 V, Relation.ReflTransGen step e₀ x →
          ∃ (r : ℕ) (c : Fin (r + 1) → Sym2 V),
            c 0 = e₀ ∧ c (Fin.last r) = x ∧
            (∀ t : Fin r, step (c t.castSucc) (c t.succ)) := by
        intro x hrx
        induction hrx with
        | refl =>
          exact ⟨0, fun _ => e₀, rfl, rfl, fun t => Fin.elim0 t⟩
        | @tail y z _ hyz ih =>
          obtain ⟨r, c, hc0, hclast, hsteps⟩ := ih
          let cnew : Fin (r + 2) → Sym2 V := fun s =>
            if h : s.val < r + 1 then c ⟨s.val, h⟩ else z
          refine ⟨r + 1, cnew, ?_, ?_, ?_⟩
          · simp [cnew, hc0]
          · simp [cnew]
          · intro t
            by_cases hlt : t.val < r
            · have h1 : cnew t.castSucc = c ⟨t.val, by omega⟩ := by
                simp only [cnew, Fin.val_castSucc, show t.val < r + 1 by omega, ↓reduceDIte]
              have h2 : cnew t.succ = c ⟨t.val + 1, by omega⟩ := by
                simp only [cnew, Fin.val_succ, show t.val + 1 < r + 1 by omega, ↓reduceDIte]
              rw [h1, h2]
              exact hsteps ⟨t.val, hlt⟩
            · have heq : t.val = r := by omega
              have h1 : cnew t.castSucc = c (Fin.last r) := by
                simp only [cnew, Fin.val_castSucc, show t.val < r + 1 by omega, ↓reduceDIte]
                congr 1; ext; simp [heq]
              have h2 : cnew t.succ = z := by
                simp only [cnew, Fin.val_succ, show ¬ (t.val + 1 < r + 1) by omega, ↓reduceDIte]
              rw [h1, h2, hclast]
              exact hyz
      obtain ⟨r, c, hc0, hclast, hsteps⟩ := hchain e hre
      exact not_hasAugChain hMmax r ⟨ft₀, e₀, c, j, hft₀, he₀G, he₀_unused, hc0, hsteps,
        u, v, hclast.trans heuv, hnot⟩
    let H_all : SimpleGraph V := SimpleGraph.fromEdgeSet {e : Sym2 V | ReachEdge e}
    let H_i : Fin m → SimpleGraph V := fun i =>
      SimpleGraph.fromEdgeSet ((ft₀.F i).edgeSet ∩ {e : Sym2 V | ReachEdge e})
    have hHi_le_F : ∀ i, H_i i ≤ ft₀.F i := by
      intro i x y hxy
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      exact hxy.1.1
    have hHi_le_Hall : ∀ i, H_i i ≤ H_all := by
      intro i x y hxy
      rw [SimpleGraph.fromEdgeSet_adj] at hxy ⊢
      exact ⟨hxy.1.2, hxy.2⟩
    have hHall_adj_to_Hi : ∀ i (u v : V), H_all.Adj u v → (H_i i).Reachable u v := by
      intro i u v huv
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      have hre : ReachEdge s(u, v) := huv.1
      have hreachF : (ft₀.F i).Reachable u v := hreach_all s(u, v) hre u v rfl i
      refine fromEdgeSet_reachable_of_bridge_closed (ft₀.acyclic i) hreachF ?_
      intro e' he' hnotdel
      refine ⟨he', Relation.ReflTransGen.tail hre ⟨i, ?_⟩⟩
      exact edgeBridgeIn_mk_iff.mpr ⟨he', hreachF, hnotdel⟩
    obtain ⟨u₀, v₀, he₀_eq⟩ : ∃ u₀ v₀, e₀ = s(u₀, v₀) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) e₀
    have hu₀v₀_ne : u₀ ≠ v₀ := G.ne_of_adj (by simpa [he₀_eq] using he₀G)
    have hu₀v₀_Hall : H_all.Adj u₀ v₀ := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨by rw [← he₀_eq]; exact Relation.ReflTransGen.refl, hu₀v₀_ne⟩
    let C : Finset V := Finset.univ.filter (fun w => H_all.Reachable u₀ w)
    have hu₀C : u₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩
    have hv₀C : v₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀v₀_Hall.reachable⟩
    have hC2 : 2 ≤ C.card := by
      have hpair : ({u₀, v₀} : Finset V) ⊆ C := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hu₀C
        · rw [Finset.mem_singleton.mp hw]; exact hv₀C
      have := Finset.card_le_card hpair
      rwa [Finset.card_pair hu₀v₀_ne] at this
    refine ⟨C, hC2, fun i => (H_i i).induce (C : Set V), ?_, ?_, ?_⟩
    · intro i
      refine ⟨?_, ((ft₀.acyclic i).anti (hHi_le_F i)).induce (C : Set V)⟩
      refine SimpleGraph.Connected.mk (nonempty := ⟨⟨u₀, hu₀C⟩⟩) ?_
      intro ⟨x, hx⟩ ⟨y, hy⟩
      have hxR : H_all.Reachable u₀ x := (Finset.mem_filter.mp hx).2
      have hyR : H_all.Reachable u₀ y := (Finset.mem_filter.mp hy).2
      have hxy : H_all.Reachable x y := hxR.symm.trans hyR
      obtain ⟨w⟩ := hxy
      have hlift_Hi : ∀ (a b : V) (ha : a ∈ C) (w' : (H_i i).Walk a b),
          ∃ hb : b ∈ C, ((H_i i).induce (C : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b ha w'
        induction w' with
        | nil => exact ⟨ha, .rfl⟩
        | @cons p q r hpq w'' ih =>
          have hpR : H_all.Reachable u₀ p := (Finset.mem_filter.mp ha).2
          have hqC : q ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hpR.trans ((hHi_le_Hall i hpq).reachable)⟩
          obtain ⟨hrC, hqr⟩ := ih hqC
          have hpq_ind : ((H_i i).induce (C : Set V)).Adj ⟨p, ha⟩ ⟨q, hqC⟩ := hpq
          exact ⟨hrC, hpq_ind.reachable.trans hqr⟩
      have hlift_all : ∀ (a b : V) (ha : a ∈ C) (hb : b ∈ C) (w' : H_all.Walk a b),
          ((H_i i).induce (C : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b ha hb w'
        induction w' with
        | nil => exact .rfl
        | @cons p q r hpq w'' ih =>
          have hpR : H_all.Reachable u₀ p := (Finset.mem_filter.mp ha).2
          obtain ⟨w_pq⟩ := hHall_adj_to_Hi i p q hpq
          obtain ⟨hqC', hpq_reach⟩ := hlift_Hi p q ha w_pq
          exact hpq_reach.trans (ih hqC' hb)
      exact hlift_all x y hx hy w
    · intro i x y hxy
      exact ft₀.le_G i (hHi_le_F i hxy)
    · intro i j hij x y h1 h2
      exact ft₀.disj i j hij x.val y.val (hHi_le_F i h1) (hHi_le_F j h2)

end AugmentingChain

section MainTheorems

variable {V : Type*} [Fintype V]

/-- Edge count of the induced subgraph `G.induce S` equals `inducedEdgeCount G S`. -/
lemma inducedEdgeCount_eq_induce_ncard (G : SimpleGraph V) (S : Finset V) :
    inducedEdgeCount G S = (G.induce (S : Set V)).edgeSet.ncard := by
  classical
  rw [inducedEdgeCount_eq_filter_card, edgeSet_ncard_eq_edgesOf_card]
  symm
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    simp only [mem_edgesOf_iff] at he
    simp only [Finset.mem_filter, mem_edgesOf_iff]
    induction e using Sym2.ind with
    | _ x y =>
      refine ⟨he, ?_⟩
      intro w hw
      simp only [Sym2.map_mk, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact x.property
      · exact y.property
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    simp only [Finset.mem_filter, mem_edgesOf_iff] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ S := he.2 u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := he.2 v (Sym2.mem_mk_right u v)
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
      simp only [mem_edgesOf_iff]
      exact he.1

/-- **Proof of Theorem 2 (`tauBar_le_iff_sparse`).** -/
public theorem tauBar_le_iff_sparse_proof
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) :
    ¬ HasEdgeDisjointSpanningTrees G (k + 1) ↔ IsSparse G (k + 1) (k + 2) := by
  classical
  constructor
  · intro hno S hS2
    by_contra hgt
    push Not at hgt
    have he : (k + 1) * (Fintype.card S - 1) ≤ (G.induce (S : Set V)).edgeSet.ncard := by
      rw [← inducedEdgeCount_eq_induce_ncard, Fintype.card_coe]
      have hmul : (k + 1) * (S.card - 1) + (k + 1) = (k + 1) * S.card := by
        have : S.card - 1 + 1 = S.card := by omega
        calc (k + 1) * (S.card - 1) + (k + 1) = (k + 1) * (S.card - 1 + 1) := by ring
          _ = (k + 1) * S.card := by rw [this]
      omega
    have htrees := exists_edge_disjoint_spanning_trees_of_edges_proof
      (G.induce (S : Set V)) (k + 1) (by omega) (by simpa using hS2) he
    rcases htrees with ⟨S', hS'2, T', hT'tree, hT'sub, hT'disj⟩
    let f : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let S_V : Finset V := S'.map f
    have hSV_card : 2 ≤ S_V.card := by simpa [S_V] using hS'2
    have hmemS : ∀ x : S_V, x.val ∈ S := fun x => by
      obtain ⟨y, _, hy⟩ := Finset.mem_map.mp x.property
      exact hy ▸ y.property
    have hmemS' : ∀ x : S_V, (⟨x.val, hmemS x⟩ : S) ∈ S' := fun x => by
      obtain ⟨y, hyS', hy⟩ := Finset.mem_map.mp x.property
      have heq : (⟨x.val, hmemS x⟩ : S) = y := Subtype.ext hy.symm
      exact heq ▸ hyS'
    let eS : S_V ≃ S' := {
      toFun := fun x => ⟨⟨x.val, hmemS x⟩, hmemS' x⟩
      invFun := fun y => ⟨y.val.val, Finset.mem_map.mpr ⟨y.val, y.property, rfl⟩⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => Subtype.ext (Subtype.ext rfl)
    }
    apply hno
    refine ⟨S_V, hSV_card, fun i => (T' i).comap eS, ?_, ?_, ?_⟩
    · intro i
      exact (SimpleGraph.Iso.isTree_iff (G := (T' i).comap eS) (G' := T' i)
        { toEquiv := eS, map_rel_iff' := Iff.rfl }).mpr (hT'tree i)
    · intro i x y hxy
      exact hT'sub i (eS x) (eS y) hxy
    · intro i j hij x y h1 h2
      exact hT'disj i j hij (eS x) (eS y) h1 h2
  · intro hsp ⟨S, hS2, T, hTtree, hTsub, hTdisj⟩
    let E_i : Fin (k + 1) → Finset (Sym2 S) := fun i => edgesOf (T i)
    have hdisj_sets : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k + 1))) E_i := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e hei hej
      rw [mem_edgesOf_iff] at hei hej
      induction e using Sym2.ind with
      | _ x y => exact hTdisj i j hij x y hei hej
    have hsub_ind : Finset.univ.biUnion E_i ⊆ edgesOf (G.induce (S : Set V)) := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
      rw [mem_edgesOf_iff] at hei ⊢
      induction e using Sym2.ind with
      | _ x y => exact hTsub i x y hei
    have hcard_union : (Finset.univ.biUnion E_i).card = (k + 1) * (S.card - 1) := by
      rw [Finset.card_biUnion hdisj_sets]
      have heach : ∀ i : Fin (k + 1), (E_i i).card = S.card - 1 := by
        intro i
        rw [← edgeSet_ncard_eq_edgesOf_card, isTree_edgeSet_ncard (hTtree i), Fintype.card_coe]
      simp [heach]
    have hle_ind : (k + 1) * (S.card - 1) ≤ inducedEdgeCount G S := by
      rw [inducedEdgeCount_eq_induce_ncard, edgeSet_ncard_eq_edgesOf_card, ← hcard_union]
      exact Finset.card_le_card hsub_ind
    have hspS := hsp S hS2
    have hmul : (k + 1) * (S.card - 1) + (k + 1) = (k + 1) * S.card := by
      have : S.card - 1 + 1 = S.card := by omega
      calc (k + 1) * (S.card - 1) + (k + 1) = (k + 1) * (S.card - 1 + 1) := by ring
        _ = (k + 1) * S.card := by rw [this]
    omega

/-- Equivalence of `τ_k`-maximality and maximal `(k + 1, k + 2)`-sparsity. -/
lemma isTauMaximal_iff_isMaximalSparse (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) :
    IsTauMaximal G k ↔ IsMaximalSparse G (k + 1) (k + 2) := by
  constructor
  · rintro ⟨hno, hadd⟩
    refine ⟨(tauBar_le_iff_sparse_proof G k hk).mp hno, ?_⟩
    intro u v huv hnadj hsp
    exact ((tauBar_le_iff_sparse_proof (G ⊔ SimpleGraph.edge u v) k hk).mpr hsp)
      (hadd u v huv hnadj)
  · rintro ⟨hsp, hadd⟩
    refine ⟨(tauBar_le_iff_sparse_proof G k hk).mpr hsp, ?_⟩
    intro u v huv hnadj
    by_contra hno
    exact hadd u v huv hnadj ((tauBar_le_iff_sparse_proof _ k hk).mp hno)

/-- **Proof of Theorem 4 (`tau_maximal_edge_count` — Wang–Tian Conjecture 1).** -/
public theorem tau_maximal_edge_count_proof
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ Fintype.card V)
    (hmax : IsTauMaximal G k) :
    G.edgeSet.ncard = (k + 1) * (Fintype.card V - 1) - 1 :=
  maximal_sparse_tau_edge_count G k hk hn ((isTauMaximal_iff_isMaximalSparse G k hk).mp hmax)

/-- **Proof of Theorem 5 (`tau_maximal_edge_count_all`).** -/
public theorem tau_maximal_edge_count_all_proof
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ Fintype.card V)
    (hmax : IsTauMaximal G k) :
    G.edgeSet.ncard = min ((Fintype.card V).choose 2) ((k + 1) * (Fintype.card V - 1) - 1) := by
  set n := Fintype.card V
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact (Nat.even_mul_pred_self n).two_dvd
  by_cases hge : 2 * k + 2 ≤ n
  · rw [tau_maximal_edge_count_proof G k hk hge hmax]
    symm
    refine min_eq_right ?_
    have hsub : (n - 1) + 1 = n := by omega
    have hpos : 1 ≤ (k + 1) * (n - 1) := Nat.mul_pos (by omega) (by omega)
    have h2 : 2 * ((k + 1) * (n - 1)) ≤ n * (n - 1) := by nlinarith
    omega
  · have hle : n ≤ 2 * k + 1 := by omega
    have htop_sp : IsSparse (⊤ : SimpleGraph V) (k + 1) (k + 2) :=
      top_isSparse_of_card_le k hk hle
    have htop_no : ¬ HasEdgeDisjointSpanningTrees (⊤ : SimpleGraph V) (k + 1) :=
      (tauBar_le_iff_sparse_proof ⊤ k hk).mpr htop_sp
    have hG_eq_top : G = ⊤ := by
      ext u v
      simp only [SimpleGraph.top_adj]
      constructor
      · exact G.ne_of_adj
      · intro huv
        by_contra hnadj
        rcases hmax.2 u v huv hnadj with ⟨S, hS2, T, hTtree, hTsub, hTdisj⟩
        apply htop_no
        refine ⟨S, hS2, T, hTtree, ?_, hTdisj⟩
        intro i x y hxy
        exact SimpleGraph.ne_of_adj _ (hTsub i x y hxy)
    rw [hG_eq_top, top_edgeSet_ncard]
    symm
    refine min_eq_left ?_
    have hsub : (n - 1) + 1 = n := by omega
    have hpos : 1 ≤ (k + 1) * (n - 1) := Nat.mul_pos (by omega) (by omega)
    have h2 : n * (n - 1) + 2 ≤ 2 * ((k + 1) * (n - 1)) := by nlinarith
    omega

end MainTheorems

end TauMaximal
