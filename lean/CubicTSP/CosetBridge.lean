module
public import CubicTSP.Multigraph
public import CubicTSP.CubicC0
public import CubicTSP.FourTerminalCoset
public import CubicTSP.PottsAndExactRationalLedger
public import CubicTSP.SubcubicAllT
public import CubicTSP.PathTransferAndCapIdentity
public import CubicTSP.MatchingComplementReduction
public import CubicTSP.UniformSharpness
public import CubicTSP.SmallBaseCasesAndK23
public import CubicTSP.EdgeDeletionAndSplice
public import CubicTSP.QuarticAtomC
public import CubicTSP.QuarticExpansionAndTheorem2

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Finset
open scoped BigOperators Classical

/-!
# Representation Bridge Between `CubicTSP.Multigraph` and `CubicTSP.Coset.Multigraph`

Provides canonical conversion maps (`toCoset` / `toCore`) and exact transport lemmas
identifying adjacency, reachability, connectivity, component counts `κ`, vertex degrees,
parity cosets `joinSet` / `cycleSpace`, cuts, simplicity, `k`-edge-connectivity, tours,
connected-parts partitions, and partition cost functionals `partCost` across both
multigraph APIs.

Using these transport lemmas, this module exposes native `CubicTSP.Multigraph` versions of:
1. Four-terminal parity-coset domination (`four_terminal_coset_domination`),
2. Potts all-integer-moment domination (`potts_all_integer_moment_domination`),
3. All-even-`T` subcubic coset domination (`subcubic_all_T_coset_domination`, Lemma 3.4),
4. Merged-root path transfer (`path_merged_root_transfer_core`, Lemma 5.1, used in Theorem 1.3),
5. Exact `8/9` multiplicity-2 tour padding (`exact_eight_ninths_padding_core`, Section 1.1),
6. Matching-complement reduction to `4/3` (`matching_complement_four_thirds_core`,
   Proposition 1.6),
7. Unconditional quartic-atom `11/8 - 5/(8n)` simultaneous tour cover (`quartic_Q0_of_atom`,
   `quartic_eleven_eighths_unconditional`, `quartic_eleven_eighths_cost_unconditional`,
   Theorem 1.2 & Theorem 4.1).
-/

namespace CubicTSP

namespace Multigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Canonical conversion from `CubicTSP.Multigraph` to `CubicTSP.Coset.Multigraph`. -/
def toCoset (G : Multigraph V E) : Coset.Multigraph V E where
  u := G.a
  v := G.b
  loopless := G.loopless

/-- Canonical conversion from `CubicTSP.Coset.Multigraph` back to `CubicTSP.Multigraph`. -/
def ofCoset (G : Coset.Multigraph V E) : Multigraph V E where
  a := G.u
  b := G.v
  loopless := G.loopless

@[simp]
theorem ofCoset_toCoset (G : Multigraph V E) : ofCoset G.toCoset = G := rfl

@[simp]
theorem toCoset_ofCoset (G : Coset.Multigraph V E) : (ofCoset G).toCoset = G := rfl

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem toCoset_adj_iff (G : Multigraph V E) (A : Finset E) (x y : V) :
    (G.toCoset.toSimpleGraph A).Adj x y ↔ G.adjIn A x y := Iff.rfl

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem toCoset_reachable_iff (G : Multigraph V E) (A : Finset E) (x y : V) :
    (G.toCoset.toSimpleGraph A).Reachable x y ↔ G.reach A x y := by
  constructor
  · intro ⟨w⟩
    induction w with
    | nil => exact G.reach_refl A _
    | cons hadj _ ih => exact Relation.ReflTransGen.head hadj ih
  · intro h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hab ih => exact ih.trans (SimpleGraph.Adj.reachable hab)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem toCoset_connected_iff (G : Multigraph V E) :
    G.toCoset.Connected ↔ G.Connected := by
  constructor <;> intro h x y
  · exact (G.toCoset_reachable_iff Finset.univ x y).mp (h x y)
  · exact (G.toCoset_reachable_iff Finset.univ x y).mpr (h x y)

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem toCoset_kappa_eq (G : Multigraph V E) (A : Finset E) :
    G.toCoset.kappa A = G.κ A := by
  unfold Coset.Multigraph.kappa Multigraph.κ
  apply Fintype.card_congr
  refine
    { toFun := Quot.lift (fun v => Quotient.mk (G.compSetoid A) v)
        (fun _ _ hr => Quotient.sound ((G.toCoset_reachable_iff A _ _).mp hr))
      invFun := Quotient.lift (fun v => (G.toCoset.toSimpleGraph A).connectedComponentMk v)
        (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr
          ((G.toCoset_reachable_iff A _ _).mpr hr))
      left_inv := fun c => by obtain ⟨v, rfl⟩ := c.exists_rep; rfl
      right_inv := fun c => by obtain ⟨v, rfl⟩ := Quotient.exists_rep c; rfl }

omit [Fintype V] in
theorem toCoset_deg_eq (G : Multigraph V E) (A : Finset E) (v : V) :
    G.toCoset.deg A v = (G.starAt v ∩ A).card := by
  unfold Coset.Multigraph.deg
  congr 1
  ext e
  rw [Finset.mem_filter, Finset.mem_inter, G.mem_starAt]
  simp only [toCoset]
  tauto

omit [Fintype V] in
theorem toCoset_deg_univ_eq (G : Multigraph V E) (v : V) :
    G.toCoset.deg Finset.univ v = G.deg v := by
  rw [G.toCoset_deg_eq Finset.univ v, Finset.inter_univ, Multigraph.deg]

theorem toCoset_coset_eq (G : Multigraph V E) (T : Finset V) :
    G.toCoset.coset T = G.joinSet T := by
  ext A
  simp only [Coset.Multigraph.coset, Multigraph.joinSet, Multigraph.TJoin,
    mem_filter, mem_univ, true_and]
  constructor
  · intro hbd v
    have hmem : v ∈ G.toCoset.boundary A ↔ v ∈ T := by rw [hbd]
    rw [Coset.Multigraph.mem_boundary, G.toCoset_deg_eq, Nat.odd_iff] at hmem
    by_cases hv : v ∈ T
    · simp [hv, hmem.mpr hv]
    · simp only [hv, ↓reduceIte]
      have hne : (G.starAt v ∩ A).card % 2 ≠ 1 := fun h => hv (hmem.mp h)
      omega
  · intro htj
    ext v
    rw [Coset.Multigraph.mem_boundary, G.toCoset_deg_eq, Nat.odd_iff]
    have hv := htj v
    by_cases hmem : v ∈ T <;> simp [hmem] at hv ⊢ <;> omega

theorem toCoset_coset_empty_eq (G : Multigraph V E) :
    G.toCoset.coset ∅ = G.cycleSpace := by
  rw [G.toCoset_coset_eq ∅, G.joinSet_empty]

omit [Fintype V] [DecidableEq E] in
theorem toCoset_edgesCut_eq (G : Multigraph V E) (S : Finset V) :
    G.toCoset.edgesCut S = G.cut S := by
  ext e
  unfold Coset.Multigraph.edgesCut Multigraph.cut
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, toCoset]
  tauto

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem toCoset_simple_iff (G : Multigraph V E) :
    Reduction.IsSimple G.toCoset ↔ G.Simple := by
  constructor
  · intro hs e₁ e₂ hpair
    apply hs e₁ e₂
    have ha : G.a e₁ ∈ ({G.a e₂, G.b e₂} : Finset V) := by
      rw [← hpair]; simp
    have hb : G.b e₁ ∈ ({G.a e₂, G.b e₂} : Finset V) := by
      rw [← hpair]; simp
    simp only [mem_insert, mem_singleton] at ha hb
    have hl1 := G.loopless e₁
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hl1
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (ha.trans hb.symm) hl1
  · intro hs e₁ e₂ hpair
    apply hs e₁ e₂
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [toCoset] at h1 h2; rw [h1, h2]
    · simp only [toCoset] at h1 h2; rw [h1, h2, Finset.pair_comm]

omit [DecidableEq E] in
theorem toCoset_kEdgeConnected_iff (G : Multigraph V E) (k : ℕ) :
    Reduction.IsKEdgeConnected G.toCoset k ↔ G.KEdgeConnected k := by
  constructor
  · intro hk S hS
    rw [← G.toCoset_edgesCut_eq S]
    exact hk S hS.1 hS.2
  · intro hk S hne hnu
    rw [G.toCoset_edgesCut_eq S]
    exact hk S ⟨hne, hnu⟩

omit [Fintype V] [DecidableEq E] in
theorem toCoset_multDeg_eq (G : Multigraph V E) (W : E → ℕ) (v : V) :
    Reduction.multDeg G.toCoset W v = ∑ e ∈ G.starAt v, W e := by
  unfold Reduction.multDeg
  congr 1
  ext e
  rw [Finset.mem_filter, G.mem_starAt]
  simp only [Finset.mem_univ, true_and, toCoset]

theorem toCoset_isTour_iff (G : Multigraph V E) (W : E → ℕ) :
    Reduction.IsTour G.toCoset W ↔ G.Tour W := by
  constructor
  · rintro ⟨heven, hconn⟩ S hS
    have hconn' : G.ConnectedSubgraph (Reduction.supportEdges W) := by
      intro x y
      exact (G.toCoset_reachable_iff (Reduction.supportEdges W) x y).mp (hconn x y)
    have hcutne := (G.connectedSubgraph_iff_cut_nonempty (Reduction.supportEdges W)).mp hconn' S hS
    constructor
    · obtain ⟨e, he⟩ := hcutne
      obtain ⟨hcut, hsupp⟩ := mem_inter.mp he
      have hpos : 0 < W e := (mem_filter.mp hsupp).2
      exact lt_of_lt_of_le hpos
        (Finset.single_le_sum (f := W) (fun _ _ => Nat.zero_le _) hcut)
    · have hh := G.handshake_nat S W
      have hsum_even : ∀ U : Finset V, Even (∑ v ∈ U, ∑ e ∈ G.starAt v, W e) := by
        intro U
        induction U using Finset.induction_on with
        | empty => simp
        | @insert v U hv ih =>
          rw [sum_insert hv]
          have hv_even : Even (∑ e ∈ G.starAt v, W e) := by
            rw [← G.toCoset_multDeg_eq W v]; exact heven v
          exact hv_even.add ih
      have hSev := hsum_even S
      rw [hh] at hSev
      exact (Nat.even_add.mp hSev).mp (even_two_mul _)
  · intro htour
    constructor
    · intro v
      rw [G.toCoset_multDeg_eq W v]
      by_cases hcard : Fintype.card V ≤ 1
      · have hemp : G.starAt v = ∅ := by
          ext e
          simp only [G.mem_starAt, notMem_empty, iff_false]
          have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
          exact absurd (Subsingleton.elim (G.a e) (G.b e)) (G.loopless e)
        rw [hemp, sum_empty]
        exact ⟨0, rfl⟩
      · have hprop : Proper ({v} : Finset V) := by
          refine ⟨singleton_nonempty v, fun hall => ?_⟩
          have hc := congrArg Finset.card hall
          rw [card_singleton, card_univ] at hc
          omega
        exact (htour {v} hprop).2
    · intro x y
      rw [G.toCoset_reachable_iff]
      have hconn : G.ConnectedSubgraph (Reduction.supportEdges W) := by
        rw [G.connectedSubgraph_iff_cut_nonempty]
        intro S hS
        have hpos := (htour S hS).1
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hzero : ∑ e ∈ G.cut S, W e = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          by_contra hne0
          have hmem : e ∈ G.cut S ∩ Reduction.supportEdges W :=
            mem_inter.mpr ⟨he, mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hne0⟩⟩
          rw [hemp] at hmem
          exact notMem_empty e hmem
        omega
      exact hconn x y

section QuotientBridge

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem toCoset_connectedParts (G : Multigraph V E) {π : V → Q} (hπ : G.ConnectedParts π) :
    G.toCoset.ConnectedParts π := by
  intro x y hxy
  rw [G.toCoset_reachable_iff]
  have hsub : G.inside (G.fiber π (π x)) ⊆ G.toCoset.internalEdges π := by
    intro e he
    simp only [inside, fiber, mem_filter, mem_univ, true_and] at he
    unfold Coset.Multigraph.internalEdges
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, he.1.trans he.2.symm⟩
  have hx : x ∈ G.fiber π (π x) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hy : y ∈ G.fiber π (π x) := mem_filter.mpr ⟨mem_univ _, hxy.symm⟩
  exact G.reach_mono hsub (hπ.conn (π x) x hx y hy)

theorem toCoset_partCost_eq (G : Multigraph V E) (π : V → Q) (A : Finset E) :
    (G.toCoset.quotientGraph π).ell (G.toCoset.projEdges π A) = G.partCost π A := by
  change (G.proj π A).card + 2 * ((G.quotient π).toCoset.kappa (G.proj π A) - 1) =
    (G.proj π A).card + 2 * ((G.quotient π).κ (G.proj π A) - 1)
  rw [(G.quotient π).toCoset_kappa_eq]

end QuotientBridge

/-! ## Native `CubicTSP.Multigraph` Transported Theorems -/

/-- **Four-Terminal Parity-Coset Domination (Native `CubicTSP.Multigraph` Form)**:
For every connected finite loopless labelled multigraph `G` and every even subset `T`
with `|T| ≤ 4`:
`∑_{A ∈ J_T} κ(G, A) ≤ ∑_{A ∈ C(G)} κ(G, A)`. -/
theorem four_terminal_coset_domination (G : Multigraph V E) (hconn : G.Connected)
    (T : Finset V) (heven : Even T.card) (hle : T.card ≤ 4) :
    ∑ A ∈ G.joinSet T, G.κ A ≤ ∑ A ∈ G.cycleSpace, G.κ A := by
  have h := G.toCoset.coset_domination_le_four (G.toCoset_connected_iff.mpr hconn) heven hle
  simpa only [G.toCoset_coset_eq, G.joinSet_empty, G.toCoset_kappa_eq] using h.2

/-- **Potts All-Integer-Moment Domination (Native `CubicTSP.Multigraph` Form)**:
For every finite loopless labelled multigraph `G`, every `T ⊆ V`, and every `q : ℕ`:
`∑_{A ∈ J_T} q ^ κ(G, A) ≤ ∑_{A ∈ C(G)} q ^ κ(G, A)`. -/
theorem potts_all_integer_moment_domination (G : Multigraph V E) (T : Finset V) (q : ℕ) :
    ∑ A ∈ G.joinSet T, q ^ G.κ A ≤ ∑ A ∈ G.cycleSpace, q ^ G.κ A := by
  have h := G.toCoset.potts_all_integer_moment_domination T q
  simpa only [G.toCoset_coset_eq, G.joinSet_empty, G.toCoset_kappa_eq] using h

/-- **All-Even-`T` Subcubic Coset Domination (Lemma 3.4, Native `CubicTSP.Multigraph` Form)**:
For every connected subcubic multigraph `G` (`∀ v, G.deg v ≤ 3`) and EVERY even `T ⊆ V`:
`|J_T| = |C(G)|` and `∑_{A ∈ J_T} κ(G, A) ≤ ∑_{A ∈ C(G)} κ(G, A)`. -/
theorem subcubic_all_T_coset_domination (G : Multigraph V E) (hconn : G.Connected)
    (hsub : ∀ v : V, G.deg v ≤ 3) (T : Finset V) (heven : Even T.card) :
    (G.joinSet T).card = G.cycleSpace.card ∧
      ∑ A ∈ G.joinSet T, G.κ A ≤ ∑ A ∈ G.cycleSpace, G.κ A := by
  have hsub' : ∀ v : V, G.toCoset.deg Finset.univ v ≤ 3 := fun v => by
    rw [G.toCoset_deg_univ_eq]; exact hsub v
  have h := G.toCoset.subcubic_all_T_coset_domination_with_card
    (G.toCoset_connected_iff.mpr hconn) hsub' heven
  simpa only [G.toCoset_coset_eq, G.joinSet_empty, G.toCoset_kappa_eq] using h

/-- **Merged-Root Path Transfer (Lemma 5.1, used in Theorem 1.3; Native `CubicTSP.Multigraph` Form)**:
For every connected bridgeless multigraph `Q`, distinct terminals `s ≠ t`, and connected-parts
partition `π : V → I` separating `s` and `t` (`π s ≠ π t`), let `Q*` be the merged graph
identifying `s` and `t` and `π*` the induced merged partition. Then:
1. `E_{A ∈ J_{s,t}(Q)}[ℓ_π(A)] ≤ E_{U ∈ C(Q*)}[ℓ_{π*}(U)] + m_{P_s, P_t} / 2`,
2. For every `w ≥ 1/2` (in particular cubic `11/12` and quartic `11/16`), any `w`-budget bound
   on `Q*` transfers verbatim to `Q`. -/
theorem path_merged_root_transfer_core {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Multigraph V E) (hconn : Q.Connected)
    (hbridgeless : ∀ e : E, ∃ C ∈ Q.cycleSpace, e ∈ C)
    (s t : V) (hst : s ≠ t) (π : V → I) (hparts : Q.ConnectedParts π) (hπst : π s ≠ π t) :
    let Q' := Q.toCoset.mergeGraph s t hst
    let π' := Coset.Multigraph.mergedPartition (s := s) (t := t) π hπst
    let LA : ℚ := (∑ A ∈ Q.joinSet {s, t}, (Q.partCost π A : ℚ)) / ((Q.joinSet {s, t}).card : ℚ)
    let LU : ℚ := (∑ U ∈ (ofCoset Q').cycleSpace, ((ofCoset Q').partCost π' U : ℚ)) /
      ((ofCoset Q').cycleSpace.card : ℚ)
    LA ≤ LU + ((Q.toCoset.partBetweenEdges π s t).card : ℚ) / 2 ∧
    (∀ w : ℚ, 1 / 2 ≤ w →
      LU ≤ w * (Fintype.card ((ofCoset Q').Crossing π') : ℚ) →
      LA ≤ w * (Fintype.card (Q.Crossing π) : ℚ)) ∧
    (LU ≤ (11 / 12 : ℚ) * (Fintype.card ((ofCoset Q').Crossing π') : ℚ) →
      LA ≤ (11 / 12 : ℚ) * (Fintype.card (Q.Crossing π) : ℚ)) ∧
    (LU ≤ (11 / 16 : ℚ) * (Fintype.card ((ofCoset Q').Crossing π') : ℚ) →
      LA ≤ (11 / 16 : ℚ) * (Fintype.card (Q.Crossing π) : ℚ)) := by
  have hbr' : ∀ e : E, ∃ C ∈ Q.toCoset.coset ∅, e ∈ C := by
    rw [Q.toCoset_coset_empty_eq]; exact hbridgeless
  have hrat := Q.toCoset.path_merged_root_transfer_rat
    (Q.toCoset_connected_iff.mpr hconn) hbr' s t hst π hparts.surj
    (Q.toCoset_connectedParts hparts) hπst
  dsimp only at hrat ⊢
  set Q' := Q.toCoset.mergeGraph s t hst
  set π' := Coset.Multigraph.mergedPartition (s := s) (t := t) π hπst
  have hLA_eq :
      (∑ A ∈ Q.toCoset.coset {s, t}, ((Q.toCoset.quotientGraph π).ell (Q.toCoset.projEdges π A) : ℚ)) /
        ((Q.toCoset.coset {s, t}).card : ℚ) =
      (∑ A ∈ Q.joinSet {s, t}, (Q.partCost π A : ℚ)) / ((Q.joinSet {s, t}).card : ℚ) := by
    simp only [Q.toCoset_coset_eq, Q.toCoset_partCost_eq]
  have hLU_eq :
      (∑ U ∈ Q'.coset ∅, ((Q'.quotientGraph π').ell (Q'.projEdges π' U) : ℚ)) /
        ((Q'.coset ∅).card : ℚ) =
      (∑ U ∈ (ofCoset Q').cycleSpace, ((ofCoset Q').partCost π' U : ℚ)) /
        ((ofCoset Q').cycleSpace.card : ℚ) := by
    have hcos : Q'.coset ∅ = (ofCoset Q').cycleSpace := (ofCoset Q').toCoset_coset_empty_eq
    have hpc : ∀ U, (Q'.quotientGraph π').ell (Q'.projEdges π' U) = (ofCoset Q').partCost π' U :=
      fun U => (ofCoset Q').toCoset_partCost_eq π' U
    simp only [hcos, hpc]
  rw [hLA_eq, hLU_eq] at hrat
  exact ⟨hrat.1, hrat.2, hrat.2 (11 / 12) (by norm_num), hrat.2 (11 / 16) (by norm_num)⟩

/-- **Exact `8/9` Multiplicity-2 Padding Lemma (Section 1.1, Native `CubicTSP.Multigraph` Form)**:
Any finite-support distribution on bounded tours `W_e ∈ {0, 1, 2}` with `E[W_e] ≤ 8/9` can be
padded to exact expectation `E[W'_e] = 8/9` on every edge while preserving `G.TourBounded`. -/
theorem exact_eight_ninths_padding_core (G : Multigraph V E)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (W : Ω → E → ℕ) (hTour : ∀ ω, G.TourBounded (W ω))
    (hmean : ∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℚ) ≤ 8 / 9) :
    ∃ (p' : Ω × (E → Bool) → ℚ) (W' : Ω × (E → Bool) → E → ℕ),
      (∀ ω', 0 ≤ p' ω') ∧
      (∑ ω' : Ω × (E → Bool), p' ω' = 1) ∧
      (∀ ω', G.TourBounded (W' ω')) ∧
      (∀ e : E, ∑ ω' : Ω × (E → Bool), p' ω' * (W' ω' e : ℚ) = 8 / 9) := by
  obtain ⟨p', W', hp'0, hp'1, hT', hle', hexact⟩ :=
    Reduction.exact_eight_ninths_padding_mult_le_two G.toCoset p hp_nonneg hp_sum W
      (fun ω => (G.toCoset_isTour_iff (W ω)).mpr (hTour ω).1)
      (fun ω e => (hTour ω).2 e) hmean
  exact ⟨p', W', hp'0, hp'1,
    fun ω' => ⟨(G.toCoset_isTour_iff (W' ω')).mp (hT' ω'), hle' ω'⟩, hexact⟩

/-- **Matching-Complement Reduction to `4/3` (Proposition 1.6, Native `CubicTSP.Multigraph` Form)**:
Combines the even-order 4-regular matching-complement `4/3` reduction on `CubicTSP.Multigraph`
with the odd-order root-slack budget inequality `(8/9)(3 S + μ) - (125/128) μ ≤ (4/3)(2 S)`. -/
theorem matching_complement_four_thirds_core
    (H : Multigraph V E) (hQ : H.Quartic)
    (π : V → ℚ) (hπ : ∀ v : V, 0 ≤ π v)
    (c : E → ℚ) (hc : ∀ e : E, c e = π (H.a e) + π (H.b e))
    (M : Finset E) (hM : ∀ v : V, (H.starAt v ∩ M).card = 1)
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (W : Ω → {e : E // e ∉ M} → ℕ)
    (hTour : ∀ ω, (ofCoset (Reduction.deleteEdges H.toCoset M)).Tour (W ω))
    (hcover : ∀ e : {e : E // e ∉ M}, ∑ ω : Ω, p ω * (W ω e : ℚ) ≤ 8 / 9) :
    (∀ ω, H.Tour (Reduction.liftMult M (W ω))) ∧
    (∑ ω : Ω, p ω * (∑ e : E, c e * (Reduction.liftMult M (W ω) e : ℚ)) ≤
      (4 / 3 : ℚ) * (2 * ∑ v : V, π v)) ∧
    (∑ ω : Ω, p ω * (∑ e : E, c e * (Reduction.liftMult M (W ω) e : ℚ)) ≤
      (4 / 3 : ℚ) * (∑ e : E, ((1 / 2 : ℚ) * c e))) ∧
    (∃ W₀ : E → ℕ, H.Tour W₀ ∧
      ∑ e : E, c e * (W₀ e : ℚ) ≤ (4 / 3 : ℚ) * (2 * ∑ v : V, π v)) ∧
    (∀ S μ : ℚ, 0 ≤ μ →
      (8 / 9 : ℚ) * (3 * S + μ) - (125 / 128 : ℚ) * μ =
        (4 / 3 : ℚ) * (2 * S) - (101 / 1152 : ℚ) * μ ∧
      (8 / 9 : ℚ) * (3 * S + μ) - (125 / 128 : ℚ) * μ ≤ (4 / 3 : ℚ) * (2 * S)) := by
  have hreg : Reduction.IsRegular H.toCoset 4 := fun v => by
    rw [H.toCoset_deg_univ_eq]; exact hQ v
  have hM' : Reduction.IsPerfectMatching H.toCoset M := fun v => by
    rw [H.toCoset_deg_eq]; exact hM v
  have hTour' : ∀ ω, Reduction.IsTour (Reduction.deleteEdges H.toCoset M) (W ω) := fun ω =>
    ((ofCoset (Reduction.deleteEdges H.toCoset M)).toCoset_isTour_iff (W ω)).mpr (hTour ω)
  have hmain := Reduction.even_atom_good_matching_gives_four_thirds
    H.toCoset hreg π hπ c hc M hM' p hp_nonneg hp_sum W hTour' hcover
  refine ⟨fun ω => (H.toCoset_isTour_iff _).mp (hmain.1 ω), hmain.2.1, hmain.2.2.1, ?_,
    fun S μ hμ => Reduction.odd_atom_root_slack_gives_four_thirds S μ hμ⟩
  rcases hmain.2.2.2 with ⟨W₀, hW₀T, hW₀c⟩
  exact ⟨W₀, (H.toCoset_isTour_iff W₀).mp hW₀T, hW₀c⟩

/-! ## Unconditional Quartic-Atom `Q0` & Theorem 1.2 Simultaneous Tour Cover Bridge -/

theorem toCoset_isolatedCount_eq (G : Multigraph V E) (A : Finset E) :
    G.toCoset.isolatedCount A = G.isoCount A := by
  unfold Coset.Multigraph.isolatedCount Coset.Multigraph.isolatedVerts Multigraph.isoCount
    Multigraph.isoSet
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.toCoset_deg_eq,
    Finset.card_eq_zero]

theorem toCoset_cPlus_eq (G : Multigraph V E) (A : Finset E) :
    G.toCoset.cPlus A = G.cPlus A := by
  have h1 : G.toCoset.cPlus A = G.toCoset.kappa A - G.toCoset.isolatedCount A := rfl
  have h2 := G.κ_eq_cPlus_add_isoCount A
  rw [h1, G.toCoset_kappa_eq, G.toCoset_isolatedCount_eq, h2]
  omega

theorem toCoset_connectedPartition {Q : Type*} [Fintype Q] [DecidableEq Q]
    (G : Multigraph V E) {π : V → Q} (hπ : G.ConnectedParts π) :
    G.toCoset.ConnectedPartition π where
  surj := hπ.surj
  conn q u hu v hv := by
    have hEq : G.toCoset.edgesIn (G.toCoset.fiber π q) = G.inside (G.fiber π q) := by
      ext e
      simp only [Coset.Multigraph.edgesIn, Coset.Multigraph.fiber, Multigraph.inside,
        Multigraph.fiber, Finset.mem_filter, Finset.mem_univ, true_and, toCoset]
    rw [hEq, G.toCoset_reachable_iff]
    exact hπ.conn q u hu v hv

theorem toCoset_isQuarticAtom (G : Multigraph V E) (hQ : G.QuarticAtom)
    (hV : 5 ≤ Fintype.card V) : G.toCoset.IsQuarticAtom :=
  Coset.Multigraph.IsQuarticAtom.mk_of_proper_cut hV
    (fun v => by rw [G.toCoset_deg_univ_eq]; exact hQ.quartic v)
    (fun X hX2 hXc2 => by
      have hcompl : Finset.univ \ X = Xᶜ := by ext v; simp
      rw [hcompl] at hXc2
      rw [G.toCoset_edgesCut_eq X]
      exact hQ.sixCut X hX2 hXc2)

/-- **UNCONDITIONAL Quartic Quotient Component Bound `Q0` (Theorem 4.1)**:
Every finite quartic atom `G` of order `n ≥ 5` satisfies `G.QuarticQ0For`. -/
theorem quartic_Q0_of_atom (G : Multigraph V E) (hQ : G.QuarticAtom)
    (hV : 5 ≤ Fintype.card V) : G.QuarticQ0For := by
  intro Q _ _ π hπ hQ3
  let J := G.quotient π
  have hAtom : G.toCoset.IsQuarticAtom := G.toCoset_isQuarticAtom hQ hV
  have hπ' : G.toCoset.ConnectedPartition π := G.toCoset_connectedPartition hπ
  have hQbound := Coset.Multigraph.quartic_quotient_C_bound hAtom hπ' hQ3
  have hQboundR :
      ((∑ B ∈ (G.toCoset.quotient π).coset ∅, ((G.toCoset.quotient π).cPlus B : ℝ)) /
        (((G.toCoset.quotient π).coset ∅).card : ℝ)) ≤
      (((G.toCoset.quotient π).expandOrder : ℝ) + 11) / 16 := by
    have hcast : (((∑ B ∈ (G.toCoset.quotient π).coset ∅,
          ((G.toCoset.quotient π).cPlus B : ℚ)) /
        (((G.toCoset.quotient π).coset ∅).card : ℚ) : ℚ) : ℝ) ≤
        ((((G.toCoset.quotient π).expandOrder : ℚ) / 16 + 11 / 16 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hQbound
    push_cast at hcast
    linarith
  have havg_eq :
      (Law.uniform J.cycleSpace J.cycleSpace_nonempty).avg (fun B => (J.cPlus B : ℝ)) =
      (∑ B ∈ (G.toCoset.quotient π).coset ∅, ((G.toCoset.quotient π).cPlus B : ℝ)) /
        (((G.toCoset.quotient π).coset ∅).card : ℝ) := by
    rw [Law.uniform_avg]
    have hcos : J.cycleSpace = (G.toCoset.quotient π).coset ∅ :=
      (J.toCoset_coset_empty_eq).symm
    have hcp : ∀ B, J.cPlus B = (G.toCoset.quotient π).cPlus B := fun B =>
      (J.toCoset_cPlus_eq B).symm
    simp only [hcos, hcp, div_eq_mul_inv]
    congr 1
  have hExp_eq :
      ((G.toCoset.quotient π).expandOrder : ℝ) =
      ((Finset.univ.filter fun q : Q => J.deg q = 4).card : ℝ) +
        ∑ q ∈ Finset.univ.filter (fun q : Q => 6 ≤ J.deg q), (J.deg q : ℝ) / 2 := by
    have hJsfc : (G.toCoset.quotient π).HasSingletonFourCuts :=
      hAtom.quotient_hasSingletonFourCuts hπ' hQ3
    unfold Coset.Multigraph.expandOrder
    rw [Nat.cast_sum]
    have hpart :
        ((Finset.univ.filter fun q : Q => J.deg q = 4).card : ℝ) +
          ∑ q ∈ Finset.univ.filter (fun q : Q => 6 ≤ J.deg q), (J.deg q : ℝ) / 2 =
        (∑ q ∈ Finset.univ.filter (fun q : Q => J.deg q = 4), (1 : ℝ)) +
          ∑ q ∈ Finset.univ.filter (fun q : Q => 6 ≤ J.deg q), (J.deg q : ℝ) / 2 := by
      simp
    rw [hpart]
    have hdisj : Disjoint (Finset.univ.filter fun q : Q => J.deg q = 4)
        (Finset.univ.filter fun q : Q => 6 ≤ J.deg q) := by
      rw [Finset.disjoint_filter]
      intro q _ h4 h6; omega
    have hunion : (Finset.univ.filter fun q : Q => J.deg q = 4) ∪
        (Finset.univ.filter fun q : Q => 6 ≤ J.deg q) = Finset.univ := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hdeg := hJsfc.deg_eq_four_or_ge_six q
      have hdeq : (G.toCoset.quotient π).deg Finset.univ q = J.deg q := J.toCoset_deg_univ_eq q
      rw [hdeq] at hdeg
      exact hdeg
    have hsplit : ∑ q : Q, ((if (G.toCoset.quotient π).deg Finset.univ q = 4 then 1
          else (G.toCoset.quotient π).deg Finset.univ q / 2 : ℕ) : ℝ) =
        (∑ q ∈ Finset.univ.filter (fun q : Q => J.deg q = 4),
          ((if (G.toCoset.quotient π).deg Finset.univ q = 4 then 1
            else (G.toCoset.quotient π).deg Finset.univ q / 2 : ℕ) : ℝ)) +
        (∑ q ∈ Finset.univ.filter (fun q : Q => 6 ≤ J.deg q),
          ((if (G.toCoset.quotient π).deg Finset.univ q = 4 then 1
            else (G.toCoset.quotient π).deg Finset.univ q / 2 : ℕ) : ℝ)) := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun q hq => ?_
      have h4 : J.deg q = 4 := (Finset.mem_filter.mp hq).2
      have hdeq : (G.toCoset.quotient π).deg Finset.univ q = J.deg q := J.toCoset_deg_univ_eq q
      rw [hdeq, h4]; simp
    · refine Finset.sum_congr rfl fun q hq => ?_
      have h6 : 6 ≤ J.deg q := (Finset.mem_filter.mp hq).2
      have hdeq : (G.toCoset.quotient π).deg Finset.univ q = J.deg q := J.toCoset_deg_univ_eq q
      have hev : Even (J.deg q) := by rw [← hdeq]; exact hJsfc.even_deg q
      rw [hdeq]
      have hne4 : J.deg q ≠ 4 := by omega
      simp only [hne4, ↓reduceIte]
      rcases hev with ⟨t, ht⟩
      have hdiv : J.deg q / 2 = t := by omega
      rw [hdiv, ht]
      push_cast; ring
  dsimp only
  change (Law.uniform J.cycleSpace J.cycleSpace_nonempty).avg (fun B => (J.cPlus B : ℝ)) ≤
    (((Finset.univ.filter fun q : Q => J.deg q = 4).card : ℝ) +
      (∑ q ∈ Finset.univ.filter (fun q : Q => 6 ≤ J.deg q), (J.deg q : ℝ) / 2) + 11) / 16
  rw [havg_eq, ← hExp_eq]
  exact hQboundR

/-- **UNCONDITIONAL Quartic `11/8 - 5/(8n)` Uniform Tour Cover Theorem (Theorem 1.2)**:
For EVERY finite quartic atom `G` of order `n ≥ 5` (`Nonempty V`), there exists a single
finitely supported distribution on bounded tours (`W_e ∈ {0, 1, 2}`) with
  `E[W_e] ≤ 11 / 16 - 5 / (16 * n)`
simultaneously for every edge `e : E` (cost ratio `≤ 11 / 8 - 5 / (8 * n)` against `x = 1/2`). -/
theorem quartic_eleven_eighths_unconditional (G : Multigraph V E) [Nonempty V]
    (hQ : G.QuarticAtom) (hV : 5 ≤ Fintype.card V) :
    ∃ ν : Law {W : E → ℕ // G.TourBounded W},
      ∀ e : E, ν.avg (fun W => (W.1 e : ℝ)) ≤
        11 / 16 - 5 / (16 * (Fintype.card V : ℝ)) :=
  G.quartic_eleven_eighths_of_Q0 hQ hV (G.quartic_Q0_of_atom hQ hV)

/-- **UNCONDITIONAL Quartic Cost-Ratio Form (Theorem 1.2)**:
For any nonnegative edge weights `c : E → ℝ`, expected tour cost is at most
`(11 / 8 - 5 / (8 * n)) * ∑ e, (1 / 2) * c e`. -/
theorem quartic_eleven_eighths_cost_unconditional (G : Multigraph V E) [Nonempty V]
    (hQ : G.QuarticAtom) (hV : 5 ≤ Fintype.card V) :
    ∃ ν : Law {W : E → ℕ // G.TourBounded W},
      ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
        ν.avg (fun W => ∑ e : E, c e * (W.1 e : ℝ)) ≤
          (11 / 8 - 5 / (8 * (Fintype.card V : ℝ))) * ∑ e : E, (1 / 2 : ℝ) * c e := by
  obtain ⟨ν, hν⟩ := G.quartic_eleven_eighths_unconditional hQ hV
  refine ⟨ν, fun c hc => ?_⟩
  rw [Law.avg_sum]
  calc ∑ e : E, ν.avg (fun W => c e * (W.1 e : ℝ))
      = ∑ e : E, c e * ν.avg (fun W => (W.1 e : ℝ)) :=
        Finset.sum_congr rfl fun e _ => Law.avg_mul _ _ _
    _ ≤ ∑ e : E, c e * (11 / 16 - 5 / (16 * (Fintype.card V : ℝ))) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hν e) (hc e)
    _ = (11 / 8 - 5 / (8 * (Fintype.card V : ℝ))) * ∑ e : E, (1 / 2 : ℝ) * c e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring

end Multigraph

end CubicTSP
