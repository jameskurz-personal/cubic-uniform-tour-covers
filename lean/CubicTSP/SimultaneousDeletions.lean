module
public import CubicTSP.GroupCubicExpansion
public import CubicTSP.CubicC0Main
public import CubicTSP.C0ShortCycle

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Finset
open scoped BigOperators Classical
open CubicTSP.Coset
open CubicTSP.Reduction
open CubicTSP.BlockGluing
open CubicTSP.EightNinths
open CubicTSP.GroupExpansion

namespace CubicTSP.SimultaneousDeletions

/-!
# Simultaneous Deletions on Marked Groups & Lemma 9.1 (Section 9.2)

This module proves Lemma 9.1 (`simultaneous_deletions_bound`, `eq:deletion-count`)
using the fixed-type `B* - D` 3-EC invariant:
1. **Generic Degree-2 Suppression (`iterated_suppressDeg2_threeEC`) & `C0` Bridge**:
   Any connected multigraph `G` with vertex degrees in `{2, 3}`, at least `2` degree-3
   vertices, and every cut separating two degree-3 vertices of size `≥ 3` suppresses
   iteratively into a loopless 3-edge-connected cubic multigraph of order `#(deg-3 vertices)`
   with identical `C_rat`, hence satisfies `C_rat G ≤ 3/4 + (#(deg-3) - 2)/16` via
   `CubicTSP.Multigraph.satisfiesC0_of_cubic_3ec`.
2. **Hexagon Opposite-Pair Uniqueness (`hexagon_excluded_pair_unique`)**:
   In the 5-EC group-quotient `Q`, any two 3-exit separator triples of a degree-6 group `x`
   induce the same unordered `3 + 3` split of `Q.starAt x`.
3. **Fixed-Type `B* - D` 3-EC Invariant (`deleted_subgraph_deg3_threeEC`)**:
   Deleting one eligible edge per marked group in any subset `M_treated` leaves a connected
   `{2, 3}`-graph satisfying `Deg3ThreeEC`.
4. **Five `decide`-Verified Deletion Loss Tables & Single-Circuit Loss Bound
   (`single_circuit_random_deletion_loss`)**:
   For a chordless `k`-circuit (`k ∈ {4, 5, 6}`) with connected exterior, deleting a uniform
   eligible edge loses at most `1/16` (pentagon, petal 4-cycle, petal 5-cycle) or `3/32`
   (hexagon, unrestricted or with opposite pair excluded).
5. **Simultaneous Reductions Bound (`simultaneous_deletions_bound`, Lemma 9.1)**:
   Telescopes the single-circuit loss bound across all `n₅ + n₆ + n_P` marked groups and
   applies `C_rat_le_of_deg3_threeEC` and `C_J_le_C_Bstar`.
-/

/-! ## Section 1: Generic Degree-2 Suppression & `C0` Bridge -/

section Deg2Suppression

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Bridge `CubicTSP.Multigraph.satisfiesC0_of_cubic_3ec` onto `Coset.Multigraph` (`C_rat`). -/
theorem C_rat_le_of_cubic_3ec (H : Coset.Multigraph V E)
    (hV : 2 ≤ Fintype.card V) (hreg : IsRegular H 3) (h3 : IsKEdgeConnected H 3) :
    C_rat H ≤ 3 / 4 + ((Fintype.card V : ℚ) - 2) / 16 := by
  let G := CubicTSP.Multigraph.ofCoset H
  have hC : G.Cubic := fun v => by
    rw [← G.toCoset_deg_univ_eq v, CubicTSP.Multigraph.toCoset_ofCoset]; exact hreg v
  have h3G : G.KEdgeConnected 3 :=
    (G.toCoset_kEdgeConnected_iff 3).mp (by rwa [CubicTSP.Multigraph.toCoset_ofCoset])
  have hC0 : G.SatisfiesC0 := CubicTSP.Multigraph.satisfiesC0_of_cubic_3ec G hV hC h3G
  have hcos : H.coset ∅ = G.cycleSpace := by
    rw [← CubicTSP.Multigraph.toCoset_ofCoset H]; exact G.toCoset_coset_empty_eq
  have hcp : ∀ A : Finset E, H.cPlus A = G.cPlus A := fun A => by
    rw [← CubicTSP.Multigraph.toCoset_ofCoset H]; exact G.toCoset_cPlus_eq A
  have hnat : 16 * ∑ A ∈ H.coset ∅, H.cPlus A ≤ (Fintype.card V + 10) * (H.coset ∅).card := by
    rw [hcos]; simpa [CubicTSP.Multigraph.SatisfiesC0, hcp] using hC0
  have hQ : (16 : ℚ) * ∑ A ∈ H.coset ∅, (H.cPlus A : ℚ) ≤
      ((Fintype.card V : ℚ) + 10) * ((H.coset ∅).card : ℚ) := by
    have := (Nat.cast_le (α := ℚ)).mpr hnat
    push_cast at this
    exact this
  have hpos : (0 : ℚ) < ((H.coset ∅).card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, by simp [Coset.Multigraph.coset, Coset.Multigraph.boundary_empty]⟩)
  unfold C_rat
  rw [div_le_iff₀ hpos]
  linarith

/-- Every vertex of `G` has degree `2` or `3`. -/
def Subcubic23 (G : Coset.Multigraph V E) : Prop :=
  ∀ v : V, G.deg Finset.univ v = 2 ∨ G.deg Finset.univ v = 3

/-- Fixed-type 3-EC invariant before suppression: at least 2 degree-3 vertices, and every cut
separating two degree-3 vertices has size at least `3`. -/
def Deg3ThreeEC (G : Coset.Multigraph V E) : Prop :=
  2 ≤ (Finset.univ.filter fun v : V => G.deg Finset.univ v = 3).card ∧
  ∀ S : Finset V,
    (∃ x ∈ S, G.deg Finset.univ x = 3) →
    (∃ y ∉ S, G.deg Finset.univ y = 3) →
    3 ≤ (G.edgesCut S).card

/-- Suppress a single degree-2 vertex `w` whose two incident edges `e₁ ≠ e₂` lead to distinct
neighbors `a ≠ b` (both `≠ w`). -/
def suppressOneDeg2 (G : Coset.Multigraph V E) (w : V) (e₁ e₂ : E)
    (a b : {x : V // x ≠ w}) (hab : a ≠ b)
    (hstar : G.starAt w = {e₁, e₂}) :
    Coset.Multigraph {x : V // x ≠ w} (Option {e : E // e ≠ e₁ ∧ e ≠ e₂}) where
  u e := match e with
    | none => a
    | some e₀ => ⟨G.u e₀.1, fun h => by
        have hm : e₀.1 ∈ G.starAt w := mem_filter.mpr ⟨mem_univ _, Or.inl h⟩
        rw [hstar] at hm; rcases mem_insert.mp hm with h1 | h2
        · exact e₀.2.1 h1
        · exact e₀.2.2 (mem_singleton.mp h2)⟩
  v e := match e with
    | none => b
    | some e₀ => ⟨G.v e₀.1, fun h => by
        have hm : e₀.1 ∈ G.starAt w := mem_filter.mpr ⟨mem_univ _, Or.inr h⟩
        rw [hstar] at hm; rcases mem_insert.mp hm with h1 | h2
        · exact e₀.2.1 h1
        · exact e₀.2.2 (mem_singleton.mp h2)⟩
  loopless e := by
    cases e with
    | none => exact hab
    | some e₀ => exact fun h => G.loopless e₀.1 (congrArg Subtype.val h)

/-- Single degree-2 suppression step: preserves `Connected`, `Subcubic23`, `Deg3ThreeEC`,
keeps the exact same degree-3 vertex count, decreases degree-2 vertex count by `1`, and
preserves `C_rat` identically! -/
lemma suppress_one_deg2_step.{u, v} {V : Type u} {E : Type v}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E)
    (hconn : G.Connected) (h23 : Subcubic23 G) (h3 : Deg3ThreeEC G)
    (w : V) (hdw : G.deg Finset.univ w = 2) :
    ∃ (V' : Type u) (E' : Type v) (_ : Fintype V') (_ : Fintype E')
      (_ : DecidableEq V') (_ : DecidableEq E') (G' : Coset.Multigraph V' E'),
      G'.Connected ∧ Subcubic23 G' ∧ Deg3ThreeEC G' ∧
      (Finset.univ.filter fun v : V' => G'.deg Finset.univ v = 3).card =
        (Finset.univ.filter fun v : V => G.deg Finset.univ v = 3).card ∧
      (Finset.univ.filter fun v : V' => G'.deg Finset.univ v = 2).card + 1 =
        (Finset.univ.filter fun v : V => G.deg Finset.univ v = 2).card ∧
      C_rat G' = C_rat G := by
  have hstar_card : (G.starAt w).card = 2 := by rw [G.card_starAt w]; exact hdw
  obtain ⟨e₁, e₂, he12, hstar⟩ := Finset.card_eq_two.mp hstar_card
  let other (e : E) : V := if G.u e = w then G.v e else G.u e
  have hother_spec : ∀ e ∈ G.starAt w,
      other e ≠ w ∧ ({G.u e, G.v e} : Finset V) = {w, other e} := by
    intro e he; dsimp only [other]
    split_ifs with hu
    · exact ⟨fun hv => G.loopless e (hu.trans hv.symm), by rw [hu]⟩
    · have hv : G.v e = w := (mem_filter.mp he).2.resolve_left hu
      exact ⟨hu, by rw [hv, Finset.pair_comm]⟩
  have he1_in : e₁ ∈ G.starAt w := hstar ▸ mem_insert_self _ _
  have he2_in : e₂ ∈ G.starAt w := hstar ▸ mem_insert_of_mem (mem_singleton_self _)
  let a0 := other e₁
  let b0 := other e₂
  have ha_ne : a0 ≠ w := (hother_spec e₁ he1_in).1
  have hb_ne : b0 ≠ w := (hother_spec e₂ he2_in).1
  have hp1 : ({G.u e₁, G.v e₁} : Finset V) = {w, a0} := (hother_spec e₁ he1_in).2
  have hp2 : ({G.u e₂, G.v e₂} : Finset V) = {w, b0} := (hother_spec e₂ he2_in).2
  -- Prove `a0 ≠ b0`!
  have hab0 : a0 ≠ b0 := by
    intro hab
    have hpair_eq : ({w, a0} : Finset V).card = 2 := card_pair ha_ne.symm
    have hhs := G.handshake_subset Finset.univ {w, a0}
    rw [Finset.univ_inter, Finset.univ_inter, sum_pair ha_ne.symm, hdw] at hhs
    have hsub2 : ({e₁, e₂} : Finset E) ⊆ G.edgesIn {w, a0} := by
      intro e he; rcases mem_insert.mp he with h1 | he
      · rw [h1]
        have hu : G.u e₁ ∈ ({w, a0} : Finset V) := hp1 ▸ by simp
        have hv : G.v e₁ ∈ ({w, a0} : Finset V) := hp1 ▸ by simp
        exact mem_filter.mpr ⟨mem_univ _, hu, hv⟩
      · rw [mem_singleton.mp he]
        have hp2' : ({G.u e₂, G.v e₂} : Finset V) = {w, a0} := hab ▸ hp2
        have hu : G.u e₂ ∈ ({w, a0} : Finset V) := hp2' ▸ by simp
        have hv : G.v e₂ ∈ ({w, a0} : Finset V) := hp2' ▸ by simp
        exact mem_filter.mpr ⟨mem_univ _, hu, hv⟩
    have hin_ge2 : 2 ≤ (G.edgesIn {w, a0}).card := (card_pair he12).symm.trans_le (card_le_card hsub2)
    rcases h23 a0 with ha2 | ha3
    · -- `deg a0 = 2`: `{w, a0}` has 0 cut edges, contradicting `G.Connected` (there is a deg-3 vertex outside!)!
      have hcut0 : (G.edgesCut {w, a0}).card = 0 := by omega
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (Finset.univ.filter fun v : V => G.deg Finset.univ v = 3).card by have := h3.1; omega)
      have hy3 : G.deg Finset.univ y = 3 := (mem_filter.mp hy).2
      have hy_not : y ∉ ({w, a0} : Finset V) := by
        intro hm; rcases mem_insert.mp hm with rfl | hm
        · omega
        · rw [mem_singleton.mp hm] at hy3; omega
      obtain ⟨e, _, heCut⟩ := exists_edge_cut_of_reachable G (mem_insert_self w _) hy_not (hconn w y)
      rw [card_eq_zero.mp hcut0] at heCut; exact notMem_empty e heCut
    · -- `deg a0 = 3`: `{w, a0}` has cut ≤ 1 separating `a0` (deg 3) from another deg-3 vertex!
      have hcut1 : (G.edgesCut {w, a0}).card ≤ 1 := by omega
      have hpos_other : 0 < ((Finset.univ.filter fun v : V => G.deg Finset.univ v = 3).erase a0).card := by
        have hma : a0 ∈ Finset.univ.filter fun v : V => G.deg Finset.univ v = 3 := mem_filter.mpr ⟨mem_univ _, ha3⟩
        rw [card_erase_of_mem hma]; have := h3.1; omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos_other
      obtain ⟨hya, hyf⟩ := mem_erase.mp hy
      have hy3 : G.deg Finset.univ y = 3 := (mem_filter.mp hyf).2
      have hy_not : y ∉ ({w, a0} : Finset V) := by
        intro hm; rcases mem_insert.mp hm with rfl | hm
        · omega
        · exact hya (mem_singleton.mp hm)
      have h3c := h3.2 {w, a0} ⟨a0, by simp, ha3⟩ ⟨y, hy_not, hy3⟩
      omega
  let a : {x : V // x ≠ w} := ⟨a0, ha_ne⟩
  let b : {x : V // x ≠ w} := ⟨b0, hb_ne⟩
  have hab : a ≠ b := fun h => hab0 (congrArg Subtype.val h)
  let G' := suppressOneDeg2 G w e₁ e₂ a b hab hstar
  -- Helper: membership of `e₁, e₂` in `G.starAt x.1` for `x : {x : V // x ≠ w}`!
  have he1_star : ∀ x : {x : V // x ≠ w}, (G.u e₁ = x.1 ∨ G.v e₁ = x.1) ↔ x = a := fun x => by
    constructor
    · intro h
      have hm : x.1 ∈ ({w, a0} : Finset V) := by
        rw [← hp1]; rcases h with h | h <;> rw [h] <;> simp
      exact Subtype.ext ((mem_insert.mp hm).resolve_left x.2 |> mem_singleton.mp)
    · rintro rfl
      have hm : a0 ∈ ({G.u e₁, G.v e₁} : Finset V) := by rw [hp1]; simp
      simp only [mem_insert, mem_singleton] at hm; exact hm.imp Eq.symm Eq.symm
  have he2_star : ∀ x : {x : V // x ≠ w}, (G.u e₂ = x.1 ∨ G.v e₂ = x.1) ↔ x = b := fun x => by
    constructor
    · intro h
      have hm : x.1 ∈ ({w, b0} : Finset V) := by
        rw [← hp2]; rcases h with h | h <;> rw [h] <;> simp
      exact Subtype.ext ((mem_insert.mp hm).resolve_left x.2 |> mem_singleton.mp)
    · rintro rfl
      have hm : b0 ∈ ({G.u e₂, G.v e₂} : Finset V) := by rw [hp2]; simp
      simp only [mem_insert, mem_singleton] at hm; exact hm.imp Eq.symm Eq.symm
  -- Helper: for ANY `A : Finset E` with `e₁ ∈ A ↔ e₂ ∈ A`, lift `A` to `mapA A : Finset E'`!
  let mapA (A : Finset E) : Finset (Option {e : E // e ≠ e₁ ∧ e ≠ e₂}) :=
    Finset.univ.filter fun e => match e with
      | none => e₁ ∈ A
      | some e₀ => e₀.1 ∈ A
  -- Degree preservation for ANY `A` with `e₁ ∈ A ↔ e₂ ∈ A`!
  have hdeg_map : ∀ (A : Finset E), (e₁ ∈ A ↔ e₂ ∈ A) → ∀ x : {x : V // x ≠ w},
      G'.deg (mapA A) x = G.deg A x.1 := by
    intro A hiff x
    unfold Coset.Multigraph.deg
    -- Biject `(mapA A).filter (inc x)` with `A.filter (inc x.1)`:
    -- `some e₀ ↦ e₀.1`, and `none ↦ (if x = a then e₁ else e₂)`!
    refine Finset.card_bij (fun e _ => match e with
        | none => if x = a then e₁ else e₂
        | some e₀ => e₀.1) ?_ ?_ ?_
    · intro e he
      obtain ⟨heM, hinc⟩ := mem_filter.mp he
      cases e with
      | none =>
        have he1A : e₁ ∈ A := (mem_filter.mp heM).2
        simp only [G', suppressOneDeg2] at hinc
        split_ifs with hxa
        · exact mem_filter.mpr ⟨he1A, (he1_star x).mpr hxa⟩
        · have hxb : x = b := (hinc.resolve_left (Ne.symm hxa)).symm
          exact mem_filter.mpr ⟨hiff.mp he1A, (he2_star x).mpr hxb⟩
      | some e₀ =>
        have he0A : e₀.1 ∈ A := (mem_filter.mp heM).2
        refine mem_filter.mpr ⟨he0A, ?_⟩
        simp only [G', suppressOneDeg2] at hinc
        rcases hinc with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
    · intro e'₁ h₁ e'₂ h₂ heq
      cases e'₁ with
      | none =>
        cases e'₂ with
        | none => rfl
        | some e₀ =>
          dsimp only at heq; split_ifs at heq with hxa
          · exact absurd heq.symm e₀.2.1
          · exact absurd heq.symm e₀.2.2
      | some e₀₁ =>
        cases e'₂ with
        | none =>
          dsimp only at heq; split_ifs at heq with hxa
          · exact absurd heq e₀₁.2.1
          · exact absurd heq e₀₁.2.2
        | some e₀₂ => exact congrArg some (Subtype.ext heq)
    · intro e he
      obtain ⟨heA, hinc⟩ := mem_filter.mp he
      by_cases h1 : e = e₁
      · subst h1
        have hxa : x = a := (he1_star x).mp hinc
        refine ⟨none, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, heA⟩, Or.inl hxa.symm⟩, ?_⟩
        simp [hxa]
      · by_cases h2 : e = e₂
        · subst h2
          have hxb : x = b := (he2_star x).mp hinc
          have hxa : x ≠ a := hxb ▸ hab.symm
          refine ⟨none, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hiff.mpr heA⟩, Or.inr hxb.symm⟩, ?_⟩
          simp [hxa]
        · refine ⟨some ⟨e, h1, h2⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, heA⟩, ?_⟩, rfl⟩
          simp only [G', suppressOneDeg2]
          rcases hinc with hu | hv
          · exact Or.inl (Subtype.ext hu)
          · exact Or.inr (Subtype.ext hv)
  -- In particular, taking `A = univ`, every `x : {x : V // x ≠ w}` keeps its EXACT total degree!
  have hdeg_univ : ∀ x : {x : V // x ≠ w}, G'.deg Finset.univ x = G.deg Finset.univ x.1 := by
    intro x
    have hmapu : mapA Finset.univ = Finset.univ := by ext e; cases e <;> simp [mapA]
    rw [← hmapu]
    exact hdeg_map Finset.univ (by simp) x
  -- Reachability equivalence for ANY `A` with `e₁ ∈ A ↔ e₂ ∈ A`:
  have hreach_map : ∀ (A : Finset E), (e₁ ∈ A ↔ e₂ ∈ A) → ∀ x y : {x : V // x ≠ w},
      (G'.toSimpleGraph (mapA A)).Reachable x y ↔ (G.toSimpleGraph A).Reachable x.1 y.1 := by
    intro A hiff x y
    constructor
    · intro hr; obtain ⟨wk⟩ := hr
      induction wk with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q r hadj _ ih =>
        rcases hadj with ⟨e, heM, hpair⟩
        cases e with
        | none =>
          have he1A : e₁ ∈ A := (mem_filter.mp heM).2
          have he2A : e₂ ∈ A := hiff.mp he1A
          have hadj1 : (G.toSimpleGraph A).Adj a.1 w := by
            have h1 := (he1_star a).mpr rfl
            have h1w : G.u e₁ = w ∨ G.v e₁ = w := (mem_filter.mp he1_in).2
            rcases h1 with hu | hv <;> rcases h1w with hu' | hv'
            · exact absurd (hu.symm.trans hu') a.2
            · exact ⟨e₁, he1A, Or.inl ⟨hu, hv'⟩⟩
            · exact ⟨e₁, he1A, Or.inr ⟨hu', hv⟩⟩
            · exact absurd (hv.symm.trans hv') a.2
          have hadj2 : (G.toSimpleGraph A).Adj w b.1 := by
            have h2 := (he2_star b).mpr rfl
            have h2w : G.u e₂ = w ∨ G.v e₂ = w := (mem_filter.mp he2_in).2
            rcases h2 with hu | hv <;> rcases h2w with hu' | hv'
            · exact absurd (hu.symm.trans hu') b.2
            · exact ⟨e₂, he2A, Or.inr ⟨hu, hv'⟩⟩
            · exact ⟨e₂, he2A, Or.inl ⟨hu', hv⟩⟩
            · exact absurd (hv.symm.trans hv') b.2
          have hab_r : (G.toSimpleGraph A).Reachable a.1 b.1 := hadj1.reachable.trans hadj2.reachable
          simp only [G', suppressOneDeg2] at hpair
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1]; rw [← h2] at ih; exact hab_r.trans ih
          · rw [← h2]; rw [← h1] at ih; exact hab_r.symm.trans ih
        | some e₀ =>
          have he0A : e₀.1 ∈ A := (mem_filter.mp heM).2
          have hadjG : (G.toSimpleGraph A).Adj p.1 q.1 := by
            refine ⟨e₀.1, he0A, ?_⟩
            simp only [G', suppressOneDeg2] at hpair
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
          exact hadjG.reachable.trans ih
    · intro hr; obtain ⟨wk⟩ := hr
      -- Strong induction on walk length `n`: whenever a step enters `w` (via `e₁` or `e₂`),
      -- look at the NEXT step leaving `w` (via `e₁` or `e₂`), skipping `w` via `none` or `refl`!
      suffices ∀ (n : ℕ) {p q : V} (wk' : (G.toSimpleGraph A).Walk p q),
          wk'.length ≤ n → ∀ (hp : p ≠ w) (hq : q ≠ w),
            (G'.toSimpleGraph (mapA A)).Reachable ⟨p, hp⟩ ⟨q, hq⟩ from
        this wk.length wk le_rfl x.2 y.2
      intro n
      induction n with
      | zero =>
        intro p q wk' hlen hp hq
        cases wk' with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro p q wk' hlen hp hq
        cases wk' with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q1 r hadj wk2 =>
          by_cases hqw : q1 = w
          · subst q1
            cases wk2 with
            | nil => exact absurd rfl hq
            | @cons _ q2 _ hadj2 wk3 =>
              have hq2_ne : q2 ≠ w := hadj2.symm.ne
              have hmem_ab : ∀ (z : {z : V // z ≠ w}), (G.toSimpleGraph A).Adj z.1 w →
                  (z = a ∨ z = b) ∧ e₁ ∈ A := by
                intro z ⟨e, heA, hpair⟩
                have heS : e ∈ G.starAt w := by
                  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                  rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
                have heZ : G.u e = z.1 ∨ G.v e = z.1 := by
                  rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
                rw [hstar] at heS
                rcases mem_insert.mp heS with rfl | h2
                · exact ⟨Or.inl ((he1_star z).mp heZ), heA⟩
                · rw [mem_singleton.mp h2] at heA heZ
                  exact ⟨Or.inr ((he2_star z).mp heZ), hiff.mpr heA⟩
              obtain ⟨hp_ab, he1A⟩ := hmem_ab ⟨p, hp⟩ hadj
              obtain ⟨hq2_ab, _⟩ := hmem_ab ⟨q2, hq2_ne⟩ hadj2.symm
              have hnone_adj : (G'.toSimpleGraph (mapA A)).Adj a b :=
                ⟨none, mem_filter.mpr ⟨mem_univ _, he1A⟩, Or.inl ⟨rfl, rfl⟩⟩
              have hstep : (G'.toSimpleGraph (mapA A)).Reachable ⟨p, hp⟩ ⟨q2, hq2_ne⟩ := by
                rcases hp_ab with h1 | h1 <;> rcases hq2_ab with h2 | h2
                · rw [h1, h2]
                · rw [h1, h2]; exact hnone_adj.reachable
                · rw [h1, h2]; exact hnone_adj.symm.reachable
                · rw [h1, h2]
              have hlen3 : wk3.length ≤ n := by
                simp only [SimpleGraph.Walk.length_cons] at hlen; omega
              exact hstep.trans (ih wk3 hlen3 hq2_ne hq)
          · -- `q1 ≠ w`: single edge `e` avoids `w`, hence `some ⟨e, _⟩ ∈ mapA A`!
            rcases hadj with ⟨e, heA, hpair⟩
            have heNotS : e ∉ G.starAt w := by
              intro hs; rcases (mem_filter.mp hs).2 with hu | hv <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hp (h1.symm.trans hu)
              · exact hqw (h1.symm.trans hu)
              · exact hqw (h2.symm.trans hv)
              · exact hp (h2.symm.trans hv)
            have hne1 : e ≠ e₁ := fun h => heNotS (h ▸ he1_in)
            have hne2 : e ≠ e₂ := fun h => heNotS (h ▸ he2_in)
            have hadj' : (G'.toSimpleGraph (mapA A)).Adj ⟨p, hp⟩ ⟨q1, hqw⟩ := by
              refine ⟨some ⟨e, hne1, hne2⟩, mem_filter.mpr ⟨mem_univ _, heA⟩, ?_⟩
              simp only [G', suppressOneDeg2]
              rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
            have hlen2 : wk2.length ≤ n := by
              change wk2.length + 1 ≤ n + 1 at hlen; omega
            exact hadj'.reachable.trans (ih wk2 hlen2 hqw hq)
  -- Package `G'` and verify all 6 conclusions!
  refine ⟨{x : V // x ≠ w}, Option {e : E // e ≠ e₁ ∧ e ≠ e₂}, inferInstance, inferInstance,
    inferInstance, inferInstance, G', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `G'.Connected`
    intro x y
    have hmapu : mapA Finset.univ = Finset.univ := by ext e; cases e <;> simp [mapA]
    rw [← hmapu, hreach_map Finset.univ (by simp) x y]
    exact hconn x.1 y.1
  · -- `Subcubic23 G'`
    intro x; rw [hdeg_univ x]; exact h23 x.1
  · -- `Deg3ThreeEC G'`
    have hcard3 : (Finset.univ.filter fun x : {x : V // x ≠ w} => G'.deg Finset.univ x = 3).card =
        (Finset.univ.filter fun v : V => G.deg Finset.univ v = 3).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro x hx; exact mem_filter.mpr ⟨mem_univ _, by rw [← hdeg_univ x]; exact (mem_filter.mp hx).2⟩
      · intro v hv
        have hv3 : G.deg Finset.univ v = 3 := (mem_filter.mp hv).2
        have hvw : v ≠ w := by intro h; rw [h] at hv3; omega
        exact ⟨⟨v, hvw⟩, mem_filter.mpr ⟨mem_univ _, by rw [hdeg_univ ⟨v, hvw⟩]; exact hv3⟩, rfl⟩
    refine ⟨by rw [hcard3]; exact h3.1, fun S' ⟨x, hxS', hx3⟩ ⟨y, hyS', hy3⟩ => ?_⟩
    -- Lift `S'` to `S ⊆ V`: put `w ∈ S` iff `a ∈ S'`!
    let S : Finset V := if a ∈ S' then insert w (S'.image Subtype.val) else S'.image Subtype.val
    have hmem_S : ∀ z : {z : V // z ≠ w}, z.1 ∈ S ↔ z ∈ S' := fun z => by
      dsimp only [S]; split_ifs
      · constructor
        · intro h; rcases mem_insert.mp h with h1 | h2
          · exact absurd h1 z.2
          · rcases mem_image.mp h2 with ⟨u, hu, heq⟩; exact Subtype.ext heq ▸ hu
        · intro h; exact mem_insert_of_mem (mem_image_of_mem _ h)
      · constructor
        · intro h; rcases mem_image.mp h with ⟨u, hu, heq⟩; exact Subtype.ext heq ▸ hu
        · intro h; exact mem_image_of_mem _ h
    have hw_S : w ∈ S ↔ a ∈ S' := by
      dsimp only [S]; split_ifs with ha
      · simp [ha]
      · simp only [ha, iff_false, mem_image, not_exists, not_and]
        intro z _ hz; exact z.2 hz
    have hcut_G : 3 ≤ (G.edgesCut S).card :=
      h3.2 S ⟨x.1, (hmem_S x).mpr hxS', by rw [← hdeg_univ x]; exact hx3⟩
        ⟨y.1, mt (hmem_S y).mp hyS', by rw [← hdeg_univ y]; exact hy3⟩
    -- Inject `G.edgesCut S` into `G'.edgesCut S'` (`e₂ ↦ none`, `e ∉ {e₁, e₂} ↦ some e`, and `e₁ ∉ G.edgesCut S`!)
    have he1_not_cut : e₁ ∉ G.edgesCut S := by
      intro hc
      have h1 : G.u e₁ ∈ ({w, a0} : Finset V) := hp1 ▸ by simp
      have h2 : G.v e₁ ∈ ({w, a0} : Finset V) := hp1 ▸ by simp
      have hwa_same : w ∈ S ↔ a0 ∈ S := hw_S.trans (hmem_S a).symm
      rcases (mem_filter.mp hc).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rcases mem_insert.mp h1 with h1' | h1' <;> rcases mem_insert.mp h2 with h2' | h2'
        · exact G.loopless e₁ (h1'.trans h2'.symm)
        · rw [h1'] at hu; rw [mem_singleton.mp h2'] at hv; exact hv (hwa_same.mp hu)
        · rw [mem_singleton.mp h1'] at hu; rw [h2'] at hv; exact hv (hwa_same.mpr hu)
        · exact G.loopless e₁ ((mem_singleton.mp h1').trans (mem_singleton.mp h2').symm)
      · rcases mem_insert.mp h1 with h1' | h1' <;> rcases mem_insert.mp h2 with h2' | h2'
        · exact G.loopless e₁ (h1'.trans h2'.symm)
        · rw [h1'] at hu; rw [mem_singleton.mp h2'] at hv; exact hu (hwa_same.mpr hv)
        · rw [mem_singleton.mp h1'] at hu; rw [h2'] at hv; exact hu (hwa_same.mp hv)
        · exact G.loopless e₁ ((mem_singleton.mp h1').trans (mem_singleton.mp h2').symm)
    have hle : (G.edgesCut S).card ≤ (G'.edgesCut S').card := by
      refine Finset.card_le_card_of_injOn (fun e =>
        if h : e ≠ e₁ ∧ e ≠ e₂ then some ⟨e, h⟩ else none) ?_ ?_
      · intro e he
        change (if h : e ≠ e₁ ∧ e ≠ e₂ then some ⟨e, h⟩ else none) ∈ G'.edgesCut S'
        split_ifs with h12
        · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hce := (mem_filter.mp he).2
          have hu_iff : G'.u (some ⟨e, h12⟩) ∈ S' ↔ G.u e ∈ S := (hmem_S _).symm
          have hv_iff : G'.v (some ⟨e, h12⟩) ∈ S' ↔ G.v e ∈ S := (hmem_S _).symm
          rwa [hu_iff, hv_iff]
        · have he2 : e = e₂ := by
            by_contra hne2; apply h12; exact ⟨fun h1 => he1_not_cut (h1 ▸ he), hne2⟩
          subst e
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          simp only [G', suppressOneDeg2]
          have h1 : G.u e₂ ∈ ({w, b0} : Finset V) := hp2 ▸ by simp
          have h2 : G.v e₂ ∈ ({w, b0} : Finset V) := hp2 ▸ by simp
          have hce := (mem_filter.mp he).2
          rcases mem_insert.mp h1 with h1' | h1' <;> rcases mem_insert.mp h2 with h2' | h2'
          · exact absurd (h1'.trans h2'.symm) (G.loopless e₂)
          · rw [h1', mem_singleton.mp h2'] at hce
            rwa [hw_S, hmem_S b] at hce
          · rw [mem_singleton.mp h1', h2'] at hce
            rw [hw_S, hmem_S b] at hce; tauto
          · exact absurd ((mem_singleton.mp h1').trans (mem_singleton.mp h2').symm) (G.loopless e₂)
      · intro e'₁ h₁ e'₂ h₂ heq
        dsimp only at heq
        split_ifs at heq with ha1 ha2 ha2
        · exact congrArg Subtype.val (Option.some.inj heq)
        · have h1 : e'₁ = e₂ := by by_contra h; exact ha1 ⟨fun h' => he1_not_cut (h' ▸ h₁), h⟩
          have h2 : e'₂ = e₂ := by by_contra h; exact ha2 ⟨fun h' => he1_not_cut (h' ▸ h₂), h⟩
          exact h1.trans h2.symm
    exact hcut_G.trans hle
  · -- `#(deg 3 in G') = #(deg 3 in G)`
    refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro x hx; exact mem_filter.mpr ⟨mem_univ _, by rw [← hdeg_univ x]; exact (mem_filter.mp hx).2⟩
    · intro v hv
      have hv3 : G.deg Finset.univ v = 3 := (mem_filter.mp hv).2
      have hvw : v ≠ w := by intro h; rw [h] at hv3; omega
      exact ⟨⟨v, hvw⟩, mem_filter.mpr ⟨mem_univ _, by rw [hdeg_univ ⟨v, hvw⟩]; exact hv3⟩, rfl⟩
  · -- `#(deg 2 in G') + 1 = #(deg 2 in G)`
    have hbij : (Finset.univ.filter fun x : {x : V // x ≠ w} => G'.deg Finset.univ x = 2).card =
        ((Finset.univ.filter fun v : V => G.deg Finset.univ v = 2).erase w).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro x hx; exact mem_erase.mpr ⟨x.2, mem_filter.mpr ⟨mem_univ _, by rw [← hdeg_univ x]; exact (mem_filter.mp hx).2⟩⟩
      · intro v hv
        obtain ⟨hvw, hv2⟩ := mem_erase.mp hv
        exact ⟨⟨v, hvw⟩, mem_filter.mpr ⟨mem_univ _, by rw [hdeg_univ ⟨v, hvw⟩]; exact (mem_filter.mp hv2).2⟩, rfl⟩
    have hwm : w ∈ Finset.univ.filter (fun v : V => G.deg Finset.univ v = 2) :=
      mem_filter.mpr ⟨mem_univ _, hdw⟩
    rw [hbij, card_erase_of_mem hwm]
    have hpos : 0 < (Finset.univ.filter fun v : V => G.deg Finset.univ v = 2).card :=
      card_pos.mpr ⟨w, hwm⟩
    omega
  · -- `C_rat G' = C_rat G`!
    -- Helper: every `A ∈ G.coset ∅` has `e₁ ∈ A ↔ e₂ ∈ A`!
    have hcos_iff : ∀ A ∈ G.coset ∅, (e₁ ∈ A ↔ e₂ ∈ A) := by
      intro A hA
      have hev : Even (G.deg A w) := G.even_deg_of_mem_coset_empty hA w
      have hfilt : A.filter (fun e => G.u e = w ∨ G.v e = w) =
          ({e₁, e₂} : Finset E).filter (fun e => e ∈ A) := by
        ext e; simp only [mem_filter]
        have hs : (G.u e = w ∨ G.v e = w) ↔ e ∈ ({e₁, e₂} : Finset E) := by
          rw [← hstar]; simp [Coset.Multigraph.starAt]
        tauto
      unfold Coset.Multigraph.deg at hev; rw [hfilt] at hev
      by_cases h1 : e₁ ∈ A <;> by_cases h2 : e₂ ∈ A <;> simp [h1, h2]
      · have : ({e₁, e₂} : Finset E).filter (fun e => e ∈ A) = {e₁} := by
          ext e; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hm⟩ => h.resolve_right (fun h' => h2 (h' ▸ hm)), fun h => ⟨Or.inl h, h ▸ h1⟩⟩
        rw [this, card_singleton] at hev; exact absurd hev (by decide)
      · have : ({e₁, e₂} : Finset E).filter (fun e => e ∈ A) = {e₂} := by
          ext e; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hm⟩ => h.resolve_left (fun h' => h1 (h' ▸ hm)), fun h => ⟨Or.inr h, h ▸ h2⟩⟩
        rw [this, card_singleton] at hev; exact absurd hev (by decide)
    -- `mapA` preserves `cPlus` on `G.coset ∅`!
    have hcPlus_map : ∀ A ∈ G.coset ∅, G'.cPlus (mapA A) = G.cPlus A := by
      intro A hA
      have hiff := hcos_iff A hA
      rw [G'.cPlus_eq_card_nonemptyComps, G.cPlus_eq_card_nonemptyComps]
      let φ : (G'.toSimpleGraph (mapA A)).ConnectedComponent → (G.toSimpleGraph A).ConnectedComponent :=
        SimpleGraph.ConnectedComponent.lift
          (fun x => (G.toSimpleGraph A).connectedComponentMk x.1)
          (fun _ _ h _ => SimpleGraph.ConnectedComponent.eq.mpr ((hreach_map A hiff _ _).mp ⟨h⟩))
      refine Finset.card_bij (fun c _ => φ c) ?_ ?_ ?_
      · intro c hc
        obtain ⟨x, hxc, hxpos⟩ := (mem_filter.mp hc).2
        rw [← hxc]
        refine mem_filter.mpr ⟨mem_univ _, x.1, rfl, ?_⟩
        rw [← hdeg_map A hiff x]; exact hxpos
      · intro c₁ _ c₂ _ heq
        obtain ⟨x, rfl⟩ := c₁.exists_rep; obtain ⟨y, rfl⟩ := c₂.exists_rep
        exact SimpleGraph.ConnectedComponent.eq.mpr
          ((hreach_map A hiff x y).mpr (SimpleGraph.ConnectedComponent.exact heq))
      · intro d hd
        obtain ⟨v, hvd, hvpos⟩ := (mem_filter.mp hd).2
        by_cases hvw : v = w
        · -- `w` has positive degree in `A`, so `e₁ ∈ A`, hence `a.1` is adjacent to `w` in `A` and has positive degree!
          subst v
          obtain ⟨e, he⟩ := card_pos.mp hvpos
          obtain ⟨heA, hinc⟩ := mem_filter.mp he
          have heS : e ∈ ({e₁, e₂} : Finset E) := hstar ▸ mem_filter.mpr ⟨mem_univ _, hinc⟩
          have he1A : e₁ ∈ A := by
            rcases mem_insert.mp heS with h1 | h2
            · exact h1 ▸ heA
            · exact hiff.mpr (mem_singleton.mp h2 ▸ heA)
          have ha_pos : 0 < G'.deg (mapA A) a := by
            rw [hdeg_map A hiff a]
            exact card_pos.mpr ⟨e₁, mem_filter.mpr ⟨he1A, (he1_star a).mpr rfl⟩⟩
          have hadj1 : (G.toSimpleGraph A).Adj a.1 w := by
            have h1 := (he1_star a).mpr rfl
            have h1w : G.u e₁ = w ∨ G.v e₁ = w := (mem_filter.mp he1_in).2
            rcases h1 with hu | hv <;> rcases h1w with hu' | hv'
            · exact absurd (hu.symm.trans hu') a.2
            · exact ⟨e₁, he1A, Or.inl ⟨hu, hv'⟩⟩
            · exact ⟨e₁, he1A, Or.inr ⟨hu', hv⟩⟩
            · exact absurd (hv.symm.trans hv') a.2
          refine ⟨(G'.toSimpleGraph (mapA A)).connectedComponentMk a,
            mem_filter.mpr ⟨mem_univ _, a, rfl, ha_pos⟩, ?_⟩
          change (G.toSimpleGraph A).connectedComponentMk a.1 = d
          rw [← hvd]; exact SimpleGraph.ConnectedComponent.eq.mpr hadj1.reachable
        · refine ⟨(G'.toSimpleGraph (mapA A)).connectedComponentMk ⟨v, hvw⟩,
            mem_filter.mpr ⟨mem_univ _, ⟨v, hvw⟩, rfl, by rw [hdeg_map A hiff ⟨v, hvw⟩]; exact hvpos⟩, hvd⟩
    -- Inverse map `unmapA : Finset E' → Finset E`!
    let unmapA (B : Finset (Option {e : E // e ≠ e₁ ∧ e ≠ e₂})) : Finset E :=
      (if none ∈ B then {e₁, e₂} else ∅) ∪
      Finset.univ.filter (fun e => ∃ h : e ≠ e₁ ∧ e ≠ e₂, some ⟨e, h⟩ ∈ B)
    have hunmap_iff : ∀ B, e₁ ∈ unmapA B ↔ e₂ ∈ unmapA B := fun B => by
      by_cases hn : none ∈ B <;> simp [unmapA, hn]
    have hmap_unmap : ∀ B, mapA (unmapA B) = B := fun B => by
      ext e; cases e with
      | none => by_cases hn : none ∈ B <;> simp [mapA, unmapA, hn]
      | some e₀ => by_cases hn : none ∈ B <;> simp [mapA, unmapA, hn, e₀.2.1, e₀.2.2]
    have hunmap_map : ∀ A ∈ G.coset ∅, unmapA (mapA A) = A := fun A hA => by
      have hiff := hcos_iff A hA
      ext e; by_cases h1 : e = e₁
      · subst e; by_cases hm : e₁ ∈ A <;> simp [unmapA, mapA, hm]
      · by_cases h2 : e = e₂
        · subst e; by_cases hm : e₁ ∈ A
          · simp [unmapA, mapA, hm, hiff.mp hm]
          · simp [unmapA, mapA, hm, mt hiff.mpr hm]
        · by_cases hm : e₁ ∈ A <;> simp [unmapA, mapA, hm, h1, h2]
    have hmap_cos : ∀ A ∈ G.coset ∅, mapA A ∈ G'.coset ∅ := by
      intro A hA
      simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and]
      ext x; simp only [Coset.Multigraph.mem_boundary, notMem_empty, iff_false]
      rw [hdeg_map A (hcos_iff A hA) x, Nat.not_odd_iff_even]
      exact G.even_deg_of_mem_coset_empty hA x.1
    have hunmap_cos : ∀ B ∈ G'.coset ∅, unmapA B ∈ G.coset ∅ := by
      intro B hB
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext v
      rw [G.mem_boundary, iff_false_intro (notMem_empty v), iff_false, Nat.not_odd_iff_even]
      by_cases hvw : v = w
      · subst v
        have hfilt : (unmapA B).filter (fun e => G.u e = w ∨ G.v e = w) =
            if none ∈ B then {e₁, e₂} else ∅ := by
          ext e
          have hs : (G.u e = w ∨ G.v e = w) ↔ e = e₁ ∨ e = e₂ := by
            have : (G.u e = w ∨ G.v e = w) ↔ e ∈ G.starAt w := by simp [Coset.Multigraph.starAt]
            rw [this, hstar, mem_insert, mem_singleton]
          rw [mem_filter, hs]
          split_ifs with hn
          · constructor
            · rintro ⟨_, h12⟩; exact mem_insert.mpr (h12.imp id mem_singleton.mpr)
            · intro h12
              have h12' : e = e₁ ∨ e = e₂ := (mem_insert.mp h12).imp id mem_singleton.mp
              refine ⟨mem_union_left _ ?_, h12'⟩
              split_ifs; exact h12
          · constructor
            · rintro ⟨hu, h12⟩
              have hu2 : e ∈ Finset.univ.filter (fun e => ∃ h : e ≠ e₁ ∧ e ≠ e₂, some ⟨e, h⟩ ∈ B) := by
                rcases mem_union.mp hu with hL | hR
                · split_ifs at hL; exact absurd hL (notMem_empty _)
                · exact hR
              obtain ⟨⟨hn1, hn2⟩, _⟩ := (mem_filter.mp hu2).2
              rcases h12 with rfl | rfl <;> [exact absurd rfl hn1; exact absurd rfl hn2]
            · intro h; exact absurd h (notMem_empty _)
        unfold Coset.Multigraph.deg; rw [hfilt]
        split_ifs
        · rw [card_pair he12]; exact even_two
        · rw [card_empty]; exact Even.zero
      · have hdeg := hdeg_map (unmapA B) (hunmap_iff B) ⟨v, hvw⟩
        rw [hmap_unmap B] at hdeg
        rw [← hdeg]
        exact G'.even_deg_of_mem_coset_empty hB ⟨v, hvw⟩
    have hcard_eq : (G'.coset ∅).card = (G.coset ∅).card :=
      (Finset.card_bij (fun A _ => mapA A) hmap_cos
        (fun A₁ h1 A₂ h2 heq => by rw [← hunmap_map A₁ h1, ← hunmap_map A₂ h2, heq])
        (fun B hB => ⟨unmapA B, hunmap_cos B hB, hmap_unmap B⟩)).symm
    have hsum_eq : ∑ B ∈ G'.coset ∅, (G'.cPlus B : ℚ) = ∑ A ∈ G.coset ∅, (G.cPlus A : ℚ) :=
      (Finset.sum_bij (fun A _ => mapA A) hmap_cos
        (fun A₁ h1 A₂ h2 heq => by rw [← hunmap_map A₁ h1, ← hunmap_map A₂ h2, heq])
        (fun B hB => ⟨unmapA B, hunmap_cos B hB, hmap_unmap B⟩)
        (fun A hA => by exact_mod_cast (hcPlus_map A hA).symm)).symm
    unfold C_rat
    rw [hcard_eq, hsum_eq]

/-- **Iterated Degree-2 Suppression (`iterated_suppressDeg2_threeEC`)**:
Every connected `{2, 3}`-graph `G` satisfying `Deg3ThreeEC G` satisfies the Lemma `C0` bound
at vertex count `N_3 = #{v : G.deg univ v = 3}`! -/
theorem C_rat_le_of_deg3_threeEC.{u, v} :
    ∀ (k : ℕ) {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Coset.Multigraph V E),
      G.Connected → Subcubic23 G → Deg3ThreeEC G →
      (Finset.univ.filter fun x : V => G.deg Finset.univ x = 2).card = k →
      C_rat G ≤ 3 / 4 + (((Finset.univ.filter fun x : V => G.deg Finset.univ x = 3).card : ℚ) - 2) / 16 := by
  intro k
  induction k with
  | zero =>
    intro V E _ _ _ _ G _ h23 h3 hk
    have hreg : IsRegular G 3 := fun v => by
      rcases h23 v with h2 | h3v
      · have hm : v ∈ Finset.univ.filter fun x : V => G.deg Finset.univ x = 2 := mem_filter.mpr ⟨mem_univ _, h2⟩
        have hpos := card_pos.mpr ⟨v, hm⟩; omega
      · exact h3v
    have hfilt3 : (Finset.univ.filter fun x : V => G.deg Finset.univ x = 3) = Finset.univ := by
      ext x; simp [hreg x]
    have hV2 : 2 ≤ Fintype.card V := by
      have h1 := h3.1; rw [hfilt3, card_univ] at h1; exact h1
    have h3ec : IsKEdgeConnected G 3 := fun S hSne hSnu => by
      obtain ⟨x, hxS⟩ := hSne
      have hex_out : ∃ y : V, y ∉ S := by
        by_contra! hall; exact hSnu (Finset.eq_univ_of_forall hall)
      obtain ⟨y, hyS⟩ := hex_out
      exact h3.2 S ⟨x, hxS, hreg x⟩ ⟨y, hyS, hreg y⟩
    rw [hfilt3, card_univ]
    exact C_rat_le_of_cubic_3ec G hV2 hreg h3ec
  | succ k ih =>
    intro V E _ _ _ _ G hconn h23 h3 hk
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (Finset.univ.filter fun x : V => G.deg Finset.univ x = 2).card by omega)
    have hdw : G.deg Finset.univ w = 2 := (mem_filter.mp hw).2
    obtain ⟨V', E', _, _, _, _, G', hconn', h23', h3', hcard3, hcard2, hCeq⟩ :=
      suppress_one_deg2_step G hconn h23 h3 w hdw
    rw [← hCeq, ← hcard3]
    exact ih G' hconn' h23' h3' (by omega)

end Deg2Suppression

/-! ## Section 2: Hexagon Separator Uniqueness & 5-Row Cut Table -/

section HexagonExclusion

variable {Q_V Q_E : Type*} [Fintype Q_V] [Fintype Q_E] [DecidableEq Q_V] [DecidableEq Q_E]

/-- In a 5-edge-connected multigraph `Q`, deleting any vertex `x` of degree `≤ 6` leaves a
connected graph `Q - x`. -/
theorem deleteVertex_connected_of_fiveEC (Q : Coset.Multigraph Q_V Q_E)
    (h5 : IsKEdgeConnected Q 5) (x : Q_V) (hdx : Q.deg Finset.univ x ≤ 6) :
    (Q.deleteVertex x).Connected := by
  intro a b
  let H := Q.deleteVertex x
  let K : Finset (Coset.Multigraph.delVert x) := Finset.univ.filter fun z => (H.toSimpleGraph Finset.univ).Reachable a z
  have haK : a ∈ K := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl a⟩
  have hK_univ : K = Finset.univ := by
    by_contra hne
    have hKc_ne : (Finset.univ \ K).Nonempty := by
      rw [Finset.sdiff_nonempty]; intro hsub
      exact hne (Finset.eq_univ_of_forall fun z => hsub (mem_univ z))
    let S₁ : Finset Q_V := K.image Subtype.val
    let S₂ : Finset Q_V := (Finset.univ \ K).image Subtype.val
    have hx1 : x ∉ S₁ := fun h => by rcases mem_image.mp h with ⟨z, _, hz⟩; exact z.2 hz
    have hx2 : x ∉ S₂ := fun h => by rcases mem_image.mp h with ⟨z, _, hz⟩; exact z.2 hz
    have h1_cut := h5 S₁ (Finset.Nonempty.image ⟨a, haK⟩ _) (fun hall => hx1 (hall ▸ mem_univ x))
    have h2_cut := h5 S₂ (hKc_ne.image _) (fun hall => hx2 (hall ▸ mem_univ x))
    -- Every edge in `Q.edgesCut S₁` and `Q.edgesCut S₂` must be in `Q.starAt x`, and they are disjoint!
    have hno_cross : ∀ e : Q_E, ¬ ((Q.u e ∈ S₁ ∧ Q.v e ∈ S₂) ∨ (Q.u e ∈ S₂ ∧ Q.v e ∈ S₁)) := by
      intro e hc
      have hu : Q.u e ≠ x := by rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> intro h <;> [exact hx1 (h ▸ h1); exact hx2 (h ▸ h1)]
      have hv : Q.v e ≠ x := by rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩ <;> intro h <;> [exact hx2 (h ▸ h2); exact hx1 (h ▸ h2)]
      have hadj : (H.toSimpleGraph Finset.univ).Adj ⟨Q.u e, hu⟩ ⟨Q.v e, hv⟩ :=
        ⟨⟨e, ⟨hu, hv⟩⟩, mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
      rcases hc with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
      · rcases mem_image.mp hu1 with ⟨z₁, hz₁, hval1⟩
        rcases mem_image.mp hv2 with ⟨z₂, hz₂, hval2⟩
        have hz1' : z₁ = ⟨Q.u e, hu⟩ := Subtype.ext hval1
        have hz2' : z₂ = ⟨Q.v e, hv⟩ := Subtype.ext hval2
        rw [hz1'] at hz₁; rw [hz2'] at hz₂
        exact (mem_sdiff.mp hz₂).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz₁).2.trans hadj.reachable⟩)
      · rcases mem_image.mp hu2 with ⟨z₂, hz₂, hval2⟩
        rcases mem_image.mp hv1 with ⟨z₁, hz₁, hval1⟩
        have hz1' : z₁ = ⟨Q.v e, hv⟩ := Subtype.ext hval1
        have hz2' : z₂ = ⟨Q.u e, hu⟩ := Subtype.ext hval2
        rw [hz1'] at hz₁; rw [hz2'] at hz₂
        exact (mem_sdiff.mp hz₂).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz₁).2.trans hadj.symm.reachable⟩)
    have hdisj_S : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
      rcases mem_image.mp h1 with ⟨z₁, hz₁, rfl⟩
      rcases mem_image.mp h2 with ⟨z₂, hz₂, hv⟩
      exact (mem_sdiff.mp hz₂).2 (Subtype.ext hv.symm ▸ hz₁)
    have hcov : ∀ v : Q_V, v = x ∨ v ∈ S₁ ∨ v ∈ S₂ := fun v => by
      by_cases hv : v = x
      · exact Or.inl hv
      · by_cases hm : (⟨v, hv⟩ : Coset.Multigraph.delVert x) ∈ K
        · exact Or.inr (Or.inl (mem_image.mpr ⟨⟨v, hv⟩, hm, rfl⟩))
        · exact Or.inr (Or.inr (mem_image.mpr ⟨⟨v, hv⟩, mem_sdiff.mpr ⟨mem_univ _, hm⟩, rfl⟩))
    have hsub1 : Q.edgesCut S₁ ⊆ Q.starAt x := fun e he => by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases (mem_filter.mp he).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rcases hcov (Q.v e) with rfl | h1 | h2
        · exact Or.inr rfl
        · exact absurd h1 hv
        · exact absurd (Or.inl ⟨hu, h2⟩) (hno_cross e)
      · rcases hcov (Q.u e) with rfl | h1 | h2
        · exact Or.inl rfl
        · exact absurd h1 hu
        · exact absurd (Or.inr ⟨h2, hv⟩) (hno_cross e)
    have hsub2 : Q.edgesCut S₂ ⊆ Q.starAt x := fun e he => by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases (mem_filter.mp he).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rcases hcov (Q.v e) with rfl | h1 | h2
        · exact Or.inr rfl
        · exact absurd (Or.inr ⟨hu, h1⟩) (hno_cross e)
        · exact absurd h2 hv
      · rcases hcov (Q.u e) with rfl | h1 | h2
        · exact Or.inl rfl
        · exact absurd (Or.inl ⟨h1, hv⟩) (hno_cross e)
        · exact absurd h2 hu
    have hdisj_c : Disjoint (Q.edgesCut S₁) (Q.edgesCut S₂) := Finset.disjoint_left.mpr fun e h1 h2 => by
      rcases (mem_filter.mp h1).2 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
        rcases (mem_filter.mp h2).2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
      · exact Finset.disjoint_left.mp hdisj_S hu1 hu2
      · exact hno_cross e (Or.inl ⟨hu1, hv2⟩)
      · exact hno_cross e (Or.inr ⟨hu2, hv1⟩)
      · exact Finset.disjoint_left.mp hdisj_S hv1 hv2
    have hle := (card_le_card (union_subset hsub1 hsub2)).trans (le_of_eq (Q.card_starAt x))
    rw [card_union_of_disjoint hdisj_c] at hle
    omega
  exact (mem_filter.mp (hK_univ.symm ▸ mem_univ b)).2

/-- A 3-exit separator triple `T ⊆ Q.starAt x` for a degree-6 vertex `x` in `Q`:
there exists `y ≠ x` and a connected component `C` of `(Q - x) - y` whose incident edges from `x`
form `T` with `|T| = 3`. -/
def IsHexSeparatorTriple (Q : Coset.Multigraph Q_V Q_E) (x : Q_V) (T : Finset Q_E) : Prop :=
  T.card = 3 ∧
  ∃ (y : Coset.Multigraph.delVert x) (c : (((Q.deleteVertex x).deleteVertex y).toSimpleGraph Finset.univ).ConnectedComponent),
    T = (Q.starAt x).filter fun e =>
      ∃ (hz : (if Q.u e = x then Q.v e else Q.u e) ≠ x)
        (hy : (⟨if Q.u e = x then Q.v e else Q.u e, hz⟩ : Coset.Multigraph.delVert x) ≠ y),
        (((Q.deleteVertex x).deleteVertex y).toSimpleGraph Finset.univ).connectedComponentMk ⟨⟨_, hz⟩, hy⟩ = c

/-- **Hexagon Opposite-Pair Uniqueness (`hexagon_excluded_pair_unique`, Paper §9.2)**:
In a 5-edge-connected multigraph `Q`, any two 3-exit separator triples `T₁, T₂` of a degree-6
vertex `x` induce the SAME unordered `3 + 3` split of `Q.starAt x` (`T₁ = T₂` or
`T₂ = Q.starAt x \ T₁`)! -/
theorem hexagon_excluded_pair_unique (Q : Coset.Multigraph Q_V Q_E)
    (h5 : IsKEdgeConnected Q 5) (x : Q_V) (hdx : Q.deg Finset.univ x = 6)
    {T₁ T₂ : Finset Q_E} (hT₁ : IsHexSeparatorTriple Q x T₁) (hT₂ : IsHexSeparatorTriple Q x T₂) :
    T₁ = T₂ ∨ T₂ = Q.starAt x \ T₁ := by
  let H := Q.deleteVertex x
  have hHconn : H.Connected := deleteVertex_connected_of_fiveEC Q h5 x (by omega)
  rcases hT₁ with ⟨hT1_card, y₁, c₁, rfl⟩
  rcases hT₂ with ⟨hT2_card, y₂, c₂, rfl⟩
  -- View `C₁, C₂` as subsets of `Coset.Multigraph.delVert x`!
  let C₁ : Finset (Coset.Multigraph.delVert x) := Finset.univ.filter fun z =>
    ∃ hz : z ≠ y₁, ((H.deleteVertex y₁).toSimpleGraph Finset.univ).connectedComponentMk ⟨z, hz⟩ = c₁
  let C₂ : Finset (Coset.Multigraph.delVert x) := Finset.univ.filter fun z =>
    ∃ hz : z ≠ y₂, ((H.deleteVertex y₂).toSimpleGraph Finset.univ).connectedComponentMk ⟨z, hz⟩ = c₂
  -- Helper: any component `C` of `H - y` is connected in `H` avoiding `y`, and has NO edge to `(V(H) \ {y}) \ C`!
  have hC_step : ∀ (y : Coset.Multigraph.delVert x) (c : ((H.deleteVertex y).toSimpleGraph Finset.univ).ConnectedComponent)
      (a b : Coset.Multigraph.delVert x) (hay : a ≠ y) (hby : b ≠ y), (H.toSimpleGraph Finset.univ).Adj a b →
      (((H.deleteVertex y).toSimpleGraph Finset.univ).connectedComponentMk ⟨a, hay⟩ = c ↔
       ((H.deleteVertex y).toSimpleGraph Finset.univ).connectedComponentMk ⟨b, hby⟩ = c) := by
    intro y c a b hay hby ⟨e, _, hpair⟩
    have hu : H.u e ≠ y := by rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h1.symm ▸ hay; exact h1.symm ▸ hby]
    have hv : H.v e ≠ y := by rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h2.symm ▸ hby; exact h2.symm ▸ hay]
    have hadj : ((H.deleteVertex y).toSimpleGraph Finset.univ).Adj ⟨a, hay⟩ ⟨b, hby⟩ := by
      refine ⟨⟨e, ⟨hu, hv⟩⟩, mem_univ _, ?_⟩
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    have hmk := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rw [hmk]
  -- Helper: every component `C` of `H - y` has a vertex adjacent in `H` to `y` (by `hHconn`)!
  have hC_adj_y : ∀ (y : Coset.Multigraph.delVert x) (c : ((H.deleteVertex y).toSimpleGraph Finset.univ).ConnectedComponent),
      ∃ z : Coset.Multigraph.delVert x, (∃ hz : z ≠ y, ((H.deleteVertex y).toSimpleGraph Finset.univ).connectedComponentMk ⟨z, hz⟩ = c) ∧
        (H.toSimpleGraph Finset.univ).Adj z y := by
    intro y c
    let S : Finset (Coset.Multigraph.delVert x) := Finset.univ.filter fun z =>
      ∃ hz : z ≠ y, ((H.deleteVertex y).toSimpleGraph Finset.univ).connectedComponentMk ⟨z, hz⟩ = c
    have hSne : S.Nonempty := ⟨c.out.1, mem_filter.mpr ⟨mem_univ _, c.out.2, c.out_eq⟩⟩
    have hyS : y ∉ S := fun hm => (mem_filter.mp hm).2.1 rfl
    obtain ⟨z₀, hz₀⟩ := hSne
    obtain ⟨e, _, heCut⟩ := exists_edge_cut_of_reachable H hz₀ hyS (hHconn z₀ y)
    have hadj : (H.toSimpleGraph Finset.univ).Adj (H.u e) (H.v e) := ⟨e, mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hvy : H.v e = y := by
        by_contra hne
        obtain ⟨hu_ne, hu_c⟩ := (mem_filter.mp hu).2
        exact hv (mem_filter.mpr ⟨mem_univ _, hne, (hC_step y c (H.u e) (H.v e) hu_ne hne hadj).mp hu_c⟩)
      exact ⟨H.u e, (mem_filter.mp hu).2, hvy ▸ hadj⟩
    · have huy : H.u e = y := by
        by_contra hne
        obtain ⟨hv_ne, hv_c⟩ := (mem_filter.mp hv).2
        exact hu (mem_filter.mpr ⟨mem_univ _, hne, (hC_step y c (H.v e) (H.u e) hv_ne hne hadj.symm).mp hv_c⟩)
      exact ⟨H.v e, (mem_filter.mp hv).2, huy ▸ hadj.symm⟩
  -- Helper: if `S` is a component of `H - y` and `y' ∉ S`, and some vertex `u ∈ S` connects in `H - y'` to `C'`, then `S ⊆ C'`!
  have hcomp_propagate : ∀ (y₁' y₂' : Coset.Multigraph.delVert x)
      (c₁' : ((H.deleteVertex y₁').toSimpleGraph Finset.univ).ConnectedComponent)
      (c₂' : ((H.deleteVertex y₂').toSimpleGraph Finset.univ).ConnectedComponent),
      let S₁ := Finset.univ.filter fun z => ∃ hz : z ≠ y₁', ((H.deleteVertex y₁').toSimpleGraph Finset.univ).connectedComponentMk ⟨z, hz⟩ = c₁'
      let S₂ := Finset.univ.filter fun z => ∃ hz : z ≠ y₂', ((H.deleteVertex y₂').toSimpleGraph Finset.univ).connectedComponentMk ⟨z, hz⟩ = c₂'
      y₂' ∉ S₁ → (∃ u ∈ S₁, u ∈ S₂) → S₁ ⊆ S₂ := by
    intro y₁' y₂' c₁' c₂' S₁ S₂ hy2not ⟨u, hu1, hu2⟩ z hz1
    obtain ⟨hu_ne1, hu_c1⟩ := (mem_filter.mp hu1).2
    obtain ⟨hz_ne1, hz_c1⟩ := (mem_filter.mp hz1).2
    have hr : ((H.deleteVertex y₁').toSimpleGraph Finset.univ).Reachable ⟨u, hu_ne1⟩ ⟨z, hz_ne1⟩ :=
      SimpleGraph.ConnectedComponent.exact (hu_c1.trans hz_c1.symm)
    obtain ⟨wk⟩ := hr
    -- Walk in `H - y₁'` stays inside `S₁`, hence avoids `y₂'`, hence stays inside `S₂`!
    suffices ∀ {p q : Coset.Multigraph.delVert y₁'}, ((H.deleteVertex y₁').toSimpleGraph Finset.univ).Walk p q →
        p.1 ∈ S₁ → p.1 ∈ S₂ → q.1 ∈ S₂ from this wk hu1 hu2
    intro p q wk'
    induction wk' with
    | nil => intro _ hp2; exact hp2
    | @cons p q r hadj _ ih =>
      intro hp1 hp2
      have hq1 : q.1 ∈ S₁ := by
        obtain ⟨_, hp_c1⟩ := (mem_filter.mp hp1).2
        exact mem_filter.mpr ⟨mem_univ _, q.2, (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hp_c1⟩
      have hq_ne2 : q.1 ≠ y₂' := fun h => hy2not (h ▸ hq1)
      have hp_ne2 : p.1 ≠ y₂' := fun h => hy2not (h ▸ hp1)
      have hadjH : (H.toSimpleGraph Finset.univ).Adj p.1 q.1 := by
        rcases hadj with ⟨e, _, hpair⟩
        refine ⟨e.1, mem_univ _, ?_⟩
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      obtain ⟨_, hp_c2⟩ := (mem_filter.mp hp2).2
      have hq2 : q.1 ∈ S₂ :=
        mem_filter.mpr ⟨mem_univ _, hq_ne2, (hC_step y₂' c₂' p.1 q.1 hp_ne2 hq_ne2 hadjH).mp hp_c2⟩
      exact ih hq1 hq2
  -- Establish the 4-way trichotomy on `(C₁, C₂)`: `Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ ∨ C₁ ∪ C₂ = univ`!
  have htrich : Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ ∨ C₁ ∪ C₂ = Finset.univ := by
    by_cases h12 : y₂ ∈ C₁
    · by_cases h21 : y₁ ∈ C₂
      · -- Both `y₂ ∈ C₁` and `y₁ ∈ C₂`: prove `C₁ ∪ C₂ = univ`!
        right; right; right
        ext w; simp only [mem_union, mem_univ, iff_true]
        by_cases hw1 : w = y₁
        · exact Or.inr (hw1 ▸ h21)
        · by_cases hwC1 : w ∈ C₁
          · exact Or.inl hwC1
          · -- Look at the component `cw` of `w` in `H - y₁`: disjoint from `C₁`, so `y₂ ∉ S_w`,
            -- and `S_w` has a neighbor of `y₁ ∈ C₂` avoiding `y₂`, so `S_w ⊆ C₂`, hence `w ∈ C₂`!
            right
            let cw := ((H.deleteVertex y₁).toSimpleGraph Finset.univ).connectedComponentMk ⟨w, hw1⟩
            let Sw : Finset (Coset.Multigraph.delVert x) := Finset.univ.filter fun z =>
              ∃ hz : z ≠ y₁, ((H.deleteVertex y₁).toSimpleGraph Finset.univ).connectedComponentMk ⟨z, hz⟩ = cw
            have hy2_not_Sw : y₂ ∉ Sw := by
              intro hm
              obtain ⟨hy2_ne1, hy2_cw⟩ := (mem_filter.mp hm).2
              obtain ⟨_, hy2_c1⟩ := (mem_filter.mp h12).2
              exact hwC1 (mem_filter.mpr ⟨mem_univ _, hw1, hy2_cw.symm.trans hy2_c1⟩)
            obtain ⟨z, hzSw, hz_adj⟩ := hC_adj_y y₁ cw
            have hz_in_Sw : z ∈ Sw := mem_filter.mpr ⟨mem_univ _, hzSw⟩
            have hz_ne2 : z ≠ y₂ := fun h => hy2_not_Sw (h ▸ hz_in_Sw)
            obtain ⟨hy1_ne2, hy1_c2⟩ := (mem_filter.mp h21).2
            have hz_in_C2 : z ∈ C₂ :=
              mem_filter.mpr ⟨mem_univ _, hz_ne2, (hC_step y₂ c₂ z y₁ hz_ne2 hy1_ne2 hz_adj).mpr hy1_c2⟩
            exact hcomp_propagate y₁ y₂ cw c₂ hy2_not_Sw ⟨z, hz_in_Sw, hz_in_C2⟩
              (mem_filter.mpr ⟨mem_univ _, hw1, rfl⟩)
      · -- `y₂ ∈ C₁` and `y₁ ∉ C₂`: `C₂` has a neighbor of `y₂ ∈ C₁` avoiding `y₁`, so `C₂ ⊆ C₁`!
        right; right; left
        obtain ⟨z, hzC2, hz_adj⟩ := hC_adj_y y₂ c₂
        have hz_in_C2 : z ∈ C₂ := mem_filter.mpr ⟨mem_univ _, hzC2⟩
        have hz_ne1 : z ≠ y₁ := fun h => h21 (h ▸ hz_in_C2)
        obtain ⟨hy2_ne1, hy2_c1⟩ := (mem_filter.mp h12).2
        have hz_in_C1 : z ∈ C₁ :=
          mem_filter.mpr ⟨mem_univ _, hz_ne1, (hC_step y₁ c₁ z y₂ hz_ne1 hy2_ne1 hz_adj).mpr hy2_c1⟩
        exact hcomp_propagate y₂ y₁ c₂ c₁ h21 ⟨z, hz_in_C2, hz_in_C1⟩
    · by_cases h21 : y₁ ∈ C₂
      · -- `y₂ ∉ C₁` and `y₁ ∈ C₂`: symmetric, `C₁ ⊆ C₂`!
        right; left
        obtain ⟨z, hzC1, hz_adj⟩ := hC_adj_y y₁ c₁
        have hz_in_C1 : z ∈ C₁ := mem_filter.mpr ⟨mem_univ _, hzC1⟩
        have hz_ne2 : z ≠ y₂ := fun h => h12 (h ▸ hz_in_C1)
        obtain ⟨hy1_ne2, hy1_c2⟩ := (mem_filter.mp h21).2
        have hz_in_C2 : z ∈ C₂ :=
          mem_filter.mpr ⟨mem_univ _, hz_ne2, (hC_step y₂ c₂ z y₁ hz_ne2 hy1_ne2 hz_adj).mpr hy1_c2⟩
        exact hcomp_propagate y₁ y₂ c₁ c₂ h12 ⟨z, hz_in_C1, hz_in_C2⟩
      · -- Neither `y₂ ∈ C₁` nor `y₁ ∈ C₂`: either `Disjoint C₁ C₂` or `C₁ ⊆ C₂`!
        by_cases hd : Disjoint C₁ C₂
        · exact Or.inl hd
        · rw [Finset.not_disjoint_iff] at hd
          exact Or.inr (Or.inl (hcomp_propagate y₁ y₂ c₁ c₂ h12 hd))
  -- Translate `htrich` directly to `T₁, T₂ ⊆ Q.starAt x` (`|T₁| = |T₂| = 3`, `|Q.starAt x| = 6`)!
  let T₁' := (Q.starAt x).filter fun e =>
    ∃ (hz : (if Q.u e = x then Q.v e else Q.u e) ≠ x)
      (hy : (⟨if Q.u e = x then Q.v e else Q.u e, hz⟩ : Coset.Multigraph.delVert x) ≠ y₁),
      (((Q.deleteVertex x).deleteVertex y₁).toSimpleGraph Finset.univ).connectedComponentMk ⟨⟨_, hz⟩, hy⟩ = c₁
  let T₂' := (Q.starAt x).filter fun e =>
    ∃ (hz : (if Q.u e = x then Q.v e else Q.u e) ≠ x)
      (hy : (⟨if Q.u e = x then Q.v e else Q.u e, hz⟩ : Coset.Multigraph.delVert x) ≠ y₂),
      (((Q.deleteVertex x).deleteVertex y₂).toSimpleGraph Finset.univ).connectedComponentMk ⟨⟨_, hz⟩, hy⟩ = c₂
  have hT1'_card : T₁'.card = 3 := hT1_card
  have hT2'_card : T₂'.card = 3 := hT2_card
  change T₁' = T₂' ∨ T₂' = Q.starAt x \ T₁'
  have hstar6 : (Q.starAt x).card = 6 := by rw [Q.card_starAt x]; exact hdx
  have hT1_sub : T₁' ⊆ Q.starAt x := filter_subset _ _
  have hT2_sub : T₂' ⊆ Q.starAt x := filter_subset _ _
  have hmem_T1 : ∀ e ∈ Q.starAt x, ∀ hz : (if Q.u e = x then Q.v e else Q.u e) ≠ x,
      e ∈ T₁' ↔ (⟨if Q.u e = x then Q.v e else Q.u e, hz⟩ : Coset.Multigraph.delVert x) ∈ C₁ := fun e he hz => by
    simp only [T₁', C₁, mem_filter, mem_univ, true_and, he]
    exact ⟨fun ⟨_, hy, hc⟩ => ⟨hy, hc⟩, fun ⟨hy, hc⟩ => ⟨hz, hy, hc⟩⟩
  have hmem_T2 : ∀ e ∈ Q.starAt x, ∀ hz : (if Q.u e = x then Q.v e else Q.u e) ≠ x,
      e ∈ T₂' ↔ (⟨if Q.u e = x then Q.v e else Q.u e, hz⟩ : Coset.Multigraph.delVert x) ∈ C₂ := fun e he hz => by
    simp only [T₂', C₂, mem_filter, mem_univ, true_and, he]
    exact ⟨fun ⟨_, hy, hc⟩ => ⟨hy, hc⟩, fun ⟨hy, hc⟩ => ⟨hz, hy, hc⟩⟩
  have hoth_ne : ∀ e ∈ Q.starAt x, (if Q.u e = x then Q.v e else Q.u e) ≠ x := fun e _ => by
    split_ifs with hu
    · exact fun hv => Q.loopless e (hu.trans hv.symm)
    · exact hu
  rcases htrich with hdisj | hsub12 | hsub21 | hun
  · right
    have hdisjT : Disjoint T₁' T₂' := Finset.disjoint_left.mpr fun e h1 h2 => by
      have he := hT1_sub h1
      exact Finset.disjoint_left.mp hdisj ((hmem_T1 e he (hoth_ne e he)).mp h1) ((hmem_T2 e he (hoth_ne e he)).mp h2)
    have hsub : T₂' ⊆ Q.starAt x \ T₁' := fun e he => mem_sdiff.mpr ⟨hT2_sub he, Finset.disjoint_right.mp hdisjT he⟩
    have hc : (Q.starAt x \ T₁').card = 3 := by rw [card_sdiff, Finset.inter_eq_left.mpr hT1_sub, hstar6]; omega
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · left
    have hsub : T₁' ⊆ T₂' := fun e he => by
      have hes := hT1_sub he
      exact (hmem_T2 e hes (hoth_ne e hes)).mpr (hsub12 ((hmem_T1 e hes (hoth_ne e hes)).mp he))
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · left
    have hsub : T₂' ⊆ T₁' := fun e he => by
      have hes := hT2_sub he
      exact (hmem_T1 e hes (hoth_ne e hes)).mpr (hsub21 ((hmem_T2 e hes (hoth_ne e hes)).mp he))
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  · right
    -- `T₁' ∪ T₂' = Q.starAt x`, and `|T₁'| = |T₂'| = 3`, `|Q.starAt x| = 6`, so `T₁'` and `T₂'` are disjoint!
    have hunT : T₁' ∪ T₂' = Q.starAt x := by
      ext e; simp only [mem_union]
      constructor
      · rintro (h | h) <;> [exact hT1_sub h; exact hT2_sub h]
      · intro he
        have hm : (⟨if Q.u e = x then Q.v e else Q.u e, hoth_ne e he⟩ : Coset.Multigraph.delVert x) ∈ C₁ ∪ C₂ :=
          hun.symm ▸ mem_univ _
        rcases mem_union.mp hm with h1 | h2
        · exact Or.inl ((hmem_T1 e he (hoth_ne e he)).mpr h1)
        · exact Or.inr ((hmem_T2 e he (hoth_ne e he)).mpr h2)
    have hcard_un := card_union_add_card_inter T₁' T₂'
    rw [hunT, hstar6] at hcard_un
    have hinter0 : T₁' ∩ T₂' = ∅ := card_eq_zero.mp (by omega)
    have hdisjT : Disjoint T₁' T₂' := Finset.disjoint_iff_inter_eq_empty.mpr hinter0
    have hsub : T₂' ⊆ Q.starAt x \ T₁' := fun e he => mem_sdiff.mpr ⟨hT2_sub he, Finset.disjoint_right.mp hdisjT he⟩
    have hc : (Q.starAt x \ T₁').card = 3 := by rw [card_sdiff, Finset.inter_eq_left.mpr hT1_sub, hstar6]; omega
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- **5-Row Cut Table Arithmetic (`two_split_groups_table_omega`, Paper §9.2)**:
One `omega` call solves all 5 rows of the `(d_x, d_y, b)` table for two split marked groups
with nonempty intact unions `S, T` on both sides! -/
lemma two_split_groups_table_omega
    {dx dy b ix iy jx jy bS bT : ℕ}
    (hdx : dx = 5 ∨ dx = 6) (hdy : dy = 5 ∨ dy = 6)
    (hb : bS + bT = b)
    (hS5 : 5 ≤ ix + iy) (hT5 : 5 ≤ jx + jy)
    (hcolx : ix + jx + b = dx) (hcoly : iy + jy + b = dy)
    (hSx : 5 + ix ≤ dx + iy) (hSy : 5 + iy ≤ dy + ix)
    (hTx : 5 + jx ≤ dx + jy) (_hTy : 5 + jy ≤ dy + jx) :
    b ≤ 1 ∧
    ((dx = 6 ∧ ix + bS = 3 ∧ jx + bT = 3 ∧ (ix = 3 ∨ jx = 3)) ∨
     (dy = 6 ∧ iy + bS = 3 ∧ jy + bT = 3 ∧ (iy = 3 ∨ jy = 3))) := by
  omega

end HexagonExclusion

/-! ## Section 3: Five `decide` Deletion-Loss Tables & Single-Circuit Loss Bound -/

section SingleCircuitDeletion

/-- Prefix-parity completion `C₀(mask)` on a `k`-cycle: edge `i` (`i < k - 1`) belongs to
`C₀(mask)` iff the popcount of `mask` on `{0, ..., i}` is odd. -/
def cycleC0Edge (k mask i : ℕ) : Bool :=
  i + 1 < k && (((List.range (i + 1)).filter fun j => mask.testBit j).length % 2 == 1)

/-- Number of bits `< k` set in `mask`. -/
def maskPopcount (k mask : ℕ) : ℕ :=
  ((List.range k).filter fun j => mask.testBit j).length

/-- Pointwise loss weight for a single even terminal mask `mask` on a `k`-cycle with eligible
edge indices `elig`:
- `pop = 0`: `+elig.length` (from `c_+(C₁) - c_+(C₀) = 1`, weight `L - 0 = L`),
- `pop = 4`: `|2 * |elig ∩ C₀| - elig.length|` (from `|c_+(C₁) - c_+(C₀)| ≤ 1`),
- `pop = 2` (diff `= 0`) or `pop = 6` (weight `= 0`): `0`. -/
def eligMaskLoss (k : ℕ) (elig : List ℕ) (mask : ℕ) : ℕ :=
  let pop := maskPopcount k mask
  if pop == 0 then elig.length
  else if pop == 4 then
    let c0 := (elig.filter fun i => cycleC0Edge k mask i).length
    Int.natAbs ((2 * (c0 : ℤ)) - (elig.length : ℤ))
  else 0

/-- Total numerator sum over all even terminal masks `mask < 2^k`. -/
def totalEligMaskLoss (k : ℕ) (elig : List ℕ) : ℕ :=
  (((List.range (2 ^ k)).filter fun m => maskPopcount k m % 2 == 0).map
    (eligMaskLoss k elig)).sum

/-- Pure-kernel `decide` verification of all 5 single-circuit deletion-loss tables
(Section 9.2):
- Pentagon (5/5): `10 / (5 * 32) = 1/16`
- Hexagon unrestricted (6/6): `24 / (6 * 64) = 1/16 ≤ 3/32`
- Hexagon excluding any opposite pair `{0,3}`, `{1,4}`, `{2,5}` (4/6): `24 / (4 * 64) = 3/32`
- Petal 4-cycle (2/4): `2 / (2 * 16) = 1/16`
- Petal 5-cycle (2/5): `4 / (2 * 32) = 1/16`. -/
theorem loss_table_pentagon : totalEligMaskLoss 5 [0, 1, 2, 3, 4] = 10 := by decide
theorem loss_table_hexagon_all : totalEligMaskLoss 6 [0, 1, 2, 3, 4, 5] = 24 := by decide
theorem loss_table_hexagon_excl03 : totalEligMaskLoss 6 [1, 2, 4, 5] = 24 := by decide
theorem loss_table_hexagon_excl14 : totalEligMaskLoss 6 [0, 2, 3, 5] = 24 := by decide
theorem loss_table_hexagon_excl25 : totalEligMaskLoss 6 [0, 1, 3, 4] = 24 := by decide
theorem loss_table_petal4 : totalEligMaskLoss 4 [0, 1] = 2 := by decide
theorem loss_table_petal5 : totalEligMaskLoss 5 [1, 2] = 4 := by decide

/-- Bitmask decoding `ℕ → Finset (Fin k)`. -/
def maskToFinset (k mask : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j => mask.testBit j.val = true

/-- Bitmask encoding `Finset (Fin k) → ℕ`. -/
def finsetToMask {k : ℕ} (W : Finset (Fin k)) : ℕ :=
  ∑ j ∈ W, 2 ^ j.val

private lemma finsetToMask_lt {k : ℕ} (W : Finset (Fin k)) : finsetToMask W < 2 ^ k := by
  have hle : finsetToMask W ≤ ∑ j : Fin k, 2 ^ j.val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum : ∀ n : ℕ, ∑ j : Fin n, 2 ^ j.val = 2 ^ n - 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have := hsum k
  omega

private lemma testBit_eq_false_of_lt_pow {m r : ℕ} (h : m < 2 ^ r) : m.testBit r = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  rfl

private lemma testBit_two_pow_add_of_lt {n b r : ℕ} (hb : b < 2 ^ n) :
    (2 ^ n + b).testBit r = if r = n then true else b.testBit r := by
  split_ifs with hrn
  · subst hrn; rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (2 ^ r + b) / 2 ^ r = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos r), Nat.div_eq_of_lt hb]
    rw [hdiv]; rfl
  · rcases lt_or_gt_of_ne hrn with hlt | hgt
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ n = 2 ^ r * (2 * 2 ^ (n - r - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hdiv : (2 ^ n + b) / 2 ^ r = 2 * 2 ^ (n - r - 1) + b / 2 ^ r := by
        rw [hpow, Nat.mul_add_div (Nat.two_pow_pos r)]
      rw [hdiv, Nat.mul_add_mod]
    · have h1 : 2 ^ n + b < 2 ^ r := by
        have h2 : 2 ^ (n + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      have h2 : b < 2 ^ r := by omega
      rw [testBit_eq_false_of_lt_pow h1, testBit_eq_false_of_lt_pow h2]

private lemma testBit_finsetToMask_all :
    ∀ (k : ℕ) (W : Finset (Fin k)) (r : ℕ),
      (finsetToMask W).testBit r = decide (∃ j ∈ W, j.val = r) := by
  intro k
  induction k with
  | zero =>
    intro W r
    have hWe : W = ∅ := Subsingleton.elim W ∅
    subst hWe; simp [finsetToMask]
  | succ k ih =>
    intro W r
    let W' : Finset (Fin k) := Finset.univ.filter fun j => j.castSucc ∈ W
    have hsum_split : finsetToMask W =
        (if Fin.last k ∈ W then 2 ^ k else 0) + finsetToMask W' := by
      unfold finsetToMask
      have hind : ∀ {n : ℕ} (S : Finset (Fin n)),
          ∑ j ∈ S, 2 ^ j.val = ∑ j : Fin n, if j ∈ S then 2 ^ j.val else 0 := fun S => by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hind W, hind W', Fin.sum_univ_castSucc]
      simp only [W', Fin.val_castSucc, Fin.val_last, mem_filter, mem_univ, true_and]
      ring
    rw [hsum_split]
    split_ifs with hlast
    · rw [testBit_two_pow_add_of_lt (finsetToMask_lt W'), ih W' r]
      split_ifs with hrk
      · symm; rw [decide_eq_true_iff]
        exact ⟨Fin.last k, hlast, hrk.symm⟩
      · congr 1; apply propext
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j.castSucc, (mem_filter.mp hj).2, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          have hne : j ≠ Fin.last k := fun h => hrk (by rw [h]; rfl)
          have hlt : j.val < k := by have := Fin.val_ne_of_ne hne; dsimp [Fin.last] at this; omega
          exact ⟨⟨j.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, by convert hj using 1; exact Fin.ext rfl⟩, rfl⟩
    · rw [zero_add, ih W' r]; congr 1; apply propext
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j.castSucc, (mem_filter.mp hj).2, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hne : j ≠ Fin.last k := fun h => hlast (h ▸ hj)
        have hlt : j.val < k := by have := Fin.val_ne_of_ne hne; dsimp [Fin.last] at this; omega
        exact ⟨⟨j.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, by convert hj using 1; exact Fin.ext rfl⟩, rfl⟩

private lemma testBit_finsetToMask {k : ℕ} (W : Finset (Fin k)) (j : Fin k) :
    (finsetToMask W).testBit j.val = decide (j ∈ W) := by
  rw [testBit_finsetToMask_all k W j.val]
  by_cases hj : j ∈ W
  · simp only [hj, decide_true, decide_eq_true_iff]; exact ⟨j, hj, rfl⟩
  · have hno : ¬ ∃ i ∈ W, i.val = j.val := fun ⟨i, hi, hij⟩ => hj (Fin.ext hij ▸ hi)
    simp [hj, hno]

private lemma maskToFinset_finsetToMask {k : ℕ} (W : Finset (Fin k)) :
    maskToFinset k (finsetToMask W) = W := by
  ext j
  simp only [maskToFinset, mem_filter, mem_univ, true_and, testBit_finsetToMask, decide_eq_true_eq]

private lemma finsetToMask_maskToFinset {k m : ℕ} (hm : m < 2 ^ k) :
    finsetToMask (maskToFinset k m) = m := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_finsetToMask_all]
  by_cases hr : r < k
  · simp only [maskToFinset, mem_filter, mem_univ, true_and]
    cases htb : m.testBit r
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro j hj hjr; rw [hjr, htb] at hj; cases hj
    · simp only [decide_eq_true_iff]
      exact ⟨⟨r, hr⟩, htb, rfl⟩
  · have hm0 : m.testBit r = false :=
      testBit_eq_false_of_lt_pow (hm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hm0]
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro j _ hj; omega

private lemma maskPopcount_finsetToMask {k : ℕ} (W : Finset (Fin k)) :
    maskPopcount k (finsetToMask W) = W.card := by
  unfold maskPopcount
  have hnodup : ((List.range k).filter fun j => (finsetToMask W).testBit j).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun n hn => ⟨n, by
      have h1 := List.mem_toFinset.mp hn
      exact List.mem_range.mp (List.mem_filter.mp h1).1⟩) ?_ ?_ ?_
  · intro n hn
    have h1 := List.mem_filter.mp (List.mem_toFinset.mp hn)
    have hlt : n < k := List.mem_range.mp h1.1
    have htb : (finsetToMask W).testBit (⟨n, hlt⟩ : Fin k).val = true := h1.2
    rw [testBit_finsetToMask, decide_eq_true_iff] at htb
    exact htb
  · intro n₁ _ n₂ _ heq; exact congrArg Fin.val heq
  · intro j hj
    refine ⟨j.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt, ?_⟩), Fin.ext rfl⟩
    rw [testBit_finsetToMask, decide_eq_true_iff]; exact hj

private lemma cycleC0Edge_finsetToMask {k : ℕ} (W : Finset (Fin k)) (i : Fin k) :
    cycleC0Edge k (finsetToMask W) i.val = true ↔
      i.val + 1 < k ∧ Odd (W.filter fun j => j.val ≤ i.val).card := by
  unfold cycleC0Edge
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← Nat.odd_iff]
  have hcard : ((List.range (i.val + 1)).filter fun j => (finsetToMask W).testBit j).length =
      (W.filter fun j => j.val ≤ i.val).card := by
    have hnodup : ((List.range (i.val + 1)).filter fun j => (finsetToMask W).testBit j).Nodup :=
      (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun n hn => ⟨n, by
        have hlt := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hn)).1
        omega⟩) ?_ ?_ ?_
    · intro n hn
      have h1 := List.mem_filter.mp (List.mem_toFinset.mp hn)
      have hlt : n < i.val + 1 := List.mem_range.mp h1.1
      have hnk : n < k := by omega
      have htb : (finsetToMask W).testBit (⟨n, hnk⟩ : Fin k).val = true := h1.2
      rw [testBit_finsetToMask, decide_eq_true_iff] at htb
      exact mem_filter.mpr ⟨htb, by dsimp; omega⟩
    · intro n₁ _ n₂ _ heq; exact congrArg Fin.val heq
    · intro j hj
      obtain ⟨hjW, hjle⟩ := mem_filter.mp hj
      refine ⟨j.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega), by rw [testBit_finsetToMask, decide_eq_true_iff]; exact hjW⟩),
        Fin.ext rfl⟩
  rw [hcard]

private lemma sum_eligMaskLoss_eq {k : ℕ} (elig : List ℕ) :
    ∑ W ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun W => Even W.card),
      eligMaskLoss k elig (finsetToMask W) = totalEligMaskLoss k elig := by
  unfold totalEligMaskLoss
  have hnodup : ((List.range (2 ^ k)).filter fun m => maskPopcount k m % 2 == 0).Nodup :=
    (List.nodup_range).filter _
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_bij (fun W _ => finsetToMask W) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro W hW
    have hev : Even W.card := (mem_filter.mp hW).2
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (finsetToMask_lt W), ?_⟩)
    rw [maskPopcount_finsetToMask, beq_iff_eq]
    exact Nat.even_iff.mp hev
  · intro W₁ _ W₂ _ heq
    rw [← maskToFinset_finsetToMask W₁, ← maskToFinset_finsetToMask W₂, heq]
  · intro m hm
    have h1 := List.mem_filter.mp (List.mem_toFinset.mp hm)
    have hlt : m < 2 ^ k := List.mem_range.mp h1.1
    have hm_eq := finsetToMask_maskToFinset hlt
    have hev : Even (maskToFinset k m).card := by
      rw [Nat.even_iff, ← maskPopcount_finsetToMask, hm_eq]
      exact beq_iff_eq.mp h1.2
    exact ⟨maskToFinset k m, mem_filter.mpr ⟨mem_univ _, hev⟩, hm_eq⟩

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A chordless `k`-circuit inside a multigraph `H`, with every circuit vertex of total degree `3`
and connected exterior `V \ VC`. -/
structure ChordlessCircuit (H : Coset.Multigraph V E) (k : ℕ) where
  hk : k = 4 ∨ k = 5 ∨ k = 6
  vc : Fin k → V
  ec : Fin k → E
  vc_inj : Function.Injective vc
  ec_inj : Function.Injective ec
  ec_ends : ∀ i : Fin k,
    ({H.u (ec i), H.v (ec i)} : Finset V) = {vc i, vc (nextMod (by omega) i)}
  chordless : H.edgesIn (Finset.univ.image vc) = Finset.univ.image ec
  deg_three : ∀ i : Fin k, H.deg Finset.univ (vc i) = 3
  ext_conn : ∀ x y : V,
    x ∉ Finset.univ.image vc → y ∉ Finset.univ.image vc →
    (H.toSimpleGraph (H.edgesOut (Finset.univ.image vc))).Reachable x y

/-- Prefix-parity completion `C₀(W) ⊆ EC` for an even subset `W ⊆ Fin k`. -/
def ChordlessCircuit.C0 {H : Coset.Multigraph V E} {k : ℕ} (C : ChordlessCircuit H k)
    (W : Finset (Fin k)) : Finset E :=
  (Finset.univ.filter fun i : Fin k =>
    i.val + 1 < k ∧ Odd (W.filter fun j => j.val ≤ i.val).card).image C.ec

/-- Complementary completion `C₁(W) = EC \ C₀(W)`. -/
def ChordlessCircuit.C1 {H : Coset.Multigraph V E} {k : ℕ} (C : ChordlessCircuit H k)
    (W : Finset (Fin k)) : Finset E :=
  (Finset.univ.image C.ec) \ C.C0 W

private lemma ChordlessCircuit.k_ge4 {H : Coset.Multigraph V E} {k : ℕ} (C : ChordlessCircuit H k) :
    4 ≤ k := by rcases C.hk with rfl | rfl | rfl <;> omega

private lemma ChordlessCircuit.k_le6 {H : Coset.Multigraph V E} {k : ℕ} (C : ChordlessCircuit H k) :
    k ≤ 6 := by rcases C.hk with rfl | rfl | rfl <;> omega

private lemma nextMod_val_eq {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (nextMod hk i).val = if i.val + 1 = k then 0 else i.val + 1 := by
  unfold nextMod; dsimp
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma prevMod_val_eq {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (prevMod hk i).val = if i.val = 0 then k - 1 else i.val - 1 := by
  unfold prevMod; dsimp
  split_ifs with h
  · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · have h1 : i.val + k - 1 = (i.val - 1) + k := by omega
    rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

private lemma ChordlessCircuit.ec_inc_iff {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (i j : Fin k) :
    (H.u (C.ec i) = C.vc j ∨ H.v (C.ec i) = C.vc j) ↔
      i = j ∨ i = prevMod (by have := C.k_ge4; omega) j := by
  have hk0 : 0 < k := by have := C.k_ge4; omega
  have h1 : (H.u (C.ec i) = C.vc j ∨ H.v (C.ec i) = C.vc j) ↔
      C.vc j ∈ ({H.u (C.ec i), H.v (C.ec i)} : Finset V) := by
    simp only [mem_insert, mem_singleton]; exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  rw [h1, C.ec_ends i, mem_insert, mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl (C.vc_inj h).symm
    · right
      have h' := congrArg Fin.val (C.vc_inj h)
      rw [nextMod_val_eq] at h'
      ext; rw [prevMod_val_eq]
      split_ifs at h' ⊢ <;> omega
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right; congr 1
      ext; rw [nextMod_val_eq, prevMod_val_eq]; split_ifs <;> omega

private lemma ChordlessCircuit.ec_star_inter {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (j : Fin k) :
    (Finset.univ.image C.ec).filter (fun e => H.u e = C.vc j ∨ H.v e = C.vc j) =
      {C.ec j, C.ec (prevMod (by have := C.k_ge4; omega) j)} := by
  have hk0 : 0 < k := by have := C.k_ge4; omega
  ext e; simp only [mem_filter, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨i, rfl⟩, hinc⟩
    rcases (C.ec_inc_iff i j).mp hinc with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨j, rfl⟩, (C.ec_inc_iff j j).mpr (Or.inl rfl)⟩
    · exact ⟨⟨prevMod hk0 j, rfl⟩, (C.ec_inc_iff _ j).mpr (Or.inr rfl)⟩

private lemma ChordlessCircuit.prev_ne_self {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (j : Fin k) :
    prevMod (by have := C.k_ge4; omega) j ≠ j := by
  have hk4 := C.k_ge4
  intro h; have hv := congrArg Fin.val h; rw [prevMod_val_eq] at hv; split_ifs at hv <;> omega

private lemma ChordlessCircuit.deg_EC_vc {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (j : Fin k) :
    H.deg (Finset.univ.image C.ec) (C.vc j) = 2 := by
  unfold Coset.Multigraph.deg
  rw [C.ec_star_inter j, card_pair (fun h => C.prev_ne_self j (C.ec_inj h).symm)]

private lemma ChordlessCircuit.deg_EC_out {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) {v : V} (hv : v ∉ Finset.univ.image C.vc) :
    H.deg (Finset.univ.image C.ec) v = 0 := by
  rw [Coset.Multigraph.deg, card_eq_zero]
  ext e; simp only [mem_filter, mem_image, mem_univ, true_and, notMem_empty, iff_false, not_and]
  rintro ⟨i, rfl⟩ hinc
  have hm : v ∈ ({H.u (C.ec i), H.v (C.ec i)} : Finset V) := by
    simp only [mem_insert, mem_singleton]; exact hinc.imp Eq.symm Eq.symm
  rw [C.ec_ends i, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl <;> exact hv (mem_image_of_mem _ (mem_univ _))

private lemma ChordlessCircuit.boundary_EC {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) :
    H.boundary (Finset.univ.image C.ec) = ∅ := by
  ext v; rw [H.mem_boundary, iff_false_intro (notMem_empty v), iff_false, Nat.not_odd_iff_even]
  by_cases hv : v ∈ Finset.univ.image C.vc
  · rcases mem_image.mp hv with ⟨j, _, rfl⟩
    rw [C.deg_EC_vc j]; exact even_two
  · rw [C.deg_EC_out hv]; exact Even.zero

private lemma ChordlessCircuit.deg_R_vc {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (j : Fin k) :
    H.deg (Finset.univ \ Finset.univ.image C.ec) (C.vc j) = 1 := by
  have hdisj : Disjoint (Finset.univ.image C.ec) (Finset.univ \ Finset.univ.image C.ec) :=
    disjoint_sdiff
  have hun : Finset.univ.image C.ec ∪ (Finset.univ \ Finset.univ.image C.ec) = Finset.univ :=
    union_sdiff_of_subset (subset_univ _)
  have hadd : H.deg Finset.univ (C.vc j) =
      H.deg (Finset.univ.image C.ec) (C.vc j) +
      H.deg (Finset.univ \ Finset.univ.image C.ec) (C.vc j) := by
    unfold Coset.Multigraph.deg
    have hfu : (Finset.univ.image C.ec ∪ (Finset.univ \ Finset.univ.image C.ec)).filter
        (fun e => H.u e = C.vc j ∨ H.v e = C.vc j) =
        (Finset.univ.image C.ec).filter (fun e => H.u e = C.vc j ∨ H.v e = C.vc j) ∪
        (Finset.univ \ Finset.univ.image C.ec).filter (fun e => H.u e = C.vc j ∨ H.v e = C.vc j) := by
      ext e; simp only [mem_filter, mem_union]; tauto
    conv_lhs => rw [← hun]
    rw [hfu, card_union_of_disjoint]
    exact hdisj.mono (filter_subset (fun e => H.u e = C.vc j ∨ H.v e = C.vc j) _)
      (filter_subset (fun e => H.u e = C.vc j ∨ H.v e = C.vc j) _)
  have h3 := C.deg_three j
  have h2 := C.deg_EC_vc j
  omega

private lemma ChordlessCircuit.R_connected {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) :
    ∀ x y : V, (H.toSimpleGraph (Finset.univ \ Finset.univ.image C.ec)).Reachable x y := by
  let VC := Finset.univ.image C.vc
  let EC := Finset.univ.image C.ec
  let R := Finset.univ \ EC
  have hout_sub : H.edgesOut VC ⊆ R := fun e he => by
    refine mem_sdiff.mpr ⟨mem_univ _, fun hec => ?_⟩
    dsimp only [EC] at hec; rw [← C.chordless] at hec
    exact (mem_filter.mp he).2.1 (mem_filter.mp hec).2.1
  have hreach_out : ∀ a b : V, a ∉ VC → b ∉ VC → (H.toSimpleGraph R).Reachable a b := fun a b ha hb =>
    (C.ext_conn a b ha hb).mono (show H.toSimpleGraph (H.edgesOut VC) ≤ H.toSimpleGraph R from
      fun _ _ ⟨e, he, hp⟩ => ⟨e, hout_sub he, hp⟩)
  -- Every `C.vc j` has an edge in `R` to a vertex outside `VC`!
  have hvc_exit : ∀ j : Fin k, ∃ z : V, z ∉ VC ∧ (H.toSimpleGraph R).Adj (C.vc j) z := by
    intro j
    have hpos : 0 < H.deg R (C.vc j) := by rw [C.deg_R_vc j]; omega
    obtain ⟨e, he⟩ := card_pos.mp hpos
    obtain ⟨heR, hinc⟩ := mem_filter.mp he
    have heNotIn : e ∉ H.edgesIn VC := by
      rw [C.chordless]; exact (mem_sdiff.mp heR).2
    rcases hinc with hu | hv
    · have hvNot : H.v e ∉ VC := fun hvIn =>
        heNotIn (mem_filter.mpr ⟨mem_univ _, hu.symm ▸ mem_image_of_mem _ (mem_univ _), hvIn⟩)
      exact ⟨H.v e, hvNot, ⟨e, heR, Or.inl ⟨hu, rfl⟩⟩⟩
    · have huNot : H.u e ∉ VC := fun huIn =>
        heNotIn (mem_filter.mpr ⟨mem_univ _, huIn, hv.symm ▸ mem_image_of_mem _ (mem_univ _)⟩)
      exact ⟨H.u e, huNot, ⟨e, heR, Or.inr ⟨rfl, hv⟩⟩⟩
  have hto_out : ∀ x : V, ∃ z : V, z ∉ VC ∧ (H.toSimpleGraph R).Reachable x z := by
    intro x
    by_cases hx : x ∈ VC
    · rcases mem_image.mp hx with ⟨j, _, rfl⟩
      obtain ⟨z, hz, hadj⟩ := hvc_exit j
      exact ⟨z, hz, hadj.reachable⟩
    · exact ⟨x, hx, SimpleGraph.Reachable.refl x⟩
  intro x y
  obtain ⟨zx, hzx, hrx⟩ := hto_out x
  obtain ⟨zy, hzy, hry⟩ := hto_out y
  exact (hrx.trans (hreach_out zx zy hzx hzy)).trans hry.symm

private lemma ChordlessCircuit.card_cosetIn_R {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (W : Finset (Fin k)) (hW : Even W.card) :
    (H.cosetIn (Finset.univ \ Finset.univ.image C.ec) (W.image C.vc)).card =
      (H.cosetIn (Finset.univ \ Finset.univ.image C.ec) ∅).card := by
  let R := Finset.univ \ Finset.univ.image C.ec
  have hne : (H.cosetIn R (W.image C.vc)).Nonempty := by
    rw [H.exists_mem_cosetIn_iff]
    intro c
    have hall : (W.image C.vc).filter (fun v => (H.toSimpleGraph R).connectedComponentMk v = c) =
        W.image C.vc := by
      ext v; simp only [mem_filter, and_iff_left_iff_imp]
      intro _
      rw [← c.out_eq]
      exact SimpleGraph.ConnectedComponent.eq.mpr (C.R_connected v c.out)
    rw [hall, card_image_of_injective _ C.vc_inj]
    exact hW
  obtain ⟨A₀, hA₀⟩ := hne
  exact H.cosetIn_card_eq_of_mem hA₀

private lemma ChordlessCircuit.C0_sub_EC {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (W : Finset (Fin k)) :
    C.C0 W ⊆ Finset.univ.image C.ec :=
  Finset.image_subset_image (filter_subset _ _)

private lemma ChordlessCircuit.C1_sub_EC {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (W : Finset (Fin k)) :
    C.C1 W ⊆ Finset.univ.image C.ec := sdiff_subset

private lemma ChordlessCircuit.mem_C0_iff {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (W : Finset (Fin k)) (i : Fin k) :
    C.ec i ∈ C.C0 W ↔ i.val + 1 < k ∧ Odd (W.filter fun j => j.val ≤ i.val).card := by
  simp only [ChordlessCircuit.C0, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨a, ha, h⟩ => (C.ec_inj h) ▸ ha, fun h => ⟨i, h, rfl⟩⟩

private lemma ChordlessCircuit.boundary_C0 {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (W : Finset (Fin k)) (hW : Even W.card) :
    H.boundary (C.C0 W) = W.image C.vc := by
  have hk4 := C.k_ge4
  have hk0 : 0 < k := by omega
  ext v; rw [H.mem_boundary]
  by_cases hv : v ∈ Finset.univ.image C.vc
  · rcases mem_image.mp hv with ⟨r, _, rfl⟩
    have hmem_im : C.vc r ∈ W.image C.vc ↔ r ∈ W := by
      simp only [mem_image]
      exact ⟨fun ⟨j, hj, h⟩ => (C.vc_inj h) ▸ hj, fun hr => ⟨r, hr, rfl⟩⟩
    rw [hmem_im]
    -- The edges of `C.C0 W` incident to `C.vc r` are a subset of `{C.ec r, C.ec (prevMod hk0 r)}`!
    have hfilt : (C.C0 W).filter (fun e => H.u e = C.vc r ∨ H.v e = C.vc r) =
        ({C.ec r, C.ec (prevMod hk0 r)} : Finset E).filter (fun e => e ∈ C.C0 W) := by
      ext e; simp only [mem_filter]
      have hsub := C.C0_sub_EC W
      have hs := C.ec_star_inter r
      constructor
      · rintro ⟨he0, hinc⟩
        have hm : e ∈ ({C.ec r, C.ec (prevMod hk0 r)} : Finset E) :=
          hs ▸ mem_filter.mpr ⟨hsub he0, hinc⟩
        exact ⟨hm, he0⟩
      · rintro ⟨hm, he0⟩
        rw [← hs] at hm
        exact ⟨he0, (mem_filter.mp hm).2⟩
    unfold Coset.Multigraph.deg; rw [hfilt]
    have hne : C.ec r ≠ C.ec (prevMod hk0 r) := fun h => C.prev_ne_self r (C.ec_inj h).symm
    have hodd_pair : Odd (({C.ec r, C.ec (prevMod hk0 r)} : Finset E).filter (fun e => e ∈ C.C0 W)).card ↔
        ((C.ec r ∈ C.C0 W ∧ C.ec (prevMod hk0 r) ∉ C.C0 W) ∨
         (C.ec r ∉ C.C0 W ∧ C.ec (prevMod hk0 r) ∈ C.C0 W)) := by
      by_cases h1 : C.ec r ∈ C.C0 W <;> by_cases h2 : C.ec (prevMod hk0 r) ∈ C.C0 W
      · have : ({C.ec r, C.ec (prevMod hk0 r)} : Finset E).filter (fun e => e ∈ C.C0 W) =
            {C.ec r, C.ec (prevMod hk0 r)} := by
          ext e; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
          rintro (rfl | rfl) <;> assumption
        rw [this, card_pair hne]; simp [h1, h2]
      · have : ({C.ec r, C.ec (prevMod hk0 r)} : Finset E).filter (fun e => e ∈ C.C0 W) = {C.ec r} := by
          ext e; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hm⟩ => h.resolve_right (fun h' => h2 (h' ▸ hm)), fun h => ⟨Or.inl h, h ▸ h1⟩⟩
        rw [this, card_singleton]; simp [h1, h2]
      · have : ({C.ec r, C.ec (prevMod hk0 r)} : Finset E).filter (fun e => e ∈ C.C0 W) =
            {C.ec (prevMod hk0 r)} := by
          ext e; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hm⟩ => h.resolve_left (fun h' => h1 (h' ▸ hm)), fun h => ⟨Or.inr h, h ▸ h2⟩⟩
        rw [this, card_singleton]; simp [h1, h2]
      · have : ({C.ec r, C.ec (prevMod hk0 r)} : Finset E).filter (fun e => e ∈ C.C0 W) = ∅ := by
          ext e; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) <;> assumption
        rw [this, card_empty]; simp [h1, h2]
    rw [hodd_pair, C.mem_C0_iff W r, C.mem_C0_iff W (prevMod hk0 r)]
    have hpar_eq : ∀ t : Fin k, (t.val + 1 < k ∧ Odd (W.filter fun j => j.val ≤ t.val).card) ↔
        Odd (W.filter fun j => j.val ≤ t.val).card := fun t => by
      constructor
      · exact And.right
      · intro ho
        refine ⟨?_, ho⟩
        by_contra hge
        have hall : (W.filter fun j => j.val ≤ t.val) = W := by
          ext j; simp only [mem_filter, and_iff_left_iff_imp]; intro _; omega
        rw [hall] at ho
        exact Nat.not_even_iff_odd.mpr ho hW
    rw [hpar_eq r, hpar_eq (prevMod hk0 r)]
    by_cases hr0 : r.val = 0
    · have hprev_last : (prevMod hk0 r).val = k - 1 := by rw [prevMod_val_eq]; simp [hr0]
      have hprev_all : (W.filter fun j => j.val ≤ (prevMod hk0 r).val) = W := by
        ext j; simp only [mem_filter, and_iff_left_iff_imp]; intro _; omega
      have hr_set : (W.filter fun j => j.val ≤ r.val) = if r ∈ W then {r} else ∅ := by
        ext j; split_ifs with hrm
        · simp only [mem_filter, mem_singleton]
          exact ⟨fun ⟨_, hle⟩ => Fin.ext (by omega), fun h => ⟨h ▸ hrm, by rw [h]⟩⟩
        · simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hj hle; exact hrm (Fin.ext (by omega : j.val = r.val) ▸ hj)
      rw [hr_set, hprev_all]
      by_cases hrm : r ∈ W <;> simp [hrm, Nat.not_odd_iff_even.mpr hW]
    · have hprev_val : (prevMod hk0 r).val = r.val - 1 := by rw [prevMod_val_eq]; simp [hr0]
      have hsplit : (W.filter fun j => j.val ≤ r.val) =
          (if r ∈ W then {r} else ∅) ∪ (W.filter fun j => j.val ≤ (prevMod hk0 r).val) := by
        ext j; simp only [mem_union, mem_filter]
        split_ifs with hrm
        · simp only [mem_singleton]
          constructor
          · rintro ⟨hj, hle⟩
            by_cases hjr : j = r
            · exact Or.inl hjr
            · right; exact ⟨hj, by have := Fin.val_ne_of_ne hjr; omega⟩
          · rintro (rfl | ⟨hj, hle⟩)
            · exact ⟨hrm, le_rfl⟩
            · exact ⟨hj, by omega⟩
        · simp only [notMem_empty, false_or]
          constructor
          · rintro ⟨hj, hle⟩
            have hjr : j ≠ r := fun h => hrm (h ▸ hj)
            exact ⟨hj, by have := Fin.val_ne_of_ne hjr; omega⟩
          · rintro ⟨hj, hle⟩; exact ⟨hj, by omega⟩
      have hdisj : Disjoint (if r ∈ W then ({r} : Finset (Fin k)) else ∅)
          (W.filter fun j => j.val ≤ (prevMod hk0 r).val) := by
        split_ifs
        · rw [Finset.disjoint_singleton_left, mem_filter]; intro h; omega
        · exact Finset.disjoint_empty_left _
      rw [hsplit, card_union_of_disjoint hdisj]
      split_ifs with hrm
      · rw [card_singleton]
        simp only [hrm, iff_true]
        by_cases ho : Odd (W.filter fun j => j.val ≤ (prevMod hk0 r).val).card
        · right; refine ⟨?_, ho⟩
          rcases ho with ⟨m, hm⟩; rw [hm]; exact Nat.not_odd_iff_even.mpr ⟨m + 1, by omega⟩
        · left; refine ⟨?_, ho⟩
          rcases Nat.not_odd_iff_even.mp ho with ⟨m, hm⟩
          exact ⟨m, by omega⟩
      · rw [card_empty, zero_add]
        simp [hrm]
  · have hnot : v ∉ W.image C.vc := fun hm =>
      hv (Finset.image_subset_image (subset_univ W) hm)
    simp only [hnot, iff_false]
    have hd0 : H.deg (C.C0 W) v = 0 := by
      have hle : H.deg (C.C0 W) v ≤ H.deg (Finset.univ.image C.ec) v :=
        card_le_card (filter_subset_filter _ (C.C0_sub_EC W))
      have := C.deg_EC_out hv; omega
    rw [hd0]; exact by decide

private lemma ChordlessCircuit.C1_eq_symmDiff {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (W : Finset (Fin k)) :
    C.C1 W = symmDiff (C.C0 W) (Finset.univ.image C.ec) := by
  ext e; simp only [ChordlessCircuit.C1, mem_sdiff, mem_symmDiff]
  have hsub := C.C0_sub_EC W
  tauto

private lemma ChordlessCircuit.boundary_C1 {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (W : Finset (Fin k)) (hW : Even W.card) :
    H.boundary (C.C1 W) = W.image C.vc := by
  rw [C.C1_eq_symmDiff, H.boundary_symmDiff, C.boundary_C0 W hW, C.boundary_EC, ← bot_eq_empty, symmDiff_bot]

private lemma ChordlessCircuit.sub_EC_boundary_empty {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) {F : Finset E} (hF : F ⊆ Finset.univ.image C.ec)
    (hb : H.boundary F = ∅) : F = ∅ ∨ F = Finset.univ.image C.ec := by
  have hk4 := C.k_ge4
  have hk0 : 0 < k := by omega
  have hstep : ∀ i : Fin k, C.ec i ∈ F ↔ C.ec (prevMod hk0 i) ∈ F := by
    intro i
    have hev : Even (H.deg F (C.vc i)) := by
      have hnot : C.vc i ∉ H.boundary F := hb ▸ notMem_empty _
      rw [H.mem_boundary, Nat.not_odd_iff_even] at hnot; exact hnot
    have hfilt : F.filter (fun e => H.u e = C.vc i ∨ H.v e = C.vc i) =
        ({C.ec i, C.ec (prevMod hk0 i)} : Finset E).filter (fun e => e ∈ F) := by
      ext e; simp only [mem_filter]
      have hs := C.ec_star_inter i
      constructor
      · rintro ⟨heF, hinc⟩; exact ⟨hs ▸ mem_filter.mpr ⟨hF heF, hinc⟩, heF⟩
      · rintro ⟨hm, heF⟩; rw [← hs] at hm; exact ⟨heF, (mem_filter.mp hm).2⟩
    unfold Coset.Multigraph.deg at hev; rw [hfilt] at hev
    by_cases h1 : C.ec i ∈ F <;> by_cases h2 : C.ec (prevMod hk0 i) ∈ F <;> simp [h1, h2]
    · have : ({C.ec i, C.ec (prevMod hk0 i)} : Finset E).filter (fun e => e ∈ F) = {C.ec i} := by
        ext e; simp only [mem_filter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hm⟩ => h.resolve_right (fun h' => h2 (h' ▸ hm)), fun h => ⟨Or.inl h, h ▸ h1⟩⟩
      rw [this, card_singleton] at hev; exact absurd hev (by decide)
    · have : ({C.ec i, C.ec (prevMod hk0 i)} : Finset E).filter (fun e => e ∈ F) =
          {C.ec (prevMod hk0 i)} := by
        ext e; simp only [mem_filter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hm⟩ => h.resolve_left (fun h' => h1 (h' ▸ hm)), fun h => ⟨Or.inr h, h ▸ h2⟩⟩
      rw [this, card_singleton] at hev; exact absurd hev (by decide)
  have hall : ∀ n : ℕ, (hn : n < k) → (C.ec ⟨n, hn⟩ ∈ F ↔ C.ec ⟨0, hk0⟩ ∈ F) := by
    intro n; induction n with
    | zero => intro _; exact Iff.rfl
    | succ n ih =>
      intro hn
      have hpr : prevMod hk0 ⟨n + 1, hn⟩ = ⟨n, by omega⟩ := by
        ext; rw [prevMod_val_eq]; simp
      rw [hstep ⟨n + 1, hn⟩, hpr]
      exact ih (by omega)
  by_cases h0 : C.ec ⟨0, hk0⟩ ∈ F
  · right; apply Finset.Subset.antisymm hF
    intro e he; rcases mem_image.mp he with ⟨i, _, rfl⟩
    exact (hall i.val i.isLt).mpr h0
  · left; ext e; simp only [notMem_empty, iff_false]
    intro heF
    rcases mem_image.mp (hF heF) with ⟨i, _, rfl⟩
    exact h0 ((hall i.val i.isLt).mp heF)

private lemma ChordlessCircuit.cPlusOut_union {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) {F A_R : Finset E}
    (hF : F ⊆ Finset.univ.image C.ec) :
    H.cPlusOut (Finset.univ.image C.vc) (F ∪ A_R) =
      H.cPlusOut (Finset.univ.image C.vc) A_R := by
  let VC := Finset.univ.image C.vc
  have hF_in : F ⊆ H.edgesIn VC := hF.trans (C.chordless ▸ Subset.rfl)
  -- Helper: any vertex `x ∉ VC` has the exact same degree in `F ∪ A_R` as in `A_R`!
  have hdeg_out : ∀ x : V, x ∉ VC → H.deg (F ∪ A_R) x = H.deg A_R x := by
    intro x hx
    unfold Coset.Multigraph.deg; congr 1; ext e; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h1 | h2, hinc⟩
      · exfalso; obtain ⟨hu, hv⟩ := (mem_filter.mp (hF_in h1)).2
        rcases hinc with rfl | rfl <;> [exact hx hu; exact hx hv]
      · exact ⟨h2, hinc⟩
    · rintro ⟨h2, hinc⟩; exact ⟨Or.inr h2, hinc⟩
  -- Helper: a walk in `F ∪ A_R` whose vertices are all outside `VC` is a walk in `A_R`!
  have hreach_out : ∀ x y : V,
      (∀ z : V, (H.toSimpleGraph (F ∪ A_R)).Reachable x z → z ∉ VC) →
      ((H.toSimpleGraph (F ∪ A_R)).Reachable x y ↔ (H.toSimpleGraph A_R).Reachable x y) := by
    intro x y havoid
    constructor
    · intro ⟨wk⟩
      suffices ∀ {p q : V}, (H.toSimpleGraph (F ∪ A_R)).Walk p q →
          (∀ z : V, (H.toSimpleGraph (F ∪ A_R)).Reachable p z → z ∉ VC) →
          (H.toSimpleGraph A_R).Reachable p q from this wk havoid
      intro p q wk'
      induction wk' with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons p q r hadj _ ih =>
        intro hpav
        have hpNot : p ∉ VC := hpav p (SimpleGraph.Reachable.refl p)
        rcases hadj with ⟨e, heU, hpair⟩
        have heAR : e ∈ A_R := by
          rcases mem_union.mp heU with heF | heR
          · exfalso; obtain ⟨hu, hv⟩ := (mem_filter.mp (hF_in heF)).2
            rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hpNot hu; exact hpNot hv]
          · exact heR
        have hadjAR : (H.toSimpleGraph A_R).Adj p q := ⟨e, heAR, hpair⟩
        have hadjU : (H.toSimpleGraph (F ∪ A_R)).Adj p q := ⟨e, heU, hpair⟩
        exact hadjAR.reachable.trans (ih (fun z hz => hpav z (hadjU.reachable.trans hz)))
    · intro hr; exact hr.mono (show H.toSimpleGraph A_R ≤ H.toSimpleGraph (F ∪ A_R) from
        fun _ _ ⟨e, he, hp⟩ => ⟨e, mem_union_right _ he, hp⟩)
  -- Also: if a component of `A_R` is disjoint from `VC`, then no vertex in it can reach `VC` in `F ∪ A_R`!
  have hno_escape : ∀ x : V,
      (∀ z : V, (H.toSimpleGraph A_R).Reachable x z → z ∉ VC) →
      (∀ z : V, (H.toSimpleGraph (F ∪ A_R)).Reachable x z → z ∉ VC) := by
    intro x hARav z ⟨wk⟩
    have hwalk : ∀ {p q : V}, (H.toSimpleGraph (F ∪ A_R)).Walk p q →
        (∀ w : V, (H.toSimpleGraph A_R).Reachable p w → w ∉ VC) → q ∉ VC := by
      intro p q wk'
      induction wk' with
      | nil => intro hp; exact hp _ (SimpleGraph.Reachable.refl _)
      | @cons p q r hadj _ ih =>
        intro hp
        have hpNot : p ∉ VC := hp p (SimpleGraph.Reachable.refl p)
        rcases hadj with ⟨e, heU, hpair⟩
        have heAR : e ∈ A_R := by
          rcases mem_union.mp heU with heF | heR
          · exfalso; obtain ⟨hu, hv⟩ := (mem_filter.mp (hF_in heF)).2
            rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hpNot hu; exact hpNot hv]
          · exact heR
        have hadjAR : (H.toSimpleGraph A_R).Adj p q := ⟨e, heAR, hpair⟩
        exact ih (fun w hw => hp w (hadjAR.reachable.trans hw))
    exact hwalk wk hARav
  -- Now biject `H.nonemptyCompsOut VC A_R` with `H.nonemptyCompsOut VC (F ∪ A_R)`!
  unfold Coset.Multigraph.cPlusOut Coset.Multigraph.nonemptyCompsOut
  symm
  let φ : (H.toSimpleGraph A_R).ConnectedComponent → (H.toSimpleGraph (F ∪ A_R)).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun v => (H.toSimpleGraph (F ∪ A_R)).connectedComponentMk v)
      (fun _ _ h _ => SimpleGraph.ConnectedComponent.eq.mpr
        (SimpleGraph.Reachable.mono (show H.toSimpleGraph A_R ≤ H.toSimpleGraph (F ∪ A_R) from
          fun _ _ ⟨e, he, hp⟩ => ⟨e, mem_union_right _ he, hp⟩) ⟨h⟩))
  refine Finset.card_bij (fun c _ => φ c) ?_ ?_ ?_
  · intro c hc
    obtain ⟨hcne, hcout⟩ := mem_filter.mp hc
    obtain ⟨v, hvc, hvpos⟩ := (mem_filter.mp hcne).2
    have hv_av_AR : ∀ z : V, (H.toSimpleGraph A_R).Reachable v z → z ∉ VC := by
      intro z hz hzVC
      apply hcout
      refine mem_image.mpr ⟨z, hzVC, ?_⟩
      rw [← hvc]; exact SimpleGraph.ConnectedComponent.eq.mpr hz.symm
    have hv_av_U := hno_escape v hv_av_AR
    have hvNot : v ∉ VC := hv_av_U v (SimpleGraph.Reachable.refl v)
    rw [← hvc]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, v, rfl, by rw [hdeg_out v hvNot]; exact hvpos⟩, ?_⟩
    intro hm; rcases mem_image.mp hm with ⟨z, hzVC, hzEq⟩
    exact hv_av_U z (SimpleGraph.ConnectedComponent.exact hzEq.symm) hzVC
  · intro c₁ hc₁ c₂ _ heq
    obtain ⟨v₁, hv₁, _⟩ := (mem_filter.mp (mem_filter.mp hc₁).1).2
    have hv₁_av_AR : ∀ z : V, (H.toSimpleGraph A_R).Reachable v₁ z → z ∉ VC := by
      intro z hz hzVC
      apply (mem_filter.mp hc₁).2
      refine mem_image.mpr ⟨z, hzVC, ?_⟩
      rw [← hv₁]; exact SimpleGraph.ConnectedComponent.eq.mpr hz.symm
    have hv₁_av_U := hno_escape v₁ hv₁_av_AR
    let v₂ := c₂.out
    have hv₂ : (H.toSimpleGraph A_R).connectedComponentMk v₂ = c₂ := c₂.out_eq
    rw [← hv₁, ← hv₂] at heq ⊢
    exact SimpleGraph.ConnectedComponent.eq.mpr
      ((hreach_out v₁ v₂ hv₁_av_U).mp (SimpleGraph.ConnectedComponent.exact heq))
  · intro d hd
    obtain ⟨hdne, hdout⟩ := mem_filter.mp hd
    obtain ⟨v, hvd, hvpos⟩ := (mem_filter.mp hdne).2
    have hv_av_U : ∀ z : V, (H.toSimpleGraph (F ∪ A_R)).Reachable v z → z ∉ VC := by
      intro z hz hzVC
      apply hdout
      refine mem_image.mpr ⟨z, hzVC, ?_⟩
      rw [← hvd]; exact SimpleGraph.ConnectedComponent.eq.mpr hz.symm
    have hvNot : v ∉ VC := hv_av_U v (SimpleGraph.Reachable.refl v)
    refine ⟨(H.toSimpleGraph A_R).connectedComponentMk v, ?_, hvd⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, v, rfl, by rw [← hdeg_out v hvNot]; exact hvpos⟩, ?_⟩
    intro hm; rcases mem_image.mp hm with ⟨z, hzVC, hzEq⟩
    have hrU : (H.toSimpleGraph (F ∪ A_R)).Reachable v z :=
      (SimpleGraph.ConnectedComponent.exact hzEq.symm).mono
        (show H.toSimpleGraph A_R ≤ H.toSimpleGraph (F ∪ A_R) from
          fun _ _ ⟨e, he, hp⟩ => ⟨e, mem_union_right _ he, hp⟩)
    exact hv_av_U z hrU hzVC

private lemma ChordlessCircuit.deg_AR_vc {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (W : Finset (Fin k)) {A_R : Finset E}
    (hAR : A_R ∈ H.cosetIn (Finset.univ \ Finset.univ.image C.ec) (W.image C.vc)) (i : Fin k) :
    H.deg A_R (C.vc i) = if i ∈ W then 1 else 0 := by
  obtain ⟨hcos, hsub⟩ := mem_filter.mp hAR
  have hbd : H.boundary A_R = W.image C.vc := (mem_filter.mp hcos).2
  have hle1 : H.deg A_R (C.vc i) ≤ 1 := by
    calc H.deg A_R (C.vc i) ≤ H.deg (Finset.univ \ Finset.univ.image C.ec) (C.vc i) :=
          card_le_card (filter_subset_filter _ hsub)
      _ = 1 := C.deg_R_vc i
  have hmem : C.vc i ∈ H.boundary A_R ↔ i ∈ W := by
    rw [hbd]; simp only [mem_image]
    exact ⟨fun ⟨j, hj, h⟩ => (C.vc_inj h) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  rw [H.mem_boundary] at hmem
  split_ifs with hi
  · have ho := hmem.mpr hi; rcases ho with ⟨m, hm⟩; omega
  · have he := Nat.not_odd_iff_even.mp (mt hmem.mp hi); rcases he with ⟨m, hm⟩; omega

private lemma ChordlessCircuit.reach_interval {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (F : Finset E) (s t : Fin k) (hst : s.val ≤ t.val)
    (hF : ∀ r : Fin k, s.val ≤ r.val → r.val < t.val → C.ec r ∈ F) :
    (H.toSimpleGraph F).Reachable (C.vc s) (C.vc t) := by
  have hk4 := C.k_ge4
  have hk0 : 0 < k := by omega
  -- Induction on `d = t.val - s.val`!
  suffices ∀ (d : ℕ) (t' : Fin k), s.val + d = t'.val → t'.val ≤ t.val →
      (H.toSimpleGraph F).Reachable (C.vc s) (C.vc t') from
    this (t.val - s.val) t (by omega) le_rfl
  intro d
  induction d with
  | zero =>
    intro t' hst' _
    have : s = t' := Fin.ext (by omega)
    rw [this]
  | succ d ih =>
    intro t' hst' hle
    let prev : Fin k := ⟨s.val + d, by omega⟩
    have hr1 := ih prev rfl (by dsimp [prev]; omega)
    have hmem : C.ec prev ∈ F := hF prev (by dsimp [prev]; omega) (by dsimp [prev]; omega)
    have hnxt : nextMod hk0 prev = t' := by
      ext; rw [nextMod_val_eq]; dsimp [prev]; split_ifs <;> omega
    have hends := C.ec_ends prev
    rw [hnxt] at hends
    have hadj : (H.toSimpleGraph F).Adj (C.vc prev) (C.vc t') := by
      have hu : H.u (C.ec prev) ∈ ({C.vc prev, C.vc t'} : Finset V) := hends ▸ by simp
      have hv : H.v (C.ec prev) ∈ ({C.vc prev, C.vc t'} : Finset V) := hends ▸ by simp
      rcases mem_insert.mp hu with hu1 | hu2 <;> rcases mem_insert.mp hv with hv1 | hv2
      · exact absurd (hu1.trans hv1.symm) (H.loopless _)
      · exact ⟨C.ec prev, hmem, Or.inl ⟨hu1, mem_singleton.mp hv2⟩⟩
      · exact ⟨C.ec prev, hmem, Or.inr ⟨mem_singleton.mp hu2, hv1⟩⟩
      · exact absurd ((mem_singleton.mp hu2).trans (mem_singleton.mp hv2).symm) (H.loopless _)
    exact hr1.trans hadj.reachable

private lemma ChordlessCircuit.adj_last_zero {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (F : Finset E)
    (hmem : C.ec ⟨k - 1, by have := C.k_ge4; omega⟩ ∈ F) :
    (H.toSimpleGraph F).Adj (C.vc ⟨k - 1, by have := C.k_ge4; omega⟩)
      (C.vc ⟨0, by have := C.k_ge4; omega⟩) := by
  have hk4 := C.k_ge4
  have hk0 : 0 < k := by omega
  let last : Fin k := ⟨k - 1, by omega⟩
  have hnxt : nextMod hk0 last = ⟨0, hk0⟩ := by
    ext; rw [nextMod_val_eq]; dsimp [last]; split_ifs <;> omega
  have hends := C.ec_ends last
  rw [hnxt] at hends
  have hu : H.u (C.ec last) ∈ ({C.vc last, C.vc ⟨0, hk0⟩} : Finset V) := hends ▸ by simp
  have hv : H.v (C.ec last) ∈ ({C.vc last, C.vc ⟨0, hk0⟩} : Finset V) := hends ▸ by simp
  rcases mem_insert.mp hu with hu1 | hu2 <;> rcases mem_insert.mp hv with hv1 | hv2
  · exact absurd (hu1.trans hv1.symm) (H.loopless _)
  · exact ⟨C.ec last, hmem, Or.inl ⟨hu1, mem_singleton.mp hv2⟩⟩
  · exact ⟨C.ec last, hmem, Or.inr ⟨mem_singleton.mp hu2, hv1⟩⟩
  · exact absurd ((mem_singleton.mp hu2).trans (mem_singleton.mp hv2).symm) (H.loopless _)

/-- Generic bound on `cPlusMeet VC (F ∪ A_R)`: if every vertex `C.vc j` with positive degree in
`F ∪ A_R` is reachable in `F` from some representative `r ∈ reps`, then `cPlusMeet VC (F ∪ A_R) ≤ reps.card`. -/
private lemma ChordlessCircuit.cPlusMeet_le_of_reps {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (F A_R : Finset E) (reps : Finset (Fin k))
    (hcov : ∀ j : Fin k, 0 < H.deg (F ∪ A_R) (C.vc j) →
      ∃ r ∈ reps, (H.toSimpleGraph F).Reachable (C.vc r) (C.vc j)) :
    H.cPlusMeet (Finset.univ.image C.vc) (F ∪ A_R) ≤ reps.card := by
  let VC := Finset.univ.image C.vc
  unfold Coset.Multigraph.cPlusMeet Coset.Multigraph.nonemptyCompsMeet
  have hsub : ((H.nonemptyComps (F ∪ A_R)).filter fun c =>
      c ∈ VC.image (H.toSimpleGraph (F ∪ A_R)).connectedComponentMk) ⊆
      reps.image (fun r => (H.toSimpleGraph (F ∪ A_R)).connectedComponentMk (C.vc r)) := by
    intro c hc
    obtain ⟨hcne, hcVC⟩ := mem_filter.mp hc
    rcases mem_image.mp hcVC with ⟨v, hvVC, rfl⟩
    rcases mem_image.mp hvVC with ⟨j, _, rfl⟩
    -- Either `C.vc j` itself has positive degree in `F ∪ A_R`, OR since its component is nonempty
    -- it has a walk of length ≥ 1, so its first step already shows `H.deg (F ∪ A_R) (C.vc j) > 0`!
    have hjpos : 0 < H.deg (F ∪ A_R) (C.vc j) := by
      obtain ⟨w, hwc, hwpos⟩ := (mem_filter.mp hcne).2
      by_cases hwv : w = C.vc j
      · rwa [← hwv]
      · obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact hwc.symm
        cases wk with
        | nil => exact absurd rfl hwv
        | @cons _ q _ hadj _ =>
          rcases hadj with ⟨e, heU, hpair⟩
          refine card_pos.mpr ⟨e, mem_filter.mpr ⟨heU, ?_⟩⟩
          rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
    obtain ⟨r, hr, hreach⟩ := hcov j hjpos
    refine mem_image.mpr ⟨r, hr, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
    exact hreach.mono (show H.toSimpleGraph F ≤ H.toSimpleGraph (F ∪ A_R) from
      fun _ _ ⟨e, he, hp⟩ => ⟨e, mem_union_left _ he, hp⟩)
  exact (card_le_card hsub).trans Finset.card_image_le

private lemma ChordlessCircuit.cPlusMeet_pos_of_mem {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (F A_R : Finset E) (j : Fin k)
    (hpos : 0 < H.deg (F ∪ A_R) (C.vc j)) :
    1 ≤ H.cPlusMeet (Finset.univ.image C.vc) (F ∪ A_R) := by
  unfold Coset.Multigraph.cPlusMeet Coset.Multigraph.nonemptyCompsMeet
  exact Finset.card_pos.mpr ⟨(H.toSimpleGraph (F ∪ A_R)).connectedComponentMk (C.vc j),
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, C.vc j, rfl, hpos⟩,
      mem_image_of_mem _ (mem_image_of_mem _ (mem_univ j))⟩⟩

private lemma ChordlessCircuit.cPlus_C0_C1_cases {H : Coset.Multigraph V E} {k : ℕ}
    (C : ChordlessCircuit H k) (W : Finset (Fin k)) (hW : Even W.card) {A_R : Finset E}
    (hAR : A_R ∈ H.cosetIn (Finset.univ \ Finset.univ.image C.ec) (W.image C.vc)) :
    (W.card = 0 → H.cPlus (C.C1 W ∪ A_R) = H.cPlus (C.C0 W ∪ A_R) + 1) ∧
    (W.card = 2 → H.cPlus (C.C1 W ∪ A_R) = H.cPlus (C.C0 W ∪ A_R)) ∧
    (W.card = 4 → Int.natAbs ((H.cPlus (C.C0 W ∪ A_R) : ℤ) - (H.cPlus (C.C1 W ∪ A_R) : ℤ)) ≤ 1) := by
  have hk4 := C.k_ge4
  have hk0 : 0 < k := by omega
  let VC := Finset.univ.image C.vc
  have hsplit0 := H.cPlus_eq_cPlusOut_add_cPlusMeet VC (C.C0 W ∪ A_R)
  have hsplit1 := H.cPlus_eq_cPlusOut_add_cPlusMeet VC (C.C1 W ∪ A_R)
  have hout0 : H.cPlusOut VC (C.C0 W ∪ A_R) = H.cPlusOut VC A_R := C.cPlusOut_union (A_R := A_R) (C.C0_sub_EC W)
  have hout1 : H.cPlusOut VC (C.C1 W ∪ A_R) = H.cPlusOut VC A_R := C.cPlusOut_union (A_R := A_R) (C.C1_sub_EC W)
  -- Helper: `H.deg (F ∪ A_R) (C.vc j) > 0` for `F ⊆ EC` implies `j ∈ W ∨ C.ec j ∈ F ∨ C.ec (prev j) ∈ F`!
  have hdeg_pos_imp : ∀ (F : Finset E), F ⊆ Finset.univ.image C.ec → ∀ j : Fin k,
      0 < H.deg (F ∪ A_R) (C.vc j) →
      j ∈ W ∨ C.ec j ∈ F ∨ C.ec (prevMod hk0 j) ∈ F := by
    intro F hF j hpos
    obtain ⟨e, he⟩ := card_pos.mp hpos
    obtain ⟨heU, hinc⟩ := mem_filter.mp he
    rcases mem_union.mp heU with heF | heR
    · right
      have hm : e ∈ ({C.ec j, C.ec (prevMod hk0 j)} : Finset E) :=
        C.ec_star_inter j ▸ mem_filter.mpr ⟨hF heF, hinc⟩
      rcases mem_insert.mp hm with rfl | h2
      · exact Or.inl heF
      · exact Or.inr (mem_singleton.mp h2 ▸ heF)
    · left
      have hposR : 0 < H.deg A_R (C.vc j) := card_pos.mpr ⟨e, mem_filter.mpr ⟨heR, hinc⟩⟩
      rw [C.deg_AR_vc W hAR j] at hposR
      split_ifs at hposR with hj
      · exact hj
      · omega
  have hdeg_ge_W : ∀ (F : Finset E) (j : Fin k), j ∈ W → 0 < H.deg (F ∪ A_R) (C.vc j) := by
    intro F j hj
    have h1 : H.deg A_R (C.vc j) = 1 := by rw [C.deg_AR_vc W hAR j]; split_ifs; rfl
    have hle : H.deg A_R (C.vc j) ≤ H.deg (F ∪ A_R) (C.vc j) :=
      card_le_card (filter_subset_filter _ subset_union_right)
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- Case `W.card = 0` (`W = ∅`)!
    intro hW0
    have hWe : W = ∅ := card_eq_zero.mp hW0
    subst hWe
    have hC0e : C.C0 ∅ = ∅ := by
      ext e; simp only [ChordlessCircuit.C0, mem_image, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨i, ⟨_, ho⟩, _⟩; simp at ho
    have hC1e : C.C1 ∅ = Finset.univ.image C.ec := by simp [ChordlessCircuit.C1, hC0e]
    have hm0 : H.cPlusMeet VC (C.C0 ∅ ∪ A_R) = 0 := by
      have hle := C.cPlusMeet_le_of_reps (C.C0 ∅) A_R ∅ (fun j hpos => by
        rcases hdeg_pos_imp _ (C.C0_sub_EC ∅) j hpos with h1 | h2 | h3
        · exact absurd h1 (notMem_empty _)
        · rw [hC0e] at h2; exact absurd h2 (notMem_empty _)
        · rw [hC0e] at h3; exact absurd h3 (notMem_empty _))
      simp at hle; exact hle
    have hm1_le : H.cPlusMeet VC (C.C1 ∅ ∪ A_R) ≤ 1 := by
      simpa using C.cPlusMeet_le_of_reps (C.C1 ∅) A_R {⟨0, hk0⟩} (fun j _ =>
        ⟨⟨0, hk0⟩, mem_singleton_self _,
          C.reach_interval (C.C1 ∅) ⟨0, hk0⟩ j (Nat.zero_le _)
            (fun r _ _ => by rw [hC1e]; exact mem_image_of_mem _ (mem_univ r))⟩)
    have hm1_ge : 1 ≤ H.cPlusMeet VC (C.C1 ∅ ∪ A_R) := by
      refine C.cPlusMeet_pos_of_mem (C.C1 ∅) A_R ⟨0, hk0⟩ ?_
      have hle : H.deg (Finset.univ.image C.ec) (C.vc ⟨0, hk0⟩) ≤ H.deg (C.C1 ∅ ∪ A_R) (C.vc ⟨0, hk0⟩) := by
        rw [hC1e]; exact card_le_card (filter_subset_filter _ subset_union_left)
      rw [C.deg_EC_vc] at hle; omega
    omega
  · -- Case `W.card = 2`: `W = {a, b}` with `a.val < b.val`!
    intro hW2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hW2
    -- Order `a < b`:
    have hab_ex : ∃ a b : Fin k, a.val < b.val ∧ ({x, y} : Finset (Fin k)) = {a, b} := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
      · exact ⟨x, y, h, rfl⟩
      · exact ⟨y, x, h, Finset.pair_comm _ _⟩
    obtain ⟨a, b, hab, hpair⟩ := hab_ex
    rw [hpair] at hAR hdeg_pos_imp hdeg_ge_W hsplit0 hsplit1 hout0 hout1 ⊢
    have hC0_mem : ∀ r : Fin k, C.ec r ∈ C.C0 {a, b} ↔ a.val ≤ r.val ∧ r.val < b.val := by
      intro r; rw [C.mem_C0_iff]
      have hfilt : (({a, b} : Finset (Fin k)).filter fun j => j.val ≤ r.val) =
          if r.val < a.val then ∅ else if r.val < b.val then {a} else {a, b} := by
        ext j; simp only [mem_filter, mem_insert, mem_singleton]
        split_ifs with h1 h2
        · simp only [notMem_empty, iff_false, not_and]; rintro (rfl | rfl) <;> omega
        · simp only [mem_singleton]
          exact ⟨fun ⟨h, hle⟩ => h.resolve_right (fun h' => by rw [h'] at hle; omega), fun h => ⟨Or.inl h, by rw [h]; omega⟩⟩
        · simp only [mem_insert, mem_singleton]
          exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, by rcases h with rfl | rfl <;> omega⟩⟩
      rw [hfilt]; split_ifs with h1 h2
      · rw [card_empty]; exact ⟨fun ⟨_, ho⟩ => absurd ho (by decide), fun ⟨h3, _⟩ => by omega⟩
      · simp only [card_singleton, odd_one, and_true]; constructor <;> intro _ <;> omega
      · rw [card_pair (Fin.ne_of_val_ne (by omega))]
        exact ⟨fun ⟨_, ho⟩ => absurd ho (by decide), fun ⟨_, h4⟩ => by omega⟩
    have hC1_mem : ∀ r : Fin k, C.ec r ∈ C.C1 {a, b} ↔ r.val < a.val ∨ b.val ≤ r.val := by
      intro r; simp only [ChordlessCircuit.C1, mem_sdiff, mem_image_of_mem _ (mem_univ r), true_and, hC0_mem]
      omega
    have hm0_le : H.cPlusMeet VC (C.C0 {a, b} ∪ A_R) ≤ 1 := by
      simpa using C.cPlusMeet_le_of_reps (C.C0 {a, b}) A_R {a} (fun j hpos => by
        refine ⟨a, mem_singleton_self a, ?_⟩
        have hj_in : a.val ≤ j.val ∧ j.val ≤ b.val := by
          rcases hdeg_pos_imp _ (C.C0_sub_EC {a, b}) j hpos with h1 | h2 | h3
          · rcases mem_insert.mp h1 with rfl | h1'
            · omega
            · rw [mem_singleton.mp h1']; omega
          · rw [hC0_mem] at h2; omega
          · rw [hC0_mem, prevMod_val_eq] at h3; split_ifs at h3 <;> omega
        exact C.reach_interval (C.C0 {a, b}) a j hj_in.1 (fun r hr1 hr2 => (hC0_mem r).mpr ⟨hr1, by omega⟩))
    have hm0_ge : 1 ≤ H.cPlusMeet VC (C.C0 {a, b} ∪ A_R) :=
      C.cPlusMeet_pos_of_mem _ _ a (hdeg_ge_W _ a (by simp))
    have hm1_le : H.cPlusMeet VC (C.C1 {a, b} ∪ A_R) ≤ 1 := by
      simpa using C.cPlusMeet_le_of_reps (C.C1 {a, b}) A_R {a} (fun j hpos => by
        refine ⟨a, mem_singleton_self a, ?_⟩
        have hj_out : j.val ≤ a.val ∨ b.val ≤ j.val := by
          rcases hdeg_pos_imp _ (C.C1_sub_EC {a, b}) j hpos with h1 | h2 | h3
          · rcases mem_insert.mp h1 with rfl | h1'
            · omega
            · rw [mem_singleton.mp h1']; omega
          · rw [hC1_mem] at h2; omega
          · rw [hC1_mem, prevMod_val_eq] at h3; split_ifs at h3 <;> omega
        rcases hj_out with hja | hbj
        · exact (C.reach_interval (C.C1 {a, b}) j a hja (fun r _ hr2 => (hC1_mem r).mpr (Or.inl hr2))).symm
        · have hr0a : (H.toSimpleGraph (C.C1 {a, b})).Reachable (C.vc ⟨0, hk0⟩) (C.vc a) :=
            C.reach_interval (C.C1 {a, b}) ⟨0, hk0⟩ a (Nat.zero_le _)
              (fun r _ hr2 => (hC1_mem r).mpr (Or.inl hr2))
          have hr_last : (H.toSimpleGraph (C.C1 {a, b})).Adj (C.vc ⟨k - 1, by omega⟩) (C.vc ⟨0, hk0⟩) :=
            C.adj_last_zero _ ((hC1_mem ⟨k - 1, by omega⟩).mpr (Or.inr (by dsimp; omega)))
          have hr_jl : (H.toSimpleGraph (C.C1 {a, b})).Reachable (C.vc j) (C.vc ⟨k - 1, by omega⟩) :=
            C.reach_interval (C.C1 {a, b}) j ⟨k - 1, by omega⟩ (by dsimp; omega)
              (fun r hr1 _ => (hC1_mem r).mpr (Or.inr (by omega)))
          exact (hr0a.symm.trans hr_last.symm.reachable).trans hr_jl.symm)
    have hm1_ge : 1 ≤ H.cPlusMeet VC (C.C1 {a, b} ∪ A_R) :=
      C.cPlusMeet_pos_of_mem _ _ a (hdeg_ge_W _ a (by simp))
    omega
  · -- Case `W.card = 4`: extract `a < b < c < d` with `W = {a, b, c, d}`!
    intro hW4
    let a := W.min' (card_pos.mp (by omega))
    have haW : a ∈ W := min'_mem W _
    let W1 := W.erase a
    have hW1_card : W1.card = 3 := by rw [card_erase_of_mem haW, hW4]
    let b := W1.min' (card_pos.mp (by omega))
    have hbW1 : b ∈ W1 := min'_mem W1 _
    let W2 := W1.erase b
    have hW2_card : W2.card = 2 := by rw [card_erase_of_mem hbW1, hW1_card]
    let c := W2.min' (card_pos.mp (by omega))
    have hcW2 : c ∈ W2 := min'_mem W2 _
    let W3 := W2.erase c
    have hW3_card : W3.card = 1 := by rw [card_erase_of_mem hcW2, hW2_card]
    obtain ⟨d, hW3_eq⟩ := Finset.card_eq_one.mp hW3_card
    have hdW3 : d ∈ W3 := hW3_eq ▸ mem_singleton_self d
    have hab : a.val < b.val := lt_of_le_of_ne (min'_le W b (mem_erase.mp hbW1).2)
      (Fin.val_ne_of_ne (mem_erase.mp hbW1).1.symm)
    have hbc : b.val < c.val := lt_of_le_of_ne (min'_le W1 c (mem_erase.mp hcW2).2)
      (Fin.val_ne_of_ne (mem_erase.mp hcW2).1.symm)
    have hcd : c.val < d.val := lt_of_le_of_ne (min'_le W2 d (mem_erase.mp hdW3).2)
      (Fin.val_ne_of_ne (mem_erase.mp hdW3).1.symm)
    have hWeq : W = {a, b, c, d} := by
      have h3 : W2 = insert c {d} := by rw [← hW3_eq]; exact (insert_erase hcW2).symm
      have h2 : W1 = insert b W2 := (insert_erase hbW1).symm
      have h1 : W = insert a W1 := (insert_erase haW).symm
      rw [h1, h2, h3]
    have hC0_mem : ∀ r : Fin k, C.ec r ∈ C.C0 W ↔
        (a.val ≤ r.val ∧ r.val < b.val) ∨ (c.val ≤ r.val ∧ r.val < d.val) := by
      intro r; rw [C.mem_C0_iff, hWeq]
      have hfilt : (({a, b, c, d} : Finset (Fin k)).filter fun j => j.val ≤ r.val) =
          if r.val < a.val then ∅
          else if r.val < b.val then {a}
          else if r.val < c.val then {a, b}
          else if r.val < d.val then {a, b, c}
          else {a, b, c, d} := by
        ext j; simp only [mem_filter, mem_insert, mem_singleton]
        split_ifs with h1 h2 h3 h4
        · simp only [notMem_empty, iff_false, not_and]; rintro (rfl | rfl | rfl | rfl) <;> omega
        · simp only [mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hle⟩ <;> first | rfl | omega
          · rintro rfl; exact ⟨Or.inl rfl, by omega⟩
        · simp only [mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hle⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
          · rintro (rfl | rfl) <;> exact ⟨by tauto, by omega⟩
        · simp only [mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hle⟩ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | omega
          · rintro (rfl | rfl | rfl) <;> exact ⟨by tauto, by omega⟩
        · simp only [mem_insert, mem_singleton]
          constructor
          · rintro ⟨h, _⟩; exact h
          · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by tauto, by omega⟩
      rw [hfilt]; split_ifs with h1 h2 h3 h4
      · rw [card_empty]; exact ⟨fun ⟨_, ho⟩ => absurd ho (by decide), fun h => by omega⟩
      · simp only [card_singleton, odd_one, and_true]; constructor <;> intro _ <;> omega
      · rw [card_pair (Fin.ne_of_val_ne (by omega))]
        exact ⟨fun ⟨_, ho⟩ => absurd ho (by decide), fun h => by omega⟩
      · have hc3 : ({a, b, c} : Finset (Fin k)).card = 3 := by
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩),
            card_pair (Fin.ne_of_val_ne (by omega))]
        rw [hc3]; simp only [show Odd 3 from ⟨1, rfl⟩, and_true]; constructor <;> intro _ <;> omega
      · have hc4 : ({a, b, c, d} : Finset (Fin k)).card = 4 := by rw [← hWeq]; exact hW4
        rw [hc4]; simp only [show ¬ Odd 4 by decide, and_false, false_iff]; omega
    have hC1_mem : ∀ r : Fin k, C.ec r ∈ C.C1 W ↔
        r.val < a.val ∨ (b.val ≤ r.val ∧ r.val < c.val) ∨ d.val ≤ r.val := by
      intro r; simp only [ChordlessCircuit.C1, mem_sdiff, mem_image_of_mem _ (mem_univ r), true_and, hC0_mem]
      omega
    have hm0_le : H.cPlusMeet VC (C.C0 W ∪ A_R) ≤ 2 := by
      have hcard_ac : ({a, c} : Finset (Fin k)).card ≤ 2 := card_le_two
      refine (C.cPlusMeet_le_of_reps (C.C0 W) A_R {a, c} (fun j hpos => ?_)).trans hcard_ac
      have hj_in : (a.val ≤ j.val ∧ j.val ≤ b.val) ∨ (c.val ≤ j.val ∧ j.val ≤ d.val) := by
        rcases hdeg_pos_imp _ (C.C0_sub_EC W) j hpos with h1 | h2 | h3
        · rw [hWeq] at h1; simp only [mem_insert, mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl | rfl <;> omega
        · rw [hC0_mem] at h2; omega
        · rw [hC0_mem, prevMod_val_eq] at h3; split_ifs at h3 <;> omega
      rcases hj_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨a, by simp, C.reach_interval _ a j h1 (fun r hr1 hr2 => (hC0_mem r).mpr (Or.inl ⟨hr1, by omega⟩))⟩
      · exact ⟨c, by simp, C.reach_interval _ c j h1 (fun r hr1 hr2 => (hC0_mem r).mpr (Or.inr ⟨hr1, by omega⟩))⟩
    have hm0_ge : 1 ≤ H.cPlusMeet VC (C.C0 W ∪ A_R) :=
      C.cPlusMeet_pos_of_mem _ _ a (hdeg_ge_W _ a haW)
    have hm1_le : H.cPlusMeet VC (C.C1 W ∪ A_R) ≤ 2 := by
      have hcard_ab : ({a, b} : Finset (Fin k)).card ≤ 2 := card_le_two
      refine (C.cPlusMeet_le_of_reps (C.C1 W) A_R {a, b} (fun j hpos => ?_)).trans hcard_ab
      have hj_in : j.val ≤ a.val ∨ (b.val ≤ j.val ∧ j.val ≤ c.val) ∨ d.val ≤ j.val := by
        rcases hdeg_pos_imp _ (C.C1_sub_EC W) j hpos with h1 | h2 | h3
        · rw [hWeq] at h1; simp only [mem_insert, mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl | rfl <;> omega
        · rw [hC1_mem] at h2; omega
        · rw [hC1_mem, prevMod_val_eq] at h3; split_ifs at h3 <;> omega
      rcases hj_in with hja | ⟨h1, h2⟩ | hdj
      · exact ⟨a, by simp, (C.reach_interval _ j a hja (fun r _ hr2 => (hC1_mem r).mpr (Or.inl hr2))).symm⟩
      · exact ⟨b, by simp, C.reach_interval _ b j h1 (fun r hr1 hr2 => (hC1_mem r).mpr (Or.inr (Or.inl ⟨hr1, by omega⟩)))⟩
      · refine ⟨a, by simp, ?_⟩
        have hr0a : (H.toSimpleGraph (C.C1 W)).Reachable (C.vc ⟨0, hk0⟩) (C.vc a) :=
          C.reach_interval _ ⟨0, hk0⟩ a (Nat.zero_le _) (fun r _ hr2 => (hC1_mem r).mpr (Or.inl hr2))
        have hr_last : (H.toSimpleGraph (C.C1 W)).Adj (C.vc ⟨k - 1, by omega⟩) (C.vc ⟨0, hk0⟩) :=
          C.adj_last_zero _ ((hC1_mem ⟨k - 1, by omega⟩).mpr (Or.inr (Or.inr (by dsimp; omega))))
        have hr_jl : (H.toSimpleGraph (C.C1 W)).Reachable (C.vc j) (C.vc ⟨k - 1, by omega⟩) :=
          C.reach_interval _ j ⟨k - 1, by omega⟩ (by dsimp; omega)
            (fun r hr1 _ => (hC1_mem r).mpr (Or.inr (Or.inr (by omega))))
        exact (hr0a.symm.trans hr_last.symm.reachable).trans hr_jl.symm
    have hm1_ge : 1 ≤ H.cPlusMeet VC (C.C1 W ∪ A_R) :=
      C.cPlusMeet_pos_of_mem _ _ a (hdeg_ge_W _ a haW)
    omega

/-- Deleting a single edge `f` of a cycle `EC` (`H.boundary EC = ∅`) restricts the cycle space
to `{A ∈ H.coset ∅ | f ∉ A}`, which has exact cardinality `|H.coset ∅| / 2`, preserving `cPlus`. -/
lemma C_rat_deleteEdge_of_cycle (H : Coset.Multigraph V E) (EC : Finset E)
    (hbd : H.boundary EC = ∅) (f : E) (hf : f ∈ EC) :
    C_rat (Reduction.deleteEdges H {f}) =
      (2 * ∑ A ∈ (H.coset ∅).filter (fun A => f ∉ A), (H.cPlus A : ℚ)) /
        ((H.coset ∅).card : ℚ) := by
  let Hf := Reduction.deleteEdges H {f}
  let liftE (B : Finset {e : E // e ∉ ({f} : Finset E)}) : Finset E := B.image Subtype.val
  have hdeg_lift : ∀ B (x : V), Hf.deg B x = H.deg (liftE B) x := fun B x => by
    unfold Coset.Multigraph.deg
    refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro e he; obtain ⟨heB, hinc⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_image_of_mem _ heB, hinc⟩
    · intro e he; obtain ⟨heL, hinc⟩ := mem_filter.mp he
      rcases mem_image.mp heL with ⟨e', he', rfl⟩
      exact ⟨e', mem_filter.mpr ⟨he', hinc⟩, rfl⟩
  have hreach_lift : ∀ B x y, (Hf.toSimpleGraph B).Reachable x y ↔ (H.toSimpleGraph (liftE B)).Reachable x y := by
    intro B x y
    have hadj : ∀ p q, (Hf.toSimpleGraph B).Adj p q ↔ (H.toSimpleGraph (liftE B)).Adj p q := fun p q => by
      constructor
      · rintro ⟨e, heB, hp⟩; exact ⟨e.1, mem_image_of_mem _ heB, hp⟩
      · rintro ⟨e, heL, hp⟩; rcases mem_image.mp heL with ⟨e', he', rfl⟩; exact ⟨e', he', hp⟩
    exact ⟨fun hr => hr.mono (fun p q h => (hadj p q).mp h), fun hr => hr.mono (fun p q h => (hadj p q).mpr h)⟩
  have hcPlus_lift : ∀ B, Hf.cPlus B = H.cPlus (liftE B) := fun B => by
    rw [Hf.cPlus_eq_card_nonemptyComps, H.cPlus_eq_card_nonemptyComps]
    let φ : (Hf.toSimpleGraph B).ConnectedComponent → (H.toSimpleGraph (liftE B)).ConnectedComponent :=
      SimpleGraph.ConnectedComponent.lift
        (fun x => (H.toSimpleGraph (liftE B)).connectedComponentMk x)
        (fun _ _ h _ => SimpleGraph.ConnectedComponent.eq.mpr ((hreach_lift B _ _).mp ⟨h⟩))
    refine Finset.card_bij (fun c _ => φ c) ?_ ?_ ?_
    · intro c hc; obtain ⟨v, hvc, hvpos⟩ := (mem_filter.mp hc).2
      rw [← hvc]; exact mem_filter.mpr ⟨mem_univ _, v, rfl, by rw [← hdeg_lift B v]; exact hvpos⟩
    · intro c₁ _ c₂ _ heq
      rw [← c₁.out_eq, ← c₂.out_eq] at heq ⊢
      exact SimpleGraph.ConnectedComponent.eq.mpr ((hreach_lift B _ _).mpr (SimpleGraph.ConnectedComponent.exact heq))
    · intro d hd; obtain ⟨v, hvd, hvpos⟩ := (mem_filter.mp hd).2
      exact ⟨(Hf.toSimpleGraph B).connectedComponentMk v,
        mem_filter.mpr ⟨mem_univ _, v, rfl, by rw [hdeg_lift B v]; exact hvpos⟩, hvd⟩
  -- Biject `Hf.coset ∅` with `(H.coset ∅).filter (f ∉ ·)`!
  have hmap_mem : ∀ B ∈ Hf.coset ∅, liftE B ∈ (H.coset ∅).filter (fun A => f ∉ A) := by
    intro B hB
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · ext v; rw [H.mem_boundary, iff_false_intro (notMem_empty v), iff_false, Nat.not_odd_iff_even, ← hdeg_lift B v]
      exact Hf.even_deg_of_mem_coset_empty hB v
    · intro hm; rcases mem_image.mp hm with ⟨e, _, he⟩; exact e.2 (mem_singleton.mpr he)
  have hmap_inj : ∀ B₁ ∈ Hf.coset ∅, ∀ B₂ ∈ Hf.coset ∅, liftE B₁ = liftE B₂ → B₁ = B₂ := by
    intro B₁ _ B₂ _ heq; ext e
    have := congrArg (fun s => e.1 ∈ s) heq
    simp only [liftE, mem_image] at this
    constructor
    · intro h1; rcases this.mp ⟨e, h1, rfl⟩ with ⟨e', he', hv⟩; exact Subtype.ext hv ▸ he'
    · intro h2; rcases this.mpr ⟨e, h2, rfl⟩ with ⟨e', he', hv⟩; exact Subtype.ext hv ▸ he'
  have hmap_surj : ∀ A ∈ (H.coset ∅).filter (fun A => f ∉ A), ∃ B, ∃ _ : B ∈ Hf.coset ∅, liftE B = A := by
    intro A hA; obtain ⟨hAc, hfnot⟩ := mem_filter.mp hA
    let B : Finset {e : E // e ∉ ({f} : Finset E)} := Finset.univ.filter fun e => e.1 ∈ A
    have hlift : liftE B = A := by
      ext e; simp only [liftE, B, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨e', he', h⟩ => h ▸ he', fun heA => ⟨⟨e, fun hm => hfnot (mem_singleton.mp hm ▸ heA)⟩, heA, rfl⟩⟩
    refine ⟨B, mem_filter.mpr ⟨mem_univ _, ?_⟩, hlift⟩
    ext v; rw [Hf.mem_boundary, iff_false_intro (notMem_empty v), iff_false, Nat.not_odd_iff_even, hdeg_lift B v, hlift]
    exact H.even_deg_of_mem_coset_empty hAc v
  have hcard_f : (Hf.coset ∅).card = ((H.coset ∅).filter (fun A => f ∉ A)).card :=
    Finset.card_bij (fun B _ => liftE B) hmap_mem hmap_inj hmap_surj
  have hsum_f : ∑ B ∈ Hf.coset ∅, (Hf.cPlus B : ℚ) =
      ∑ A ∈ (H.coset ∅).filter (fun A => f ∉ A), (H.cPlus A : ℚ) :=
    Finset.sum_bij (fun B _ => liftE B) hmap_mem hmap_inj hmap_surj (fun B _ => by exact_mod_cast hcPlus_lift B)
  -- Show `2 * |{A ∈ H.coset ∅ | f ∉ A}| = |H.coset ∅|` via involution `A ↦ symmDiff A EC`!
  have hhalf : ((H.coset ∅).filter (fun A => f ∉ A)).card = ((H.coset ∅).filter (fun A => f ∈ A)).card := by
    refine Finset.card_bij (fun A _ => symmDiff A EC) ?_ ?_ ?_
    · intro A hA; obtain ⟨hAc, hfnot⟩ := mem_filter.mp hA
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [H.boundary_symmDiff, (mem_filter.mp hAc).2, hbd, ← bot_eq_empty, symmDiff_bot]
      · rw [mem_symmDiff]; exact Or.inr ⟨hf, hfnot⟩
    · intro A₁ _ A₂ _ heq
      have := congrArg (fun X => symmDiff EC X) heq
      rw [symmDiff_comm A₁ EC, symmDiff_comm A₂ EC, symmDiff_symmDiff_cancel_left, symmDiff_symmDiff_cancel_left] at this
      exact this
    · intro A hA; obtain ⟨hAc, hfin⟩ := mem_filter.mp hA
      refine ⟨symmDiff A EC, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩,
        by rw [symmDiff_comm (symmDiff A EC) EC, symmDiff_comm A EC, symmDiff_symmDiff_cancel_left]⟩
      · rw [H.boundary_symmDiff, (mem_filter.mp hAc).2, hbd, ← bot_eq_empty, symmDiff_bot]
      · rw [mem_symmDiff]; rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> [exact h2 hf; exact h2 hfin]
  have htot := Finset.card_filter_add_card_filter_not (s := H.coset ∅) (p := fun A => f ∈ A)
  have h2card : 2 * ((H.coset ∅).filter (fun A => f ∉ A)).card = (H.coset ∅).card := by omega
  have hcard_pos : (0 : ℚ) < ((Hf.coset ∅).card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, by simp [Coset.Multigraph.coset, Coset.Multigraph.boundary_empty]⟩)
  have h2cardQ : ((H.coset ∅).card : ℚ) = 2 * ((Hf.coset ∅).card : ℚ) := by
    rw [hcard_f, ← h2card]; push_cast; ring
  change C_rat Hf = _
  unfold C_rat
  rw [hsum_f, h2cardQ]
  field_simp [ne_of_gt hcard_pos]

/-- **Single-Circuit Random-Deletion Loss Bound (`single_circuit_random_deletion_loss`, Section 9.2)**:
For any chordless `k`-circuit `C` (`k ∈ {4, 5, 6}`) with connected exterior and any nonempty
eligible edge list `elig` (balanced across even/odd indices when `k = 6`), deleting a uniformly
random eligible edge `f ∈ E_elig` decreases `C_rat` by at most `totalEligMaskLoss k elig / (|E_elig| * 2^k)`. -/
theorem single_circuit_random_deletion_loss (H : Coset.Multigraph V E) {k : ℕ}
    (C : ChordlessCircuit H k) (elig : List ℕ)
    (hnodup : elig.Nodup) (hne : elig ≠ []) (hlt : ∀ i ∈ elig, i < k)
    (hbal6 : k = 6 → 2 * (elig.filter fun i => i % 2 == 0).length = elig.length) :
    let E_elig : Finset E := (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image C.ec
    C_rat H - (∑ f ∈ E_elig, C_rat (Reduction.deleteEdges H {f})) / (E_elig.card : ℚ) ≤
      (totalEligMaskLoss k elig : ℚ) / ((E_elig.card : ℚ) * (2 ^ k : ℚ)) := by
  intro E_elig
  have hk4 := C.k_ge4
  have hk6 := C.k_le6
  let EC := Finset.univ.image C.ec
  let R := Finset.univ \ EC
  have hEelig_sub : E_elig ⊆ EC := Finset.image_subset_image (filter_subset _ _)
  have hEelig_card : E_elig.card = elig.length := by
    rw [card_image_of_injective _ C.ec_inj, ← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro i hi; exact List.mem_toFinset.mpr (mem_filter.mp hi).2
    · intro n hn
      have hne' := List.mem_toFinset.mp hn
      exact ⟨⟨n, hlt n hne'⟩, mem_filter.mpr ⟨mem_univ _, hne'⟩, rfl⟩
  have hLpos : 0 < E_elig.card := by rw [hEelig_card]; exact List.length_pos_iff.mpr hne
  have hLposQ : (0 : ℚ) < (E_elig.card : ℚ) := Nat.cast_pos.mpr hLpos
  have hcos_pos : (0 : ℚ) < ((H.coset ∅).card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, by simp [Coset.Multigraph.coset, Coset.Multigraph.boundary_empty]⟩)
  -- Express `C_rat H - avg_f C_rat (H - f)` as a single weighted sum over `A ∈ H.coset ∅`!
  have hlhs_eq :
      C_rat H - (∑ f ∈ E_elig, C_rat (Reduction.deleteEdges H {f})) / (E_elig.card : ℚ) =
      (∑ A ∈ H.coset ∅, (((E_elig.card : ℤ) - 2 * ((E_elig.filter fun f => f ∉ A).card : ℤ) : ℤ) : ℚ) *
        (H.cPlus A : ℚ)) / ((E_elig.card : ℚ) * ((H.coset ∅).card : ℚ)) := by
    have hsum_del : ∑ f ∈ E_elig, C_rat (Reduction.deleteEdges H {f}) =
        (2 * ∑ A ∈ H.coset ∅, ((E_elig.filter fun f => f ∉ A).card : ℚ) * (H.cPlus A : ℚ)) /
          ((H.coset ∅).card : ℚ) := by
      have h1 : ∑ f ∈ E_elig, C_rat (Reduction.deleteEdges H {f}) =
          (∑ f ∈ E_elig, 2 * ∑ A ∈ (H.coset ∅).filter (fun A => f ∉ A), (H.cPlus A : ℚ)) /
            ((H.coset ∅).card : ℚ) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun f hf => C_rat_deleteEdge_of_cycle H EC C.boundary_EC f (hEelig_sub hf)
      rw [h1, ← Finset.mul_sum]
      congr 2
      have hswap : ∑ f ∈ E_elig, ∑ A ∈ (H.coset ∅).filter (fun A => f ∉ A), (H.cPlus A : ℚ) =
          ∑ A ∈ H.coset ∅, ∑ f ∈ E_elig.filter (fun f => f ∉ A), (H.cPlus A : ℚ) := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_del]
    unfold C_rat
    have hLne : (E_elig.card : ℚ) ≠ 0 := ne_of_gt hLposQ
    have hCne : ((H.coset ∅).card : ℚ) ≠ 0 := ne_of_gt hcos_pos
    field_simp [hLne, hCne]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    push_cast; ring
  -- Partition `H.coset ∅` by `(W_even, A_R ∈ H.cosetIn R (W.image C.vc), b ∈ {0, 1})`!
  let Wevens : Finset (Finset (Fin k)) := (Finset.univ : Finset (Finset (Fin k))).filter (fun W => Even W.card)
  let pairSet := Wevens.sigma (fun W => H.cosetIn R (W.image C.vc))
  let toCos (b : Bool) (p : Σ W : Finset (Fin k), Finset E) : Finset E :=
    (if b then C.C1 p.1 else C.C0 p.1) ∪ p.2
  have hdisj_C_R : ∀ (F A_R : Finset E), F ⊆ EC → A_R ⊆ R → Disjoint F A_R := fun F A_R hF hAR =>
    disjoint_sdiff.mono hF hAR
  have htoCos_mem : ∀ b, ∀ p ∈ pairSet, toCos b p ∈ H.coset ∅ := by
    intro b ⟨W, A_R⟩ hp
    obtain ⟨hWe, hAR⟩ := mem_sigma.mp hp
    have hW : Even W.card := (mem_filter.mp hWe).2
    obtain ⟨hcosR, hsubR⟩ := mem_filter.mp hAR
    have hbdR : H.boundary A_R = W.image C.vc := (mem_filter.mp hcosR).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    cases b
    · dsimp only [toCos]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Coset.Multigraph.union_eq_symmDiff_of_disjoint (hdisj_C_R _ _ (C.C0_sub_EC W) hsubR),
        H.boundary_symmDiff, C.boundary_C0 W hW, hbdR, symmDiff_self, bot_eq_empty]
    · dsimp only [toCos]; simp only [↓reduceIte]
      rw [Coset.Multigraph.union_eq_symmDiff_of_disjoint (hdisj_C_R _ _ (C.C1_sub_EC W) hsubR),
        H.boundary_symmDiff, C.boundary_C1 W hW, hbdR, symmDiff_self, bot_eq_empty]
  have htoCos_inter : ∀ b, ∀ p ∈ pairSet, toCos b p ∩ EC = if b then C.C1 p.1 else C.C0 p.1 := by
    intro b ⟨W, A_R⟩ hp
    have hsubR : A_R ⊆ R := (mem_filter.mp (mem_sigma.mp hp).2).2
    have hsubC : (if b then C.C1 W else C.C0 W) ⊆ EC := by cases b <;> [exact C.C0_sub_EC W; exact C.C1_sub_EC W]
    ext e; simp only [toCos, mem_inter, mem_union]
    constructor
    · rintro ⟨h1 | h2, heEC⟩
      · exact h1
      · exact absurd heEC (mem_sdiff.mp (hsubR h2)).2
    · intro h1; exact ⟨Or.inl h1, hsubC h1⟩
  have htoCos_sdiff : ∀ b, ∀ p ∈ pairSet, toCos b p \ EC = p.2 := by
    intro b ⟨W, A_R⟩ hp
    have hsubR : A_R ⊆ R := (mem_filter.mp (mem_sigma.mp hp).2).2
    have hsubC : (if b then C.C1 W else C.C0 W) ⊆ EC := by cases b <;> [exact C.C0_sub_EC W; exact C.C1_sub_EC W]
    ext e; simp only [toCos, mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1 | h2, heNot⟩
      · exact absurd (hsubC h1) heNot
      · exact h2
    · intro h2; exact ⟨Or.inr h2, (mem_sdiff.mp (hsubR h2)).2⟩
  -- `toCos false` and `toCos true` partition `H.coset ∅` into two disjoint images of `pairSet`!
  have hlast_not_C0 : ∀ W : Finset (Fin k), C.ec ⟨k - 1, by omega⟩ ∉ C.C0 W := by
    intro W hm; rw [C.mem_C0_iff] at hm; dsimp at hm; omega
  have hlast_in_C1 : ∀ W : Finset (Fin k), C.ec ⟨k - 1, by omega⟩ ∈ C.C1 W := by
    intro W; exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), hlast_not_C0 W⟩
  have hdecomp : ∀ A ∈ H.coset ∅,
      ∃ (b : Bool) (p : Σ W : Finset (Fin k), Finset E), p ∈ pairSet ∧ toCos b p = A := by
    intro A hA
    let A_C := A ∩ EC
    let A_R := A \ EC
    have hsubR : A_R ⊆ R := fun e he => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp he).2⟩
    have hsubC : A_C ⊆ EC := inter_subset_right
    have hA_un : A = A_C ∪ A_R := by ext e; simp only [A_C, A_R, mem_union, mem_inter, mem_sdiff]; tauto
    have hbd_eq : H.boundary A_R = H.boundary A_C := by
      have h0 : H.boundary A = ∅ := (mem_filter.mp hA).2
      rw [hA_un, Coset.Multigraph.union_eq_symmDiff_of_disjoint (hdisj_C_R _ _ hsubC hsubR), H.boundary_symmDiff] at h0
      exact (symmDiff_eq_bot.mp h0).symm
    have hbd_sub : H.boundary A_C ⊆ Finset.univ.image C.vc :=
      H.boundary_subset_of_subset_edgesIn (hsubC.trans (C.chordless ▸ Subset.rfl))
    let W : Finset (Fin k) := Finset.univ.filter fun j => C.vc j ∈ H.boundary A_C
    have hWim : W.image C.vc = H.boundary A_C := by
      ext v; simp only [W, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hv; rcases mem_image.mp (hbd_sub hv) with ⟨j, _, rfl⟩; exact ⟨j, hv, rfl⟩
    have hWe : Even W.card := by
      rw [← card_image_of_injective W C.vc_inj, hWim]; exact H.boundary_even_card A_C
    have hAR_mem : A_R ∈ H.cosetIn R (W.image C.vc) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hbd_eq.trans hWim.symm⟩, hsubR⟩
    have hsym_sub : symmDiff A_C (C.C0 W) ⊆ EC := fun e he => by
      rcases mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hsubC h1
      · exact C.C0_sub_EC W h2
    have hsym_bd : H.boundary (symmDiff A_C (C.C0 W)) = ∅ := by
      rw [H.boundary_symmDiff, C.boundary_C0 W hWe, hWim, symmDiff_self, bot_eq_empty]
    rcases C.sub_EC_boundary_empty hsym_sub hsym_bd with h0 | h1
    · have hAC0 : A_C = C.C0 W := symmDiff_eq_bot.mp h0
      refine ⟨false, ⟨W, A_R⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hWe⟩, hAR_mem⟩, ?_⟩
      dsimp only [toCos]; simp only [Bool.false_eq_true, ↓reduceIte, ← hAC0, ← hA_un]
    · have hAC1 : A_C = C.C1 W := by
        rw [C.C1_eq_symmDiff]
        have := congrArg (fun X => symmDiff (C.C0 W) X) h1
        rw [symmDiff_comm A_C (C.C0 W), symmDiff_symmDiff_cancel_left] at this
        exact this
      refine ⟨true, ⟨W, A_R⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hWe⟩, hAR_mem⟩, ?_⟩
      dsimp only [toCos]; simp only [↓reduceIte, ← hAC1, ← hA_un]
  have hbij_inj : ∀ b₁ p₁, p₁ ∈ pairSet → ∀ b₂ p₂, p₂ ∈ pairSet →
      toCos b₁ p₁ = toCos b₂ p₂ → b₁ = b₂ ∧ p₁ = p₂ := by
    intro b₁ ⟨W₁, R₁⟩ hp₁ b₂ ⟨W₂, R₂⟩ hp₂ heq
    have hR : R₁ = R₂ := by
      have h1 := htoCos_sdiff b₁ ⟨W₁, R₁⟩ hp₁
      have h2 := htoCos_sdiff b₂ ⟨W₂, R₂⟩ hp₂
      dsimp only at h1 h2
      rw [← h1, ← h2, heq]
    have hW : W₁ = W₂ := by
      have h1 : H.boundary R₁ = W₁.image C.vc := (mem_filter.mp (mem_filter.mp (mem_sigma.mp hp₁).2).1).2
      have h2 : H.boundary R₂ = W₂.image C.vc := (mem_filter.mp (mem_filter.mp (mem_sigma.mp hp₂).2).1).2
      rw [hR] at h1
      have him : W₁.image C.vc = W₂.image C.vc := h1.symm.trans h2
      ext j
      have := congrArg (fun s => C.vc j ∈ s) him
      simpa [C.vc_inj.eq_iff] using this
    subst hW; subst hR
    have hb : b₁ = b₂ := by
      by_contra hne
      have hinter := congrArg (fun s => C.ec ⟨k - 1, by omega⟩ ∈ s ∩ EC) heq
      rw [htoCos_inter b₁ _ hp₁, htoCos_inter b₂ _ hp₂] at hinter
      cases b₁ <;> cases b₂
      · exact hne rfl
      · simp [hlast_not_C0 W₁, hlast_in_C1 W₁] at hinter
      · simp [hlast_not_C0 W₁, hlast_in_C1 W₁] at hinter
      · exact hne rfl
    exact ⟨hb, rfl⟩
  -- Compute `|(H.coset ∅)| = 2^k * |(H.cosetIn R ∅)|`!
  let M := (H.cosetIn R ∅).card
  have hpair_card : pairSet.card = 2 ^ (k - 1) * M := by
    rw [Finset.card_sigma]
    have hsum : ∑ W ∈ Wevens, (H.cosetIn R (W.image C.vc)).card = ∑ _W ∈ Wevens, M :=
      Finset.sum_congr rfl fun W hW => C.card_cosetIn_R W (mem_filter.mp hW).2
    rw [hsum, Finset.sum_const, smul_eq_mul]
    have hWev_card : Wevens.card = 2 ^ (k - 1) := by
      have h := Coset.Multigraph.card_even_subsets (S := (Finset.univ : Finset (Fin k)))
        ⟨⟨0, by omega⟩, mem_univ _⟩
      have heq : Wevens = (Finset.univ : Finset (Fin k)).powerset.filter (fun W => Even W.card) := by
        ext W; simp [Wevens]
      rw [heq, h, card_univ, Fintype.card_fin]
    rw [hWev_card]
  have hcos_card : (H.coset ∅).card = 2 ^ k * M := by
    have hbij : (H.coset ∅).card = (Finset.univ (α := Bool) ×ˢ pairSet).card := by
      symm
      refine Finset.card_bij (fun x _ => toCos x.1 x.2) ?_ ?_ ?_
      · intro ⟨b, p⟩ hx; exact htoCos_mem b p (mem_product.mp hx).2
      · intro ⟨b₁, p₁⟩ h1 ⟨b₂, p₂⟩ h2 heq
        obtain ⟨hb, hp⟩ := hbij_inj b₁ p₁ (mem_product.mp h1).2 b₂ p₂ (mem_product.mp h2).2 heq
        exact Prod.ext hb hp
      · intro A hA; obtain ⟨b, p, hp, heq⟩ := hdecomp A hA
        exact ⟨(b, p), mem_product.mpr ⟨mem_univ _, hp⟩, heq⟩
    rw [hbij, Finset.card_product, card_univ, Fintype.card_bool, hpair_card]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow, mul_assoc]
  -- Now rewrite the weighted sum over `H.coset ∅` by pairing `toCos false p` and `toCos true p`!
  let wt (A : Finset E) : ℤ := (E_elig.card : ℤ) - 2 * ((E_elig.filter fun f => f ∉ A).card : ℤ)
  have hsum_pair : ∑ A ∈ H.coset ∅, ((wt A : ℚ) * (H.cPlus A : ℚ)) =
      ∑ p ∈ pairSet, ((wt (toCos false p) : ℚ) * (H.cPlus (toCos false p) : ℚ) +
                      (wt (toCos true p) : ℚ) * (H.cPlus (toCos true p) : ℚ)) := by
    have h1 : ∑ A ∈ H.coset ∅, ((wt A : ℚ) * (H.cPlus A : ℚ)) =
        ∑ x ∈ Finset.univ (α := Bool) ×ˢ pairSet, ((wt (toCos x.1 x.2) : ℚ) * (H.cPlus (toCos x.1 x.2) : ℚ)) := by
      symm
      refine Finset.sum_bij (fun x _ => toCos x.1 x.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨b, p⟩ hx; exact htoCos_mem b p (mem_product.mp hx).2
      · intro ⟨b₁, p₁⟩ h1 ⟨b₂, p₂⟩ h2 heq
        obtain ⟨hb, hp⟩ := hbij_inj b₁ p₁ (mem_product.mp h1).2 b₂ p₂ (mem_product.mp h2).2 heq
        exact Prod.ext hb hp
      · intro A hA; obtain ⟨b, p, hp, heq⟩ := hdecomp A hA
        exact ⟨(b, p), mem_product.mpr ⟨mem_univ _, hp⟩, heq⟩
    rw [h1, Finset.sum_product, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by dsimp only; exact add_comm _ _
  -- Bound each pair `p = ⟨W, A_R⟩ ∈ pairSet` by `(eligMaskLoss k elig (finsetToMask W) : ℚ)`!
  have hpair_bound : ∀ p ∈ pairSet,
      (wt (toCos false p) : ℚ) * (H.cPlus (toCos false p) : ℚ) +
      (wt (toCos true p) : ℚ) * (H.cPlus (toCos true p) : ℚ) ≤
        (eligMaskLoss k elig (finsetToMask p.1) : ℚ) := by
    intro ⟨W, A_R⟩ hp
    obtain ⟨hWe, hAR⟩ := mem_sigma.mp hp
    have hW : Even W.card := (mem_filter.mp hWe).2
    -- Compute `wt (toCos false p)` and `wt (toCos true p)` via `c0 := (E_elig ∩ C.C0 W).card`!
    let c0 := (E_elig ∩ C.C0 W).card
    have hnot0 : (E_elig.filter fun f => f ∉ toCos false ⟨W, A_R⟩).card + c0 = E_elig.card := by
      have heq : E_elig.filter (fun f => f ∈ toCos false ⟨W, A_R⟩) = E_elig ∩ C.C0 W := by
        ext f; simp only [mem_filter, mem_inter]
        constructor
        · rintro ⟨hfE, hfA⟩
          have hfI : f ∈ toCos false ⟨W, A_R⟩ ∩ EC := mem_inter.mpr ⟨hfA, hEelig_sub hfE⟩
          rw [htoCos_inter false ⟨W, A_R⟩ hp] at hfI
          simp only [Bool.false_eq_true, ↓reduceIte] at hfI
          exact ⟨hfE, hfI⟩
        · rintro ⟨hfE, hf0⟩; exact ⟨hfE, mem_union_left _ hf0⟩
      have htot := Finset.card_filter_add_card_filter_not (s := E_elig) (p := fun f => f ∈ toCos false ⟨W, A_R⟩)
      rw [heq] at htot; omega
    have hnot1 : (E_elig.filter fun f => f ∉ toCos true ⟨W, A_R⟩).card = c0 := by
      congr 1; ext f; simp only [mem_filter, mem_inter]
      constructor
      · rintro ⟨hfE, hfnot⟩
        refine ⟨hfE, ?_⟩
        have hfEC := hEelig_sub hfE
        by_contra hnot0'
        apply hfnot; exact mem_union_left _ (mem_sdiff.mpr ⟨hfEC, hnot0'⟩)
      · rintro ⟨hfE, hf0⟩
        refine ⟨hfE, fun hfA => ?_⟩
        have hfI : f ∈ toCos true ⟨W, A_R⟩ ∩ EC := mem_inter.mpr ⟨hfA, hEelig_sub hfE⟩
        rw [htoCos_inter true ⟨W, A_R⟩ hp] at hfI
        simp only [↓reduceIte] at hfI
        exact (mem_sdiff.mp hfI).2 hf0
    have hwt0 : wt (toCos false ⟨W, A_R⟩) = 2 * (c0 : ℤ) - (E_elig.card : ℤ) := by
      dsimp only [wt]; omega
    have hwt1 : wt (toCos true ⟨W, A_R⟩) = - (2 * (c0 : ℤ) - (E_elig.card : ℤ)) := by
      dsimp only [wt]; omega
    -- Also show `c0 = (elig.filter fun i => cycleC0Edge k (finsetToMask W) i).length`!
    have hc0_eq : c0 = (elig.filter fun i => cycleC0Edge k (finsetToMask W) i).length := by
      have hnodup_f : (elig.filter fun i => cycleC0Edge k (finsetToMask W) i).Nodup := hnodup.filter _
      rw [← List.toFinset_card_of_nodup hnodup_f]
      dsimp only [c0]
      refine Finset.card_bij (fun e he => (Finset.mem_image.mp (hEelig_sub (mem_inter.mp he).1)).choose.val) ?_ ?_ ?_
      · intro e he
        obtain ⟨heE, he0⟩ := mem_inter.mp he
        set i := (Finset.mem_image.mp (hEelig_sub heE)).choose
        have hi_eq : C.ec i = e := (Finset.mem_image.mp (hEelig_sub heE)).choose_spec.2
        have hi_elig : i.val ∈ elig := by
          rcases mem_image.mp heE with ⟨j, hj, hje⟩
          have : j = i := C.ec_inj (hje.trans hi_eq.symm)
          rw [← this]; exact (mem_filter.mp hj).2
        have hi_c0 : cycleC0Edge k (finsetToMask W) i.val = true := by
          rw [cycleC0Edge_finsetToMask, ← C.mem_C0_iff]; rwa [hi_eq]
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hi_elig, hi_c0⟩)
      · intro e₁ h₁ e₂ h₂ heq
        have h1eq := (Finset.mem_image.mp (hEelig_sub (mem_inter.mp h₁).1)).choose_spec.2
        have h2eq := (Finset.mem_image.mp (hEelig_sub (mem_inter.mp h₂).1)).choose_spec.2
        rw [← h1eq, ← h2eq, Fin.ext heq]
      · intro n hn
        obtain ⟨hn_el, hn_c0⟩ := List.mem_filter.mp (List.mem_toFinset.mp hn)
        let i : Fin k := ⟨n, hlt n hn_el⟩
        have heE : C.ec i ∈ E_elig := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hn_el⟩)
        have he0 : C.ec i ∈ C.C0 W := (C.mem_C0_iff W i).mpr ((cycleC0Edge_finsetToMask W i).mp hn_c0)
        refine ⟨C.ec i, mem_inter.mpr ⟨heE, he0⟩, ?_⟩
        have heq := (Finset.mem_image.mp (hEelig_sub heE)).choose_spec.2
        exact congrArg Fin.val (C.ec_inj heq)
    have hfactor : (wt (toCos false ⟨W, A_R⟩) : ℚ) * (H.cPlus (toCos false ⟨W, A_R⟩) : ℚ) +
        (wt (toCos true ⟨W, A_R⟩) : ℚ) * (H.cPlus (toCos true ⟨W, A_R⟩) : ℚ) =
        ((2 * (c0 : ℤ) - (E_elig.card : ℤ) : ℤ) : ℚ) *
          (((H.cPlus (C.C0 W ∪ A_R) : ℤ) - (H.cPlus (C.C1 W ∪ A_R) : ℤ) : ℤ) : ℚ) := by
      rw [hwt0, hwt1]; dsimp only [toCos]; simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast; ring
    rw [hfactor]
    -- Case split on `W.card ∈ {0, 2, 4, 6}` (since `Even W.card` and `W.card ≤ k ≤ 6`)!
    have hWle : W.card ≤ 6 := (card_le_univ W).trans (by rw [Fintype.card_fin]; exact hk6)
    have hcases := C.cPlus_C0_C1_cases W hW hAR
    have hWvals : W.card = 0 ∨ W.card = 2 ∨ W.card = 4 ∨ W.card = 6 := by
      rcases hW with ⟨m, hm⟩; omega
    unfold eligMaskLoss
    rw [maskPopcount_finsetToMask W, ← hc0_eq, ← hEelig_card]
    rcases hWvals with h0 | h2 | h4 | h6
    · -- `W.card = 0`
      simp only [h0, beq_self_eq_true, ↓reduceIte]
      have hWe : W = ∅ := card_eq_zero.mp h0
      have hc00 : c0 = 0 := by
        dsimp only [c0]; rw [hWe]
        have hC0e : C.C0 ∅ = ∅ := by
          ext e; simp only [ChordlessCircuit.C0, mem_image, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨i, ⟨_, ho⟩, _⟩; simp at ho
        rw [hC0e, inter_empty, card_empty]
      have hdiff := hcases.1 h0
      rw [hc00, hdiff]; push_cast; ring_nf; exact le_rfl
    · -- `W.card = 2`
      simp only [h2, show (2 == 0) = false by decide, show (2 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [hcases.2.1 h2]; norm_num
    · -- `W.card = 4`
      simp only [h4, show (4 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      have hdiff := hcases.2.2 h4
      have hZ : (2 * (c0 : ℤ) - (E_elig.card : ℤ)) *
          ((H.cPlus (C.C0 W ∪ A_R) : ℤ) - (H.cPlus (C.C1 W ∪ A_R) : ℤ)) ≤
          ((Int.natAbs (2 * (c0 : ℤ) - (E_elig.card : ℤ)) : ℕ) : ℤ) := by
        have h1 : (2 * (c0 : ℤ) - (E_elig.card : ℤ)) *
            ((H.cPlus (C.C0 W ∪ A_R) : ℤ) - (H.cPlus (C.C1 W ∪ A_R) : ℤ)) ≤
            |2 * (c0 : ℤ) - (E_elig.card : ℤ)| *
            |(H.cPlus (C.C0 W ∪ A_R) : ℤ) - (H.cPlus (C.C1 W ∪ A_R) : ℤ)| := by
          rw [← abs_mul]; exact le_abs_self _
        have h2 : |(H.cPlus (C.C0 W ∪ A_R) : ℤ) - (H.cPlus (C.C1 W ∪ A_R) : ℤ)| ≤ 1 := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hdiff
        have h3 : |2 * (c0 : ℤ) - (E_elig.card : ℤ)| *
            |(H.cPlus (C.C0 W ∪ A_R) : ℤ) - (H.cPlus (C.C1 W ∪ A_R) : ℤ)| ≤
            |2 * (c0 : ℤ) - (E_elig.card : ℤ)| * 1 :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        rw [mul_one] at h3
        exact (h1.trans h3).trans (le_of_eq (Int.natCast_natAbs _).symm)
      have hQ : (((2 * (c0 : ℤ) - (E_elig.card : ℤ)) *
          ((H.cPlus (C.C0 W ∪ A_R) : ℤ) - (H.cPlus (C.C1 W ∪ A_R) : ℤ)) : ℤ) : ℚ) ≤
          (((Int.natAbs (2 * (c0 : ℤ) - (E_elig.card : ℤ)) : ℕ) : ℤ) : ℚ) :=
        Int.cast_le.mpr hZ
      rw [Int.cast_mul, Int.cast_natCast] at hQ
      exact hQ
    · -- `W.card = 6` ⇒ `k = 6` and `W = univ` ⇒ `2 * c0 = E_elig.card` by `hbal6`!
      simp only [h6, show (6 == 0) = false by decide, show (6 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte]
      have hk_eq6 : k = 6 := by have := card_le_univ W; rw [Fintype.card_fin] at this; omega
      have hW_univ : W = Finset.univ := Finset.eq_univ_of_card W (by rw [Fintype.card_fin]; omega)
      have hc0_bal : 2 * c0 = E_elig.card := by
        rw [hc0_eq, hEelig_card, ← hbal6 hk_eq6]
        congr 2
        refine List.filter_congr fun i hi => ?_
        have hlti : i < k := hlt i hi
        have hlt6 : i < 6 := hk_eq6 ▸ hlti
        have h1 : cycleC0Edge k (finsetToMask W) (⟨i, hlti⟩ : Fin k).val = true ↔
            (i % 2 == 0) = true := by
          rw [cycleC0Edge_finsetToMask W ⟨i, hlti⟩, hW_univ, beq_iff_eq]
          have hcard : ((Finset.univ : Finset (Fin k)).filter fun j => j.val ≤ i).card = i + 1 := by
            have : (Finset.univ.filter fun j : Fin k => j.val ≤ i).card = (Finset.range (i + 1)).card := by
              refine Finset.card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
              · intro j hj; exact mem_range.mpr (by have := (mem_filter.mp hj).2; omega)
              · intro n hn; exact ⟨⟨n, by have := mem_range.mp hn; omega⟩,
                  mem_filter.mpr ⟨mem_univ _, by have := mem_range.mp hn; dsimp; omega⟩, rfl⟩
            rw [this, card_range]
          rw [hcard, Nat.odd_iff]
          constructor
          · rintro ⟨_, h⟩; omega
          · intro h; exact ⟨by dsimp; omega, by omega⟩
        exact Bool.eq_iff_iff.mpr h1
      have h0z : (2 * (c0 : ℤ) - (E_elig.card : ℤ)) = 0 := by omega
      rw [h0z]; simp
  -- Sum `hpair_bound` over `p ∈ pairSet`!
  have hsum_le : ∑ p ∈ pairSet,
      ((wt (toCos false p) : ℚ) * (H.cPlus (toCos false p) : ℚ) +
       (wt (toCos true p) : ℚ) * (H.cPlus (toCos true p) : ℚ)) ≤
      (M : ℚ) * (totalEligMaskLoss k elig : ℚ) := by
    calc ∑ p ∈ pairSet, ((wt (toCos false p) : ℚ) * (H.cPlus (toCos false p) : ℚ) +
            (wt (toCos true p) : ℚ) * (H.cPlus (toCos true p) : ℚ))
        ≤ ∑ p ∈ pairSet, (eligMaskLoss k elig (finsetToMask p.1) : ℚ) :=
          Finset.sum_le_sum hpair_bound
      _ = ∑ W ∈ Wevens, ∑ _A_R ∈ H.cosetIn R (W.image C.vc), (eligMaskLoss k elig (finsetToMask W) : ℚ) :=
          Finset.sum_sigma _ _ _
      _ = ∑ W ∈ Wevens, (M : ℚ) * (eligMaskLoss k elig (finsetToMask W) : ℚ) := by
          refine Finset.sum_congr rfl fun W hW => ?_
          rw [Finset.sum_const, nsmul_eq_mul, C.card_cosetIn_R W (mem_filter.mp hW).2]
      _ = (M : ℚ) * ∑ W ∈ Wevens, (eligMaskLoss k elig (finsetToMask W) : ℚ) := (Finset.mul_sum _ _ _).symm
      _ = (M : ℚ) * (totalEligMaskLoss k elig : ℚ) := by
          congr 1; exact_mod_cast sum_eligMaskLoss_eq elig
  -- Combine `hlhs_eq`, `hsum_pair`, `hsum_le`, and `hcos_card`!
  rw [hlhs_eq, hsum_pair]
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have : 0 < M := by
      have : 0 < (H.coset ∅).card := Finset.card_pos.mpr ⟨∅, by simp [Coset.Multigraph.coset, Coset.Multigraph.boundary_empty]⟩
      rw [hcos_card] at this
      exact Nat.pos_of_mul_pos_left this
    exact Nat.cast_pos.mpr this
  have h2kpos : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
  rw [hcos_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod_nn : (0 : ℚ) ≤ (E_elig.card : ℚ) * (2 ^ k : ℚ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hsum_le hprod_nn
  linarith

/-- Averaging corollary: there exists a concrete eligible edge `f ∈ E_elig` whose deletion
loses at most `totalEligMaskLoss k elig / (|E_elig| * 2^k)`! -/
theorem exists_eligible_deletion_loss (H : Coset.Multigraph V E) {k : ℕ}
    (C : ChordlessCircuit H k) (elig : List ℕ)
    (hnodup : elig.Nodup) (hne : elig ≠ []) (hlt : ∀ i ∈ elig, i < k)
    (hbal6 : k = 6 → 2 * (elig.filter fun i => i % 2 == 0).length = elig.length) :
    ∃ f ∈ (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image C.ec,
      C_rat H ≤ C_rat (Reduction.deleteEdges H {f}) +
        (totalEligMaskLoss k elig : ℚ) /
          ((((Finset.univ.filter fun i : Fin k => i.val ∈ elig).image C.ec).card : ℚ) * (2 ^ k : ℚ)) := by
  let E_elig := (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image C.ec
  have hneE : E_elig.Nonempty := by
    rcases List.exists_mem_of_ne_nil elig hne with ⟨n, hn⟩
    exact ⟨C.ec ⟨n, hlt n hn⟩, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hn⟩)⟩
  have havg := single_circuit_random_deletion_loss H C elig hnodup hne hlt hbal6
  by_contra! hall
  have hsum_gt : ∑ f ∈ E_elig, C_rat (Reduction.deleteEdges H {f}) <
      ∑ _f ∈ E_elig, (C_rat H - (totalEligMaskLoss k elig : ℚ) / ((E_elig.card : ℚ) * (2 ^ k : ℚ))) :=
    Finset.sum_lt_sum_of_nonempty hneE (fun f hf => by linarith [hall f hf])
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_gt
  have hLpos : (0 : ℚ) < (E_elig.card : ℚ) := Nat.cast_pos.mpr hneE.card_pos
  have hlt_avg : (∑ f ∈ E_elig, C_rat (Reduction.deleteEdges H {f})) / (E_elig.card : ℚ) <
      C_rat H - (totalEligMaskLoss k elig : ℚ) / ((E_elig.card : ℚ) * (2 ^ k : ℚ)) := by
    rw [div_lt_iff₀ hLpos]; linarith
  linarith

end SingleCircuitDeletion

/-! ## Section 4: Fixed-Type `B* - D` 3-EC Invariant (`deleted_subgraph_deg3_threeEC`) -/

section MarkedGroupDeletions

variable {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
  [DecidableEq V] [DecidableEq E] [DecidableEq P]

/-- Expanded vertex set `Vg* = proj⁻¹(compVerts FJ g)` of a group `g` in `E_exp.Bstar`. -/
def groupVertsStar {J_V J_E : Type*} [Fintype J_V] [Fintype J_E] [DecidableEq J_V] [DecidableEq J_E]
    {J : Coset.Multigraph J_V J_E} {FJ : Finset J_E}
    (E_exp : GroupCubicExpansion J FJ) (g : (J.toSimpleGraph FJ).ConnectedComponent) :
    Finset E_exp.Vstar :=
  Finset.univ.filter fun w => (J.toSimpleGraph FJ).connectedComponentMk (E_exp.proj w) = g

/-- Unified local reduction plan for a single marked group `g` in `E_exp.Bstar` (`q ≥ 2`),
packaging its chordless circuit, eligible edge list, loss bound, degree-3 assignments, and
local normalized cut properties `(L0)–(L3)`. -/
structure MarkedGroupPlan (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o)
    (π : V → P) (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent) where
  k : ℕ
  hk : k = 4 ∨ k = 5 ∨ k = 6
  vc : Fin k → E_exp.Vstar
  ec : Fin k → E_exp.Estar
  vc_inj : Function.Injective vc
  ec_inj : Function.Injective ec
  ec_ends : ∀ i : Fin k,
    ({E_exp.Bstar.u (ec i), E_exp.Bstar.v (ec i)} : Finset E_exp.Vstar) =
      {vc i, vc (nextMod (by rcases hk with rfl | rfl | rfl <;> omega) i)}
  vc_in_Vg : ∀ i : Fin k, vc i ∈ groupVertsStar E_exp g
  ec_in_Vg : ∀ i : Fin k, ec i ∈ E_exp.Bstar.edgesIn (groupVertsStar E_exp g)
  chordless_Bstar : E_exp.Bstar.edgesIn (Finset.univ.image vc) = Finset.univ.image ec
  rem_has_exit : ∀ w ∈ groupVertsStar E_exp g, w ∉ Finset.univ.image vc →
    ∃ e ∈ E_exp.Bstar.edgesCut (groupVertsStar E_exp g),
      E_exp.Bstar.u e = w ∨ E_exp.Bstar.v e = w
  elig : List ℕ
  elig_nodup : elig.Nodup
  elig_ne : elig ≠ []
  elig_lt : ∀ i ∈ elig, i < k
  elig_bal6 : k = 6 → 2 * (elig.filter fun i => i % 2 == 0).length = elig.length
  loss_bound : (totalEligMaskLoss k elig : ℚ) / ((elig.length : ℚ) * (2 ^ k : ℚ)) ≤
    if IsPureGroup (B.quotient π) (B.proj π BF.edges) g 6 then 3 / 32 else 1 / 16
  exits_card :
    ((B.quotient π).edgesCut ((B.quotient π).compVerts (B.proj π BF.edges) g)).card = 5 ∨
    ((B.quotient π).edgesCut ((B.quotient π).compVerts (B.proj π BF.edges) g)).card = 6
  conn_minus : ∀ f ∈ (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image ec,
    ∀ x ∈ groupVertsStar E_exp g, ∀ y ∈ groupVertsStar E_exp g,
      (E_exp.Bstar.toSimpleGraph ((E_exp.Bstar.edgesIn (groupVertsStar E_exp g)).erase f)).Reachable x y
  assign_u : ∀ f ∈ (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image ec, E_exp.Vstar
  assign_v : ∀ f ∈ (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image ec, E_exp.Vstar
  assign_spec : ∀ (f : E_exp.Estar) (hf : f ∈ (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image ec),
    let Vgstar := groupVertsStar E_exp g
    let au := assign_u f hf
    let av := assign_v f hf
    au ∈ Vgstar ∧ av ∈ Vgstar ∧
    au ≠ E_exp.Bstar.u f ∧ au ≠ E_exp.Bstar.v f ∧
    av ≠ E_exp.Bstar.u f ∧ av ≠ E_exp.Bstar.v f ∧
    (∃ eu ∈ (E_exp.Bstar.edgesIn Vgstar).erase f,
      ({E_exp.Bstar.u eu, E_exp.Bstar.v eu} : Finset E_exp.Vstar) = {E_exp.Bstar.u f, au}) ∧
    (∃ ev ∈ (E_exp.Bstar.edgesIn Vgstar).erase f,
      ({E_exp.Bstar.u ev, E_exp.Bstar.v ev} : Finset E_exp.Vstar) = {E_exp.Bstar.v f, av})
  cut_props : ∀ (f : E_exp.Estar) (hf : f ∈ (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image ec)
    (S : Finset E_exp.Vstar),
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    let Vgstar := groupVertsStar E_exp g
    let I_cut := ((E_exp.Bstar.edgesIn Vgstar).erase f ∩ E_exp.Bstar.edgesCut S).card
    let exS := (E_exp.Bstar.edgesCut Vgstar).filter fun e =>
      (E_exp.Bstar.u e ∈ Vgstar ∧ E_exp.Bstar.u e ∈ S) ∨
      (E_exp.Bstar.v e ∈ Vgstar ∧ E_exp.Bstar.v e ∈ S)
    let exT := E_exp.Bstar.edgesCut Vgstar \ exS
    (Vgstar ∩ S).Nonempty → (Vgstar \ S).Nonempty →
    (E_exp.Bstar.u f ∈ S ↔ assign_u f hf ∈ S) →
    (E_exp.Bstar.v f ∈ S ↔ assign_v f hf ∈ S) →
    (I_cut = 1 → 2 ≤ exS.card ∧ 2 ≤ exT.card) ∧
    (I_cut = 2 → 1 ≤ exS.card ∧ 1 ≤ exT.card) ∧
    (I_cut = 1 → exS.card = 2 →
      ∃ (p₁ p₂ : P) (eF : B.Crossing π),
        p₁ ≠ p₂ ∧ p₁ ∈ J.compVerts FJ g ∧ p₂ ∈ J.compVerts FJ g ∧
        J.deg Finset.univ p₁ = 3 ∧ J.deg Finset.univ p₂ = 3 ∧
        eF ∈ FJ ∧ ({J.u eF, J.v eF} : Finset P) = {p₁, p₂} ∧
        ∀ e ∈ exS, E_exp.proj (E_exp.Bstar.u e) ∈ ({p₁, p₂} : Finset P) ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ ({p₁, p₂} : Finset P)) ∧
    (I_cut = 1 → exS.card = 3 →
      (∃ (p : Fin 3 → P) (e01 e12 : B.Crossing π),
        Function.Injective p ∧
        (∀ i : Fin 3, p i ∈ J.compVerts FJ g ∧ J.deg Finset.univ (p i) = 3) ∧
        e01 ∈ FJ ∧ e12 ∈ FJ ∧
        ({J.u e01, J.v e01} : Finset P) = {p 0, p 1} ∧
        ({J.u e12, J.v e12} : Finset P) = {p 1, p 2} ∧
        ∀ e ∈ exS, E_exp.proj (E_exp.Bstar.u e) ∈ Finset.univ.image p ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ Finset.univ.image p) ∧
      ((J.edgesCut (J.compVerts FJ g)).card = 6 →
        ¬ IsHexSeparatorTriple
          (J.quotient (J.toSimpleGraph FJ).connectedComponentMk)
          g
          (Finset.univ.filter fun eQ => (E_exp.embedEdge eQ.1).1 ∈ exS)))

/-- Eligible edge finset of a `MarkedGroupPlan`. -/
abbrev MarkedGroupPlan.eligEdges {B : Coset.Multigraph V E} {o : V} {BF : BlockFactor B o}
    {π : V → P} {E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges)}
    {g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent}
    (pl : MarkedGroupPlan B o BF π E_exp g) : Finset E_exp.Estar :=
  (Finset.univ.filter fun i : Fin pl.k => i.val ∈ pl.elig).image pl.ec

/-- Single-vertex degree-2 cut normalization: moving a degree-2 vertex `u` to match a neighbor
`a` never increases `(H.edgesCut S).card`. -/
private lemma card_edgesCut_flip_deg2 {V₀ E₀ : Type*} [Fintype V₀] [Fintype E₀]
    [DecidableEq V₀] [DecidableEq E₀]
    (H : Coset.Multigraph V₀ E₀) (u a : V₀) (e₁ : E₀)
    (hdeg2 : H.deg Finset.univ u = 2)
    (he₁ : ({H.u e₁, H.v e₁} : Finset V₀) = {u, a}) (S : Finset V₀) :
    let S' := if a ∈ S then insert u S else S.erase u
    (H.edgesCut S').card ≤ (H.edgesCut S).card := by
  intro S'
  have hau : u ≠ a := by
    intro h; subst h
    have hu : H.u e₁ = u := by
      have hm : H.u e₁ ∈ ({u, u} : Finset V₀) := he₁ ▸ by simp
      simpa using hm
    have hv : H.v e₁ = u := by
      have hm : H.v e₁ ∈ ({u, u} : Finset V₀) := he₁ ▸ by simp
      simpa using hm
    exact H.loopless e₁ (hu.trans hv.symm)
  by_cases hsame : (u ∈ S ↔ a ∈ S)
  · have hEq : S' = S := by
      dsimp only [S']; split_ifs with ha
      · exact insert_eq_of_mem (hsame.mpr ha)
      · exact erase_eq_of_notMem (mt hsame.mp ha)
    rw [hEq]
  · -- `u` and `a` are on OPPOSITE sides of `S`! So `e₁ ∈ H.edgesCut S` and `e₁ ∉ H.edgesCut S'`!
    have hstar_card : (H.starAt u).card = 2 := by rw [H.card_starAt u]; exact hdeg2
    have he1_star : e₁ ∈ H.starAt u := by
      have hm : u ∈ ({H.u e₁, H.v e₁} : Finset V₀) := he₁ ▸ by simp
      simp only [mem_insert, mem_singleton] at hm
      exact mem_filter.mpr ⟨mem_univ _, hm.imp Eq.symm Eq.symm⟩
    have hrem_card : ((H.starAt u).erase e₁).card = 1 := by
      rw [card_erase_of_mem he1_star, hstar_card]
    obtain ⟨e₂, he2_eq⟩ := Finset.card_eq_one.mp hrem_card
    have hstar_eq : H.starAt u = {e₁, e₂} := by
      rw [← insert_erase he1_star, he2_eq]
    have hmem_S' : ∀ z : V₀, z ≠ u → (z ∈ S' ↔ z ∈ S) := fun z hzu => by
      dsimp only [S']; split_ifs <;> simp [hzu]
    have hu_S' : u ∈ S' ↔ a ∈ S := by
      dsimp only [S']; split_ifs with ha <;> simp [ha]
    have he1_in_S : e₁ ∈ H.edgesCut S := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hu : H.u e₁ ∈ ({u, a} : Finset V₀) := he₁ ▸ by simp
      have hv : H.v e₁ ∈ ({u, a} : Finset V₀) := he₁ ▸ by simp
      rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
      · exact absurd (h1.trans h2.symm) (H.loopless e₁)
      · rw [h1, mem_singleton.mp h2]; tauto
      · rw [mem_singleton.mp h1, h2]; tauto
      · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) (H.loopless e₁)
    have he1_not_S' : e₁ ∉ H.edgesCut S' := by
      intro hc
      have hu : H.u e₁ ∈ ({u, a} : Finset V₀) := he₁ ▸ by simp
      have hv : H.v e₁ ∈ ({u, a} : Finset V₀) := he₁ ▸ by simp
      have ha_S' : a ∈ S' ↔ a ∈ S := hmem_S' a hau.symm
      rcases (mem_filter.mp hc).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases mem_insert.mp hu with hu' | hu' <;> rcases mem_insert.mp hv with hv' | hv'
        · exact H.loopless e₁ (hu'.trans hv'.symm)
        · rw [hu'] at h1; rw [mem_singleton.mp hv'] at h2; exact h2 (ha_S'.mpr (hu_S'.mp h1))
        · rw [mem_singleton.mp hu'] at h1; rw [hv'] at h2; exact h2 (hu_S'.mpr (ha_S'.mp h1))
        · exact H.loopless e₁ ((mem_singleton.mp hu').trans (mem_singleton.mp hv').symm)
      · rcases mem_insert.mp hu with hu' | hu' <;> rcases mem_insert.mp hv with hv' | hv'
        · exact H.loopless e₁ (hu'.trans hv'.symm)
        · rw [hu'] at h1; rw [mem_singleton.mp hv'] at h2; exact h1 (hu_S'.mpr (ha_S'.mp h2))
        · rw [mem_singleton.mp hu'] at h1; rw [hv'] at h2; exact h1 (ha_S'.mpr (hu_S'.mp h2))
        · exact H.loopless e₁ ((mem_singleton.mp hu').trans (mem_singleton.mp hv').symm)
    -- Every edge in `H.edgesCut S'` is either `e₂` or in `(H.edgesCut S).erase e₁`!
    have hsub : H.edgesCut S' ⊆ insert e₂ ((H.edgesCut S).erase e₁) := by
      intro e he
      by_cases he2 : e = e₂
      · exact he2 ▸ mem_insert_self _ _
      · apply mem_insert_of_mem
        have he1 : e ≠ e₁ := fun h => he1_not_S' (h ▸ he)
        refine mem_erase.mpr ⟨he1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        have hnotS : e ∉ H.starAt u := by
          rw [hstar_eq]; simp [he1, he2]
        have hu_ne : H.u e ≠ u := fun h => hnotS (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
        have hv_ne : H.v e ≠ u := fun h => hnotS (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
        have hce := (mem_filter.mp he).2
        rwa [hmem_S' _ hu_ne, hmem_S' _ hv_ne] at hce
    calc (H.edgesCut S').card ≤ (insert e₂ ((H.edgesCut S).erase e₁)).card := card_le_card hsub
      _ ≤ ((H.edgesCut S).erase e₁).card + 1 := card_insert_le _ _
      _ = (H.edgesCut S).card := by
          rw [card_erase_of_mem he1_in_S]
          have := card_pos.mpr ⟨e₁, he1_in_S⟩; omega

/-- Iterated degree-2 normalization over any list of `(u, a)` pairs where all `u` are degree-2
and all `a` are degree-3 (hence disjoint from all `u`!). -/
private lemma normalize_deg2_list {V₀ E₀ : Type*} [Fintype V₀] [Fintype E₀]
    [DecidableEq V₀] [DecidableEq E₀]
    (H : Coset.Multigraph V₀ E₀) :
    ∀ (L : List (V₀ × V₀)),
      (L.map Prod.fst).Nodup →
      (∀ p ∈ L, H.deg Finset.univ p.1 = 2 ∧ H.deg Finset.univ p.2 = 3 ∧
        ∃ e : E₀, ({H.u e, H.v e} : Finset V₀) = {p.1, p.2}) →
      ∀ S : Finset V₀, ∃ S' : Finset V₀,
        (H.edgesCut S').card ≤ (H.edgesCut S).card ∧
        (∀ z : V₀, z ∉ L.map Prod.fst → (z ∈ S' ↔ z ∈ S)) ∧
        (∀ p ∈ L, p.1 ∈ S' ↔ p.2 ∈ S') := by
  intro L
  induction L with
  | nil =>
    intro _ _ S
    exact ⟨S, le_rfl, fun _ _ => Iff.rfl, fun _ h => absurd h (by simp)⟩
  | cons p L ih =>
    intro hnod hspec S
    have hp := hspec p (List.mem_cons_self ..)
    obtain ⟨hp2, hp3, e₁, he₁⟩ := hp
    have hnodL : (L.map Prod.fst).Nodup := (List.nodup_cons.mp hnod).2
    have hp_notL : p.1 ∉ L.map Prod.fst := (List.nodup_cons.mp hnod).1
    have hspecL : ∀ q ∈ L, H.deg Finset.univ q.1 = 2 ∧ H.deg Finset.univ q.2 = 3 ∧
        ∃ e : E₀, ({H.u e, H.v e} : Finset V₀) = {q.1, q.2} :=
      fun q hq => hspec q (List.mem_cons_of_mem _ hq)
    obtain ⟨S₁, hcut1, hout1, hin1⟩ := ih hnodL hspecL S
    let S₂ := if p.2 ∈ S₁ then insert p.1 S₁ else S₁.erase p.1
    have hcut2 : (H.edgesCut S₂).card ≤ (H.edgesCut S₁).card :=
      card_edgesCut_flip_deg2 H p.1 p.2 e₁ hp2 he₁ S₁
    have hp12 : p.1 ≠ p.2 := by intro h; rw [h] at hp2; omega
    refine ⟨S₂, hcut2.trans hcut1, ?_, ?_⟩
    · intro z hz
      have hzp1 : z ≠ p.1 := fun h => hz (by simp [h])
      have hzL : z ∉ L.map Prod.fst := fun h => hz (by simp [h])
      have hs2 : z ∈ S₂ ↔ z ∈ S₁ := by dsimp only [S₂]; split_ifs <;> simp [hzp1]
      exact hs2.trans (hout1 z hzL)
    · intro q hq
      rcases List.mem_cons.mp hq with hqp | hqL
      · rw [hqp]
        have h1 : p.1 ∈ S₂ ↔ p.2 ∈ S₁ := by dsimp only [S₂]; split_ifs with h <;> simp [h]
        have h2 : p.2 ∈ S₂ ↔ p.2 ∈ S₁ := by dsimp only [S₂]; split_ifs <;> simp [hp12.symm]
        exact h1.trans h2.symm
      · have hq1_ne : q.1 ≠ p.1 := fun h => hp_notL (h ▸ List.mem_map.mpr ⟨q, hqL, rfl⟩)
        have hq2_ne : q.2 ≠ p.1 := by
          have hq3 := (hspecL q hqL).2.1
          intro h; rw [h] at hq3; omega
        have hs1 : q.1 ∈ S₂ ↔ q.1 ∈ S₁ := by dsimp only [S₂]; split_ifs <;> simp [hq1_ne]
        have hs2 : q.2 ∈ S₂ ↔ q.2 ∈ S₁ := by dsimp only [S₂]; split_ifs <;> simp [hq2_ne]
        exact hs1.trans ((hin1 q hqL).trans hs2.symm)

/-- Lifting an alternating square from two distinct marked groups `gx ≠ gy` in `J = B / π`
contradicts `BF.noSquare`! -/
private lemma no_alternating_square_pair (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (o : V) (BF : BlockFactor B o) (π : V → P) (hcp : B.ConnectedPartition π)
    (hP3 : 3 ≤ Fintype.card P)
    {gx gy : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent}
    (hxy : gx ≠ gy)
    (hmkx : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (π o) ≠ gx)
    (hmky : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (π o) ≠ gy)
    {p₁ p₂ q₁ q₂ : P} (hp12 : p₁ ≠ p₂) (hq12 : q₁ ≠ q₂)
    (hp1g : p₁ ∈ (B.quotient π).compVerts (B.proj π BF.edges) gx)
    (hp2g : p₂ ∈ (B.quotient π).compVerts (B.proj π BF.edges) gx)
    (hq1g : q₁ ∈ (B.quotient π).compVerts (B.proj π BF.edges) gy)
    (hq2g : q₂ ∈ (B.quotient π).compVerts (B.proj π BF.edges) gy)
    (hdp1 : (B.quotient π).deg Finset.univ p₁ = 3) (hdp2 : (B.quotient π).deg Finset.univ p₂ = 3)
    (hdq1 : (B.quotient π).deg Finset.univ q₁ = 3) (hdq2 : (B.quotient π).deg Finset.univ q₂ = 3)
    {ex ey e₁ e₂ : B.Crossing π}
    (hexF : ex ∈ B.proj π BF.edges) (heyF : ey ∈ B.proj π BF.edges)
    (hex_ends : ({(B.quotient π).u ex, (B.quotient π).v ex} : Finset P) = {p₁, p₂})
    (hey_ends : ({(B.quotient π).u ey, (B.quotient π).v ey} : Finset P) = {q₁, q₂})
    (he1_ends : ({(B.quotient π).u e₁, (B.quotient π).v e₁} : Finset P) = {p₁, q₁})
    (he2_ends : ({(B.quotient π).u e₂, (B.quotient π).v e₂} : Finset P) = {p₂, q₂}) :
    False := by
  let J := B.quotient π
  let FJ := B.proj π BF.edges
  -- Every light vertex has a singleton fiber in `B`!
  obtain ⟨wp1, hwp1⟩ := Finset.card_eq_one.mp (light_fiber_card_one B hmin π hcp hP3 p₁ hdp1)
  obtain ⟨wp2, hwp2⟩ := Finset.card_eq_one.mp (light_fiber_card_one B hmin π hcp hP3 p₂ hdp2)
  obtain ⟨wq1, hwq1⟩ := Finset.card_eq_one.mp (light_fiber_card_one B hmin π hcp hP3 q₁ hdq1)
  obtain ⟨wq2, hwq2⟩ := Finset.card_eq_one.mp (light_fiber_card_one B hmin π hcp hP3 q₂ hdq2)
  have hpi : ∀ (p : P) (w : V), B.fiber π p = {w} → π w = p := fun p w hw => by
    have hm : w ∈ B.fiber π p := hw ▸ mem_singleton_self w
    exact (mem_filter.mp hm).2
  have hpi_eq : ∀ (p : P) (w x : V), B.fiber π p = {w} → π x = p → x = w := fun p w x hw hpx =>
    mem_singleton.mp (hw ▸ mem_filter.mpr ⟨mem_univ x, hpx⟩)
  have hπ_p1 : π wp1 = p₁ := hpi p₁ wp1 hwp1
  have hπ_p2 : π wp2 = p₂ := hpi p₂ wp2 hwp2
  have hπ_q1 : π wq1 = q₁ := hpi q₁ wq1 hwq1
  have hπ_q2 : π wq2 = q₂ := hpi q₂ wq2 hwq2
  -- All 4 vertices `p₁, p₂, q₁, q₂` are pairwise distinct!
  have hpq : ∀ a ∈ ({p₁, p₂} : Finset P), ∀ b ∈ ({q₁, q₂} : Finset P), a ≠ b := by
    intro a ha b hb hab; subst hab
    have h1 : (J.toSimpleGraph FJ).connectedComponentMk a = gx := by
      rcases mem_insert.mp ha with rfl | h
      · exact (mem_filter.mp hp1g).2
      · rw [mem_singleton.mp h]; exact (mem_filter.mp hp2g).2
    have h2 : (J.toSimpleGraph FJ).connectedComponentMk a = gy := by
      rcases mem_insert.mp hb with rfl | h
      · exact (mem_filter.mp hq1g).2
      · rw [mem_singleton.mp h]; exact (mem_filter.mp hq2g).2
    exact hxy (h1.symm.trans h2)
  -- Helper: lift any crossing edge with endpoints `{a, b}` in `J` to `{wa, wb}` in `B`!
  have hlift : ∀ (e : B.Crossing π) (a b : P) (wa wb : V),
      B.fiber π a = {wa} → B.fiber π b = {wb} →
      ({J.u e, J.v e} : Finset P) = {a, b} →
      (B.u e.1 = wa ∧ B.v e.1 = wb) ∨ (B.u e.1 = wb ∧ B.v e.1 = wa) := by
    intro e a b wa wb hfa hfb hends
    have hu : π (B.u e.1) ∈ ({a, b} : Finset P) := hends ▸ mem_insert_self (J.u e) {J.v e}
    have hv : π (B.v e.1) ∈ ({a, b} : Finset P) := hends ▸ mem_insert_of_mem (mem_singleton_self (J.v e))
    rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
    · exact absurd (h1.trans h2.symm) e.2
    · exact Or.inl ⟨hpi_eq a wa _ hfa h1, hpi_eq b wb _ hfb (mem_singleton.mp h2)⟩
    · exact Or.inr ⟨hpi_eq b wb _ hfb (mem_singleton.mp h1), hpi_eq a wa _ hfa h2⟩
    · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) e.2
  -- Build the 4-cycle `wp1 —(ex)— wp2 —(e₂)— wq2 —(ey)— wq1 —(e₁)— wp1`!
  apply BF.noSquare
  let v4 : Fin 4 → V := ![wp1, wp2, wq2, wq1]
  let e4 : Fin 4 → E := ![ex.1, e₂.1, ey.1, e₁.1]
  refine ⟨v4, e4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of `v4`
    intro i j hij
    have hπ := congrArg π hij
    fin_cases i <;> fin_cases j <;> dsimp [v4] at hπ ⊢
    all_goals first
      | (rw [hπ_p1, hπ_p2] at hπ; exact absurd hπ hp12)
      | (rw [hπ_p2, hπ_p1] at hπ; exact absurd hπ.symm hp12)
      | (rw [hπ_q1, hπ_q2] at hπ; exact absurd hπ hq12)
      | (rw [hπ_q2, hπ_q1] at hπ; exact absurd hπ.symm hq12)
      | (rw [hπ_p1, hπ_q1] at hπ; exact absurd hπ (hpq p₁ (by simp) q₁ (by simp)))
      | (rw [hπ_p1, hπ_q2] at hπ; exact absurd hπ (hpq p₁ (by simp) q₂ (by simp)))
      | (rw [hπ_p2, hπ_q1] at hπ; exact absurd hπ (hpq p₂ (by simp) q₁ (by simp)))
      | (rw [hπ_p2, hπ_q2] at hπ; exact absurd hπ (hpq p₂ (by simp) q₂ (by simp)))
      | (rw [hπ_q1, hπ_p1] at hπ; exact absurd hπ.symm (hpq p₁ (by simp) q₁ (by simp)))
      | (rw [hπ_q2, hπ_p1] at hπ; exact absurd hπ.symm (hpq p₁ (by simp) q₂ (by simp)))
      | (rw [hπ_q1, hπ_p2] at hπ; exact absurd hπ.symm (hpq p₂ (by simp) q₁ (by simp)))
      | (rw [hπ_q2, hπ_p2] at hπ; exact absurd hπ.symm (hpq p₂ (by simp) q₂ (by simp)))
  · -- `v4 i ≠ o`
    intro i hi
    have hπ := congrArg (fun z => (J.toSimpleGraph FJ).connectedComponentMk (π z)) hi
    fin_cases i <;> dsimp [v4] at hπ
    · rw [hπ_p1, (mem_filter.mp hp1g).2] at hπ; exact hmkx hπ.symm
    · rw [hπ_p2, (mem_filter.mp hp2g).2] at hπ; exact hmkx hπ.symm
    · rw [hπ_q2, (mem_filter.mp hq2g).2] at hπ; exact hmky hπ.symm
    · rw [hπ_q1, (mem_filter.mp hq1g).2] at hπ; exact hmky hπ.symm
  · -- Edge endpoints
    intro i
    fin_cases i
    · exact hlift ex p₁ p₂ wp1 wp2 hwp1 hwp2 hex_ends
    · exact hlift e₂ p₂ q₂ wp2 wq2 hwp2 hwq2 he2_ends
    · exact hlift ey q₂ q₁ wq2 wq1 hwq2 hwq1 (hey_ends.trans (Finset.pair_comm _ _))
    · exact hlift e₁ q₁ p₁ wq1 wp1 hwq1 hwp1 (he1_ends.trans (Finset.pair_comm _ _))
  · exact (mem_filter.mp hexF).2
  · exact (mem_filter.mp heyF).2
  · -- `e₂.1 ∉ BF.edges`
    intro hm
    have he2F : e₂ ∈ FJ := mem_filter.mpr ⟨mem_univ _, hm⟩
    have hadj : (J.toSimpleGraph FJ).Adj p₂ q₂ := by
      have hu : J.u e₂ ∈ ({p₂, q₂} : Finset P) := he2_ends ▸ mem_insert_self (J.u e₂) {J.v e₂}
      have hv : J.v e₂ ∈ ({p₂, q₂} : Finset P) := he2_ends ▸ mem_insert_of_mem (mem_singleton_self (J.v e₂))
      rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
      · exact absurd (h1.trans h2.symm) e₂.2
      · exact ⟨e₂, he2F, Or.inl ⟨h1, mem_singleton.mp h2⟩⟩
      · exact ⟨e₂, he2F, Or.inr ⟨mem_singleton.mp h1, h2⟩⟩
      · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) e₂.2
    have hmk : (J.toSimpleGraph FJ).connectedComponentMk p₂ = (J.toSimpleGraph FJ).connectedComponentMk q₂ :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rw [(mem_filter.mp hp2g).2, (mem_filter.mp hq2g).2] at hmk
    exact hxy hmk
  · -- `e₁.1 ∉ BF.edges`
    intro hm
    have he1F : e₁ ∈ FJ := mem_filter.mpr ⟨mem_univ _, hm⟩
    have hadj : (J.toSimpleGraph FJ).Adj p₁ q₁ := by
      have hu : J.u e₁ ∈ ({p₁, q₁} : Finset P) := he1_ends ▸ mem_insert_self (J.u e₁) {J.v e₁}
      have hv : J.v e₁ ∈ ({p₁, q₁} : Finset P) := he1_ends ▸ mem_insert_of_mem (mem_singleton_self (J.v e₁))
      rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
      · exact absurd (h1.trans h2.symm) e₁.2
      · exact ⟨e₁, he1F, Or.inl ⟨h1, mem_singleton.mp h2⟩⟩
      · exact ⟨e₁, he1F, Or.inr ⟨mem_singleton.mp h1, h2⟩⟩
      · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) e₁.2
    have hmk : (J.toSimpleGraph FJ).connectedComponentMk p₁ = (J.toSimpleGraph FJ).connectedComponentMk q₁ :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rw [(mem_filter.mp hp1g).2, (mem_filter.mp hq1g).2] at hmk
    exact hxy hmk
  · -- `¬ (B.toSimpleGraph BF.edges).Reachable wp1 wq2`
    intro ⟨wk⟩
    have hproj : ∀ {a b : V}, (B.toSimpleGraph BF.edges).Walk a b →
        (J.toSimpleGraph FJ).Reachable (π a) (π b) := by
      intro a b wk'
      induction wk' with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj _ ih =>
        rcases hadj with ⟨e, heF, hpair⟩
        by_cases hne : π (B.u e) = π (B.v e)
        · have hab : π a = π b := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]
          rwa [hab]
        · have hadjJ : (J.toSimpleGraph FJ).Adj (π a) (π b) := by
            refine ⟨⟨e, hne⟩, mem_filter.mpr ⟨mem_univ _, heF⟩, ?_⟩
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          exact hadjJ.reachable.trans ih
    have hr := hproj wk
    change (J.toSimpleGraph FJ).Reachable (π wp1) (π wq2) at hr
    rw [hπ_p1, hπ_q2] at hr
    have hmk := SimpleGraph.ConnectedComponent.eq.mpr hr
    rw [(mem_filter.mp hp1g).2, (mem_filter.mp hq2g).2] at hmk
    exact hxy hmk

/-- Complement version of `MarkedGroupPlan.cut_props`: swaps `exS` and `exT` cleanly without
dragging local context into `whnf`. -/
private lemma markedPlan_cut_props_compl
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o)
    (π : V → P) (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    {g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent}
    (pl : MarkedGroupPlan B o BF π E_exp g)
    (f : E_exp.Estar) (hf : f ∈ pl.eligEdges) (S : Finset E_exp.Vstar)
    (h1 : (groupVertsStar E_exp g ∩ S).Nonempty)
    (h2 : (groupVertsStar E_exp g \ S).Nonempty)
    (hnu : E_exp.Bstar.u f ∈ S ↔ pl.assign_u f hf ∈ S)
    (hnv : E_exp.Bstar.v f ∈ S ↔ pl.assign_v f hf ∈ S)
    (hI1 : ((E_exp.Bstar.edgesIn (groupVertsStar E_exp g)).erase f ∩ E_exp.Bstar.edgesCut S).card = 1) :
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    let exS := (E_exp.Bstar.edgesCut (groupVertsStar E_exp g)).filter fun e =>
      (E_exp.Bstar.u e ∈ groupVertsStar E_exp g ∧ E_exp.Bstar.u e ∈ S) ∨
      (E_exp.Bstar.v e ∈ groupVertsStar E_exp g ∧ E_exp.Bstar.v e ∈ S)
    let exT := E_exp.Bstar.edgesCut (groupVertsStar E_exp g) \ exS
    (exT.card = 2 →
      ∃ (p₁ p₂ : P) (eF : B.Crossing π),
        p₁ ≠ p₂ ∧ p₁ ∈ J.compVerts FJ g ∧ p₂ ∈ J.compVerts FJ g ∧
        J.deg Finset.univ p₁ = 3 ∧ J.deg Finset.univ p₂ = 3 ∧
        eF ∈ FJ ∧ ({J.u eF, J.v eF} : Finset P) = {p₁, p₂} ∧
        ∀ e ∈ exT, E_exp.proj (E_exp.Bstar.u e) ∈ ({p₁, p₂} : Finset P) ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ ({p₁, p₂} : Finset P)) ∧
    (exT.card = 3 →
      (∃ (p : Fin 3 → P) (e01 e12 : B.Crossing π),
        Function.Injective p ∧
        (∀ i : Fin 3, p i ∈ J.compVerts FJ g ∧ J.deg Finset.univ (p i) = 3) ∧
        e01 ∈ FJ ∧ e12 ∈ FJ ∧
        ({J.u e01, J.v e01} : Finset P) = {p 0, p 1} ∧
        ({J.u e12, J.v e12} : Finset P) = {p 1, p 2} ∧
        ∀ e ∈ exT, E_exp.proj (E_exp.Bstar.u e) ∈ Finset.univ.image p ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ Finset.univ.image p) ∧
      ((J.edgesCut (J.compVerts FJ g)).card = 6 →
        ¬ IsHexSeparatorTriple
          (J.quotient (J.toSimpleGraph FJ).connectedComponentMk)
          g
          (Finset.univ.filter fun eQ => (E_exp.embedEdge eQ.1).1 ∈ exT))) := by
  intro J FJ exS exT
  let Sc := Finset.univ \ S
  have hcut_eq_c : E_exp.Bstar.edgesCut Sc = E_exp.Bstar.edgesCut S := by
    ext e; simp only [Coset.Multigraph.edgesCut, Sc, mem_filter, mem_univ, mem_sdiff, true_and]; tauto
  have hne1 : (groupVertsStar E_exp g ∩ Sc).Nonempty := by
    obtain ⟨w, hw⟩ := h2
    exact ⟨w, mem_inter.mpr ⟨(mem_sdiff.mp hw).1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩⟩⟩
  have hne2 : (groupVertsStar E_exp g \ Sc).Nonempty := by
    obtain ⟨w, hw⟩ := h1
    exact ⟨w, mem_sdiff.mpr ⟨(mem_inter.mp hw).1, fun hm => (mem_sdiff.mp hm).2 (mem_inter.mp hw).2⟩⟩
  have hnu_c : E_exp.Bstar.u f ∈ Sc ↔ pl.assign_u f hf ∈ Sc := by
    simp only [Sc, mem_sdiff, mem_univ, true_and]; exact not_congr hnu
  have hnv_c : E_exp.Bstar.v f ∈ Sc ↔ pl.assign_v f hf ∈ Sc := by
    simp only [Sc, mem_sdiff, mem_univ, true_and]; exact not_congr hnv
  have hcp_c := pl.cut_props f hf Sc hne1 hne2 hnu_c hnv_c
  have hex_eq : ((E_exp.Bstar.edgesCut (groupVertsStar E_exp g)).filter fun e =>
      (E_exp.Bstar.u e ∈ groupVertsStar E_exp g ∧ E_exp.Bstar.u e ∈ Sc) ∨
      (E_exp.Bstar.v e ∈ groupVertsStar E_exp g ∧ E_exp.Bstar.v e ∈ Sc)) = exT := by
    ext e; simp only [exT, exS, Sc, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨hcut, h1'⟩; refine ⟨hcut, fun ⟨_, h2'⟩ => ?_⟩
      rcases (mem_filter.mp hcut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rcases h1' with ⟨_, huNot⟩ | ⟨hvIn, _⟩
        · rcases h2' with ⟨_, huS⟩ | ⟨hvIn, _⟩ <;> [exact huNot huS; exact hv hvIn]
        · exact hv hvIn
      · rcases h1' with ⟨huIn, _⟩ | ⟨_, hvNot⟩
        · exact hu huIn
        · rcases h2' with ⟨huIn, _⟩ | ⟨_, hvS⟩ <;> [exact hu huIn; exact hvNot hvS]
    · rintro ⟨hcut, hnot⟩; refine ⟨hcut, ?_⟩
      rcases (mem_filter.mp hcut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left; exact ⟨hu, fun huS => hnot ⟨hcut, Or.inl ⟨hu, huS⟩⟩⟩
      · right; exact ⟨hv, fun hvS => hnot ⟨hcut, Or.inr ⟨hv, hvS⟩⟩⟩
  have hI1' : ((E_exp.Bstar.edgesIn (groupVertsStar E_exp g)).erase f ∩ E_exp.Bstar.edgesCut Sc).card = 1 := by
    rw [hcut_eq_c]; exact hI1
  rw [hex_eq] at hcp_c
  exact ⟨hcp_c.2.2.1 hI1', hcp_c.2.2.2 hI1'⟩

/-- No 2-edge or 3-edge consecutive-light matching between two distinct marked groups `x ≠ y`
(contradicting `BF.noSquare` via `no_alternating_square_pair`). -/
private lemma no_matching_23_of_marked
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π) (hP3 : 3 ≤ Fintype.card P)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    {x y : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent}
    (hxy : x ≠ y)
    (hmkx : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (π o) ≠ x)
    (hmky : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (π o) ≠ y)
    (exX exY : Finset E_exp.Estar) (hXY : exX = exY)
    (hXsub : exX ⊆ E_exp.Bstar.edgesCut (groupVertsStar E_exp x))
    (hYsub : exY ⊆ E_exp.Bstar.edgesCut (groupVertsStar E_exp y)) :
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    (exX.card = 2 →
      (∃ (p₁ p₂ : P) (exF : B.Crossing π),
        p₁ ≠ p₂ ∧ p₁ ∈ J.compVerts FJ x ∧ p₂ ∈ J.compVerts FJ x ∧
        J.deg Finset.univ p₁ = 3 ∧ J.deg Finset.univ p₂ = 3 ∧
        exF ∈ FJ ∧ ({J.u exF, J.v exF} : Finset P) = {p₁, p₂} ∧
        ∀ e ∈ exX, E_exp.proj (E_exp.Bstar.u e) ∈ ({p₁, p₂} : Finset P) ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ ({p₁, p₂} : Finset P)) →
      (∃ (q₁ q₂ : P) (eyF : B.Crossing π),
        q₁ ≠ q₂ ∧ q₁ ∈ J.compVerts FJ y ∧ q₂ ∈ J.compVerts FJ y ∧
        J.deg Finset.univ q₁ = 3 ∧ J.deg Finset.univ q₂ = 3 ∧
        eyF ∈ FJ ∧ ({J.u eyF, J.v eyF} : Finset P) = {q₁, q₂} ∧
        ∀ e ∈ exY, E_exp.proj (E_exp.Bstar.u e) ∈ ({q₁, q₂} : Finset P) ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ ({q₁, q₂} : Finset P)) → False) ∧
    (exX.card = 3 →
      (∃ (p : Fin 3 → P) (ex01 ex12 : B.Crossing π),
        Function.Injective p ∧
        (∀ i : Fin 3, p i ∈ J.compVerts FJ x ∧ J.deg Finset.univ (p i) = 3) ∧
        ex01 ∈ FJ ∧ ex12 ∈ FJ ∧
        ({J.u ex01, J.v ex01} : Finset P) = {p 0, p 1} ∧
        ({J.u ex12, J.v ex12} : Finset P) = {p 1, p 2} ∧
        ∀ e ∈ exX, E_exp.proj (E_exp.Bstar.u e) ∈ Finset.univ.image p ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ Finset.univ.image p) →
      (∃ (q : Fin 3 → P) (ey01 ey12 : B.Crossing π),
        Function.Injective q ∧
        (∀ i : Fin 3, q i ∈ J.compVerts FJ y ∧ J.deg Finset.univ (q i) = 3) ∧
        ey01 ∈ FJ ∧ ey12 ∈ FJ ∧
        ({J.u ey01, J.v ey01} : Finset P) = {q 0, q 1} ∧
        ({J.u ey12, J.v ey12} : Finset P) = {q 1, q 2} ∧
        ∀ e ∈ exY, E_exp.proj (E_exp.Bstar.u e) ∈ Finset.univ.image q ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ Finset.univ.image q) → False) := by
  intro J FJ
  let mkG := (J.toSimpleGraph FJ).connectedComponentMk
  let Q := J.quotient mkG
  let toBstar (eQ : J.Crossing mkG) : E_exp.Estar := (E_exp.embedEdge eQ.1).1
  have htoBstar_inj : Function.Injective toBstar := fun a b h =>
    Subtype.ext (E_exp.embedEdge.injective (Subtype.ext h))
  have hstarQ_bij : ∀ g, (Q.starAt g).image toBstar = E_exp.Bstar.edgesCut (groupVertsStar E_exp g) := by
    intro g; ext e; simp only [mem_image, Coset.Multigraph.starAt, Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨eQ, hinc, rfl⟩
      have hu : mkG (E_exp.proj (E_exp.Bstar.u (toBstar eQ))) = Q.u eQ := by dsimp [toBstar, Q, Coset.Multigraph.quotient]; rw [E_exp.embed_u]
      have hv : mkG (E_exp.proj (E_exp.Bstar.v (toBstar eQ))) = Q.v eQ := by dsimp [toBstar, Q, Coset.Multigraph.quotient]; rw [E_exp.embed_v]
      have hne := Q.loopless eQ
      rcases hinc with h1 | h2
      · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _, hu.trans h1⟩, fun hm => hne (h1.trans (hv.symm.trans (mem_filter.mp hm).2).symm)⟩
      · exact Or.inr ⟨fun hm => hne ((hu.symm.trans (mem_filter.mp hm).2).trans h2.symm), mem_filter.mpr ⟨mem_univ _, hv.trans h2⟩⟩
    · intro hcut
      have hcr : E_exp.proj (E_exp.Bstar.u e) ≠ E_exp.proj (E_exp.Bstar.v e) := by
        intro heq; rcases hcut with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hv (mem_filter.mpr ⟨mem_univ _, heq ▸ (mem_filter.mp hu).2⟩)
        · exact hu (mem_filter.mpr ⟨mem_univ _, heq.symm ▸ (mem_filter.mp hv).2⟩)
      let eJ := E_exp.embedEdge.symm ⟨e, hcr⟩
      have heJ_eq : (E_exp.embedEdge eJ).1 = e := congrArg Subtype.val (E_exp.embedEdge.apply_symm_apply _)
      have hmk_ne : mkG (J.u eJ) ≠ mkG (J.v eJ) := by
        rw [← E_exp.embed_u eJ, ← E_exp.embed_v eJ, heJ_eq]
        rcases hcut with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · intro h; exact hv (mem_filter.mpr ⟨mem_univ _, h.symm.trans (mem_filter.mp hu).2⟩)
        · intro h; exact hu (mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hv).2⟩)
      refine ⟨⟨eJ, hmk_ne⟩, ?_, heJ_eq⟩
      change mkG (J.u eJ) = g ∨ mkG (J.v eJ) = g
      rw [← E_exp.embed_u eJ, ← E_exp.embed_v eJ, heJ_eq]
      rcases hcut with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact Or.inl (mem_filter.mp hu).2
      · exact Or.inr (mem_filter.mp hv).2
  have hlight_atmost1 : ∀ (g : (J.toSimpleGraph FJ).ConnectedComponent) (p : P),
      p ∈ J.compVerts FJ g → J.deg Finset.univ p = 3 →
      ((E_exp.Bstar.edgesCut (groupVertsStar E_exp g)).filter fun e =>
        E_exp.proj (E_exp.Bstar.u e) = p ∨ E_exp.proj (E_exp.Bstar.v e) = p).card ≤ 1 := by
    intro g p _ hd3
    have hf2 : J.deg FJ p = 2 := light_factor_deg_two B o BF π hcp (by omega) p hd3
    have hrem1 : ((Finset.univ \ FJ).filter fun eJ => J.u eJ = p ∨ J.v eJ = p).card = 1 := by
      have hdisj : Disjoint (FJ.filter fun eJ => J.u eJ = p ∨ J.v eJ = p)
          ((Finset.univ \ FJ).filter fun eJ => J.u eJ = p ∨ J.v eJ = p) :=
        disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _)
      have hun : FJ.filter (fun eJ => J.u eJ = p ∨ J.v eJ = p) ∪
          (Finset.univ \ FJ).filter (fun eJ => J.u eJ = p ∨ J.v eJ = p) =
          Finset.univ.filter (fun eJ => J.u eJ = p ∨ J.v eJ = p) := by
        ext eJ; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
      have hadd := card_union_of_disjoint hdisj
      rw [hun] at hadd
      change J.deg Finset.univ p = J.deg FJ p + _ at hadd
      omega
    have hfilt_eq : ((E_exp.Bstar.edgesCut (groupVertsStar E_exp g)).filter fun e =>
        E_exp.proj (E_exp.Bstar.u e) = p ∨ E_exp.proj (E_exp.Bstar.v e) = p) =
        ((Q.starAt g).filter fun eQ => J.u eQ.1 = p ∨ J.v eQ.1 = p).image toBstar := by
      ext e; simp only [mem_filter, mem_image, ← hstarQ_bij g]
      constructor
      · rintro ⟨⟨eQ, heQ, rfl⟩, hinc⟩
        refine ⟨eQ, ⟨heQ, ?_⟩, rfl⟩
        dsimp only [toBstar] at hinc; rwa [E_exp.embed_u, E_exp.embed_v] at hinc
      · rintro ⟨eQ, ⟨heQ, hinc⟩, rfl⟩
        refine ⟨⟨eQ, heQ, rfl⟩, ?_⟩
        dsimp only [toBstar]; rwa [E_exp.embed_u, E_exp.embed_v]
    rw [hfilt_eq, card_image_of_injective _ htoBstar_inj, ← hrem1]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro eQ heQ
    obtain ⟨_, hinc⟩ := mem_filter.mp heQ
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun heF => ?_⟩, hinc⟩
    have hadj : (J.toSimpleGraph FJ).Adj (J.u eQ.1) (J.v eQ.1) := ⟨eQ.1, heF, Or.inl ⟨rfl, rfl⟩⟩
    exact eQ.2 (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
  have hextract_bijection : ∀ {m : ℕ} (g : (J.toSimpleGraph FJ).ConnectedComponent)
      (exSub : Finset E_exp.Estar) (v : Fin m → P),
      exSub ⊆ E_exp.Bstar.edgesCut (groupVertsStar E_exp g) →
      exSub.card = m →
      Function.Injective v →
      (∀ i : Fin m, v i ∈ J.compVerts FJ g ∧ J.deg Finset.univ (v i) = 3) →
      (∀ e ∈ exSub, E_exp.proj (E_exp.Bstar.u e) ∈ Finset.univ.image v ∨
                    E_exp.proj (E_exp.Bstar.v e) ∈ Finset.univ.image v) →
      ∀ i : Fin m, ∃ e ∈ exSub,
        (E_exp.proj (E_exp.Bstar.u e) = v i ∨ E_exp.proj (E_exp.Bstar.v e) = v i) ∧
        ∀ e' ∈ exSub, (E_exp.proj (E_exp.Bstar.u e') = v i ∨ E_exp.proj (E_exp.Bstar.v e') = v i) → e' = e := by
    intro m g exSub v hex_sub hcard _ hv_light hcov
    let bucket (i : Fin m) : Finset E_exp.Estar :=
      exSub.filter fun e => E_exp.proj (E_exp.Bstar.u e) = v i ∨ E_exp.proj (E_exp.Bstar.v e) = v i
    have hbuck_le1 : ∀ i : Fin m, (bucket i).card ≤ 1 := fun i =>
      (card_le_card (filter_subset_filter _ hex_sub)).trans (hlight_atmost1 g (v i) (hv_light i).1 (hv_light i).2)
    have hcov_un : exSub ⊆ Finset.univ.biUnion bucket := by
      intro e he
      rcases hcov e he with hu | hv
      · rcases mem_image.mp hu with ⟨i, _, hi⟩
        exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨he, Or.inl hi.symm⟩⟩
      · rcases mem_image.mp hv with ⟨i, _, hi⟩
        exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨he, Or.inr hi.symm⟩⟩
    have hsum_ge : m ≤ ∑ i : Fin m, (bucket i).card := by
      calc m = exSub.card := hcard.symm
        _ ≤ (Finset.univ.biUnion bucket).card := card_le_card hcov_un
        _ ≤ ∑ i : Fin m, (bucket i).card := card_biUnion_le
    have hbuck_eq1 : ∀ i : Fin m, (bucket i).card = 1 := by
      intro i; by_contra hne
      have h0 : (bucket i).card = 0 := by have := hbuck_le1 i; omega
      have hlt : ∑ j : Fin m, (bucket j).card < ∑ _j : Fin m, 1 := by
        refine Finset.sum_lt_sum (fun j _ => hbuck_le1 j) ⟨i, mem_univ i, by omega⟩
      simp at hlt; omega
    intro i
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp (hbuck_eq1 i)
    have he_mem : e ∈ bucket i := he_eq ▸ mem_singleton_self e
    exact ⟨e, (mem_filter.mp he_mem).1, (mem_filter.mp he_mem).2, fun e' he' hinc =>
      mem_singleton.mp (he_eq ▸ mem_filter.mpr ⟨he', hinc⟩)⟩
  have hlift_edge : ∀ (e : E_exp.Estar) (p q : P),
      p ∈ J.compVerts FJ x → q ∈ J.compVerts FJ y →
      (E_exp.proj (E_exp.Bstar.u e) = p ∨ E_exp.proj (E_exp.Bstar.v e) = p) →
      (E_exp.proj (E_exp.Bstar.u e) = q ∨ E_exp.proj (E_exp.Bstar.v e) = q) →
      ∃ eJ : B.Crossing π, ({J.u eJ, J.v eJ} : Finset P) = {p, q} := by
    intro e p q hpx hqy hp hq
    have hpq_ne : p ≠ q := fun h => hxy ((mem_filter.mp hpx).2.symm.trans (h ▸ (mem_filter.mp hqy).2))
    have hcr : E_exp.proj (E_exp.Bstar.u e) ≠ E_exp.proj (E_exp.Bstar.v e) := by
      rcases hp with h1 | h1 <;> rcases hq with h2 | h2
      · exact absurd (h1.symm.trans h2) hpq_ne
      · exact h1.symm ▸ h2.symm ▸ hpq_ne
      · exact h1.symm ▸ h2.symm ▸ hpq_ne.symm
      · exact absurd (h1.symm.trans h2) hpq_ne
    let eJ := E_exp.embedEdge.symm ⟨e, hcr⟩
    have heJ : (E_exp.embedEdge eJ).1 = e := congrArg Subtype.val (E_exp.embedEdge.apply_symm_apply _)
    have huJ : J.u eJ = E_exp.proj (E_exp.Bstar.u e) := by rw [← E_exp.embed_u eJ, heJ]
    have hvJ : J.v eJ = E_exp.proj (E_exp.Bstar.v e) := by rw [← E_exp.embed_v eJ, heJ]
    refine ⟨eJ, ?_⟩
    rw [huJ, hvJ]
    rcases hp with h1 | h1 <;> rcases hq with h2 | h2
    · exact absurd (h1.symm.trans h2) hpq_ne
    · rw [h1, h2]
    · rw [h1, h2, Finset.pair_comm]
    · exact absurd (h1.symm.trans h2) hpq_ne
  constructor
  · intro hcard2 ⟨p₁, p₂, exF, hp12, hp1x, hp2x, hdp1, hdp2, hexF, hex_ends, hcovX⟩
      ⟨q₁, q₂, eyF, hq12, hq1y, hq2y, hdq1, hdq2, heyF, hey_ends, hcovY⟩
    let vp : Fin 2 → P := ![p₁, p₂]
    let vq : Fin 2 → P := ![q₁, q₂]
    have hvp_inj : Function.Injective vp := by
      intro i j h; fin_cases i <;> fin_cases j <;> dsimp [vp] at h ⊢ <;> first | exact absurd h hp12 | exact absurd h.symm hp12
    have hvq_inj : Function.Injective vq := by
      intro i j h; fin_cases i <;> fin_cases j <;> dsimp [vq] at h ⊢ <;> first | exact absurd h hq12 | exact absurd h.symm hq12
    have hvp_im : Finset.univ.image vp = {p₁, p₂} := by ext z; simp [vp, Fin.exists_fin_two, eq_comm]
    have hvq_im : Finset.univ.image vq = {q₁, q₂} := by ext z; simp [vq, Fin.exists_fin_two, eq_comm]
    have hbx := hextract_bijection x exX vp hXsub hcard2 hvp_inj
      (fun i => by fin_cases i <;> [exact ⟨hp1x, hdp1⟩; exact ⟨hp2x, hdp2⟩]) (by rwa [hvp_im])
    have hby := hextract_bijection y exY vq hYsub (hXY ▸ hcard2) hvq_inj
      (fun i => by fin_cases i <;> [exact ⟨hq1y, hdq1⟩; exact ⟨hq2y, hdq2⟩]) (by rwa [hvq_im])
    obtain ⟨e0, he0X, he0p, _⟩ := hbx 0
    obtain ⟨e1, he1X, he1p, _⟩ := hbx 1
    have he01 : e0 ≠ e1 := fun h => by
      have hp_eq : p₁ = p₂ := by
        have hcut := (mem_filter.mp (hXsub he0X)).2
        rcases hcut with ⟨_, hvNotX⟩ | ⟨huNotX, _⟩
        · have hu_p1 : E_exp.proj (E_exp.Bstar.u e0) = p₁ := he0p.resolve_right (fun hv =>
            hvNotX (mem_filter.mpr ⟨mem_univ _, hv.symm ▸ (mem_filter.mp hp1x).2⟩))
          have hu_p2 : E_exp.proj (E_exp.Bstar.u e0) = p₂ := (h ▸ he1p).resolve_right (fun hv =>
            hvNotX (mem_filter.mpr ⟨mem_univ _, hv.symm ▸ (mem_filter.mp hp2x).2⟩))
          exact hu_p1.symm.trans hu_p2
        · have hv_p1 : E_exp.proj (E_exp.Bstar.v e0) = p₁ := he0p.resolve_left (fun hu =>
            huNotX (mem_filter.mpr ⟨mem_univ _, hu.symm ▸ (mem_filter.mp hp1x).2⟩))
          have hv_p2 : E_exp.proj (E_exp.Bstar.v e0) = p₂ := (h ▸ he1p).resolve_left (fun hu =>
            huNotX (mem_filter.mpr ⟨mem_univ _, hu.symm ▸ (mem_filter.mp hp2x).2⟩))
          exact hv_p1.symm.trans hv_p2
      exact hp12 hp_eq
    obtain ⟨f0, hf0Y, hf0q, _⟩ := hby 0
    obtain ⟨f1, hf1Y, hf1q, _⟩ := hby 1
    have he0Y : e0 ∈ exY := hXY ▸ he0X
    have he1Y : e1 ∈ exY := hXY ▸ he1X
    have hpair_ex : exY = {e0, e1} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro e he; rcases mem_insert.mp he with rfl | h; exact he0Y; exact mem_singleton.mp h ▸ he1Y
      · rw [card_pair he01, ← hXY, hcard2]
    have hf0_in : f0 = e0 ∨ f0 = e1 := (mem_insert.mp (hpair_ex ▸ hf0Y)).imp id mem_singleton.mp
    have hf1_in : f1 = e0 ∨ f1 = e1 := (mem_insert.mp (hpair_ex ▸ hf1Y)).imp id mem_singleton.mp
    have hf01 : f0 ≠ f1 := fun h => by
      have hq_eq : q₁ = q₂ := by
        have hcut := (mem_filter.mp (hYsub hf0Y)).2
        rcases hcut with ⟨_, hvNotY⟩ | ⟨huNotY, _⟩
        · have hu1 : E_exp.proj (E_exp.Bstar.u f0) = q₁ := hf0q.resolve_right (fun hv =>
            hvNotY (mem_filter.mpr ⟨mem_univ _, hv.symm ▸ (mem_filter.mp hq1y).2⟩))
          have hu2 : E_exp.proj (E_exp.Bstar.u f0) = q₂ := (h ▸ hf1q).resolve_right (fun hv =>
            hvNotY (mem_filter.mpr ⟨mem_univ _, hv.symm ▸ (mem_filter.mp hq2y).2⟩))
          exact hu1.symm.trans hu2
        · have hv1 : E_exp.proj (E_exp.Bstar.v f0) = q₁ := hf0q.resolve_left (fun hu =>
            huNotY (mem_filter.mpr ⟨mem_univ _, hu.symm ▸ (mem_filter.mp hq1y).2⟩))
          have hv2 : E_exp.proj (E_exp.Bstar.v f0) = q₂ := (h ▸ hf1q).resolve_left (fun hu =>
            huNotY (mem_filter.mpr ⟨mem_univ _, hu.symm ▸ (mem_filter.mp hq2y).2⟩))
          exact hv1.symm.trans hv2
      exact hq12 hq_eq
    rcases hf0_in with rfl | rfl <;> rcases hf1_in with h | h
    · exact hf01 h.symm
    · subst h
      obtain ⟨eJ1, heJ1⟩ := hlift_edge f0 p₁ q₁ hp1x hq1y he0p hf0q
      obtain ⟨eJ2, heJ2⟩ := hlift_edge f1 p₂ q₂ hp2x hq2y he1p hf1q
      exact no_alternating_square_pair B hmin o BF π hcp hP3 hxy hmkx hmky
        hp12 hq12 hp1x hp2x hq1y hq2y hdp1 hdp2 hdq1 hdq2 hexF heyF hex_ends hey_ends heJ1 heJ2
    · subst h
      obtain ⟨eJ1, heJ1⟩ := hlift_edge f1 p₁ q₂ hp1x hq2y he0p hf1q
      obtain ⟨eJ2, heJ2⟩ := hlift_edge f0 p₂ q₁ hp2x hq1y he1p hf0q
      exact no_alternating_square_pair B hmin o BF π hcp hP3 hxy hmkx hmky
        hp12 hq12.symm hp1x hp2x hq2y hq1y hdp1 hdp2 hdq2 hdq1 hexF heyF hex_ends
        (hey_ends.trans (Finset.pair_comm _ _)) heJ1 heJ2
    · exact hf01 h.symm
  · intro hcard3 ⟨p, ex01, ex12, hp_inj, hp_light, hex01F, hex12F, hex01_e, hex12_e, hcovX⟩
      ⟨q, ey01, ey12, hq_inj, hq_light, hey01F, hey12F, hey01_e, hey12_e, hcovY⟩
    have hbx := hextract_bijection x exX p hXsub hcard3 hp_inj hp_light hcovX
    have hby := hextract_bijection y exY q hYsub (hXY ▸ hcard3) hq_inj hq_light hcovY
    choose exE hexE_mem hexE_inc hexE_uniq using hbx
    choose eyE heyE_mem heyE_inc heyE_uniq using hby
    have hex_hits_q : ∀ i : Fin 3, ∃ j : Fin 3, exE i = eyE j := by
      intro i
      have hmY : exE i ∈ exY := hXY ▸ hexE_mem i
      rcases hcovY (exE i) hmY with hu | hv
      · rcases mem_image.mp hu with ⟨j, _, hj⟩
        exact ⟨j, heyE_uniq j (exE i) hmY (Or.inl hj.symm)⟩
      · rcases mem_image.mp hv with ⟨j, _, hj⟩
        exact ⟨j, heyE_uniq j (exE i) hmY (Or.inr hj.symm)⟩
    choose σ hσ using hex_hits_q
    have hexE_inj : Function.Injective exE := by
      intro i₁ i₂ heq; by_contra hne
      have hcut := (mem_filter.mp (hXsub (hexE_mem i₁))).2
      have hpi : p i₁ = p i₂ := by
        rcases hcut with ⟨_, hvNotX⟩ | ⟨huNotX, _⟩
        · have h1 := (hexE_inc i₁).resolve_right (fun hv =>
            hvNotX (mem_filter.mpr ⟨mem_univ _, hv.symm ▸ (mem_filter.mp (hp_light i₁).1).2⟩))
          have h2 := (heq ▸ hexE_inc i₂).resolve_right (fun hv =>
            hvNotX (mem_filter.mpr ⟨mem_univ _, hv.symm ▸ (mem_filter.mp (hp_light i₂).1).2⟩))
          exact h1.symm.trans h2
        · have h1 := (hexE_inc i₁).resolve_left (fun hu =>
            huNotX (mem_filter.mpr ⟨mem_univ _, hu.symm ▸ (mem_filter.mp (hp_light i₁).1).2⟩))
          have h2 := (heq ▸ hexE_inc i₂).resolve_left (fun hu =>
            huNotX (mem_filter.mpr ⟨mem_univ _, hu.symm ▸ (mem_filter.mp (hp_light i₂).1).2⟩))
          exact h1.symm.trans h2
      exact hne (hp_inj hpi)
    have hσ_inj : Function.Injective σ := fun i₁ i₂ h => hexE_inj (by rw [hσ i₁, hσ i₂, h])
    have hkill : ∀ (i₁ i₂ : Fin 3) (exF eyF : B.Crossing π),
        i₁ ≠ i₂ → exF ∈ FJ → eyF ∈ FJ →
        ({J.u exF, J.v exF} : Finset P) = {p i₁, p i₂} →
        ({J.u eyF, J.v eyF} : Finset P) = {q (σ i₁), q (σ i₂)} → False := by
      intro i₁ i₂ exF eyF hi12 hexF heyF hex_e hey_e
      obtain ⟨eJ1, heJ1⟩ := hlift_edge (exE i₁) (p i₁) (q (σ i₁))
        (hp_light i₁).1 (hq_light (σ i₁)).1 (hexE_inc i₁) (hσ i₁ ▸ heyE_inc (σ i₁))
      obtain ⟨eJ2, heJ2⟩ := hlift_edge (exE i₂) (p i₂) (q (σ i₂))
        (hp_light i₂).1 (hq_light (σ i₂)).1 (hexE_inc i₂) (hσ i₂ ▸ heyE_inc (σ i₂))
      exact no_alternating_square_pair B hmin o BF π hcp hP3 hxy hmkx hmky
        (fun h => hi12 (hp_inj h)) (fun h => hi12 (hσ_inj (hq_inj h)))
        (hp_light i₁).1 (hp_light i₂).1 (hq_light (σ i₁)).1 (hq_light (σ i₂)).1
        (hp_light i₁).2 (hp_light i₂).2 (hq_light (σ i₁)).2 (hq_light (σ i₂)).2
        hexF heyF hex_e hey_e heJ1 heJ2
    have h01 : σ 0 ≠ σ 1 := fun h => by have := hσ_inj h; omega
    have h02 : σ 0 ≠ σ 2 := fun h => by have := hσ_inj h; omega
    have h12 : σ 1 ≠ σ 2 := fun h => by have := hσ_inj h; omega
    generalize hσ0 : σ 0 = a0 at h01 h02
    generalize hσ1 : σ 1 = a1 at h01 h12
    generalize hσ2 : σ 2 = a2 at h02 h12
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2
    all_goals first
      | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12
      | exact hkill 0 1 ex01 ey01 (by decide) hex01F hey01F hex01_e (by rw [hσ0, hσ1]; exact hey01_e)
      | exact hkill 0 1 ex01 ey01 (by decide) hex01F hey01F hex01_e (by rw [hσ0, hσ1]; exact hey01_e.trans (Finset.pair_comm _ _))
      | exact hkill 0 1 ex01 ey12 (by decide) hex01F hey12F hex01_e (by rw [hσ0, hσ1]; exact hey12_e)
      | exact hkill 0 1 ex01 ey12 (by decide) hex01F hey12F hex01_e (by rw [hσ0, hσ1]; exact hey12_e.trans (Finset.pair_comm _ _))
      | exact hkill 1 2 ex12 ey01 (by decide) hex12F hey01F hex12_e (by rw [hσ1, hσ2]; exact hey01_e)
      | exact hkill 1 2 ex12 ey12 (by decide) hex12F hey12F hex12_e (by rw [hσ1, hσ2]; exact hey12_e.trans (Finset.pair_comm _ _))

/-- Subcase B of `|Split| = 2`: when BOTH intact group unions `US` (all inside `S`) and `UT`
(all outside `S`) are nonempty and `Bcross = ∅`, the 5-row cut table `two_split_groups_table_omega`
forces an excluded `IsHexSeparatorTriple` on one of `{x, y}`, contradicting `MarkedGroupPlan.cut_props`. -/
private lemma two_split_both_sides_impossible
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o) (π : V → P)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (hQ5 : IsKEdgeConnected ((B.quotient π).quotient (((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk)) 5)
    (S : Finset E_exp.Vstar)
    {x y : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent}
    (hxy : x ≠ y)
    (plx : MarkedGroupPlan B o BF π E_exp x) (ply : MarkedGroupPlan B o BF π E_exp y)
    (fx : E_exp.Estar) (hfx : fx ∈ plx.eligEdges)
    (fy : E_exp.Estar) (hfy : fy ∈ ply.eligEdges)
    (hno_cross_S : ∀ e : E_exp.Estar,
      ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (E_exp.proj (E_exp.Bstar.u e)) ≠
      ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (E_exp.proj (E_exp.Bstar.v e)) →
      (E_exp.Bstar.u e ∈ S ↔ E_exp.Bstar.v e ∈ S))
    (hSp_eq : (Finset.univ.filter fun g =>
      (groupVertsStar E_exp g ∩ S).Nonempty ∧ (groupVertsStar E_exp g \ S).Nonempty) = {x, y})
    (hUS_ne : (Finset.univ.filter fun g => groupVertsStar E_exp g ⊆ S).Nonempty)
    (hUT_ne : (Finset.univ.filter fun g => Disjoint (groupVertsStar E_exp g) S).Nonempty)
    (hnu_x : E_exp.Bstar.u fx ∈ S ↔ plx.assign_u fx hfx ∈ S)
    (hnv_x : E_exp.Bstar.v fx ∈ S ↔ plx.assign_v fx hfx ∈ S)
    (hnu_y : E_exp.Bstar.u fy ∈ S ↔ ply.assign_u fy hfy ∈ S)
    (hnv_y : E_exp.Bstar.v fy ∈ S ↔ ply.assign_v fy hfy ∈ S)
    (hIx_er : ((E_exp.Bstar.edgesIn (groupVertsStar E_exp x)).erase fx ∩ E_exp.Bstar.edgesCut S).card = 1)
    (hIy_er : ((E_exp.Bstar.edgesIn (groupVertsStar E_exp y)).erase fy ∩ E_exp.Bstar.edgesCut S).card = 1) :
    False := by
  let J := B.quotient π
  let FJ := B.proj π BF.edges
  let mkG := (J.toSimpleGraph FJ).connectedComponentMk
  let Q := J.quotient mkG
  change IsKEdgeConnected Q 5 at hQ5
  let US := Finset.univ.filter fun g => groupVertsStar E_exp g ⊆ S
  let UT := Finset.univ.filter fun g => Disjoint (groupVertsStar E_exp g) S
  let Split := Finset.univ.filter fun g =>
    (groupVertsStar E_exp g ∩ S).Nonempty ∧ (groupVertsStar E_exp g \ S).Nonempty
  change Split = {x, y} at hSp_eq
  change US.Nonempty at hUS_ne
  change UT.Nonempty at hUT_ne
  change ∀ e : E_exp.Estar, mkG (E_exp.proj (E_exp.Bstar.u e)) ≠ mkG (E_exp.proj (E_exp.Bstar.v e)) →
    (E_exp.Bstar.u e ∈ S ↔ E_exp.Bstar.v e ∈ S) at hno_cross_S
  have hxSp : x ∈ Split := hSp_eq.symm ▸ mem_insert_self x {y}
  have hySp : y ∈ Split := hSp_eq.symm ▸ mem_insert_of_mem (mem_singleton_self y)
  have hpart_G : ∀ g, g ∈ US ∨ g ∈ UT ∨ g ∈ Split := fun g => by
    by_cases h1 : (groupVertsStar E_exp g ∩ S).Nonempty
    · by_cases h2 : (groupVertsStar E_exp g \ S).Nonempty
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _, h1, h2⟩))
      · left; refine mem_filter.mpr ⟨mem_univ _, fun w hw => ?_⟩
        by_contra hnot; exact h2 ⟨w, mem_sdiff.mpr ⟨hw, hnot⟩⟩
    · right; left; refine mem_filter.mpr ⟨mem_univ _, Finset.disjoint_left.mpr fun w hw hwS => h1 ⟨w, mem_inter.mpr ⟨hw, hwS⟩⟩⟩
  let toBstar : J.Crossing mkG → E_exp.Estar := fun eQ => (E_exp.embedEdge eQ.1).1
  have htoBstar_inj : Function.Injective toBstar := fun e₁ e₂ h =>
    Subtype.ext (E_exp.embedEdge.injective (Subtype.ext h))
  have htoBstar_u : ∀ eQ : J.Crossing mkG, mkG (E_exp.proj (E_exp.Bstar.u (toBstar eQ))) = Q.u eQ := fun eQ => by
    change mkG (E_exp.proj (E_exp.Bstar.u (E_exp.embedEdge eQ.1).1)) = mkG (J.u eQ.1)
    rw [E_exp.embed_u]
  have htoBstar_v : ∀ eQ : J.Crossing mkG, mkG (E_exp.proj (E_exp.Bstar.v (toBstar eQ))) = Q.v eQ := fun eQ => by
    change mkG (E_exp.proj (E_exp.Bstar.v (E_exp.embedEdge eQ.1).1)) = mkG (J.v eQ.1)
    rw [E_exp.embed_v]
  have hstarQ_bij : ∀ g, (Q.starAt g).image toBstar = E_exp.Bstar.edgesCut (groupVertsStar E_exp g) := by
    intro g; ext e; simp only [mem_image, Coset.Multigraph.starAt, Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨eQ, hinc, rfl⟩
      have hne := eQ.2
      rcases hinc with hu | hv
      · left; exact ⟨mem_filter.mpr ⟨mem_univ _, (htoBstar_u eQ).trans hu⟩, fun h => hne (hu.trans ((htoBstar_v eQ).symm.trans (mem_filter.mp h).2).symm)⟩
      · right; exact ⟨fun h => hne (((htoBstar_u eQ).symm.trans (mem_filter.mp h).2).trans hv.symm), mem_filter.mpr ⟨mem_univ _, (htoBstar_v eQ).trans hv⟩⟩
    · intro hcut
      have hcr_proj : E_exp.proj (E_exp.Bstar.u e) ≠ E_exp.proj (E_exp.Bstar.v e) := by
        intro h; rcases hcut with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hv (mem_filter.mpr ⟨mem_univ _, by rw [← h]; exact (mem_filter.mp hu).2⟩)
        · exact hu (mem_filter.mpr ⟨mem_univ _, by rw [h]; exact (mem_filter.mp hv).2⟩)
      let eJ := E_exp.embedEdge.symm ⟨e, hcr_proj⟩
      have heJ : (E_exp.embedEdge eJ).1 = e := congrArg Subtype.val (E_exp.embedEdge.apply_symm_apply _)
      have hcr_mk : mkG (J.u eJ) ≠ mkG (J.v eJ) := by
        rw [← E_exp.embed_u eJ, ← E_exp.embed_v eJ, heJ]
        rcases hcut with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · intro h; exact hv (mem_filter.mpr ⟨mem_univ _, h.symm.trans (mem_filter.mp hu).2⟩)
        · intro h; exact hu (mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hv).2⟩)
      refine ⟨⟨eJ, hcr_mk⟩, ?_, heJ⟩
      rcases hcut with ⟨hu, _⟩ | ⟨_, hv⟩
      · left; exact (htoBstar_u ⟨eJ, hcr_mk⟩).symm.trans (by rw [show toBstar ⟨eJ, hcr_mk⟩ = e from heJ]; exact (mem_filter.mp hu).2)
      · right; exact (htoBstar_v ⟨eJ, hcr_mk⟩).symm.trans (by rw [show toBstar ⟨eJ, hcr_mk⟩ = e from heJ]; exact (mem_filter.mp hv).2)
  have hdegQ_eq : ∀ g, (Q.starAt g).card = (J.edgesCut (J.compVerts FJ g)).card := fun g => by
    rw [Q.card_starAt g, J.deg_quotient_univ mkG g]; rfl
  let exS_x := (E_exp.Bstar.edgesCut (groupVertsStar E_exp x)).filter fun e =>
    (E_exp.Bstar.u e ∈ groupVertsStar E_exp x ∧ E_exp.Bstar.u e ∈ S) ∨
    (E_exp.Bstar.v e ∈ groupVertsStar E_exp x ∧ E_exp.Bstar.v e ∈ S)
  let exS_y := (E_exp.Bstar.edgesCut (groupVertsStar E_exp y)).filter fun e =>
    (E_exp.Bstar.u e ∈ groupVertsStar E_exp y ∧ E_exp.Bstar.u e ∈ S) ∨
    (E_exp.Bstar.v e ∈ groupVertsStar E_exp y ∧ E_exp.Bstar.v e ∈ S)
  have hxNotUS : x ∉ US := fun h => by
    obtain ⟨w, hw⟩ := (mem_filter.mp hxSp).2.2
    exact (mem_sdiff.mp hw).2 ((mem_filter.mp h).2 (mem_sdiff.mp hw).1)
  have hyNotUS : y ∉ US := fun h => by
    obtain ⟨w, hw⟩ := (mem_filter.mp hySp).2.2
    exact (mem_sdiff.mp hw).2 ((mem_filter.mp h).2 (mem_sdiff.mp hw).1)
  have hxNotUT : x ∉ UT := fun h => by
    obtain ⟨w, hw⟩ := (mem_filter.mp hxSp).2.1
    exact Finset.disjoint_left.mp (mem_filter.mp h).2 (mem_inter.mp hw).1 (mem_inter.mp hw).2
  have hyNotUT : y ∉ UT := fun h => by
    obtain ⟨w, hw⟩ := (mem_filter.mp hySp).2.1
    exact Finset.disjoint_left.mp (mem_filter.mp h).2 (mem_inter.mp hw).1 (mem_inter.mp hw).2
  have hdisj_UST : Disjoint US UT := Finset.disjoint_left.mpr fun g h1 h2 => by
    obtain ⟨w, hw⟩ := (E_exp.group_connected_and_bridgeless g).1
    exact Finset.disjoint_left.mp (mem_filter.mp h2).2 hw ((mem_filter.mp h1).2 hw)
  have hno_UST : ∀ eQ : J.Crossing mkG, ¬ ((Q.u eQ ∈ US ∧ Q.v eQ ∈ UT) ∨ (Q.u eQ ∈ UT ∧ Q.v eQ ∈ US)) := by
    intro eQ hc
    have hsame := hno_cross_S (toBstar eQ) (by rw [htoBstar_u, htoBstar_v]; exact Q.loopless eQ)
    rcases hc with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have huS : E_exp.Bstar.u (toBstar eQ) ∈ S :=
        (mem_filter.mp hu).2 (mem_filter.mpr ⟨mem_univ _, htoBstar_u eQ⟩)
      have hvNotS : E_exp.Bstar.v (toBstar eQ) ∉ S :=
        Finset.disjoint_left.mp (mem_filter.mp hv).2 (mem_filter.mpr ⟨mem_univ _, htoBstar_v eQ⟩)
      exact hvNotS (hsame.mp huS)
    · have hvS : E_exp.Bstar.v (toBstar eQ) ∈ S :=
        (mem_filter.mp hv).2 (mem_filter.mpr ⟨mem_univ _, htoBstar_v eQ⟩)
      have huNotS : E_exp.Bstar.u (toBstar eQ) ∉ S :=
        Finset.disjoint_left.mp (mem_filter.mp hu).2 (mem_filter.mpr ⟨mem_univ _, htoBstar_u eQ⟩)
      exact huNotS (hsame.mpr hvS)
  let ExS := (Q.starAt x).filter fun eQ => Q.u eQ ∈ US ∨ Q.v eQ ∈ US
  let ExT := (Q.starAt x).filter fun eQ => Q.u eQ ∈ UT ∨ Q.v eQ ∈ UT
  let EyS := (Q.starAt y).filter fun eQ => Q.u eQ ∈ US ∨ Q.v eQ ∈ US
  let EyT := (Q.starAt y).filter fun eQ => Q.u eQ ∈ UT ∨ Q.v eQ ∈ UT
  let Exy := (Q.starAt x).filter fun eQ => Q.u eQ = y ∨ Q.v eQ = y
  let ExyS := Exy.filter fun eQ => toBstar eQ ∈ exS_x
  let ExyT := Exy \ ExyS
  have hpart_star : ∀ (a b : (J.toSimpleGraph FJ).ConnectedComponent),
      a ≠ b → ({a, b} : Finset _) = Split →
      a ∉ US → a ∉ UT → b ∉ US → b ∉ UT →
      ((Q.starAt a).filter fun eQ => Q.u eQ ∈ US ∨ Q.v eQ ∈ US).card +
      ((Q.starAt a).filter fun eQ => Q.u eQ ∈ UT ∨ Q.v eQ ∈ UT).card +
      ((Q.starAt a).filter fun eQ => Q.u eQ = b ∨ Q.v eQ = b).card = (Q.starAt a).card := by
    intro a b hab hpair haS haT hbS hbT
    let A1 := (Q.starAt a).filter fun eQ => Q.u eQ ∈ US ∨ Q.v eQ ∈ US
    let A2 := (Q.starAt a).filter fun eQ => Q.u eQ ∈ UT ∨ Q.v eQ ∈ UT
    let A3 := (Q.starAt a).filter fun eQ => Q.u eQ = b ∨ Q.v eQ = b
    have hd12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun eQ h1 h2 => by
      rcases (mem_filter.mp h1).2 with h | h <;> rcases (mem_filter.mp h2).2 with h' | h'
      · exact Finset.disjoint_left.mp hdisj_UST h h'
      · exact hno_UST eQ (Or.inl ⟨h, h'⟩)
      · exact hno_UST eQ (Or.inr ⟨h', h⟩)
      · exact Finset.disjoint_left.mp hdisj_UST h h'
    have hd13 : Disjoint A1 A3 := Finset.disjoint_left.mpr fun eQ h1 h3 => by
      have haInc := (mem_filter.mp (mem_filter.mp h1).1).2
      rcases haInc with hua | hva <;> rcases (mem_filter.mp h3).2 with hub | hvb
      · exact hab (hua.symm.trans hub)
      · rcases (mem_filter.mp h1).2 with h | h <;> [exact haS (hua ▸ h); exact hbS (hvb ▸ h)]
      · rcases (mem_filter.mp h1).2 with h | h <;> [exact hbS (hub ▸ h); exact haS (hva ▸ h)]
      · exact hab (hva.symm.trans hvb)
    have hd23 : Disjoint A2 A3 := Finset.disjoint_left.mpr fun eQ h2 h3 => by
      have haInc := (mem_filter.mp (mem_filter.mp h2).1).2
      rcases haInc with hua | hva <;> rcases (mem_filter.mp h3).2 with hub | hvb
      · exact hab (hua.symm.trans hub)
      · rcases (mem_filter.mp h2).2 with h | h <;> [exact haT (hua ▸ h); exact hbT (hvb ▸ h)]
      · rcases (mem_filter.mp h2).2 with h | h <;> [exact hbT (hub ▸ h); exact haT (hva ▸ h)]
      · exact hab (hva.symm.trans hvb)
    have hun : A1 ∪ A2 ∪ A3 = Q.starAt a := by
      ext eQ; simp only [A1, A2, A3, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h; rcases (mem_filter.mp h).2 with hua | hva
        · rcases hpart_G (Q.v eQ) with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨h, Or.inr h1⟩)
          · exact Or.inl (Or.inr ⟨h, Or.inr h2⟩)
          · rw [← hpair] at h3
            have hvb : Q.v eQ = b := (mem_insert.mp h3).resolve_left (fun hv => Q.loopless eQ (hua.trans hv.symm)) |> mem_singleton.mp
            exact Or.inr ⟨h, Or.inr hvb⟩
        · rcases hpart_G (Q.u eQ) with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨h, Or.inl h1⟩)
          · exact Or.inl (Or.inr ⟨h, Or.inl h2⟩)
          · rw [← hpair] at h3
            have hub : Q.u eQ = b := (mem_insert.mp h3).resolve_left (fun hu => Q.loopless eQ (hu.trans hva.symm)) |> mem_singleton.mp
            exact Or.inr ⟨h, Or.inl hub⟩
    rw [← card_union_of_disjoint hd12, ← card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), hun]
  have hExy_sym : Exy = (Q.starAt y).filter fun eQ => Q.u eQ = x ∨ Q.v eQ = x := by
    ext eQ; simp only [Exy, Coset.Multigraph.starAt, mem_filter, mem_univ, true_and]; exact and_comm
  have hcolx : ExS.card + ExT.card + Exy.card = (J.edgesCut (J.compVerts FJ x)).card := by
    rw [← hdegQ_eq x]; exact hpart_star x y hxy hSp_eq.symm hxNotUS hxNotUT hyNotUS hyNotUT
  have hcoly : EyS.card + EyT.card + Exy.card = (J.edgesCut (J.compVerts FJ y)).card := by
    rw [← hdegQ_eq y, hExy_sym]
    exact hpart_star y x hxy.symm ((Finset.pair_comm _ _).trans hSp_eq.symm) hyNotUS hyNotUT hxNotUS hxNotUT
  have hcut_US : Q.edgesCut US = ExS ∪ EyS := by
    ext eQ; simp only [Coset.Multigraph.edgesCut, ExS, EyS, Coset.Multigraph.starAt, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · rcases hpart_G (Q.v eQ) with h1 | h2 | h3
        · exact absurd h1 hv
        · exact absurd (Or.inl ⟨hu, h2⟩) (hno_UST eQ)
        · rw [hSp_eq] at h3
          rcases mem_insert.mp h3 with hvx | hvy
          · exact Or.inl ⟨Or.inr hvx, Or.inl hu⟩
          · exact Or.inr ⟨Or.inr (mem_singleton.mp hvy), Or.inl hu⟩
      · rcases hpart_G (Q.u eQ) with h1 | h2 | h3
        · exact absurd h1 hu
        · exact absurd (Or.inr ⟨h2, hv⟩) (hno_UST eQ)
        · rw [hSp_eq] at h3
          rcases mem_insert.mp h3 with hux | huy
          · exact Or.inl ⟨Or.inl hux, Or.inr hv⟩
          · exact Or.inr ⟨Or.inl (mem_singleton.mp huy), Or.inr hv⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases h1 with hux | hvx <;> rcases h2 with huS | hvS
        · exact absurd (hux ▸ huS) hxNotUS
        · exact Or.inr ⟨hux.symm ▸ hxNotUS, hvS⟩
        · exact Or.inl ⟨huS, hvx.symm ▸ hxNotUS⟩
        · exact absurd (hvx ▸ hvS) hxNotUS
      · rcases h1 with huy | hvy <;> rcases h2 with huS | hvS
        · exact absurd (huy ▸ huS) hyNotUS
        · exact Or.inr ⟨huy.symm ▸ hyNotUS, hvS⟩
        · exact Or.inl ⟨huS, hvy.symm ▸ hyNotUS⟩
        · exact absurd (hvy ▸ hvS) hyNotUS
  have hcut_UT : Q.edgesCut UT = ExT ∪ EyT := by
    ext eQ; simp only [Coset.Multigraph.edgesCut, ExT, EyT, Coset.Multigraph.starAt, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · rcases hpart_G (Q.v eQ) with h1 | h2 | h3
        · exact absurd (Or.inr ⟨hu, h1⟩) (hno_UST eQ)
        · exact absurd h2 hv
        · rw [hSp_eq] at h3
          rcases mem_insert.mp h3 with hvx | hvy
          · exact Or.inl ⟨Or.inr hvx, Or.inl hu⟩
          · exact Or.inr ⟨Or.inr (mem_singleton.mp hvy), Or.inl hu⟩
      · rcases hpart_G (Q.u eQ) with h1 | h2 | h3
        · exact absurd (Or.inl ⟨h1, hv⟩) (hno_UST eQ)
        · exact absurd h2 hu
        · rw [hSp_eq] at h3
          rcases mem_insert.mp h3 with hux | huy
          · exact Or.inl ⟨Or.inl hux, Or.inr hv⟩
          · exact Or.inr ⟨Or.inl (mem_singleton.mp huy), Or.inr hv⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases h1 with hux | hvx <;> rcases h2 with huT | hvT
        · exact absurd (hux ▸ huT) hxNotUT
        · exact Or.inr ⟨hux.symm ▸ hxNotUT, hvT⟩
        · exact Or.inl ⟨huT, hvx.symm ▸ hxNotUT⟩
        · exact absurd (hvx ▸ hvT) hxNotUT
      · rcases h1 with huy | hvy <;> rcases h2 with huT | hvT
        · exact absurd (huy ▸ huT) hyNotUT
        · exact Or.inr ⟨huy.symm ▸ hyNotUT, hvT⟩
        · exact Or.inl ⟨huT, hvy.symm ▸ hyNotUT⟩
        · exact absurd (hvy ▸ hvT) hyNotUT
  have hS5 : 5 ≤ ExS.card + EyS.card := by
    have := hQ5 US hUS_ne (fun hall => hxNotUS (hall ▸ mem_univ x))
    rw [hcut_US] at this; exact this.trans (card_union_le _ _)
  have hT5 : 5 ≤ ExT.card + EyT.card := by
    have := hQ5 UT hUT_ne (fun hall => hxNotUT (hall ▸ mem_univ x))
    rw [hcut_UT] at this; exact this.trans (card_union_le _ _)
  have hcut_shift : ∀ (U : Finset _) (a : (J.toSimpleGraph FJ).ConnectedComponent),
      a ∉ U →
      (Q.edgesCut (insert a U)).card +
        2 * ((Q.starAt a).filter fun eQ => Q.u eQ ∈ U ∨ Q.v eQ ∈ U).card =
        (Q.edgesCut U).card + (Q.starAt a).card := by
    intro U a haU
    let EaU := (Q.starAt a).filter fun eQ => Q.u eQ ∈ U ∨ Q.v eQ ∈ U
    have h1 : Q.edgesCut (insert a U) = (Q.edgesCut U \ EaU) ∪ (Q.starAt a \ EaU) := by
      ext eQ; simp only [Coset.Multigraph.edgesCut, Coset.Multigraph.starAt, EaU, mem_union, mem_sdiff, mem_filter, mem_univ, mem_insert, true_and]
      have hne := Q.loopless eQ
      constructor
      · rintro (⟨rfl | huU, hvNot⟩ | ⟨huNot, rfl | hvU⟩)
        · right; refine ⟨Or.inl rfl, fun ⟨_, h⟩ => ?_⟩
          rcases h with h1 | h2 <;> [exact haU h1; exact hvNot (Or.inr h2)]
        · left; refine ⟨Or.inl ⟨huU, fun h => hvNot (Or.inr h)⟩, fun ⟨h, _⟩ => ?_⟩
          rcases h with rfl | rfl <;> [exact haU huU; exact hvNot (Or.inl rfl)]
        · right; refine ⟨Or.inr rfl, fun ⟨_, h⟩ => ?_⟩
          rcases h with h1 | h2 <;> [exact huNot (Or.inr h1); exact haU h2]
        · left; refine ⟨Or.inr ⟨fun h => huNot (Or.inr h), hvU⟩, fun ⟨h, _⟩ => ?_⟩
          rcases h with rfl | rfl <;> [exact huNot (Or.inl rfl); exact haU hvU]
      · rintro (⟨⟨huU, hvNotU⟩ | ⟨huNotU, hvU⟩, hnot⟩ | ⟨hua | hva, hnot⟩)
        · left; refine ⟨Or.inr huU, fun h => ?_⟩
          rcases h with rfl | h2 <;> [exact hnot ⟨Or.inr rfl, Or.inl huU⟩; exact hvNotU h2]
        · right; refine ⟨fun h => ?_, Or.inr hvU⟩
          rcases h with rfl | h1 <;> [exact hnot ⟨Or.inl rfl, Or.inr hvU⟩; exact huNotU h1]
        · left; refine ⟨Or.inl hua, fun h => ?_⟩
          rcases h with h1 | h2 <;> [exact hne (hua.trans h1.symm); exact hnot ⟨Or.inl hua, Or.inr h2⟩]
        · right; refine ⟨fun h => ?_, Or.inl hva⟩
          rcases h with h1 | h2 <;> [exact hne (h1.trans hva.symm); exact hnot ⟨Or.inr hva, Or.inl h2⟩]
    have hsub1 : EaU ⊆ Q.edgesCut U := fun eQ he => by
      obtain ⟨ha, hU⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases (mem_filter.mp ha).2 with rfl | rfl <;> rcases hU with h1 | h2
      · exact absurd h1 haU
      · exact Or.inr ⟨haU, h2⟩
      · exact Or.inl ⟨h1, haU⟩
      · exact absurd h2 haU
    have hsub2 : EaU ⊆ Q.starAt a := filter_subset _ _
    have hdisj : Disjoint (Q.edgesCut U \ EaU) (Q.starAt a \ EaU) := Finset.disjoint_left.mpr fun eQ h1 h2 => by
      obtain ⟨hcut, hnot⟩ := mem_sdiff.mp h1
      have ha := (mem_sdiff.mp h2).1
      apply hnot; refine mem_filter.mpr ⟨ha, ?_⟩
      rcases (mem_filter.mp hcut).2 with ⟨hu, _⟩ | ⟨_, hv⟩ <;> [exact Or.inl hu; exact Or.inr hv]
    rw [h1, card_union_of_disjoint hdisj, card_sdiff, Finset.inter_eq_left.mpr hsub1,
      card_sdiff, Finset.inter_eq_left.mpr hsub2]
    change (Q.edgesCut U).card - EaU.card + ((Q.starAt a).card - EaU.card) + 2 * EaU.card =
      (Q.edgesCut U).card + (Q.starAt a).card
    have hle1 := card_le_card hsub1; have hle2 := card_le_card hsub2; omega
  have hExS_disj_EyS : Disjoint ExS EyS := Finset.disjoint_left.mpr fun eQ h1 h2 => by
    have hxI := (mem_filter.mp (mem_filter.mp h1).1).2
    have hyI := (mem_filter.mp (mem_filter.mp h2).1).2
    rcases hxI with rfl | rfl <;> rcases hyI with h | h
    · exact hxy h
    · rcases (mem_filter.mp h1).2 with hS | hS <;> [exact hxNotUS hS; exact hyNotUS (h ▸ hS)]
    · rcases (mem_filter.mp h1).2 with hS | hS <;> [exact hyNotUS (h ▸ hS); exact hxNotUS hS]
    · exact hxy h
  have hExT_disj_EyT : Disjoint ExT EyT := Finset.disjoint_left.mpr fun eQ h1 h2 => by
    have hxI := (mem_filter.mp (mem_filter.mp h1).1).2
    have hyI := (mem_filter.mp (mem_filter.mp h2).1).2
    rcases hxI with rfl | rfl <;> rcases hyI with h | h
    · exact hxy h
    · rcases (mem_filter.mp h1).2 with hT | hT <;> [exact hxNotUT hT; exact hyNotUT (h ▸ hT)]
    · rcases (mem_filter.mp h1).2 with hT | hT <;> [exact hyNotUT (h ▸ hT); exact hxNotUT hT]
    · exact hxy h
  have hcut_US_card : (Q.edgesCut US).card = ExS.card + EyS.card := by
    rw [hcut_US, card_union_of_disjoint hExS_disj_EyS]
  have hcut_UT_card : (Q.edgesCut UT).card = ExT.card + EyT.card := by
    rw [hcut_UT, card_union_of_disjoint hExT_disj_EyT]
  have hSx : 5 + ExS.card ≤ (J.edgesCut (J.compVerts FJ x)).card + EyS.card := by
    have h5 := hQ5 (insert x US) ⟨x, mem_insert_self _ _⟩ (fun hall => by
      have := hall ▸ mem_univ y; rcases mem_insert.mp this with h | h
      · exact hxy h.symm
      · exact hyNotUS h)
    have hsh := hcut_shift US x hxNotUS
    change (Q.edgesCut (insert x US)).card + 2 * ExS.card = (Q.edgesCut US).card + (Q.starAt x).card at hsh
    rw [hcut_US_card, hdegQ_eq x] at hsh; omega
  have hSy : 5 + EyS.card ≤ (J.edgesCut (J.compVerts FJ y)).card + ExS.card := by
    have h5 := hQ5 (insert y US) ⟨y, mem_insert_self _ _⟩ (fun hall => by
      have := hall ▸ mem_univ x; rcases mem_insert.mp this with h | h
      · exact hxy h
      · exact hxNotUS h)
    have hsh := hcut_shift US y hyNotUS
    change (Q.edgesCut (insert y US)).card + 2 * EyS.card = (Q.edgesCut US).card + (Q.starAt y).card at hsh
    rw [hcut_US_card, hdegQ_eq y] at hsh; omega
  have hTx : 5 + ExT.card ≤ (J.edgesCut (J.compVerts FJ x)).card + EyT.card := by
    have h5 := hQ5 (insert x UT) ⟨x, mem_insert_self _ _⟩ (fun hall => by
      have := hall ▸ mem_univ y; rcases mem_insert.mp this with h | h
      · exact hxy h.symm
      · exact hyNotUT h)
    have hsh := hcut_shift UT x hxNotUT
    rw [hcut_UT_card, hdegQ_eq x] at hsh; omega
  have hTy : 5 + EyT.card ≤ (J.edgesCut (J.compVerts FJ y)).card + ExT.card := by
    have h5 := hQ5 (insert y UT) ⟨y, mem_insert_self _ _⟩ (fun hall => by
      have := hall ▸ mem_univ x; rcases mem_insert.mp this with h | h
      · exact hxy h
      · exact hxNotUT h)
    have hsh := hcut_shift UT y hyNotUT
    rw [hcut_UT_card, hdegQ_eq y] at hsh; omega
  have hb : ExyS.card + ExyT.card = Exy.card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
  have htab := two_split_groups_table_omega plx.exits_card ply.exits_card hb hS5 hT5 hcolx hcoly hSx hSy hTx hTy
  have hkill_hex : ∀ (a b : (J.toSimpleGraph FJ).ConnectedComponent)
      (pla : MarkedGroupPlan B o BF π E_exp a) (fa : E_exp.Estar) (hfa : fa ∈ pla.eligEdges)
      (haSp : a ∈ Split) (U : Finset _),
      a ≠ b → ({a, b} : Finset _) = Split →
      (U = US ∨ U = UT) →
      (J.edgesCut (J.compVerts FJ a)).card = 6 →
      ((Q.starAt a).filter fun eQ => Q.u eQ ∈ U ∨ Q.v eQ ∈ U).card = 3 →
      ((Q.starAt b).filter fun eQ => Q.u eQ ∈ U ∨ Q.v eQ ∈ U).card ≤ 6 →
      (E_exp.Bstar.u fa ∈ S ↔ pla.assign_u fa hfa ∈ S) →
      (E_exp.Bstar.v fa ∈ S ↔ pla.assign_v fa hfa ∈ S) →
      ((E_exp.Bstar.edgesIn (groupVertsStar E_exp a)).erase fa ∩ E_exp.Bstar.edgesCut S).card = 1 →
      (∀ eQ ∈ Q.starAt a, Q.u eQ = b ∨ Q.v eQ = b →
        (U = US → toBstar eQ ∉ (E_exp.Bstar.edgesCut (groupVertsStar E_exp a)).filter fun e =>
          (E_exp.Bstar.u e ∈ groupVertsStar E_exp a ∧ E_exp.Bstar.u e ∈ S) ∨
          (E_exp.Bstar.v e ∈ groupVertsStar E_exp a ∧ E_exp.Bstar.v e ∈ S)) ∧
        (U = UT → toBstar eQ ∈ (E_exp.Bstar.edgesCut (groupVertsStar E_exp a)).filter fun e =>
          (E_exp.Bstar.u e ∈ groupVertsStar E_exp a ∧ E_exp.Bstar.u e ∈ S) ∨
          (E_exp.Bstar.v e ∈ groupVertsStar E_exp a ∧ E_exp.Bstar.v e ∈ S))) → False := by
    intro a b pla fa hfa haSp U hab hpair hU_eq hda6 hEaU3 hEbU6 hnua hnva hIa_er hb_zero
    have haNotU : a ∉ U := by
      have hm : a ∈ ({x, y} : Finset _) := hSp_eq ▸ haSp
      rcases hU_eq with rfl | rfl <;> rcases mem_insert.mp hm with rfl | h
      · exact hxNotUS
      · rw [mem_singleton.mp h]; exact hyNotUS
      · exact hxNotUT
      · rw [mem_singleton.mp h]; exact hyNotUT
    have hbNotU : b ∉ U := by
      have hbSp : b ∈ Split := hpair ▸ mem_insert_of_mem (mem_singleton_self b)
      have hm : b ∈ ({x, y} : Finset _) := hSp_eq ▸ hbSp
      rcases hU_eq with rfl | rfl <;> rcases mem_insert.mp hm with rfl | h
      · exact hxNotUS
      · rw [mem_singleton.mp h]; exact hyNotUS
      · exact hxNotUT
      · rw [mem_singleton.mp h]; exact hyNotUT
    have hU_ne : U.Nonempty := by rcases hU_eq with rfl | rfl <;> assumption
    have hQ_U_only_ab : ∀ eQ ∈ Q.edgesCut U, eQ ∈ Q.starAt a ∨ eQ ∈ Q.starAt b := by
      intro eQ heQ
      have hmem : eQ ∈ ExS ∪ EyS ∨ eQ ∈ ExT ∪ EyT := by
        rcases hU_eq with rfl | rfl
        · left; rwa [← hcut_US]
        · right; rwa [← hcut_UT]
      have hsub_xy : eQ ∈ Q.starAt x ∨ eQ ∈ Q.starAt y := by
        rcases hmem with h | h <;> rcases mem_union.mp h with h1 | h2
        · exact Or.inl (filter_subset _ _ h1)
        · exact Or.inr (filter_subset _ _ h2)
        · exact Or.inl (filter_subset _ _ h1)
        · exact Or.inr (filter_subset _ _ h2)
      have hpair_xy : ({a, b} : Finset _) = {x, y} := hpair.trans hSp_eq
      have h1 : x ∈ ({a, b} : Finset _) := hpair_xy ▸ by simp
      have h2 : y ∈ ({a, b} : Finset _) := hpair_xy ▸ by simp
      rcases hsub_xy with hx1 | hy1
      · rcases mem_insert.mp h1 with h | h; exact Or.inl (h ▸ hx1); exact Or.inr (mem_singleton.mp h ▸ hx1)
      · rcases mem_insert.mp h2 with h | h; exact Or.inl (h ▸ hy1); exact Or.inr (mem_singleton.mp h ▸ hy1)
    let Qab := (Q.deleteVertex a).deleteVertex ⟨b, hab.symm⟩
    obtain ⟨u₀, hu₀⟩ := hU_ne
    have hu₀_a : u₀ ≠ a := fun h => haNotU (h ▸ hu₀)
    have hu₀_b : (⟨u₀, hu₀_a⟩ : Coset.Multigraph.delVert a) ≠ ⟨b, hab.symm⟩ := fun h => by
      have h1 : u₀ = b := congrArg Subtype.val h
      exact hbNotU (h1 ▸ hu₀)
    let cU := (Qab.toSimpleGraph Finset.univ).connectedComponentMk ⟨⟨u₀, hu₀_a⟩, hu₀_b⟩
    have hU_eq_comp : ∀ z : (J.toSimpleGraph FJ).ConnectedComponent,
        z ∈ U ↔ ∃ (hz : z ≠ a) (hb : (⟨z, hz⟩ : Coset.Multigraph.delVert a) ≠ ⟨b, hab.symm⟩),
          (Qab.toSimpleGraph Finset.univ).connectedComponentMk ⟨⟨z, hz⟩, hb⟩ = cU := by
      let K : Finset _ := Finset.univ.filter fun z =>
        ∃ (hz : z ≠ a) (hb : (⟨z, hz⟩ : Coset.Multigraph.delVert a) ≠ ⟨b, hab.symm⟩),
          (Qab.toSimpleGraph Finset.univ).connectedComponentMk ⟨⟨z, hz⟩, hb⟩ = cU
      have hK_sub : K ⊆ U := by
        intro z hz
        obtain ⟨hza, hzb, hmk⟩ := (mem_filter.mp hz).2
        obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact hmk.symm
        suffices ∀ {p q : Coset.Multigraph.delVert (⟨b, hab.symm⟩ : Coset.Multigraph.delVert a)},
            (Qab.toSimpleGraph Finset.univ).Walk p q → p.1.1 ∈ U → q.1.1 ∈ U from this wk hu₀
        intro p q wk'
        induction wk' with
        | nil => intro hp; exact hp
        | @cons p q r hadj _ ih =>
          intro hpU
          apply ih
          by_contra hqNotU
          rcases hadj with ⟨e, _, hpairE⟩
          have heCut : e.1.1 ∈ Q.edgesCut U := by
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            rcases hpairE with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hu1 : Q.u e.1.1 = p.1.1 := congrArg (fun t => t.1.1) h1
              have hv2 : Q.v e.1.1 = q.1.1 := congrArg (fun t => t.1.1) h2
              exact Or.inl ⟨hu1.symm ▸ hpU, hv2.symm ▸ hqNotU⟩
            · have hu1 : Q.u e.1.1 = q.1.1 := congrArg (fun t => t.1.1) h1
              have hv2 : Q.v e.1.1 = p.1.1 := congrArg (fun t => t.1.1) h2
              exact Or.inr ⟨hu1.symm ▸ hqNotU, hv2.symm ▸ hpU⟩
          rcases hQ_U_only_ab e.1.1 heCut with hA | hB
          · rcases (mem_filter.mp hA).2 with huA | hvA <;> [exact e.1.2.1 huA; exact e.1.2.2 hvA]
          · rcases (mem_filter.mp hB).2 with huB | hvB
            · exact e.2.1 (Subtype.ext huB)
            · exact e.2.2 (Subtype.ext hvB)
      have hU_sub : U ⊆ K := by
        by_contra hnot
        rw [Finset.not_subset] at hnot
        obtain ⟨w, hwU, hwNotK⟩ := hnot
        have hKne : K.Nonempty := ⟨u₀, mem_filter.mpr ⟨mem_univ _, hu₀_a, hu₀_b, rfl⟩⟩
        have hBne : (U \ K).Nonempty := ⟨w, mem_sdiff.mpr ⟨hwU, hwNotK⟩⟩
        have h5A := hQ5 K hKne (fun hall => haNotU (hK_sub (hall ▸ mem_univ a)))
        have h5B := hQ5 (U \ K) hBne (fun hall => haNotU (sdiff_subset (hall ▸ mem_univ a)))
        have hno_KB : ∀ eQ : J.Crossing mkG, ¬ ((Q.u eQ ∈ K ∧ Q.v eQ ∈ U \ K) ∨ (Q.u eQ ∈ U \ K ∧ Q.v eQ ∈ K)) := by
          intro eQ hc
          have hne_a : Q.u eQ ≠ a ∧ Q.v eQ ≠ a := by
            rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨fun h => haNotU (h ▸ hK_sub h1), fun h => haNotU (h ▸ sdiff_subset h2)⟩
            · exact ⟨fun h => haNotU (h ▸ sdiff_subset h1), fun h => haNotU (h ▸ hK_sub h2)⟩
          have hne_b : (⟨Q.u eQ, hne_a.1⟩ : Coset.Multigraph.delVert a) ≠ ⟨b, hab.symm⟩ ∧
              (⟨Q.v eQ, hne_a.2⟩ : Coset.Multigraph.delVert a) ≠ ⟨b, hab.symm⟩ := by
            rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨fun h => by have heq : Q.u eQ = b := congrArg Subtype.val h; exact hbNotU (heq ▸ hK_sub h1),
                fun h => by have heq : Q.v eQ = b := congrArg Subtype.val h; exact hbNotU (heq ▸ sdiff_subset h2)⟩
            · exact ⟨fun h => by have heq : Q.u eQ = b := congrArg Subtype.val h; exact hbNotU (heq ▸ sdiff_subset h1),
                fun h => by have heq : Q.v eQ = b := congrArg Subtype.val h; exact hbNotU (heq ▸ hK_sub h2)⟩
          have hadj : (Qab.toSimpleGraph Finset.univ).Adj ⟨⟨Q.u eQ, hne_a.1⟩, hne_b.1⟩ ⟨⟨Q.v eQ, hne_a.2⟩, hne_b.2⟩ :=
            ⟨⟨⟨eQ, hne_a⟩, hne_b⟩, mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
          rcases hc with ⟨huK, hvB⟩ | ⟨huB, hvK⟩
          · obtain ⟨_, _, hmk⟩ := (mem_filter.mp huK).2
            exact (mem_sdiff.mp hvB).2 (mem_filter.mpr ⟨mem_univ _, hne_a.2, hne_b.2,
              (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hmk⟩)
          · obtain ⟨_, _, hmk⟩ := (mem_filter.mp hvK).2
            exact (mem_sdiff.mp huB).2 (mem_filter.mpr ⟨mem_univ _, hne_a.1, hne_b.1,
              (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hmk⟩)
        have hsubA : Q.edgesCut K ⊆ Q.edgesCut U := fun eQ heQ => by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases (mem_filter.mp heQ).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨hK_sub hu, fun hvU => hno_KB eQ (Or.inl ⟨hu, mem_sdiff.mpr ⟨hvU, hv⟩⟩)⟩
          · exact Or.inr ⟨fun huU => hno_KB eQ (Or.inr ⟨mem_sdiff.mpr ⟨huU, hu⟩, hv⟩), hK_sub hv⟩
        have hsubB : Q.edgesCut (U \ K) ⊆ Q.edgesCut U := fun eQ heQ => by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases (mem_filter.mp heQ).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨sdiff_subset hu, fun hvU => by
              by_cases hvK : Q.v eQ ∈ K
              · exact hno_KB eQ (Or.inr ⟨hu, hvK⟩)
              · exact hv (mem_sdiff.mpr ⟨hvU, hvK⟩)⟩
          · exact Or.inr ⟨fun huU => by
              by_cases huK : Q.u eQ ∈ K
              · exact hno_KB eQ (Or.inl ⟨huK, hv⟩)
              · exact hu (mem_sdiff.mpr ⟨huU, huK⟩), sdiff_subset hv⟩
        have hdisjAB : Disjoint (Q.edgesCut K) (Q.edgesCut (U \ K)) := Finset.disjoint_left.mpr fun eQ hA hB => by
          rcases (mem_filter.mp hA).2 with ⟨huA, hvA⟩ | ⟨huA, hvA⟩ <;>
            rcases (mem_filter.mp hB).2 with ⟨huB, hvB⟩ | ⟨huB, hvB⟩
          · exact (mem_sdiff.mp huB).2 huA
          · exact hno_KB eQ (Or.inl ⟨huA, hvB⟩)
          · exact hno_KB eQ (Or.inr ⟨huB, hvA⟩)
          · exact (mem_sdiff.mp hvB).2 hvA
        have hcutU_le9 : (Q.edgesCut U).card ≤ 9 := by
          have hsub9 : Q.edgesCut U ⊆
              ((Q.starAt a).filter fun eQ => Q.u eQ ∈ U ∨ Q.v eQ ∈ U) ∪
              ((Q.starAt b).filter fun eQ => Q.u eQ ∈ U ∨ Q.v eQ ∈ U) := by
            intro eQ heQ
            have hor : Q.u eQ ∈ U ∨ Q.v eQ ∈ U := by
              rcases (mem_filter.mp heQ).2 with ⟨hu, _⟩ | ⟨_, hv⟩ <;> [exact Or.inl hu; exact Or.inr hv]
            rcases hQ_U_only_ab eQ heQ with h1 | h2
            · exact mem_union_left _ (mem_filter.mpr ⟨h1, hor⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨h2, hor⟩)
          have := (card_le_card hsub9).trans (card_union_le _ _); omega
        have h10 := (card_le_card (union_subset hsubA hsubB)).trans hcutU_le9
        rw [card_union_of_disjoint hdisjAB] at h10
        omega
      intro z; exact ⟨fun hz => (mem_filter.mp (hU_sub hz)).2, fun h => hK_sub (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    let exS_a := (E_exp.Bstar.edgesCut (groupVertsStar E_exp a)).filter fun e =>
      (E_exp.Bstar.u e ∈ groupVertsStar E_exp a ∧ E_exp.Bstar.u e ∈ S) ∨
      (E_exp.Bstar.v e ∈ groupVertsStar E_exp a ∧ E_exp.Bstar.v e ∈ S)
    let exT_a := E_exp.Bstar.edgesCut (groupVertsStar E_exp a) \ exS_a
    let T_U := (Q.starAt a).filter fun eQ => Q.u eQ ∈ U ∨ Q.v eQ ∈ U
    have hT_sep : IsHexSeparatorTriple Q a T_U := by
      refine ⟨hEaU3, ⟨b, hab.symm⟩, cU, ?_⟩
      ext eQ; simp only [T_U, mem_filter]
      refine and_congr_right fun hstar => ?_
      have hoth_in : (Q.u eQ ∈ U ∨ Q.v eQ ∈ U) ↔ (if Q.u eQ = a then Q.v eQ else Q.u eQ) ∈ U := by
        split_ifs with hua
        · exact ⟨fun h => h.resolve_left (fun hu => haNotU (hua ▸ hu)), Or.inr⟩
        · have hva : Q.v eQ = a := (mem_filter.mp hstar).2.resolve_left hua
          exact ⟨fun h => h.resolve_right (fun hv => haNotU (hva ▸ hv)), Or.inl⟩
      rw [hoth_in, hU_eq_comp]
    rcases hU_eq with rfl | rfl
    · have hT_eq : T_U = Finset.univ.filter fun eQ => toBstar eQ ∈ exS_a := by
        ext eQ; simp only [T_U, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hstar, hUS⟩
          have heCut : toBstar eQ ∈ E_exp.Bstar.edgesCut (groupVertsStar E_exp a) :=
            hstarQ_bij a ▸ mem_image_of_mem _ hstar
          have hsame := hno_cross_S (toBstar eQ) (by rw [htoBstar_u, htoBstar_v]; exact Q.loopless eQ)
          refine mem_filter.mpr ⟨heCut, ?_⟩
          rcases (mem_filter.mp hstar).2 with hua | hva
          · have hvUS : Q.v eQ ∈ US := hUS.resolve_left (fun hu => haNotU (hua ▸ hu))
            have hvS : E_exp.Bstar.v (toBstar eQ) ∈ S := (mem_filter.mp hvUS).2 (mem_filter.mpr ⟨mem_univ _, htoBstar_v eQ⟩)
            exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _, (htoBstar_u eQ).trans hua⟩, hsame.mpr hvS⟩
          · have huUS : Q.u eQ ∈ US := hUS.resolve_right (fun hv => haNotU (hva ▸ hv))
            have huS : E_exp.Bstar.u (toBstar eQ) ∈ S := (mem_filter.mp huUS).2 (mem_filter.mpr ⟨mem_univ _, htoBstar_u eQ⟩)
            exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _, (htoBstar_v eQ).trans hva⟩, hsame.mp huS⟩
        · intro hmS
          have heCut : toBstar eQ ∈ E_exp.Bstar.edgesCut (groupVertsStar E_exp a) := (mem_filter.mp hmS).1
          have hstar : eQ ∈ Q.starAt a := by
            rw [← hstarQ_bij a] at heCut
            rcases mem_image.mp heCut with ⟨eQ', heQ', heq⟩
            exact htoBstar_inj heq ▸ heQ'
          refine ⟨hstar, ?_⟩
          have hsame := hno_cross_S (toBstar eQ) (by rw [htoBstar_u, htoBstar_v]; exact Q.loopless eQ)
          have hbothS : E_exp.Bstar.u (toBstar eQ) ∈ S ∧ E_exp.Bstar.v (toBstar eQ) ∈ S := by
            rcases (mem_filter.mp hmS).2 with ⟨_, huS⟩ | ⟨_, hvS⟩
            · exact ⟨huS, hsame.mp huS⟩
            · exact ⟨hsame.mpr hvS, hvS⟩
          have hnot_UT : ∀ g, g ∈ UT → ∀ w : E_exp.Vstar, mkG (E_exp.proj w) = g → w ∉ S := fun g hg w hw =>
            Finset.disjoint_left.mp (mem_filter.mp hg).2 (mem_filter.mpr ⟨mem_univ _, hw⟩)
          rcases (mem_filter.mp hstar).2 with hua | hva
          · right
            rcases hpart_G (Q.v eQ) with h1 | h2 | h3
            · exact h1
            · exact absurd hbothS.2 (hnot_UT _ h2 _ (htoBstar_v eQ))
            · rw [← hpair] at h3
              have hvb : Q.v eQ = b := (mem_insert.mp h3).resolve_left (fun h => Q.loopless eQ (hua.trans h.symm)) |> mem_singleton.mp
              exact absurd hmS ((hb_zero eQ hstar (Or.inr hvb)).1 rfl)
          · left
            rcases hpart_G (Q.u eQ) with h1 | h2 | h3
            · exact h1
            · exact absurd hbothS.1 (hnot_UT _ h2 _ (htoBstar_u eQ))
            · rw [← hpair] at h3
              have hub : Q.u eQ = b := (mem_insert.mp h3).resolve_left (fun h => Q.loopless eQ (h.trans hva.symm)) |> mem_singleton.mp
              exact absurd hmS ((hb_zero eQ hstar (Or.inl hub)).1 rfl)
      have hexS_card3 : exS_a.card = 3 := by
        have him : T_U.image toBstar = exS_a := by
          ext e; simp only [mem_image, hT_eq, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨eQ, h, rfl⟩; exact h
          · intro h
            have hm : e ∈ (Q.starAt a).image toBstar := hstarQ_bij a ▸ (mem_filter.mp h).1
            rcases mem_image.mp hm with ⟨eQ, _, rfl⟩; exact ⟨eQ, h, rfl⟩
        rw [← him, card_image_of_injective _ htoBstar_inj, hEaU3]
      have hcp_a := pla.cut_props fa hfa S (mem_filter.mp haSp).2.1 (mem_filter.mp haSp).2.2 hnua hnva
      exact (hcp_a.2.2.2 hIa_er hexS_card3).2 hda6 (hT_eq ▸ hT_sep)
    · have hT_eq : T_U = Finset.univ.filter fun eQ => toBstar eQ ∈ exT_a := by
        ext eQ; simp only [T_U, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hstar, hUT⟩
          have heCut : toBstar eQ ∈ E_exp.Bstar.edgesCut (groupVertsStar E_exp a) :=
            hstarQ_bij a ▸ mem_image_of_mem _ hstar
          have hsame := hno_cross_S (toBstar eQ) (by rw [htoBstar_u, htoBstar_v]; exact Q.loopless eQ)
          refine mem_sdiff.mpr ⟨heCut, fun hm => ?_⟩
          have hbothS : E_exp.Bstar.u (toBstar eQ) ∈ S ∧ E_exp.Bstar.v (toBstar eQ) ∈ S := by
            rcases (mem_filter.mp hm).2 with ⟨_, huS⟩ | ⟨_, hvS⟩
            · exact ⟨huS, hsame.mp huS⟩
            · exact ⟨hsame.mpr hvS, hvS⟩
          rcases hUT with huUT | hvUT
          · exact Finset.disjoint_left.mp (mem_filter.mp huUT).2 (mem_filter.mpr ⟨mem_univ _, htoBstar_u eQ⟩) hbothS.1
          · exact Finset.disjoint_left.mp (mem_filter.mp hvUT).2 (mem_filter.mpr ⟨mem_univ _, htoBstar_v eQ⟩) hbothS.2
        · intro hmT
          have heCut : toBstar eQ ∈ E_exp.Bstar.edgesCut (groupVertsStar E_exp a) := (mem_sdiff.mp hmT).1
          have hstar : eQ ∈ Q.starAt a := by
            rw [← hstarQ_bij a] at heCut
            rcases mem_image.mp heCut with ⟨eQ', heQ', heq⟩
            exact htoBstar_inj heq ▸ heQ'
          refine ⟨hstar, ?_⟩
          have hsame := hno_cross_S (toBstar eQ) (by rw [htoBstar_u, htoBstar_v]; exact Q.loopless eQ)
          have hneitherS : E_exp.Bstar.u (toBstar eQ) ∉ S ∧ E_exp.Bstar.v (toBstar eQ) ∉ S := by
            have hnot := (mem_sdiff.mp hmT).2
            rcases (mem_filter.mp hstar).2 with hua | hva
            · have huA : E_exp.Bstar.u (toBstar eQ) ∈ groupVertsStar E_exp a := mem_filter.mpr ⟨mem_univ _, (htoBstar_u eQ).trans hua⟩
              have huNot : E_exp.Bstar.u (toBstar eQ) ∉ S := fun huS => hnot (mem_filter.mpr ⟨heCut, Or.inl ⟨huA, huS⟩⟩)
              exact ⟨huNot, mt hsame.mpr huNot⟩
            · have hvA : E_exp.Bstar.v (toBstar eQ) ∈ groupVertsStar E_exp a := mem_filter.mpr ⟨mem_univ _, (htoBstar_v eQ).trans hva⟩
              have hvNot : E_exp.Bstar.v (toBstar eQ) ∉ S := fun hvS => hnot (mem_filter.mpr ⟨heCut, Or.inr ⟨hvA, hvS⟩⟩)
              exact ⟨mt hsame.mp hvNot, hvNot⟩
          rcases (mem_filter.mp hstar).2 with hua | hva
          · right
            rcases hpart_G (Q.v eQ) with h1 | h2 | h3
            · exact absurd ((mem_filter.mp h1).2 (mem_filter.mpr ⟨mem_univ _, htoBstar_v eQ⟩)) hneitherS.2
            · exact h2
            · rw [← hpair] at h3
              have hvb : Q.v eQ = b := (mem_insert.mp h3).resolve_left (fun h => Q.loopless eQ (hua.trans h.symm)) |> mem_singleton.mp
              exact False.elim ((mem_sdiff.mp hmT).2 ((hb_zero eQ hstar (Or.inr hvb)).2 rfl))
          · left
            rcases hpart_G (Q.u eQ) with h1 | h2 | h3
            · exact absurd ((mem_filter.mp h1).2 (mem_filter.mpr ⟨mem_univ _, htoBstar_u eQ⟩)) hneitherS.1
            · exact h2
            · rw [← hpair] at h3
              have hub : Q.u eQ = b := (mem_insert.mp h3).resolve_left (fun h => Q.loopless eQ (h.trans hva.symm)) |> mem_singleton.mp
              exact False.elim ((mem_sdiff.mp hmT).2 ((hb_zero eQ hstar (Or.inl hub)).2 rfl))
      have hexT_card3 : exT_a.card = 3 := by
        have him : T_U.image toBstar = exT_a := by
          ext e; simp only [mem_image, hT_eq, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨eQ, h, rfl⟩; exact h
          · intro h
            have hm : e ∈ (Q.starAt a).image toBstar := hstarQ_bij a ▸ (mem_sdiff.mp h).1
            rcases mem_image.mp hm with ⟨eQ, _, rfl⟩; exact ⟨eQ, h, rfl⟩
        rw [← him, card_image_of_injective _ htoBstar_inj, hEaU3]
      have hcp_c := markedPlan_cut_props_compl B o BF π E_exp pla fa hfa S
        (mem_filter.mp haSp).2.1 (mem_filter.mp haSp).2.2 hnua hnva hIa_er
      exact (hcp_c.2 hexT_card3).2 hda6 (hT_eq ▸ hT_sep)
  have hxy_same_side : ∀ eQ ∈ Exy, toBstar eQ ∈ exS_x ↔ toBstar eQ ∈ exS_y := by
    intro eQ heQ
    have hxI := (mem_filter.mp (mem_filter.mp heQ).1).2
    have hyI := (mem_filter.mp heQ).2
    have hsame := hno_cross_S (toBstar eQ) (by rw [htoBstar_u, htoBstar_v]; exact Q.loopless eQ)
    have hcutX : toBstar eQ ∈ E_exp.Bstar.edgesCut (groupVertsStar E_exp x) :=
      hstarQ_bij x ▸ mem_image_of_mem _ (mem_filter.mp heQ).1
    have hcutY : toBstar eQ ∈ E_exp.Bstar.edgesCut (groupVertsStar E_exp y) :=
      hstarQ_bij y ▸ mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hyI⟩)
    simp only [exS_x, exS_y, mem_filter, hcutX, hcutY, true_and]
    rcases hxI with hux | hvx <;> rcases hyI with huy | hvy
    · exact absurd (hux.symm.trans huy) hxy
    · have huX : E_exp.Bstar.u (toBstar eQ) ∈ groupVertsStar E_exp x := mem_filter.mpr ⟨mem_univ _, (htoBstar_u eQ).trans hux⟩
      have hvY : E_exp.Bstar.v (toBstar eQ) ∈ groupVertsStar E_exp y := mem_filter.mpr ⟨mem_univ _, (htoBstar_v eQ).trans hvy⟩
      have hvNotX : E_exp.Bstar.v (toBstar eQ) ∉ groupVertsStar E_exp x := fun h => hxy ((mem_filter.mp h).2.symm.trans (mem_filter.mp hvY).2)
      have huNotY : E_exp.Bstar.u (toBstar eQ) ∉ groupVertsStar E_exp y := fun h => hxy ((mem_filter.mp huX).2.symm.trans (mem_filter.mp h).2)
      simp [huX, hvY, hvNotX, huNotY, hsame]
    · have hvX : E_exp.Bstar.v (toBstar eQ) ∈ groupVertsStar E_exp x := mem_filter.mpr ⟨mem_univ _, (htoBstar_v eQ).trans hvx⟩
      have huY : E_exp.Bstar.u (toBstar eQ) ∈ groupVertsStar E_exp y := mem_filter.mpr ⟨mem_univ _, (htoBstar_u eQ).trans huy⟩
      have huNotX : E_exp.Bstar.u (toBstar eQ) ∉ groupVertsStar E_exp x := fun h => hxy ((mem_filter.mp h).2.symm.trans (mem_filter.mp huY).2)
      have hvNotY : E_exp.Bstar.v (toBstar eQ) ∉ groupVertsStar E_exp y := fun h => hxy ((mem_filter.mp hvX).2.symm.trans (mem_filter.mp h).2)
      simp [hvX, huY, huNotX, hvNotY, hsame]
    · exact absurd (hvx.symm.trans hvy) hxy
  have hdx56 : (J.edgesCut (J.compVerts FJ x)).card = 5 ∨ (J.edgesCut (J.compVerts FJ x)).card = 6 := plx.exits_card
  have hdy56 : (J.edgesCut (J.compVerts FJ y)).card = 5 ∨ (J.edgesCut (J.compVerts FJ y)).card = 6 := ply.exits_card
  have hEyS_le6 : EyS.card ≤ 6 := by omega
  have hEyT_le6 : EyT.card ≤ 6 := by omega
  have hExS_le6 : ExS.card ≤ 6 := by omega
  have hExT_le6 : ExT.card ≤ 6 := by omega
  rcases htab.2 with ⟨hdx6, hixS, hjxT, hix3 | hjx3⟩ | ⟨hdy6, hiyS, hjyT, hiy3 | hjy3⟩
  · have hbS0 : ExyS = ∅ := card_eq_zero.mp (by omega)
    exact hkill_hex x y plx fx hfx hxSp US hxy hSp_eq.symm (Or.inl rfl) hdx6 hix3 hEyS_le6 hnu_x hnv_x hIx_er
      (fun eQ h1 h2 => ⟨fun _ hm => by
        have : eQ ∈ ExyS := mem_filter.mpr ⟨mem_filter.mpr ⟨h1, h2⟩, hm⟩
        rw [hbS0] at this; exact notMem_empty eQ this, fun h => absurd h (by
          intro heq; obtain ⟨u, hu⟩ := hUS_ne; exact Finset.disjoint_left.mp hdisj_UST hu (heq ▸ hu))⟩)
  · have hbT0 : ExyT = ∅ := card_eq_zero.mp (by omega)
    exact hkill_hex x y plx fx hfx hxSp UT hxy hSp_eq.symm (Or.inr rfl) hdx6 hjx3 hEyT_le6 hnu_x hnv_x hIx_er
      (fun eQ h1 h2 => ⟨fun h => absurd h (by
          intro heq; obtain ⟨u, hu⟩ := hUT_ne; exact Finset.disjoint_left.mp hdisj_UST (heq ▸ hu) hu),
        fun _ => by
          by_contra hnot
          have : eQ ∈ ExyT := mem_sdiff.mpr ⟨mem_filter.mpr ⟨h1, h2⟩, fun hm => hnot (mem_filter.mp hm).2⟩
          rw [hbT0] at this; exact notMem_empty eQ this⟩)
  · have hbS0 : ExyS = ∅ := card_eq_zero.mp (by omega)
    exact hkill_hex y x ply fy hfy hySp US hxy.symm ((Finset.pair_comm _ _).trans hSp_eq.symm) (Or.inl rfl) hdy6 hiy3 hExS_le6 hnu_y hnv_y hIy_er
      (fun eQ h1 h2 => ⟨fun _ hm => by
        have heExy : eQ ∈ Exy := hExy_sym ▸ mem_filter.mpr ⟨h1, h2⟩
        have : eQ ∈ ExyS := mem_filter.mpr ⟨heExy, (hxy_same_side eQ heExy).mpr hm⟩
        rw [hbS0] at this; exact notMem_empty eQ this, fun h => absurd h (by
          intro heq; obtain ⟨u, hu⟩ := hUS_ne; exact Finset.disjoint_left.mp hdisj_UST hu (heq ▸ hu))⟩)
  · have hbT0 : ExyT = ∅ := card_eq_zero.mp (by omega)
    exact hkill_hex y x ply fy hfy hySp UT hxy.symm ((Finset.pair_comm _ _).trans hSp_eq.symm) (Or.inr rfl) hdy6 hjy3 hExT_le6 hnu_y hnv_y hIy_er
      (fun eQ h1 h2 => ⟨fun h => absurd h (by
          intro heq; obtain ⟨u, hu⟩ := hUT_ne; exact Finset.disjoint_left.mp hdisj_UST (heq ▸ hu) hu),
        fun _ => by
          by_contra hnot
          have heExy : eQ ∈ Exy := hExy_sym ▸ mem_filter.mpr ⟨h1, h2⟩
          have : eQ ∈ ExyT := mem_sdiff.mpr ⟨heExy, fun hm => hnot ((hxy_same_side eQ heExy).mp (mem_filter.mp hm).2)⟩
          rw [hbT0] at this; exact notMem_empty eQ this⟩)

set_option maxHeartbeats 400000 in
/-- **Fixed-Type `B* - D` 3-EC Invariant (`deleted_subgraph_deg3_threeEC`, preserving 3-edge-connectivity on degree-3 vertices)**:
For any subset `M_treated` of marked groups and any choice `f_g ∈ (plans g).eligEdges` (`g ∈ M_treated`),
deleting `D = {f_g : g ∈ M_treated}` from `E_exp.Bstar` yields a connected `{2, 3}`-graph satisfying
`Deg3ThreeEC`, with exact degree-3 vertex count `|V*| - 2 * |M_treated|`. -/
theorem deleted_subgraph_deg3_threeEC
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π)
    (hq : 2 ≤ Fintype.card ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (plans : ∀ g, IsMarkedGroup B o BF π g → MarkedGroupPlan B o BF π E_exp g)
    (M_treated : Finset ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    (hM_sub : ∀ g ∈ M_treated, IsMarkedGroup B o BF π g)
    (choice : ∀ g ∈ M_treated, E_exp.Estar)
    (hchoice : ∀ g (hg : g ∈ M_treated), choice g hg ∈ (plans g (hM_sub g hg)).eligEdges) :
    let D : Finset E_exp.Estar := M_treated.attach.image fun g => choice g.1 g.2
    let H := Reduction.deleteEdges E_exp.Bstar D
    H.Connected ∧ Subcubic23 H ∧ Deg3ThreeEC H ∧
    (Finset.univ.filter fun w : E_exp.Vstar => H.deg Finset.univ w = 3).card + 2 * M_treated.card =
      Fintype.card E_exp.Vstar := by
  intro D H
  let J := B.quotient π
  let FJ := B.proj π BF.edges
  let mkG := (J.toSimpleGraph FJ).connectedComponentMk
  let Q := J.quotient mkG
  have hQ5 : IsKEdgeConnected Q 5 := group_quotient_fiveEC B o BF π hcp
  -- Basic edge/group facts about `D`:
  have hchoice_in_Vg : ∀ g (hg : g ∈ M_treated),
      choice g hg ∈ E_exp.Bstar.edgesIn (groupVertsStar E_exp g) := by
    intro g hg
    have hc := hchoice g hg
    rcases mem_image.mp hc with ⟨i, _, hi⟩
    rw [← hi]; exact (plans g (hM_sub g hg)).ec_in_Vg i
  have hdisj_Vg : ∀ g₁ g₂, g₁ ≠ g₂ → Disjoint (groupVertsStar E_exp g₁) (groupVertsStar E_exp g₂) := by
    intro g₁ g₂ hne; rw [Finset.disjoint_left]; intro w h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hchoice_inj : ∀ g₁ (h1 : g₁ ∈ M_treated) g₂ (h2 : g₂ ∈ M_treated),
      choice g₁ h1 = choice g₂ h2 → g₁ = g₂ := by
    intro g₁ h1 g₂ h2 heq
    by_contra hne
    have hu1 : E_exp.Bstar.u (choice g₁ h1) ∈ groupVertsStar E_exp g₁ :=
      (mem_filter.mp (hchoice_in_Vg g₁ h1)).2.1
    have hu2 : E_exp.Bstar.u (choice g₂ h2) ∈ groupVertsStar E_exp g₂ :=
      (mem_filter.mp (hchoice_in_Vg g₂ h2)).2.1
    rw [heq] at hu1
    exact Finset.disjoint_left.mp (hdisj_Vg g₁ g₂ hne) hu1 hu2
  -- For any `g`, `D ∩ E_exp.Bstar.edgesIn (groupVertsStar E_exp g)` is `{choice g hg}` if `g ∈ M_treated`, else `∅`!
  have hD_inter_Vg : ∀ g, D ∩ E_exp.Bstar.edgesIn (groupVertsStar E_exp g) =
      if hg : g ∈ M_treated then {choice g hg} else ∅ := by
    intro g; ext e
    split_ifs with hg
    · simp only [D, mem_inter, mem_image, mem_attach, true_and, Subtype.exists, mem_singleton]
      constructor
      · rintro ⟨⟨g', hg', rfl⟩, heIn⟩
        have hgg' : g' = g := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj_Vg g' g hne)
            (mem_filter.mp (hchoice_in_Vg g' hg')).2.1 (mem_filter.mp heIn).2.1
        subst hgg'; rfl
      · rintro rfl; exact ⟨⟨g, hg, rfl⟩, hchoice_in_Vg g hg⟩
    · simp only [D, mem_inter, mem_image, mem_attach, true_and, Subtype.exists, notMem_empty, iff_false, not_and]
      rintro ⟨g', hg', rfl⟩ heIn
      have hgg' : g' = g := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj_Vg g' g hne)
          (mem_filter.mp (hchoice_in_Vg g' hg')).2.1 (mem_filter.mp heIn).2.1
      exact hg (hgg' ▸ hg')
  -- Every `e ∈ D` lies inside ONE `groupVertsStar E_exp g`, so NO inter-group edge is in `D`!
  have hD_no_cross : ∀ e ∈ D, mkG (E_exp.proj (E_exp.Bstar.u e)) = mkG (E_exp.proj (E_exp.Bstar.v e)) := by
    intro e he
    rcases mem_image.mp he with ⟨⟨g, hg⟩, _, rfl⟩
    obtain ⟨hu, hv⟩ := (mem_filter.mp (hchoice_in_Vg g hg)).2
    exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  -- Exact degree formula in `H`!
  have hdeg_H : ∀ w : E_exp.Vstar,
      H.deg Finset.univ w =
        if hg : mkG (E_exp.proj w) ∈ M_treated then
          if w = E_exp.Bstar.u (choice _ hg) ∨ w = E_exp.Bstar.v (choice _ hg) then 2 else 3
        else 3 := by
    intro w
    -- Count edges of `D` incident to `w` (`0` or `1`)!
    let g := mkG (E_exp.proj w)
    have hD_star : D.filter (fun e => E_exp.Bstar.u e = w ∨ E_exp.Bstar.v e = w) =
        if hg : g ∈ M_treated then
          if w = E_exp.Bstar.u (choice g hg) ∨ w = E_exp.Bstar.v (choice g hg) then {choice g hg} else ∅
        else ∅ := by
      ext e; simp only [mem_filter]
      split_ifs with hg hinc
      · simp only [mem_singleton]
        constructor
        · rintro ⟨heD, heW⟩
          rcases mem_image.mp heD with ⟨⟨g', hg'⟩, _, rfl⟩
          have hgg' : g' = g := by
            obtain ⟨hu, hv⟩ := (mem_filter.mp (hchoice_in_Vg g' hg')).2
            rcases heW with huw | hvw
            · exact ((mem_filter.mp (huw ▸ hu)).2).symm
            · exact ((mem_filter.mp (hvw ▸ hv)).2).symm
          subst hgg'; rfl
        · rintro rfl
          exact ⟨mem_image.mpr ⟨⟨g, hg⟩, mem_attach _ _, rfl⟩, hinc.imp Eq.symm Eq.symm⟩
      · simp only [notMem_empty, iff_false, not_and]
        intro heD heW
        rcases mem_image.mp heD with ⟨⟨g', hg'⟩, _, rfl⟩
        have hgg' : g' = g := by
          obtain ⟨hu, hv⟩ := (mem_filter.mp (hchoice_in_Vg g' hg')).2
          rcases heW with huw | hvw
          · exact ((mem_filter.mp (huw ▸ hu)).2).symm
          · exact ((mem_filter.mp (hvw ▸ hv)).2).symm
        subst hgg'; exact hinc (heW.imp Eq.symm Eq.symm)
      · simp only [notMem_empty, iff_false, not_and]
        intro heD heW
        rcases mem_image.mp heD with ⟨⟨g', hg'⟩, _, rfl⟩
        have hgg' : g' = g := by
          obtain ⟨hu, hv⟩ := (mem_filter.mp (hchoice_in_Vg g' hg')).2
          rcases heW with huw | hvw
          · exact ((mem_filter.mp (huw ▸ hu)).2).symm
          · exact ((mem_filter.mp (hvw ▸ hv)).2).symm
        exact hg (hgg' ▸ hg')
    have hH_plus_D : H.deg Finset.univ w + (D.filter fun e => E_exp.Bstar.u e = w ∨ E_exp.Bstar.v e = w).card =
        E_exp.Bstar.deg Finset.univ w := by
      have hH_eq : H.deg Finset.univ w = ((Finset.univ \ D).filter fun e => E_exp.Bstar.u e = w ∨ E_exp.Bstar.v e = w).card := by
        unfold Coset.Multigraph.deg
        refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro e he; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, e.2⟩, (mem_filter.mp he).2⟩
        · intro e he; obtain ⟨hsd, hinc⟩ := mem_filter.mp he
          exact ⟨⟨e, (mem_sdiff.mp hsd).2⟩, mem_filter.mpr ⟨mem_univ _, hinc⟩, rfl⟩
      rw [hH_eq, ← card_union_of_disjoint (disjoint_sdiff.symm.mono (filter_subset _ _) (filter_subset _ _))]
      unfold Coset.Multigraph.deg; congr 1; ext e; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    have h3 := E_exp.cubic w
    rw [hD_star] at hH_plus_D
    dsimp only [g] at hH_plus_D
    split_ifs at hH_plus_D ⊢ <;> simp at hH_plus_D <;> omega
  -- (2) `Subcubic23 H`:
  have h23 : Subcubic23 H := fun w => by rw [hdeg_H w]; split_ifs <;> simp
  -- (4) Degree-3 count `= |V*| - 2 * |M_treated|`:
  have hdeg2_card : (Finset.univ.filter fun w : E_exp.Vstar => H.deg Finset.univ w = 2).card = 2 * M_treated.card := by
    let pairOf (g : {g // g ∈ M_treated}) : Finset E_exp.Vstar :=
      {E_exp.Bstar.u (choice g.1 g.2), E_exp.Bstar.v (choice g.1 g.2)}
    have hdeg2_eq : (Finset.univ.filter fun w : E_exp.Vstar => H.deg Finset.univ w = 2) =
        M_treated.attach.biUnion pairOf := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_attach, pairOf, mem_insert, mem_singleton]
      rw [hdeg_H w]
      constructor
      · intro h2
        split_ifs at h2 with hg hinc
        · exact ⟨⟨mkG (E_exp.proj w), hg⟩, hinc⟩
        · omega
        · omega
      · rintro ⟨⟨g, hg⟩, hw⟩
        have hwg : mkG (E_exp.proj w) = g := by
          obtain ⟨hu, hv⟩ := (mem_filter.mp (hchoice_in_Vg g hg)).2
          rcases hw with rfl | rfl
          · exact (mem_filter.mp hu).2
          · exact (mem_filter.mp hv).2
        split_ifs with hg' hinc
        · rfl
        · exfalso; subst hwg; exact hinc hw
        · exact absurd (hwg.symm ▸ hg) hg'
    rw [hdeg2_eq, Finset.card_biUnion]
    · calc ∑ g ∈ M_treated.attach, (pairOf g).card = ∑ _g ∈ M_treated.attach, 2 :=
            Finset.sum_congr rfl fun g _ => card_pair (E_exp.Bstar.loopless _)
        _ = 2 * M_treated.card := by rw [Finset.sum_const, card_attach, smul_eq_mul, mul_comm]
    · intro g₁ _ g₂ _ hne
      have hsub1 : pairOf g₁ ⊆ groupVertsStar E_exp g₁.1 := by
        obtain ⟨hu, hv⟩ := (mem_filter.mp (hchoice_in_Vg g₁.1 g₁.2)).2
        intro w hw; rcases mem_insert.mp hw with rfl | hw
        · exact hu
        · exact mem_singleton.mp hw ▸ hv
      have hsub2 : pairOf g₂ ⊆ groupVertsStar E_exp g₂.1 := by
        obtain ⟨hu, hv⟩ := (mem_filter.mp (hchoice_in_Vg g₂.1 g₂.2)).2
        intro w hw; rcases mem_insert.mp hw with rfl | hw
        · exact hu
        · exact mem_singleton.mp hw ▸ hv
      exact (hdisj_Vg g₁.1 g₂.1 (fun h => hne (Subtype.ext h))).mono hsub1 hsub2
  have hcard3_add : (Finset.univ.filter fun w : E_exp.Vstar => H.deg Finset.univ w = 3).card + 2 * M_treated.card =
      Fintype.card E_exp.Vstar := by
    rw [← hdeg2_card]
    have hdisj : Disjoint (Finset.univ.filter fun w : E_exp.Vstar => H.deg Finset.univ w = 3)
        (Finset.univ.filter fun w : E_exp.Vstar => H.deg Finset.univ w = 2) := by
      rw [Finset.disjoint_left]; intro w h3 h2
      have := (mem_filter.mp h3).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hdisj, ← card_univ]
    congr 1; ext w; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact (h23 w).symm
  -- (1) `H.Connected`: every group `Vg*` stays connected in `H`, and every inter-group edge stays in `H`!
  have hgroup_conn_H : ∀ g, ∀ x ∈ groupVertsStar E_exp g, ∀ y ∈ groupVertsStar E_exp g,
      (H.toSimpleGraph Finset.univ).Reachable x y := by
    intro g x hx y hy
    by_cases hg : g ∈ M_treated
    · have hr := (plans g (hM_sub g hg)).conn_minus (choice g hg) (hchoice g hg) x hx y hy
      refine hr.mono (show E_exp.Bstar.toSimpleGraph ((E_exp.Bstar.edgesIn (groupVertsStar E_exp g)).erase (choice g hg)) ≤
          H.toSimpleGraph Finset.univ from fun _ _ ⟨e, he, hp⟩ => ?_)
      obtain ⟨hne, heIn⟩ := mem_erase.mp he
      have heNotD : e ∉ D := by
        intro heD
        have hm : e ∈ D ∩ E_exp.Bstar.edgesIn (groupVertsStar E_exp g) := mem_inter.mpr ⟨heD, heIn⟩
        rw [hD_inter_Vg g] at hm; simp only [hg, ↓reduceDIte] at hm
        exact hne (mem_singleton.mp hm)
      exact ⟨⟨e, heNotD⟩, mem_univ _, hp⟩
    · have hr := (E_exp.group_connected_and_bridgeless g).2.1 x hx y hy
      refine hr.mono (show E_exp.Bstar.toSimpleGraph (E_exp.Bstar.edgesIn (groupVertsStar E_exp g)) ≤
          H.toSimpleGraph Finset.univ from fun _ _ ⟨e, heIn, hp⟩ => ?_)
      have heNotD : e ∉ D := by
        intro heD
        have hm : e ∈ D ∩ E_exp.Bstar.edgesIn (groupVertsStar E_exp g) := mem_inter.mpr ⟨heD, heIn⟩
        rw [hD_inter_Vg g] at hm; simp only [hg, ↓reduceDIte] at hm
        exact notMem_empty e hm
      exact ⟨⟨e, heNotD⟩, mem_univ _, hp⟩
  have hconn : H.Connected := by
    -- Lift connectedness of `Q` (5-EC ⇒ connected!) into `H`!
    have hQconn : Q.Connected := by
      intro g₁ g₂
      by_contra hnot
      let K : Finset _ := Finset.univ.filter fun z => (Q.toSimpleGraph Finset.univ).Reachable g₁ z
      have hKne : K.Nonempty := ⟨g₁, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl g₁⟩⟩
      have hKnu : K ≠ Finset.univ := fun hall => hnot (mem_filter.mp (hall ▸ mem_univ g₂)).2
      have h5 := hQ5 K hKne hKnu
      obtain ⟨eQ, heQ⟩ := card_pos.mp (show 0 < (Q.edgesCut K).card by omega)
      have hadj : (Q.toSimpleGraph Finset.univ).Adj (Q.u eQ) (Q.v eQ) := ⟨eQ, mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
      rcases (mem_filter.mp heQ).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.trans hadj.reachable⟩)
      · exact hu (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.trans hadj.symm.reachable⟩)
    intro x y
    obtain ⟨wk⟩ := hQconn (mkG (E_exp.proj x)) (mkG (E_exp.proj y))
    suffices ∀ {g₁ g₂} (wk' : (Q.toSimpleGraph Finset.univ).Walk g₁ g₂) (a b : E_exp.Vstar),
        a ∈ groupVertsStar E_exp g₁ → b ∈ groupVertsStar E_exp g₂ →
        (H.toSimpleGraph Finset.univ).Reachable a b from
      this wk x y (mem_filter.mpr ⟨mem_univ _, rfl⟩) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    intro g₁ g₂ wk'
    induction wk' with
    | nil => intro a b ha hb; exact hgroup_conn_H _ a ha b hb
    | @cons g₁ g₂ g₃ hadj _ ih =>
      intro a b ha hb
      rcases hadj with ⟨eQ, _, hpair⟩
      let eB := (E_exp.embedEdge eQ.1).1
      have heB_notD : eB ∉ D := fun heD => by
        have hsame := hD_no_cross eB heD
        rw [E_exp.embed_u, E_exp.embed_v] at hsame
        exact eQ.2 hsame
      have hadjH : (H.toSimpleGraph Finset.univ).Adj (E_exp.Bstar.u eB) (E_exp.Bstar.v eB) :=
        ⟨⟨eB, heB_notD⟩, mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
      rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hu_in : E_exp.Bstar.u eB ∈ groupVertsStar E_exp g₁ :=
          mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_u]; exact hu⟩
        have hv_in : E_exp.Bstar.v eB ∈ groupVertsStar E_exp g₂ :=
          mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_v]; exact hv⟩
        exact ((hgroup_conn_H g₁ a ha _ hu_in).trans hadjH.reachable).trans (ih _ b hv_in hb)
      · have hv_in : E_exp.Bstar.v eB ∈ groupVertsStar E_exp g₁ :=
          mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_v]; exact hv⟩
        have hu_in : E_exp.Bstar.u eB ∈ groupVertsStar E_exp g₂ :=
          mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_u]; exact hu⟩
        exact ((hgroup_conn_H g₁ a ha _ hv_in).trans hadjH.symm.reachable).trans (ih _ b hu_in hb)
  -- (3) `Deg3ThreeEC H`:
  -- First, show `#(deg-3 in H) ≥ 2`!
  -- Every group `g` has at least `2` degree-3 vertices in `H`? Wait: the group `g₀ = mkG (π o)` is NEVER marked
  -- (so NEVER in `M_treated`), and has `≥ 1` vertex (actually `≥ 5` exits in `J`, so `|Vg₀*| ≥ 3`!).
  have hdeg3_ge2 : 2 ≤ (Finset.univ.filter fun w : E_exp.Vstar => H.deg Finset.univ w = 3).card := by
    let g₀ := mkG (π o)
    have hg₀_notM : g₀ ∉ M_treated := fun hm => (hM_sub g₀ hm).1 rfl
    have hVg₀_deg3 : ∀ w ∈ groupVertsStar E_exp g₀, H.deg Finset.univ w = 3 := by
      intro w hw; rw [hdeg_H w]
      have hmk : mkG (E_exp.proj w) = g₀ := (mem_filter.mp hw).2
      rw [hmk]; simp [hg₀_notM]
    -- `groupVertsStar E_exp g₀` has `≥ 2` vertices because `|edgesCut Vg₀*| = |J.edgesCut Vg₀| ≥ 5`,
    -- and each vertex of `B*` has degree 3, so `3 * |Vg₀*| ≥ 5` ⇒ `|Vg₀*| ≥ 2`!
    have hcut5 : 5 ≤ (E_exp.Bstar.edgesCut (groupVertsStar E_exp g₀)).card := by
      have h1 : 5 ≤ (J.edgesCut (J.compVerts FJ g₀)).card := single_group_cut_ge_five B o BF π hcp hq g₀
      have h2 : (E_exp.Bstar.edgesCut (groupVertsStar E_exp g₀)).card =
          (J.edgesCut (J.compVerts FJ g₀)).card := by
        have hlift_eq : (E_exp.Bstar.quotient E_exp.proj).edgesCut (J.compVerts FJ g₀) =
            (J.edgesCut (J.compVerts FJ g₀)).image E_exp.embedEdge := by
          ext e'; simp only [Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro h; refine ⟨E_exp.embedEdge.symm e', ?_, E_exp.embedEdge.apply_symm_apply e'⟩
            have hu := E_exp.embed_u (E_exp.embedEdge.symm e')
            have hv := E_exp.embed_v (E_exp.embedEdge.symm e')
            rw [Equiv.apply_symm_apply] at hu hv
            change J.u _ ∈ _ ∧ J.v _ ∉ _ ∨ J.u _ ∉ _ ∧ J.v _ ∈ _
            rw [← hu, ← hv]; exact h
          · rintro ⟨e, he, rfl⟩
            change E_exp.proj (E_exp.Bstar.u (E_exp.embedEdge e).1) ∈ _ ∧
                   E_exp.proj (E_exp.Bstar.v (E_exp.embedEdge e).1) ∉ _ ∨
                   E_exp.proj (E_exp.Bstar.u (E_exp.embedEdge e).1) ∉ _ ∧
                   E_exp.proj (E_exp.Bstar.v (E_exp.embedEdge e).1) ∈ _
            rw [E_exp.embed_u, E_exp.embed_v]; exact he
        rw [← card_image_of_injective _ E_exp.embedEdge.injective, ← hlift_eq,
          E_exp.Bstar.card_edgesCut_quotient E_exp.proj]
        congr 2; ext w; simp [groupVertsStar, Coset.Multigraph.compVerts, J, FJ]
      omega
    have hhs := E_exp.Bstar.handshake_subset Finset.univ (groupVertsStar E_exp g₀)
    rw [Finset.univ_inter, Finset.univ_inter] at hhs
    have hsum3 : ∑ w ∈ groupVertsStar E_exp g₀, E_exp.Bstar.deg Finset.univ w =
        3 * (groupVertsStar E_exp g₀).card := by
      calc ∑ w ∈ groupVertsStar E_exp g₀, E_exp.Bstar.deg Finset.univ w =
            ∑ _w ∈ groupVertsStar E_exp g₀, 3 := Finset.sum_congr rfl fun w _ => E_exp.cubic w
        _ = 3 * (groupVertsStar E_exp g₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_ge2 : 2 ≤ (groupVertsStar E_exp g₀).card := by omega
    exact hcard_ge2.trans (card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _, hVg₀_deg3 w hw⟩)
  -- Helper: cut size in `H` equals `|Bstar.edgesCut S \ D|`!
  have hcut_H_eq : ∀ S : Finset E_exp.Vstar,
      (H.edgesCut S).card = (E_exp.Bstar.edgesCut S \ D).card := fun S => by
    refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro e he; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, e.2⟩
    · intro e he; obtain ⟨hcut, hnotD⟩ := mem_sdiff.mp he
      exact ⟨⟨e, hnotD⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcut).2⟩, rfl⟩
  -- Main 3-EC proof on `H`: suppose `S₀` separates two deg-3 vertices `x₀, y₀` and has `|H.edgesCut S₀| ≤ 2`!
  refine ⟨hconn, h23, ⟨hdeg3_ge2, ?_⟩, hcard3_add⟩
  intro S₀ ⟨x₀, hx₀S, hx₀3⟩ ⟨y₀, hy₀S, hy₀3⟩
  by_contra hlt3
  -- Build the list `L_deg2` of `(u_f, au_f)` and `(v_f, av_f)` pairs across `g ∈ M_treated`!
  let L_deg2 : List (E_exp.Vstar × E_exp.Vstar) :=
    M_treated.attach.toList.flatMap fun g =>
      let pl := plans g.1 (hM_sub g.1 g.2)
      let f := choice g.1 g.2
      let hf : f ∈ (Finset.univ.filter fun i : Fin pl.k => i.val ∈ pl.elig).image pl.ec := hchoice g.1 g.2
      [(E_exp.Bstar.u f, pl.assign_u f hf), (E_exp.Bstar.v f, pl.assign_v f hf)]
  have hL_spec : ∀ p ∈ L_deg2, H.deg Finset.univ p.1 = 2 ∧ H.deg Finset.univ p.2 = 3 ∧
      ∃ e : {e : E_exp.Estar // e ∉ D}, ({H.u e, H.v e} : Finset E_exp.Vstar) = {p.1, p.2} := by
    intro p hp
    simp only [L_deg2, List.mem_flatMap, Finset.mem_toList, mem_attach, true_and, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨⟨g, hg⟩, rfl | rfl⟩
    · have hsp := (plans g (hM_sub g hg)).assign_spec (choice g hg) (hchoice g hg)
      obtain ⟨hauVg, _, hau_u, hau_v, _, _, ⟨eu, heu, heu_ends⟩, _⟩ := hsp
      have huVg : E_exp.Bstar.u (choice g hg) ∈ groupVertsStar E_exp g := (mem_filter.mp (hchoice_in_Vg g hg)).2.1
      have hdu : H.deg Finset.univ (E_exp.Bstar.u (choice g hg)) = 2 := by
        rw [hdeg_H]; have hmk : mkG (E_exp.proj (E_exp.Bstar.u (choice g hg))) = g := (mem_filter.mp huVg).2
        rw [hmk]; simp [hg]
      have hdau : H.deg Finset.univ ((plans g (hM_sub g hg)).assign_u (choice g hg) (hchoice g hg)) = 3 := by
        rw [hdeg_H]; have hmk : mkG (E_exp.proj ((plans g (hM_sub g hg)).assign_u (choice g hg) (hchoice g hg))) = g := (mem_filter.mp hauVg).2
        rw [hmk]; simp [hg, hau_u, hau_v]
      have heu_notD : eu ∉ D := fun heD => by
        have hm : eu ∈ D ∩ E_exp.Bstar.edgesIn (groupVertsStar E_exp g) := mem_inter.mpr ⟨heD, (mem_erase.mp heu).2⟩
        rw [hD_inter_Vg g] at hm; simp only [hg, ↓reduceDIte] at hm
        exact (mem_erase.mp heu).1 (mem_singleton.mp hm)
      exact ⟨hdu, hdau, ⟨eu, heu_notD⟩, heu_ends⟩
    · have hsp := (plans g (hM_sub g hg)).assign_spec (choice g hg) (hchoice g hg)
      obtain ⟨_, havVg, _, _, hav_u, hav_v, _, ⟨ev, hev, hev_ends⟩⟩ := hsp
      have hvVg : E_exp.Bstar.v (choice g hg) ∈ groupVertsStar E_exp g := (mem_filter.mp (hchoice_in_Vg g hg)).2.2
      have hdv : H.deg Finset.univ (E_exp.Bstar.v (choice g hg)) = 2 := by
        rw [hdeg_H]; have hmk : mkG (E_exp.proj (E_exp.Bstar.v (choice g hg))) = g := (mem_filter.mp hvVg).2
        rw [hmk]; simp [hg]
      have hdav : H.deg Finset.univ ((plans g (hM_sub g hg)).assign_v (choice g hg) (hchoice g hg)) = 3 := by
        rw [hdeg_H]; have hmk : mkG (E_exp.proj ((plans g (hM_sub g hg)).assign_v (choice g hg) (hchoice g hg))) = g := (mem_filter.mp havVg).2
        rw [hmk]; simp [hg, hav_u, hav_v]
      have hev_notD : ev ∉ D := fun heD => by
        have hm : ev ∈ D ∩ E_exp.Bstar.edgesIn (groupVertsStar E_exp g) := mem_inter.mpr ⟨heD, (mem_erase.mp hev).2⟩
        rw [hD_inter_Vg g] at hm; simp only [hg, ↓reduceDIte] at hm
        exact (mem_erase.mp hev).1 (mem_singleton.mp hm)
      exact ⟨hdv, hdav, ⟨ev, hev_notD⟩, hev_ends⟩
  have hL_nodup : (L_deg2.map Prod.fst).Nodup := by
    have hmap : L_deg2.map Prod.fst =
        M_treated.attach.toList.flatMap fun g => [E_exp.Bstar.u (choice g.1 g.2), E_exp.Bstar.v (choice g.1 g.2)] := by
      simp [L_deg2, List.map_flatMap]
    rw [hmap, List.nodup_flatMap]
    refine ⟨fun g _ => by simp [E_exp.Bstar.loopless], ?_⟩
    exact (Finset.nodup_toList M_treated.attach).imp fun {g₁ g₂} hne w h1 h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      have h1Vg : w ∈ groupVertsStar E_exp g₁.1 := by
        obtain ⟨hu, hv⟩ := (mem_filter.mp (hchoice_in_Vg g₁.1 g₁.2)).2
        rcases h1 with rfl | rfl <;> assumption
      have h2Vg : w ∈ groupVertsStar E_exp g₂.1 := by
        obtain ⟨hu, hv⟩ := (mem_filter.mp (hchoice_in_Vg g₂.1 g₂.2)).2
        rcases h2 with rfl | rfl <;> assumption
      exact Finset.disjoint_left.mp (hdisj_Vg g₁.1 g₂.1 (fun h => hne (Subtype.ext h))) h1Vg h2Vg
  obtain ⟨S, hcutS_le, houtS, hinS⟩ := normalize_deg2_list H L_deg2 hL_nodup hL_spec S₀
  have hcutS : (E_exp.Bstar.edgesCut S \ D).card ≤ 2 := by rw [← hcut_H_eq S]; omega
  have hx₀_S : x₀ ∈ S := (houtS x₀ (fun hm => by
    rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
    have := (hL_spec p hp).1; omega)).mpr hx₀S
  have hy₀_S : y₀ ∉ S := mt (houtS y₀ (fun hm => by
    rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
    have := (hL_spec p hp).1; omega)).mp hy₀S
  have hSne : S.Nonempty := ⟨x₀, hx₀_S⟩
  have hSnu : S ≠ Finset.univ := fun hall => hy₀_S (hall ▸ mem_univ y₀)
  have hS_norm : ∀ g (hg : g ∈ M_treated),
      (E_exp.Bstar.u (choice g hg) ∈ S ↔ (plans g (hM_sub g hg)).assign_u (choice g hg) (hchoice g hg) ∈ S) ∧
      (E_exp.Bstar.v (choice g hg) ∈ S ↔ (plans g (hM_sub g hg)).assign_v (choice g hg) (hchoice g hg) ∈ S) := by
    intro g hg
    constructor
    · exact hinS (E_exp.Bstar.u (choice g hg), (plans g (hM_sub g hg)).assign_u (choice g hg) (hchoice g hg))
        (by dsimp only [L_deg2]; exact List.mem_flatMap.mpr ⟨⟨g, hg⟩, Finset.mem_toList.mpr (mem_attach _ _), by simp⟩)
    · exact hinS (E_exp.Bstar.v (choice g hg), (plans g (hM_sub g hg)).assign_v (choice g hg) (hchoice g hg))
        (by dsimp only [L_deg2]; exact List.mem_flatMap.mpr ⟨⟨g, hg⟩, Finset.mem_toList.mpr (mem_attach _ _), by simp⟩)
  -- Partition groups into intact-in-`S` (`US`), intact-in-`Sᶜ` (`UT`), and `Split`!
  let US := Finset.univ.filter fun g => groupVertsStar E_exp g ⊆ S
  let UT := Finset.univ.filter fun g => Disjoint (groupVertsStar E_exp g) S
  let Split := Finset.univ.filter fun g =>
    (groupVertsStar E_exp g ∩ S).Nonempty ∧ (groupVertsStar E_exp g \ S).Nonempty
  have hpart_G : ∀ g, g ∈ US ∨ g ∈ UT ∨ g ∈ Split := fun g => by
    by_cases h1 : (groupVertsStar E_exp g ∩ S).Nonempty
    · by_cases h2 : (groupVertsStar E_exp g \ S).Nonempty
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _, h1, h2⟩))
      · left; refine mem_filter.mpr ⟨mem_univ _, fun w hw => ?_⟩
        by_contra hnot; exact h2 ⟨w, mem_sdiff.mpr ⟨hw, hnot⟩⟩
    · right; left; refine mem_filter.mpr ⟨mem_univ _, Finset.disjoint_left.mpr fun w hw hwS => h1 ⟨w, mem_inter.mpr ⟨hw, hwS⟩⟩⟩
  -- Inter-group cut edges `Bcross` and per-group internal cut edges `Icut g`:
  let Bcross : Finset E_exp.Estar :=
    (E_exp.Bstar.edgesCut S).filter fun e => mkG (E_exp.proj (E_exp.Bstar.u e)) ≠ mkG (E_exp.proj (E_exp.Bstar.v e))
  let Icut (g : (J.toSimpleGraph FJ).ConnectedComponent) : Finset E_exp.Estar :=
    (E_exp.Bstar.edgesIn (groupVertsStar E_exp g) \ D) ∩ E_exp.Bstar.edgesCut S
  have hIcut_eq_treated : ∀ g (hg : g ∈ M_treated),
      Icut g = (E_exp.Bstar.edgesIn (groupVertsStar E_exp g)).erase (choice g hg) ∩ E_exp.Bstar.edgesCut S := by
    intro g hg; ext e; simp only [Icut, mem_inter, mem_sdiff, mem_erase]
    constructor
    · rintro ⟨⟨heIn, heNotD⟩, heCut⟩
      exact ⟨⟨fun h => heNotD (h ▸ mem_image.mpr ⟨⟨g, hg⟩, mem_attach _ _, rfl⟩), heIn⟩, heCut⟩
    · rintro ⟨⟨hne, heIn⟩, heCut⟩
      refine ⟨⟨heIn, fun heD => ?_⟩, heCut⟩
      have hm : e ∈ D ∩ E_exp.Bstar.edgesIn (groupVertsStar E_exp g) := mem_inter.mpr ⟨heD, heIn⟩
      rw [hD_inter_Vg g] at hm; simp only [hg, ↓reduceDIte] at hm
      exact hne (mem_singleton.mp hm)
  have hIcut_eq_untreated : ∀ g, g ∉ M_treated →
      Icut g = E_exp.Bstar.edgesIn (groupVertsStar E_exp g) ∩ E_exp.Bstar.edgesCut S := by
    intro g hg; ext e; simp only [Icut, mem_inter, mem_sdiff]
    constructor
    · rintro ⟨⟨heIn, _⟩, heCut⟩; exact ⟨heIn, heCut⟩
    · rintro ⟨heIn, heCut⟩
      refine ⟨⟨heIn, fun heD => ?_⟩, heCut⟩
      have hm : e ∈ D ∩ E_exp.Bstar.edgesIn (groupVertsStar E_exp g) := mem_inter.mpr ⟨heD, heIn⟩
      rw [hD_inter_Vg g] at hm; simp only [hg, ↓reduceDIte] at hm
      exact notMem_empty e hm
  -- Exact decomposition: `(E_exp.Bstar.edgesCut S \ D).card = Bcross.card + ∑ g ∈ Split, (Icut g).card`!
  have hcut_decomp : (E_exp.Bstar.edgesCut S \ D).card = Bcross.card + ∑ g ∈ Split, (Icut g).card := by
    have hun : E_exp.Bstar.edgesCut S \ D = Bcross ∪ Split.biUnion Icut := by
      ext e; simp only [mem_sdiff, mem_union, mem_biUnion, Bcross, Icut, mem_filter, mem_inter]
      constructor
      · rintro ⟨heCut, heNotD⟩
        by_cases hcr : mkG (E_exp.proj (E_exp.Bstar.u e)) ≠ mkG (E_exp.proj (E_exp.Bstar.v e))
        · exact Or.inl ⟨heCut, hcr⟩
        · push Not at hcr; right
          let g := mkG (E_exp.proj (E_exp.Bstar.u e))
          have huIn : E_exp.Bstar.u e ∈ groupVertsStar E_exp g := mem_filter.mpr ⟨mem_univ _, rfl⟩
          have hvIn : E_exp.Bstar.v e ∈ groupVertsStar E_exp g := mem_filter.mpr ⟨mem_univ _, hcr.symm⟩
          have hgSp : g ∈ Split := by
            refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩ <;>
              rcases (mem_filter.mp heCut).2 with ⟨huS, hvS⟩ | ⟨huS, hvS⟩
            · exact ⟨E_exp.Bstar.u e, mem_inter.mpr ⟨huIn, huS⟩⟩
            · exact ⟨E_exp.Bstar.v e, mem_inter.mpr ⟨hvIn, hvS⟩⟩
            · exact ⟨E_exp.Bstar.v e, mem_sdiff.mpr ⟨hvIn, hvS⟩⟩
            · exact ⟨E_exp.Bstar.u e, mem_sdiff.mpr ⟨huIn, huS⟩⟩
          exact ⟨g, hgSp, ⟨mem_filter.mpr ⟨mem_univ _, huIn, hvIn⟩, heNotD⟩, heCut⟩
      · rintro (⟨heCut, hcr⟩ | ⟨g, _, ⟨_, heNotD⟩, heCut⟩)
        · exact ⟨heCut, fun heD => hcr (hD_no_cross e heD)⟩
        · exact ⟨heCut, heNotD⟩
    have hdisj_B : Disjoint Bcross (Split.biUnion Icut) := by
      rw [Finset.disjoint_left]; intro e hB hI
      rcases mem_biUnion.mp hI with ⟨g, _, heI⟩
      obtain ⟨hu, hv⟩ := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp heI).1).1).2
      exact (mem_filter.mp hB).2 ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    have hdisj_I : Set.PairwiseDisjoint (Split : Set _) Icut := fun g₁ _ g₂ _ hne => by
      change Disjoint (Icut g₁) (Icut g₂)
      rw [Finset.disjoint_left]; intro e h1 h2
      have hu1 := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h1).1).1).2.1
      have hu2 := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h2).1).1).2.1
      exact Finset.disjoint_left.mp (hdisj_Vg g₁ g₂ hne) hu1 hu2
    rw [hun, card_union_of_disjoint hdisj_B, card_biUnion hdisj_I]
  -- Lower bound on `(Icut g).card` for every `g ∈ Split`: `≥ 1` if treated, `≥ 2` if untreated!
  have hIcut_ge1 : ∀ g ∈ Split, 1 ≤ (Icut g).card := by
    intro g hg
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := (mem_filter.mp hg).2
    have hxVg : x ∈ groupVertsStar E_exp g := (mem_inter.mp hx).1
    have hxS : x ∈ S := (mem_inter.mp hx).2
    have hyVg : y ∈ groupVertsStar E_exp g := (mem_sdiff.mp hy).1
    have hyS : y ∉ S := (mem_sdiff.mp hy).2
    by_cases hM : g ∈ M_treated
    · rw [hIcut_eq_treated g hM]
      have hr := (plans g (hM_sub g hM)).conn_minus (choice g hM) (hchoice g hM) x hxVg y hyVg
      obtain ⟨e, heEr, heCut⟩ := exists_edge_cut_of_reachable E_exp.Bstar hxS hyS hr
      exact card_pos.mpr ⟨e, mem_inter.mpr ⟨heEr, heCut⟩⟩
    · rw [hIcut_eq_untreated g hM]
      have hss : groupVertsStar E_exp g ∩ S ⊂ groupVertsStar E_exp g := by
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨inter_subset_left, fun heq => hyS (mem_inter.mp (heq ▸ hyVg)).2⟩
      have h2 := (E_exp.group_connected_and_bridgeless g).2.2 (groupVertsStar E_exp g ∩ S) ⟨x, hx⟩ hss
      have hsub : E_exp.Bstar.edgesIn (groupVertsStar E_exp g) ∩ E_exp.Bstar.edgesCut (groupVertsStar E_exp g ∩ S) ⊆
          E_exp.Bstar.edgesIn (groupVertsStar E_exp g) ∩ E_exp.Bstar.edgesCut S := by
        intro e he; obtain ⟨heIn, heCut⟩ := mem_inter.mp he
        obtain ⟨hu, hv⟩ := (mem_filter.mp heIn).2
        refine mem_inter.mpr ⟨heIn, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        rcases (mem_filter.mp heCut).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(mem_inter.mp h1).2, fun hvS => h2 (mem_inter.mpr ⟨hv, hvS⟩)⟩
        · exact Or.inr ⟨fun huS => h1 (mem_inter.mpr ⟨hu, huS⟩), (mem_inter.mp h2).2⟩
      have := h2.trans (card_le_card hsub); omega
  have hIcut_ge2_untreated : ∀ g ∈ Split, g ∉ M_treated → 2 ≤ (Icut g).card := by
    intro g hg hM
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := (mem_filter.mp hg).2
    have hyVg : y ∈ groupVertsStar E_exp g := (mem_sdiff.mp hy).1
    have hyS : y ∉ S := (mem_sdiff.mp hy).2
    rw [hIcut_eq_untreated g hM]
    have hss : groupVertsStar E_exp g ∩ S ⊂ groupVertsStar E_exp g := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨inter_subset_left, fun heq => hyS (mem_inter.mp (heq ▸ hyVg)).2⟩
    have h2 := (E_exp.group_connected_and_bridgeless g).2.2 (groupVertsStar E_exp g ∩ S) ⟨x, hx⟩ hss
    have hsub : E_exp.Bstar.edgesIn (groupVertsStar E_exp g) ∩ E_exp.Bstar.edgesCut (groupVertsStar E_exp g ∩ S) ⊆
        E_exp.Bstar.edgesIn (groupVertsStar E_exp g) ∩ E_exp.Bstar.edgesCut S := by
      intro e he; obtain ⟨heIn, heCut⟩ := mem_inter.mp he
      obtain ⟨hu, hv⟩ := (mem_filter.mp heIn).2
      refine mem_inter.mpr ⟨heIn, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rcases (mem_filter.mp heCut).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(mem_inter.mp h1).2, fun hvS => h2 (mem_inter.mpr ⟨hv, hvS⟩)⟩
      · exact Or.inr ⟨fun huS => h1 (mem_inter.mpr ⟨hu, huS⟩), (mem_inter.mp h2).2⟩
    exact h2.trans (card_le_card hsub)
  -- Immediately `Split.card ≤ 2`!
  have hSplit_le2 : Split.card ≤ 2 := by
    have h1 : Split.card ≤ ∑ g ∈ Split, (Icut g).card := by
      calc Split.card = ∑ _g ∈ Split, 1 := by simp
        _ ≤ ∑ g ∈ Split, (Icut g).card := Finset.sum_le_sum hIcut_ge1
    omega
  -- Helper: bridge `Q.edgesCut A` (for any set of groups `A`) into `E_exp.Bstar` edges!
  let toBstar (eQ : J.Crossing mkG) : E_exp.Estar := (E_exp.embedEdge eQ.1).1
  have htoBstar_inj : Function.Injective toBstar := fun a b h =>
    Subtype.ext (E_exp.embedEdge.injective (Subtype.ext h))
  have htoBstar_u : ∀ eQ : J.Crossing mkG, mkG (E_exp.proj (E_exp.Bstar.u (toBstar eQ))) = Q.u eQ := fun eQ => by
    dsimp only [toBstar, Q, Coset.Multigraph.quotient]; rw [E_exp.embed_u]
  have htoBstar_v : ∀ eQ : J.Crossing mkG, mkG (E_exp.proj (E_exp.Bstar.v (toBstar eQ))) = Q.v eQ := fun eQ => by
    dsimp only [toBstar, Q, Coset.Multigraph.quotient]; rw [E_exp.embed_v]
  -- Helper: edges of `Q.starAt g` biject via `toBstar` with `E_exp.Bstar.edgesCut (groupVertsStar E_exp g)`!
  have hstarQ_bij : ∀ g, (Q.starAt g).image toBstar = E_exp.Bstar.edgesCut (groupVertsStar E_exp g) := by
    intro g; ext e; simp only [mem_image, Coset.Multigraph.starAt, Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨eQ, hinc, rfl⟩
      have hu := htoBstar_u eQ; have hv := htoBstar_v eQ; have hne := Q.loopless eQ
      rcases hinc with h1 | h2
      · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _, hu.trans h1⟩, fun hm => hne (h1.trans (hv.symm.trans (mem_filter.mp hm).2).symm)⟩
      · exact Or.inr ⟨fun hm => hne ((hu.symm.trans (mem_filter.mp hm).2).trans h2.symm), mem_filter.mpr ⟨mem_univ _, hv.trans h2⟩⟩
    · intro hcut
      have hcr : E_exp.proj (E_exp.Bstar.u e) ≠ E_exp.proj (E_exp.Bstar.v e) := by
        intro heq; rcases hcut with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hv (mem_filter.mpr ⟨mem_univ _, heq ▸ (mem_filter.mp hu).2⟩)
        · exact hu (mem_filter.mpr ⟨mem_univ _, heq.symm ▸ (mem_filter.mp hv).2⟩)
      let eJ := E_exp.embedEdge.symm ⟨e, hcr⟩
      have heJ_eq : (E_exp.embedEdge eJ).1 = e := congrArg Subtype.val (E_exp.embedEdge.apply_symm_apply _)
      have hmk_ne : mkG (J.u eJ) ≠ mkG (J.v eJ) := by
        rw [← E_exp.embed_u eJ, ← E_exp.embed_v eJ, heJ_eq]
        rcases hcut with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · intro h; exact hv (mem_filter.mpr ⟨mem_univ _, h.symm.trans (mem_filter.mp hu).2⟩)
        · intro h; exact hu (mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hv).2⟩)
      refine ⟨⟨eJ, hmk_ne⟩, ?_, heJ_eq⟩
      change mkG (J.u eJ) = g ∨ mkG (J.v eJ) = g
      rw [← E_exp.embed_u eJ, ← E_exp.embed_v eJ, heJ_eq]
      rcases hcut with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact Or.inl (mem_filter.mp hu).2
      · exact Or.inr (mem_filter.mp hv).2
  -- Now case-split on `Split.card ∈ {0, 1, 2}`!
  have hSp_cases : Split.card = 0 ∨ Split.card = 1 ∨ Split.card = 2 := by omega
  rcases hSp_cases with hSp0 | hSp1 | hSp2
  · -- **CASE 0 (`Split = ∅`)**: `S` is a union of whole groups `US` (`US ≠ ∅, univ`), contradicting `Q` 5-EC!
    have hSpE : Split = ∅ := card_eq_zero.mp hSp0
    have hUS_ne : US.Nonempty := by
      let g := mkG (E_exp.proj x₀)
      refine ⟨g, ?_⟩
      rcases hpart_G g with h1 | h2 | h3
      · exact h1
      · exact absurd hx₀_S (Finset.disjoint_left.mp (mem_filter.mp h2).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩))
      · rw [hSpE] at h3; exact absurd h3 (notMem_empty _)
    have hUS_nu : US ≠ Finset.univ := by
      intro hall
      let g := mkG (E_exp.proj y₀)
      have hgUS : g ∈ US := hall ▸ mem_univ g
      exact hy₀_S ((mem_filter.mp hgUS).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩))
    have h5 := hQ5 US hUS_ne hUS_nu
    have hle : (Q.edgesCut US).card ≤ Bcross.card := by
      refine (card_image_of_injective (Q.edgesCut US) htoBstar_inj).symm.trans_le (card_le_card ?_)
      intro e he; rcases mem_image.mp he with ⟨eQ, heQ, rfl⟩
      have huQ := htoBstar_u eQ; have hvQ := htoBstar_v eQ
      have hce := (mem_filter.mp heQ).2
      have hmem_iff : ∀ w : E_exp.Vstar, w ∈ S ↔ mkG (E_exp.proj w) ∈ US := fun w => by
        rcases hpart_G (mkG (E_exp.proj w)) with h1 | h2 | h3
        · exact ⟨fun _ => h1, fun _ => (mem_filter.mp h1).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩)⟩
        · have hnotS : w ∉ S := Finset.disjoint_left.mp (mem_filter.mp h2).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩)
          have hnotUS : mkG (E_exp.proj w) ∉ US := fun hUS =>
            hnotS ((mem_filter.mp hUS).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩))
          simp [hnotS, hnotUS]
        · rw [hSpE] at h3; exact absurd h3 (notMem_empty _)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rwa [hmem_iff, hmem_iff, huQ, hvQ]
      · rw [huQ, hvQ]; exact Q.loopless eQ
    omega
  · -- **CASE 1 (`Split = {x}`)**:
    obtain ⟨x, hSp_eq⟩ := Finset.card_eq_one.mp hSp1
    have hxSp : x ∈ Split := hSp_eq ▸ mem_singleton_self x
    by_cases hxM : x ∈ M_treated
    · -- `x` is treated! Check `US = ∅`, `UT = ∅`, or both nonempty!
      let pl := plans x (hM_sub x hxM)
      let f := choice x hxM
      let hf := hchoice x hxM
      let exS := (E_exp.Bstar.edgesCut (groupVertsStar E_exp x)).filter fun e =>
        (E_exp.Bstar.u e ∈ groupVertsStar E_exp x ∧ E_exp.Bstar.u e ∈ S) ∨
        (E_exp.Bstar.v e ∈ groupVertsStar E_exp x ∧ E_exp.Bstar.v e ∈ S)
      let exT := E_exp.Bstar.edgesCut (groupVertsStar E_exp x) \ exS
      have hcut_x_le : Bcross.card + (Icut x).card ≤ 2 := by
        rw [hSp_eq, sum_singleton] at hcut_decomp; omega
      have hIx1 : 1 ≤ (Icut x).card := hIcut_ge1 x hxSp
      have hcp_x := pl.cut_props f hf S (mem_filter.mp hxSp).2.1 (mem_filter.mp hxSp).2.2
        (hS_norm x hxM).1 (hS_norm x hxM).2
      have hIx_eq : (Icut x).card = ((E_exp.Bstar.edgesIn (groupVertsStar E_exp x)).erase f ∩ E_exp.Bstar.edgesCut S).card := by
        rw [hIcut_eq_treated x hxM]
      by_cases hUS_e : US = ∅
      · -- `US = ∅`: every edge of `exS` crosses `S` (since its other endpoint is in `UT ⊆ Sᶜ`!), so `exS ⊆ Bcross`!
        have hexS_sub : exS ⊆ Bcross := by
          intro e he
          obtain ⟨heCutX, heInS⟩ := mem_filter.mp he
          have hcr : mkG (E_exp.proj (E_exp.Bstar.u e)) ≠ mkG (E_exp.proj (E_exp.Bstar.v e)) := by
            rcases (mem_filter.mp heCutX).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · intro h; exact hv (mem_filter.mpr ⟨mem_univ _, h.symm.trans (mem_filter.mp hu).2⟩)
            · intro h; exact hu (mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hv).2⟩)
          have hother_notS : ∀ w : E_exp.Vstar, w ∉ groupVertsStar E_exp x → w ∉ S := by
            intro w hw
            have hne : mkG (E_exp.proj w) ≠ x := fun h => hw (mem_filter.mpr ⟨mem_univ _, h⟩)
            rcases hpart_G (mkG (E_exp.proj w)) with h1 | h2 | h3
            · rw [hUS_e] at h1; exact absurd h1 (notMem_empty _)
            · exact Finset.disjoint_left.mp (mem_filter.mp h2).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩)
            · rw [hSp_eq] at h3; exact absurd (mem_singleton.mp h3) hne
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hcr⟩
          rcases heInS with ⟨huX, huS⟩ | ⟨hvX, hvS⟩
          · have hvNotX : E_exp.Bstar.v e ∉ groupVertsStar E_exp x := by
              rcases (mem_filter.mp heCutX).2 with ⟨_, hv⟩ | ⟨hu, _⟩
              · exact hv
              · exact absurd huX hu
            exact Or.inl ⟨huS, hother_notS _ hvNotX⟩
          · have huNotX : E_exp.Bstar.u e ∉ groupVertsStar E_exp x := by
              rcases (mem_filter.mp heCutX).2 with ⟨_, hv⟩ | ⟨hu, _⟩
              · exact absurd hvX hv
              · exact hu
            exact Or.inr ⟨hother_notS _ huNotX, hvS⟩
        have hle := card_le_card hexS_sub
        have hI12 : (Icut x).card = 1 ∨ (Icut x).card = 2 := by omega
        rcases hI12 with h1 | h2
        · have hge2 : 2 ≤ exS.card := (hcp_x.1 (hIx_eq.symm.trans h1)).1; omega
        · have hge1 : 1 ≤ exS.card := (hcp_x.2.1 (hIx_eq.symm.trans h2)).1; omega
      · by_cases hUT_e : UT = ∅
        · -- `UT = ∅`: symmetrically `exT ⊆ Bcross`!
          have hexT_sub : exT ⊆ Bcross := by
            intro e he
            obtain ⟨heCutX, heNotS⟩ := mem_sdiff.mp he
            have hcr : mkG (E_exp.proj (E_exp.Bstar.u e)) ≠ mkG (E_exp.proj (E_exp.Bstar.v e)) := by
              rcases (mem_filter.mp heCutX).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · intro h; exact hv (mem_filter.mpr ⟨mem_univ _, h.symm.trans (mem_filter.mp hu).2⟩)
              · intro h; exact hu (mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hv).2⟩)
            have hother_inS : ∀ w : E_exp.Vstar, w ∉ groupVertsStar E_exp x → w ∈ S := by
              intro w hw
              have hne : mkG (E_exp.proj w) ≠ x := fun h => hw (mem_filter.mpr ⟨mem_univ _, h⟩)
              rcases hpart_G (mkG (E_exp.proj w)) with h1 | h2 | h3
              · exact (mem_filter.mp h1).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩)
              · rw [hUT_e] at h2; exact absurd h2 (notMem_empty _)
              · rw [hSp_eq] at h3; exact absurd (mem_singleton.mp h3) hne
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hcr⟩
            rcases (mem_filter.mp heCutX).2 with ⟨huX, hvNotX⟩ | ⟨huNotX, hvX⟩
            · have huNotS : E_exp.Bstar.u e ∉ S := fun huS => heNotS (mem_filter.mpr ⟨heCutX, Or.inl ⟨huX, huS⟩⟩)
              exact Or.inr ⟨huNotS, hother_inS _ hvNotX⟩
            · have hvNotS : E_exp.Bstar.v e ∉ S := fun hvS => heNotS (mem_filter.mpr ⟨heCutX, Or.inr ⟨hvX, hvS⟩⟩)
              exact Or.inl ⟨hother_inS _ huNotX, hvNotS⟩
          have hle := card_le_card hexT_sub
          have hI12 : (Icut x).card = 1 ∨ (Icut x).card = 2 := by omega
          rcases hI12 with h1 | h2
          · have hge2 : 2 ≤ exT.card := (hcp_x.1 (hIx_eq.symm.trans h1)).2; omega
          · have hge1 : 1 ≤ exT.card := (hcp_x.2.1 (hIx_eq.symm.trans h2)).2; omega
        · -- Both `US.Nonempty` and `UT.Nonempty`!
          have hUS_ne : US.Nonempty := Finset.ne_empty_iff_nonempty.mp hUS_e
          have hUT_ne : UT.Nonempty := Finset.ne_empty_iff_nonempty.mp hUT_e
          have hx_notUS : x ∉ US := fun h => by
            obtain ⟨w, hw⟩ := (mem_filter.mp hxSp).2.2
            exact (mem_sdiff.mp hw).2 ((mem_filter.mp h).2 (mem_sdiff.mp hw).1)
          have hx_notUT : x ∉ UT := fun h => by
            obtain ⟨w, hw⟩ := (mem_filter.mp hxSp).2.1
            exact Finset.disjoint_left.mp (mem_filter.mp h).2 (mem_inter.mp hw).1 (mem_inter.mp hw).2
          have h5S := hQ5 US hUS_ne (fun hall => hx_notUS (hall ▸ mem_univ x))
          have h5T := hQ5 UT hUT_ne (fun hall => hx_notUT (hall ▸ mem_univ x))
          -- Every edge in `(Q.edgesCut US).image toBstar` is in `Bcross ∪ exS`!
          have hsubS : (Q.edgesCut US).image toBstar ⊆ Bcross ∪ exS := by
            intro e he; rcases mem_image.mp he with ⟨eQ, heQ, rfl⟩
            have huQ := htoBstar_u eQ; have hvQ := htoBstar_v eQ
            have hce := (mem_filter.mp heQ).2
            by_cases hcut : toBstar eQ ∈ E_exp.Bstar.edgesCut S
            · exact mem_union_left _ (mem_filter.mpr ⟨hcut, by rw [huQ, hvQ]; exact Q.loopless eQ⟩)
            · apply mem_union_right
              -- Neither endpoint crosses `S`, so the non-`US` endpoint MUST be in `S`, hence in `x ∩ S`!
              have hmem_of_US : ∀ w : E_exp.Vstar, mkG (E_exp.proj w) ∈ US → w ∈ S := fun w hw =>
                (mem_filter.mp hw).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩)
              have hnot_of_UT : ∀ w : E_exp.Vstar, mkG (E_exp.proj w) ∈ UT → w ∉ S := fun w hw =>
                Finset.disjoint_left.mp (mem_filter.mp hw).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩)
              rcases hce with ⟨huUS, hvNotUS⟩ | ⟨huNotUS, hvUS⟩
              · have huS : E_exp.Bstar.u (toBstar eQ) ∈ S := hmem_of_US _ (huQ.symm ▸ huUS)
                have hvS : E_exp.Bstar.v (toBstar eQ) ∈ S := by
                  by_contra hvNotS; exact hcut (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨huS, hvNotS⟩⟩)
                have hvx : Q.v eQ = x := by
                  rcases hpart_G (Q.v eQ) with h1 | h2 | h3
                  · exact absurd h1 hvNotUS
                  · exact absurd hvS (hnot_of_UT _ (hvQ.symm ▸ h2))
                  · exact mem_singleton.mp (hSp_eq ▸ h3)
                have hvX : E_exp.Bstar.v (toBstar eQ) ∈ groupVertsStar E_exp x := mem_filter.mpr ⟨mem_univ _, hvQ.trans hvx⟩
                have huNotX : E_exp.Bstar.u (toBstar eQ) ∉ groupVertsStar E_exp x := fun hm =>
                  hx_notUS ((huQ.symm.trans (mem_filter.mp hm).2) ▸ huUS)
                exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr ⟨huNotX, hvX⟩⟩, Or.inr ⟨hvX, hvS⟩⟩
              · have hvS : E_exp.Bstar.v (toBstar eQ) ∈ S := hmem_of_US _ (hvQ.symm ▸ hvUS)
                have huS : E_exp.Bstar.u (toBstar eQ) ∈ S := by
                  by_contra huNotS; exact hcut (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨huNotS, hvS⟩⟩)
                have hux : Q.u eQ = x := by
                  rcases hpart_G (Q.u eQ) with h1 | h2 | h3
                  · exact absurd h1 huNotUS
                  · exact absurd huS (hnot_of_UT _ (huQ.symm ▸ h2))
                  · exact mem_singleton.mp (hSp_eq ▸ h3)
                have huX : E_exp.Bstar.u (toBstar eQ) ∈ groupVertsStar E_exp x := mem_filter.mpr ⟨mem_univ _, huQ.trans hux⟩
                have hvNotX : E_exp.Bstar.v (toBstar eQ) ∉ groupVertsStar E_exp x := fun hm =>
                  hx_notUS ((hvQ.symm.trans (mem_filter.mp hm).2) ▸ hvUS)
                exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ⟨huX, hvNotX⟩⟩, Or.inl ⟨huX, huS⟩⟩
          -- Symmetrically `(Q.edgesCut UT).image toBstar ⊆ Bcross ∪ exT`!
          have hsubT : (Q.edgesCut UT).image toBstar ⊆ Bcross ∪ exT := by
            intro e he; rcases mem_image.mp he with ⟨eQ, heQ, rfl⟩
            have huQ := htoBstar_u eQ; have hvQ := htoBstar_v eQ
            have hce := (mem_filter.mp heQ).2
            by_cases hcut : toBstar eQ ∈ E_exp.Bstar.edgesCut S
            · exact mem_union_left _ (mem_filter.mpr ⟨hcut, by rw [huQ, hvQ]; exact Q.loopless eQ⟩)
            · apply mem_union_right
              have hmem_of_US : ∀ w : E_exp.Vstar, mkG (E_exp.proj w) ∈ US → w ∈ S := fun w hw =>
                (mem_filter.mp hw).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩)
              have hnot_of_UT : ∀ w : E_exp.Vstar, mkG (E_exp.proj w) ∈ UT → w ∉ S := fun w hw =>
                Finset.disjoint_left.mp (mem_filter.mp hw).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩)
              rcases hce with ⟨huUT, hvNotUT⟩ | ⟨huNotUT, hvUT⟩
              · have huNotS : E_exp.Bstar.u (toBstar eQ) ∉ S := hnot_of_UT _ (huQ.symm ▸ huUT)
                have hvNotS : E_exp.Bstar.v (toBstar eQ) ∉ S := fun hvS =>
                  hcut (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨huNotS, hvS⟩⟩)
                have hvx : Q.v eQ = x := by
                  rcases hpart_G (Q.v eQ) with h1 | h2 | h3
                  · exact absurd (hmem_of_US _ (hvQ.symm ▸ h1)) hvNotS
                  · exact absurd h2 hvNotUT
                  · exact mem_singleton.mp (hSp_eq ▸ h3)
                have hvX : E_exp.Bstar.v (toBstar eQ) ∈ groupVertsStar E_exp x := mem_filter.mpr ⟨mem_univ _, hvQ.trans hvx⟩
                have huNotX : E_exp.Bstar.u (toBstar eQ) ∉ groupVertsStar E_exp x := fun hm =>
                  hx_notUT ((huQ.symm.trans (mem_filter.mp hm).2) ▸ huUT)
                refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr ⟨huNotX, hvX⟩⟩, fun hm => ?_⟩
                rcases (mem_filter.mp hm).2 with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact huNotX h1
                · exact hvNotS h2
              · have hvNotS : E_exp.Bstar.v (toBstar eQ) ∉ S := hnot_of_UT _ (hvQ.symm ▸ hvUT)
                have huNotS : E_exp.Bstar.u (toBstar eQ) ∉ S := fun huS =>
                  hcut (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨huS, hvNotS⟩⟩)
                have hux : Q.u eQ = x := by
                  rcases hpart_G (Q.u eQ) with h1 | h2 | h3
                  · exact absurd (hmem_of_US _ (huQ.symm ▸ h1)) huNotS
                  · exact absurd h2 huNotUT
                  · exact mem_singleton.mp (hSp_eq ▸ h3)
                have huX : E_exp.Bstar.u (toBstar eQ) ∈ groupVertsStar E_exp x := mem_filter.mpr ⟨mem_univ _, huQ.trans hux⟩
                have hvNotX : E_exp.Bstar.v (toBstar eQ) ∉ groupVertsStar E_exp x := fun hm =>
                  hx_notUT ((hvQ.symm.trans (mem_filter.mp hm).2) ▸ hvUT)
                refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ⟨huX, hvNotX⟩⟩, fun hm => ?_⟩
                rcases (mem_filter.mp hm).2 with ⟨_, h1⟩ | ⟨h2, _⟩
                · exact huNotS h1
                · exact hvNotX h2
          have hleS : (Q.edgesCut US).card ≤ Bcross.card + exS.card := by
            rw [← card_image_of_injective _ htoBstar_inj]
            exact (card_le_card hsubS).trans (card_union_le _ _)
          have hleT : (Q.edgesCut UT).card ≤ Bcross.card + exT.card := by
            rw [← card_image_of_injective _ htoBstar_inj]
            exact (card_le_card hsubT).trans (card_union_le _ _)
          have hsum_ex : exS.card + exT.card = (J.edgesCut (J.compVerts FJ x)).card := by
            have hun : exS ∪ exT = E_exp.Bstar.edgesCut (groupVertsStar E_exp x) :=
              union_sdiff_of_subset (filter_subset _ _)
            rw [← card_union_of_disjoint disjoint_sdiff, hun, ← hstarQ_bij x,
              card_image_of_injective _ htoBstar_inj, Q.card_starAt x, J.deg_quotient_univ mkG x]
            congr 2
          have hdeg_le6 : (J.edgesCut (J.compVerts FJ x)).card ≤ 6 := by
            have h56 : (J.edgesCut (J.compVerts FJ x)).card = 5 ∨ (J.edgesCut (J.compVerts FJ x)).card = 6 := pl.exits_card
            omega
          omega
    · -- `x ∉ M_treated`: NO deleted edge crosses `S`, so `|Bstar.edgesCut S| = |Bstar.edgesCut S \ D| ≤ 2`,
      -- directly contradicting `E_exp.threeEC`!
      have hdisjD : Disjoint (E_exp.Bstar.edgesCut S) D := by
        rw [Finset.disjoint_left]; intro e heCut heD
        rcases mem_image.mp heD with ⟨⟨g, hg⟩, _, rfl⟩
        obtain ⟨hu, hv⟩ := (mem_filter.mp (hchoice_in_Vg g hg)).2
        have hgx : g ≠ x := fun h => hxM (h ▸ hg)
        rcases hpart_G g with hUS | hUT | hSp
        · have huS := (mem_filter.mp hUS).2 hu
          have hvS := (mem_filter.mp hUS).2 hv
          rcases (mem_filter.mp heCut).2 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2 hvS; exact h1 huS]
        · have huNot := Finset.disjoint_left.mp (mem_filter.mp hUT).2 hu
          have hvNot := Finset.disjoint_left.mp (mem_filter.mp hUT).2 hv
          rcases (mem_filter.mp heCut).2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact huNot h1; exact hvNot h2]
        · rw [hSp_eq] at hSp; exact hgx (mem_singleton.mp hSp)
      have h3 := E_exp.threeEC S hSne hSnu
      rw [sdiff_eq_left.mpr hdisjD] at hcutS
      omega
  · -- **CASE 2 (`Split = {x, y}` with `x ≠ y`)**:
    obtain ⟨x, y, hxy, hSp_eq⟩ := Finset.card_eq_two.mp hSp2
    have hxSp : x ∈ Split := hSp_eq ▸ mem_insert_self x _
    have hySp : y ∈ Split := hSp_eq ▸ mem_insert_of_mem (mem_singleton_self y)
    have hsum2 : Bcross.card + ((Icut x).card + (Icut y).card) ≤ 2 := by
      rw [hSp_eq, sum_pair hxy] at hcut_decomp; omega
    have hIx1 : 1 ≤ (Icut x).card := hIcut_ge1 x hxSp
    have hIy1 : 1 ≤ (Icut y).card := hIcut_ge1 y hySp
    have hB0 : Bcross = ∅ := card_eq_zero.mp (by omega)
    have hIx_eq1 : (Icut x).card = 1 := by omega
    have hIy_eq1 : (Icut y).card = 1 := by omega
    have hxM : x ∈ M_treated := by by_contra h; have := hIcut_ge2_untreated x hxSp h; omega
    have hyM : y ∈ M_treated := by by_contra h; have := hIcut_ge2_untreated y hySp h; omega
    let plx := plans x (hM_sub x hxM)
    let ply := plans y (hM_sub y hyM)
    let fx := choice x hxM; let hfx := hchoice x hxM
    let fy := choice y hyM; let hfy := hchoice y hyM
    -- `|P| ≥ 5 ≥ 3` (since `x` is a marked group with `≥ 5` exits in `J`, wait: `deg_Q x ≥ 5` and `x` is pure 5/6 or petal ⇒ `|Vx| ≥ 5`!):
    have hP3 : 3 ≤ Fintype.card P := by
      rcases (hM_sub x hxM).2 with h5p | h6p | ⟨X, z, hpet⟩
      · have hle : (J.compVerts FJ x).card ≤ Fintype.card P := card_le_univ _
        have h5 : (J.compVerts FJ x).card = 5 := h5p.1; omega
      · have hle : (J.compVerts FJ x).card ≤ Fintype.card P := card_le_univ _
        have h6 : (J.compVerts FJ x).card = 6 := h6p.1; omega
      · have hle : ((J.compVerts FJ x).erase X).card ≤ Fintype.card P := card_le_univ _
        have hz56 : z = 5 ∨ z = 6 := hpet.2.2.2.1
        have hcz : ((J.compVerts FJ x).erase X).card = z := hpet.2.2.2.2.1; omega
    -- Helper: because `Bcross = ∅`, NO inter-group edge crosses `S`!
    have hno_cross_S : ∀ e : E_exp.Estar,
        mkG (E_exp.proj (E_exp.Bstar.u e)) ≠ mkG (E_exp.proj (E_exp.Bstar.v e)) →
        (E_exp.Bstar.u e ∈ S ↔ E_exp.Bstar.v e ∈ S) := by
      intro e hcr; by_contra hnot
      have heCut : e ∈ E_exp.Bstar.edgesCut S := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩; tauto
      have hm : e ∈ Bcross := mem_filter.mpr ⟨heCut, hcr⟩
      rw [hB0] at hm; exact notMem_empty e hm
    -- Define `exS_x, exT_x, exS_y, exT_y`:
    let exS_x := (E_exp.Bstar.edgesCut (groupVertsStar E_exp x)).filter fun e =>
      (E_exp.Bstar.u e ∈ groupVertsStar E_exp x ∧ E_exp.Bstar.u e ∈ S) ∨
      (E_exp.Bstar.v e ∈ groupVertsStar E_exp x ∧ E_exp.Bstar.v e ∈ S)
    let exT_x := E_exp.Bstar.edgesCut (groupVertsStar E_exp x) \ exS_x
    let exS_y := (E_exp.Bstar.edgesCut (groupVertsStar E_exp y)).filter fun e =>
      (E_exp.Bstar.u e ∈ groupVertsStar E_exp y ∧ E_exp.Bstar.u e ∈ S) ∨
      (E_exp.Bstar.v e ∈ groupVertsStar E_exp y ∧ E_exp.Bstar.v e ∈ S)
    let exT_y := E_exp.Bstar.edgesCut (groupVertsStar E_exp y) \ exS_y
    -- Apply `plx.cut_props` and `ply.cut_props` on both `S` and `Sᶜ` (`univ \ S`)!
    have hcpx := plx.cut_props fx hfx S (mem_filter.mp hxSp).2.1 (mem_filter.mp hxSp).2.2
      (hS_norm x hxM).1 (hS_norm x hxM).2
    have hcpy := ply.cut_props fy hfy S (mem_filter.mp hySp).2.1 (mem_filter.mp hySp).2.2
      (hS_norm y hyM).1 (hS_norm y hyM).2
    have hIx_er : ((E_exp.Bstar.edgesIn (groupVertsStar E_exp x)).erase fx ∩ E_exp.Bstar.edgesCut S).card = 1 := by
      rw [← hIcut_eq_treated x hxM]; exact hIx_eq1
    have hIy_er : ((E_exp.Bstar.edgesIn (groupVertsStar E_exp y)).erase fy ∩ E_exp.Bstar.edgesCut S).card = 1 := by
      rw [← hIcut_eq_treated y hyM]; exact hIy_eq1
    -- Complement cut props for `x` and `y` via `markedPlan_cut_props_compl`:
    have hcpx_c := markedPlan_cut_props_compl B o BF π E_exp plx fx hfx S
      (mem_filter.mp hxSp).2.1 (mem_filter.mp hxSp).2.2 (hS_norm x hxM).1 (hS_norm x hxM).2 hIx_er
    have hcpy_c := markedPlan_cut_props_compl B o BF π E_exp ply fy hfy S
      (mem_filter.mp hySp).2.1 (mem_filter.mp hySp).2.2 (hS_norm y hyM).1 (hS_norm y hyM).2 hIy_er
    -- Helper: given a side `exSide ⊆ E_exp.Bstar.edgesCut (groupVertsStar E_exp x)` of size `m ∈ {2, 3}`
    -- that equals `exSide_y ⊆ E_exp.Bstar.edgesCut (groupVertsStar E_exp y)`, deduce `False` via `no_matching_23_of_marked`!
    have hno_match_23 := fun exX exY hXY hXsub hYsub =>
      no_matching_23_of_marked B hmin o BF π hcp hP3 E_exp hxy (hM_sub x hxM).1 (hM_sub y hyM).1 exX exY hXY hXsub hYsub
    -- Helper: `exS_x` + `exT_x` partition `edgesCut Vx*` (`dx ∈ {5, 6}`), same for `y` (`dy ∈ {5, 6}`)!
    have hdegQ_eq : ∀ g, (Q.starAt g).card = (J.edgesCut (J.compVerts FJ g)).card := fun g => by
      rw [Q.card_starAt g, J.deg_quotient_univ mkG g]; rfl
    have hsum_ex_x : exS_x.card + exT_x.card = (J.edgesCut (J.compVerts FJ x)).card := by
      have hun : exS_x ∪ exT_x = E_exp.Bstar.edgesCut (groupVertsStar E_exp x) := union_sdiff_of_subset (filter_subset _ _)
      rw [← card_union_of_disjoint disjoint_sdiff, hun, ← hstarQ_bij x, card_image_of_injective _ htoBstar_inj, hdegQ_eq x]
    have hsum_ex_y : exS_y.card + exT_y.card = (J.edgesCut (J.compVerts FJ y)).card := by
      have hun : exS_y ∪ exT_y = E_exp.Bstar.edgesCut (groupVertsStar E_exp y) := union_sdiff_of_subset (filter_subset _ _)
      rw [← card_union_of_disjoint disjoint_sdiff, hun, ← hstarQ_bij y, card_image_of_injective _ htoBstar_inj, hdegQ_eq y]
    have hge2_x : 2 ≤ exS_x.card ∧ 2 ≤ exT_x.card := hcpx.1 hIx_er
    have hge2_y : 2 ≤ exS_y.card ∧ 2 ≤ exT_y.card := hcpy.1 hIy_er
    -- Helper: if `US = ∅`, then `exS_x = exS_y`!
    have hUS_empty_eq : US = ∅ → exS_x = exS_y := by
      intro hUSe
      have hsub : ∀ (a b : (J.toSimpleGraph FJ).ConnectedComponent),
          a ≠ b → ({a, b} : Finset _) = Split →
          ((E_exp.Bstar.edgesCut (groupVertsStar E_exp a)).filter fun e =>
            (E_exp.Bstar.u e ∈ groupVertsStar E_exp a ∧ E_exp.Bstar.u e ∈ S) ∨
            (E_exp.Bstar.v e ∈ groupVertsStar E_exp a ∧ E_exp.Bstar.v e ∈ S)) ⊆
          ((E_exp.Bstar.edgesCut (groupVertsStar E_exp b)).filter fun e =>
            (E_exp.Bstar.u e ∈ groupVertsStar E_exp b ∧ E_exp.Bstar.u e ∈ S) ∨
            (E_exp.Bstar.v e ∈ groupVertsStar E_exp b ∧ E_exp.Bstar.v e ∈ S)) := by
        intro a b hab hpair e he
        obtain ⟨heCut, heS⟩ := mem_filter.mp he
        have hcr : mkG (E_exp.proj (E_exp.Bstar.u e)) ≠ mkG (E_exp.proj (E_exp.Bstar.v e)) := by
          rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · intro h; exact hv (mem_filter.mpr ⟨mem_univ _, h.symm.trans (mem_filter.mp hu).2⟩)
          · intro h; exact hu (mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hv).2⟩)
        have hsameS := hno_cross_S e hcr
        have hmem_b : ∀ w : E_exp.Vstar, w ∉ groupVertsStar E_exp a → w ∈ S → w ∈ groupVertsStar E_exp b := by
          intro w hwNotA hwS
          have hne : mkG (E_exp.proj w) ≠ a := fun h => hwNotA (mem_filter.mpr ⟨mem_univ _, h⟩)
          rcases hpart_G (mkG (E_exp.proj w)) with h1 | h2 | h3
          · rw [hUSe] at h1; exact absurd h1 (notMem_empty _)
          · exact absurd hwS (Finset.disjoint_left.mp (mem_filter.mp h2).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩))
          · rw [← hpair] at h3
            exact mem_filter.mpr ⟨mem_univ _, (mem_insert.mp h3).resolve_left hne |> mem_singleton.mp⟩
        rcases heS with ⟨huA, huS⟩ | ⟨hvA, hvS⟩
        · have hvNotA : E_exp.Bstar.v e ∉ groupVertsStar E_exp a :=
            (mem_filter.mp heCut).2.elim And.right (fun h => absurd huA h.1)
          have hvS : E_exp.Bstar.v e ∈ S := hsameS.mp huS
          have hvB : E_exp.Bstar.v e ∈ groupVertsStar E_exp b := hmem_b _ hvNotA hvS
          have huNotB : E_exp.Bstar.u e ∉ groupVertsStar E_exp b := fun huB =>
            hab ((mem_filter.mp huA).2.symm.trans (mem_filter.mp huB).2)
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr ⟨huNotB, hvB⟩⟩, Or.inr ⟨hvB, hvS⟩⟩
        · have huNotA : E_exp.Bstar.u e ∉ groupVertsStar E_exp a :=
            (mem_filter.mp heCut).2.elim (fun h => absurd hvA h.2) And.left
          have huS : E_exp.Bstar.u e ∈ S := hsameS.mpr hvS
          have huB : E_exp.Bstar.u e ∈ groupVertsStar E_exp b := hmem_b _ huNotA huS
          have hvNotB : E_exp.Bstar.v e ∉ groupVertsStar E_exp b := fun hvB =>
            hab ((mem_filter.mp hvA).2.symm.trans (mem_filter.mp hvB).2)
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ⟨huB, hvNotB⟩⟩, Or.inl ⟨huB, huS⟩⟩
      exact Finset.Subset.antisymm (hsub x y hxy hSp_eq.symm)
        (hsub y x hxy.symm ((Finset.pair_comm _ _).trans hSp_eq.symm))
    -- Symmetrically, if `UT = ∅`, then `exT_x = exT_y`!
    have hUT_empty_eq : UT = ∅ → exT_x = exT_y := by
      intro hUTe
      have hsub : ∀ (a b : (J.toSimpleGraph FJ).ConnectedComponent),
          a ≠ b → ({a, b} : Finset _) = Split →
          (E_exp.Bstar.edgesCut (groupVertsStar E_exp a) \
            ((E_exp.Bstar.edgesCut (groupVertsStar E_exp a)).filter fun e =>
              (E_exp.Bstar.u e ∈ groupVertsStar E_exp a ∧ E_exp.Bstar.u e ∈ S) ∨
              (E_exp.Bstar.v e ∈ groupVertsStar E_exp a ∧ E_exp.Bstar.v e ∈ S))) ⊆
          (E_exp.Bstar.edgesCut (groupVertsStar E_exp b) \
            ((E_exp.Bstar.edgesCut (groupVertsStar E_exp b)).filter fun e =>
              (E_exp.Bstar.u e ∈ groupVertsStar E_exp b ∧ E_exp.Bstar.u e ∈ S) ∨
              (E_exp.Bstar.v e ∈ groupVertsStar E_exp b ∧ E_exp.Bstar.v e ∈ S))) := by
        intro a b hab hpair e he
        obtain ⟨heCut, heNotS⟩ := mem_sdiff.mp he
        have hcr : mkG (E_exp.proj (E_exp.Bstar.u e)) ≠ mkG (E_exp.proj (E_exp.Bstar.v e)) := by
          rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · intro h; exact hv (mem_filter.mpr ⟨mem_univ _, h.symm.trans (mem_filter.mp hu).2⟩)
          · intro h; exact hu (mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hv).2⟩)
        have hsameS := hno_cross_S e hcr
        have hmem_b : ∀ w : E_exp.Vstar, w ∉ groupVertsStar E_exp a → w ∉ S → w ∈ groupVertsStar E_exp b := by
          intro w hwNotA hwNotS
          have hne : mkG (E_exp.proj w) ≠ a := fun h => hwNotA (mem_filter.mpr ⟨mem_univ _, h⟩)
          rcases hpart_G (mkG (E_exp.proj w)) with h1 | h2 | h3
          · exact absurd ((mem_filter.mp h1).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩)) hwNotS
          · rw [hUTe] at h2; exact absurd h2 (notMem_empty _)
          · rw [← hpair] at h3
            exact mem_filter.mpr ⟨mem_univ _, (mem_insert.mp h3).resolve_left hne |> mem_singleton.mp⟩
        rcases (mem_filter.mp heCut).2 with ⟨huA, hvNotA⟩ | ⟨huNotA, hvA⟩
        · have huNotS : E_exp.Bstar.u e ∉ S := fun huS => heNotS (mem_filter.mpr ⟨heCut, Or.inl ⟨huA, huS⟩⟩)
          have hvNotS : E_exp.Bstar.v e ∉ S := mt hsameS.mpr huNotS
          have hvB : E_exp.Bstar.v e ∈ groupVertsStar E_exp b := hmem_b _ hvNotA hvNotS
          have huNotB : E_exp.Bstar.u e ∉ groupVertsStar E_exp b := fun huB =>
            hab ((mem_filter.mp huA).2.symm.trans (mem_filter.mp huB).2)
          refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr ⟨huNotB, hvB⟩⟩, fun hm => ?_⟩
          rcases (mem_filter.mp hm).2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact huNotB h1; exact hvNotS h2]
        · have hvNotS : E_exp.Bstar.v e ∉ S := fun hvS => heNotS (mem_filter.mpr ⟨heCut, Or.inr ⟨hvA, hvS⟩⟩)
          have huNotS : E_exp.Bstar.u e ∉ S := mt hsameS.mp hvNotS
          have huB : E_exp.Bstar.u e ∈ groupVertsStar E_exp b := hmem_b _ huNotA huNotS
          have hvNotB : E_exp.Bstar.v e ∉ groupVertsStar E_exp b := fun hvB =>
            hab ((mem_filter.mp hvA).2.symm.trans (mem_filter.mp hvB).2)
          refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ⟨huB, hvNotB⟩⟩, fun hm => ?_⟩
          rcases (mem_filter.mp hm).2 with ⟨_, h1⟩ | ⟨h2, _⟩ <;> [exact huNotS h1; exact hvNotB h2]
      exact Finset.Subset.antisymm (hsub x y hxy hSp_eq.symm)
        (hsub y x hxy.symm ((Finset.pair_comm _ _).trans hSp_eq.symm))
    -- Now split on whether `US` or `UT` is empty!
    by_cases hUSe : US = ∅
    · have hexS_eq := hUS_empty_eq hUSe
      by_cases hUTe : UT = ∅
      · -- Both `US = ∅` and `UT = ∅`: `exS_x = exS_y` and `exT_x = exT_y`, one of them has size `∈ {2, 3}`!
        have hexT_eq := hUT_empty_eq hUTe
        have hdx56 : (J.edgesCut (J.compVerts FJ x)).card = 5 ∨ (J.edgesCut (J.compVerts FJ x)).card = 6 := plx.exits_card
        have hor : exS_x.card = 2 ∨ exS_x.card = 3 ∨ exT_x.card = 2 := by omega
        rcases hor with h2 | h3 | hT2
        · exact (hno_match_23 exS_x exS_y hexS_eq (filter_subset _ _) (filter_subset _ _)).1 h2
            (hcpx.2.2.1 hIx_er h2) (hcpy.2.2.1 hIy_er (by change exS_y.card = 2; rw [← hexS_eq]; exact h2))
        · exact (hno_match_23 exS_x exS_y hexS_eq (filter_subset _ _) (filter_subset _ _)).2 h3
            (hcpx.2.2.2 hIx_er h3).1 (hcpy.2.2.2 hIy_er (by change exS_y.card = 3; rw [← hexS_eq]; exact h3)).1
        · exact (hno_match_23 exT_x exT_y hexT_eq sdiff_subset sdiff_subset).1 hT2
            (hcpx_c.1 hT2) (hcpy_c.1 (by change exT_y.card = 2; rw [← hexT_eq]; exact hT2))
      · -- `US = ∅`, `UT.Nonempty`: `5 ≤ |Q.edgesCut UT| ≤ exT_x.card + exT_y.card ≤ 12 - 2 * exS_x.card` ⇒ `exS_x.card ∈ {2, 3}`!
        have hUT_ne : UT.Nonempty := Finset.ne_empty_iff_nonempty.mp hUTe
        have hxNotUT : x ∉ UT := fun h => by
          obtain ⟨w, hw⟩ := (mem_filter.mp hxSp).2.1
          exact Finset.disjoint_left.mp (mem_filter.mp h).2 (mem_inter.mp hw).1 (mem_inter.mp hw).2
        have h5T := hQ5 UT hUT_ne (fun hall => hxNotUT (hall ▸ mem_univ x))
        have hsubT : (Q.edgesCut UT).image toBstar ⊆ exT_x ∪ exT_y := by
          intro e he; rcases mem_image.mp he with ⟨eQ, heQ, rfl⟩
          have huQ := htoBstar_u eQ; have hvQ := htoBstar_v eQ
          have hsameS := hno_cross_S (toBstar eQ) (by rw [huQ, hvQ]; exact Q.loopless eQ)
          have hnot_UT : ∀ w : E_exp.Vstar, mkG (E_exp.proj w) ∈ UT → w ∉ S := fun w hw =>
            Finset.disjoint_left.mp (mem_filter.mp hw).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩)
          have hplace : ∀ g, g ∉ UT → g = x ∨ g = y := fun g hg => by
            rcases hpart_G g with h1 | h2 | h3
            · rw [hUSe] at h1; exact absurd h1 (notMem_empty _)
            · exact absurd h2 hg
            · rw [hSp_eq] at h3; exact (mem_insert.mp h3).imp id mem_singleton.mp
          rcases (mem_filter.mp heQ).2 with ⟨huUT, hvNotUT⟩ | ⟨huNotUT, hvUT⟩
          · have huNotS : E_exp.Bstar.u (toBstar eQ) ∉ S := hnot_UT _ (huQ.symm ▸ huUT)
            have hvNotS : E_exp.Bstar.v (toBstar eQ) ∉ S := mt hsameS.mpr huNotS
            rcases hplace (Q.v eQ) hvNotUT with hvx | hvy
            · apply mem_union_left
              have hvX : E_exp.Bstar.v (toBstar eQ) ∈ groupVertsStar E_exp x := mem_filter.mpr ⟨mem_univ _, hvQ.trans hvx⟩
              have huNotX : E_exp.Bstar.u (toBstar eQ) ∉ groupVertsStar E_exp x := fun hm =>
                hxNotUT ((huQ.symm.trans (mem_filter.mp hm).2) ▸ huUT)
              refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr ⟨huNotX, hvX⟩⟩, fun hm => ?_⟩
              rcases (mem_filter.mp hm).2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact huNotX h1; exact hvNotS h2]
            · apply mem_union_right
              have hvY : E_exp.Bstar.v (toBstar eQ) ∈ groupVertsStar E_exp y := mem_filter.mpr ⟨mem_univ _, hvQ.trans hvy⟩
              have huNotY : E_exp.Bstar.u (toBstar eQ) ∉ groupVertsStar E_exp y := fun hm => by
                have hyNotUT : y ∉ UT := fun h => by
                  obtain ⟨w, hw⟩ := (mem_filter.mp hySp).2.1
                  exact Finset.disjoint_left.mp (mem_filter.mp h).2 (mem_inter.mp hw).1 (mem_inter.mp hw).2
                exact hyNotUT ((huQ.symm.trans (mem_filter.mp hm).2) ▸ huUT)
              refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr ⟨huNotY, hvY⟩⟩, fun hm => ?_⟩
              rcases (mem_filter.mp hm).2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact huNotY h1; exact hvNotS h2]
          · have hvNotS : E_exp.Bstar.v (toBstar eQ) ∉ S := hnot_UT _ (hvQ.symm ▸ hvUT)
            have huNotS : E_exp.Bstar.u (toBstar eQ) ∉ S := mt hsameS.mp hvNotS
            rcases hplace (Q.u eQ) huNotUT with hux | huy
            · apply mem_union_left
              have huX : E_exp.Bstar.u (toBstar eQ) ∈ groupVertsStar E_exp x := mem_filter.mpr ⟨mem_univ _, huQ.trans hux⟩
              have hvNotX : E_exp.Bstar.v (toBstar eQ) ∉ groupVertsStar E_exp x := fun hm =>
                hxNotUT ((hvQ.symm.trans (mem_filter.mp hm).2) ▸ hvUT)
              refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ⟨huX, hvNotX⟩⟩, fun hm => ?_⟩
              rcases (mem_filter.mp hm).2 with ⟨_, h1⟩ | ⟨h2, _⟩ <;> [exact huNotS h1; exact hvNotX h2]
            · apply mem_union_right
              have huY : E_exp.Bstar.u (toBstar eQ) ∈ groupVertsStar E_exp y := mem_filter.mpr ⟨mem_univ _, huQ.trans huy⟩
              have hvNotY : E_exp.Bstar.v (toBstar eQ) ∉ groupVertsStar E_exp y := fun hm => by
                have hyNotUT : y ∉ UT := fun h => by
                  obtain ⟨w, hw⟩ := (mem_filter.mp hySp).2.1
                  exact Finset.disjoint_left.mp (mem_filter.mp h).2 (mem_inter.mp hw).1 (mem_inter.mp hw).2
                exact hyNotUT ((hvQ.symm.trans (mem_filter.mp hm).2) ▸ hvUT)
              refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ⟨huY, hvNotY⟩⟩, fun hm => ?_⟩
              rcases (mem_filter.mp hm).2 with ⟨_, h1⟩ | ⟨h2, _⟩ <;> [exact huNotS h1; exact hvNotY h2]
        have hleT : (Q.edgesCut UT).card ≤ exT_x.card + exT_y.card := by
          rw [← card_image_of_injective _ htoBstar_inj]
          exact (card_le_card hsubT).trans (card_union_le _ _)
        have hdx56 : (J.edgesCut (J.compVerts FJ x)).card = 5 ∨ (J.edgesCut (J.compVerts FJ x)).card = 6 := plx.exits_card
        have hdy56 : (J.edgesCut (J.compVerts FJ y)).card = 5 ∨ (J.edgesCut (J.compVerts FJ y)).card = 6 := ply.exits_card
        have hcard_eq : exS_x.card = exS_y.card := congrArg Finset.card hexS_eq
        have h23 : exS_x.card = 2 ∨ exS_x.card = 3 := by omega
        rcases h23 with h2 | h3
        · exact (hno_match_23 exS_x exS_y hexS_eq (filter_subset _ _) (filter_subset _ _)).1 h2
            (hcpx.2.2.1 hIx_er h2) (hcpy.2.2.1 hIy_er (by change exS_y.card = 2; rw [← hexS_eq]; exact h2))
        · exact (hno_match_23 exS_x exS_y hexS_eq (filter_subset _ _) (filter_subset _ _)).2 h3
            (hcpx.2.2.2 hIx_er h3).1 (hcpy.2.2.2 hIy_er (by change exS_y.card = 3; rw [← hexS_eq]; exact h3)).1
    · by_cases hUTe : UT = ∅
      · -- `US.Nonempty`, `UT = ∅`: symmetric to above (`exT_x = exT_y` has size `∈ {2, 3}`)!
        have hexT_eq := hUT_empty_eq hUTe
        have hUS_ne : US.Nonempty := Finset.ne_empty_iff_nonempty.mp hUSe
        have hxNotUS : x ∉ US := fun h => by
          obtain ⟨w, hw⟩ := (mem_filter.mp hxSp).2.2
          exact (mem_sdiff.mp hw).2 ((mem_filter.mp h).2 (mem_sdiff.mp hw).1)
        have h5S := hQ5 US hUS_ne (fun hall => hxNotUS (hall ▸ mem_univ x))
        have hsubS : (Q.edgesCut US).image toBstar ⊆ exS_x ∪ exS_y := by
          intro e he; rcases mem_image.mp he with ⟨eQ, heQ, rfl⟩
          have huQ := htoBstar_u eQ; have hvQ := htoBstar_v eQ
          have hsameS := hno_cross_S (toBstar eQ) (by rw [huQ, hvQ]; exact Q.loopless eQ)
          have hmem_US : ∀ w : E_exp.Vstar, mkG (E_exp.proj w) ∈ US → w ∈ S := fun w hw =>
            (mem_filter.mp hw).2 (mem_filter.mpr ⟨mem_univ _, rfl⟩)
          have hplace : ∀ g, g ∉ US → g = x ∨ g = y := fun g hg => by
            rcases hpart_G g with h1 | h2 | h3
            · exact absurd h1 hg
            · rw [hUTe] at h2; exact absurd h2 (notMem_empty _)
            · rw [hSp_eq] at h3; exact (mem_insert.mp h3).imp id mem_singleton.mp
          rcases (mem_filter.mp heQ).2 with ⟨huUS, hvNotUS⟩ | ⟨huNotUS, hvUS⟩
          · have huS : E_exp.Bstar.u (toBstar eQ) ∈ S := hmem_US _ (huQ.symm ▸ huUS)
            have hvS : E_exp.Bstar.v (toBstar eQ) ∈ S := hsameS.mp huS
            rcases hplace (Q.v eQ) hvNotUS with hvx | hvy
            · apply mem_union_left
              have hvX : E_exp.Bstar.v (toBstar eQ) ∈ groupVertsStar E_exp x := mem_filter.mpr ⟨mem_univ _, hvQ.trans hvx⟩
              have huNotX : E_exp.Bstar.u (toBstar eQ) ∉ groupVertsStar E_exp x := fun hm =>
                hxNotUS ((huQ.symm.trans (mem_filter.mp hm).2) ▸ huUS)
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr ⟨huNotX, hvX⟩⟩, Or.inr ⟨hvX, hvS⟩⟩
            · apply mem_union_right
              have hvY : E_exp.Bstar.v (toBstar eQ) ∈ groupVertsStar E_exp y := mem_filter.mpr ⟨mem_univ _, hvQ.trans hvy⟩
              have huNotY : E_exp.Bstar.u (toBstar eQ) ∉ groupVertsStar E_exp y := fun hm => by
                have hyNotUS : y ∉ US := fun h => by
                  obtain ⟨w, hw⟩ := (mem_filter.mp hySp).2.2
                  exact (mem_sdiff.mp hw).2 ((mem_filter.mp h).2 (mem_sdiff.mp hw).1)
                exact hyNotUS ((huQ.symm.trans (mem_filter.mp hm).2) ▸ huUS)
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr ⟨huNotY, hvY⟩⟩, Or.inr ⟨hvY, hvS⟩⟩
          · have hvS : E_exp.Bstar.v (toBstar eQ) ∈ S := hmem_US _ (hvQ.symm ▸ hvUS)
            have huS : E_exp.Bstar.u (toBstar eQ) ∈ S := hsameS.mpr hvS
            rcases hplace (Q.u eQ) huNotUS with hux | huy
            · apply mem_union_left
              have huX : E_exp.Bstar.u (toBstar eQ) ∈ groupVertsStar E_exp x := mem_filter.mpr ⟨mem_univ _, huQ.trans hux⟩
              have hvNotX : E_exp.Bstar.v (toBstar eQ) ∉ groupVertsStar E_exp x := fun hm =>
                hxNotUS ((hvQ.symm.trans (mem_filter.mp hm).2) ▸ hvUS)
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ⟨huX, hvNotX⟩⟩, Or.inl ⟨huX, huS⟩⟩
            · apply mem_union_right
              have huY : E_exp.Bstar.u (toBstar eQ) ∈ groupVertsStar E_exp y := mem_filter.mpr ⟨mem_univ _, huQ.trans huy⟩
              have hvNotY : E_exp.Bstar.v (toBstar eQ) ∉ groupVertsStar E_exp y := fun hm => by
                have hyNotUS : y ∉ US := fun h => by
                  obtain ⟨w, hw⟩ := (mem_filter.mp hySp).2.2
                  exact (mem_sdiff.mp hw).2 ((mem_filter.mp h).2 (mem_sdiff.mp hw).1)
                exact hyNotUS ((hvQ.symm.trans (mem_filter.mp hm).2) ▸ hvUS)
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ⟨huY, hvNotY⟩⟩, Or.inl ⟨huY, huS⟩⟩
        have hleS : (Q.edgesCut US).card ≤ exS_x.card + exS_y.card := by
          rw [← card_image_of_injective _ htoBstar_inj]
          exact (card_le_card hsubS).trans (card_union_le _ _)
        have hdx56 : (J.edgesCut (J.compVerts FJ x)).card = 5 ∨ (J.edgesCut (J.compVerts FJ x)).card = 6 := plx.exits_card
        have hdy56 : (J.edgesCut (J.compVerts FJ y)).card = 5 ∨ (J.edgesCut (J.compVerts FJ y)).card = 6 := ply.exits_card
        have hcard_eq : exT_x.card = exT_y.card := congrArg Finset.card hexT_eq
        have h23 : exT_x.card = 2 ∨ exT_x.card = 3 := by omega
        rcases h23 with h2 | h3
        · exact (hno_match_23 exT_x exT_y hexT_eq sdiff_subset sdiff_subset).1 h2
            (hcpx_c.1 h2) (hcpy_c.1 (by change exT_y.card = 2; rw [← hexT_eq]; exact h2))
        · exact (hno_match_23 exT_x exT_y hexT_eq sdiff_subset sdiff_subset).2 h3
            (hcpx_c.2 h3).1 (hcpy_c.2 (by change exT_y.card = 3; rw [← hexT_eq]; exact h3)).1
      · -- **SUBCASE B (`US.Nonempty ∧ UT.Nonempty`)**: delegate to standalone `two_split_both_sides_impossible`!
        exact two_split_both_sides_impossible B o BF π E_exp hQ5 S hxy plx ply
          (choice x hxM) (hchoice x hxM) (choice y hyM) (hchoice y hyM)
          hno_cross_S hSp_eq (Finset.ne_empty_iff_nonempty.mp hUSe) (Finset.ne_empty_iff_nonempty.mp hUTe)
          (hS_norm x hxM).1 (hS_norm x hxM).2 (hS_norm y hyM).1 (hS_norm y hyM).2 hIx_er hIy_er

end MarkedGroupDeletions

/-! ## Section 5: Telescoping & Lemma 9.1 (`simultaneous_deletions_bound`) -/

section SimultaneousReductions

variable {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
  [DecidableEq V] [DecidableEq E] [DecidableEq P]

/-- Edge-deletion composition: `deleteEdges (deleteEdges G D) {⟨f, hf⟩}` has identical `C_rat`
to `deleteEdges G (insert f D)`. -/
private lemma C_rat_deleteEdges_insert {V₀ E₀ : Type*} [Fintype V₀] [Fintype E₀]
    [DecidableEq V₀] [DecidableEq E₀]
    (G : Coset.Multigraph V₀ E₀) (D : Finset E₀) (f : E₀) (hf : f ∉ D) :
    C_rat (Reduction.deleteEdges (Reduction.deleteEdges G D) {⟨f, hf⟩}) =
      C_rat (Reduction.deleteEdges G (insert f D)) := by
  let eEq : {e : {e : E₀ // e ∉ D} // e ∉ ({⟨f, hf⟩} : Finset _)} ≃
      {e : E₀ // e ∉ insert f D} :=
    { toFun := fun x => ⟨x.1.1, fun hm => by
        rcases mem_insert.mp hm with h1 | hD
        · exact x.2 (mem_singleton.mpr (Subtype.ext h1))
        · exact x.1.2 hD⟩
      invFun := fun y => ⟨⟨y.1, fun hD => y.2 (mem_insert_of_mem hD)⟩, fun hm =>
        y.2 (by rw [congrArg Subtype.val (mem_singleton.mp hm)]; exact mem_insert_self _ _)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  exact C_rat_eq_of_edgeEquiv _ _ eEq (fun _ => rfl) (fun _ => rfl)

/-- Helper: given a `MarkedGroupPlan` for EVERY marked group (`q ≥ 2`), telescope
`exists_eligible_deletion_loss` across all marked groups and invoke `deleted_subgraph_deg3_threeEC`
+ `C_rat_le_of_deg3_threeEC` + `C_J_le_C_Bstar` + `card_Vstar_eq` to prove Lemma 9.1! -/
theorem simultaneous_deletions_bound_of_plans
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π) (hP : 2 ≤ Fintype.card P)
    (hq : 2 ≤ Fintype.card ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (plans : ∀ g, IsMarkedGroup B o BF π g → MarkedGroupPlan B o BF π E_exp g) :
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    let h := (Finset.univ.filter fun v : P => J.deg FJ v = 0).card
    let n5 := (Finset.univ.filter fun g =>
      (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ IsPureGroup J FJ g 5).card
    let n6 := (Finset.univ.filter fun g =>
      (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ IsPureGroup J FJ g 6).card
    let nP := (Finset.univ.filter fun g =>
      (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ ∃ X z, IsPetalGroup J FJ g X z).card
    C_rat J ≤ 3 / 4 +
      ((2 * (Fintype.card (B.Crossing π) : ℚ) - 2 * (Fintype.card P : ℚ) + 2 * (h : ℚ) - 2) / 16) -
      (n5 : ℚ) / 16 - (n6 : ℚ) / 32 - (nP : ℚ) / 16 := by
  intro J FJ h n5 n6 nP
  let mkG := (J.toSimpleGraph FJ).connectedComponentMk
  let Q := J.quotient mkG
  have hQ5 : IsKEdgeConnected Q 5 := group_quotient_fiveEC B o BF π hcp
  have hJ3 : IsKEdgeConnected J 3 := quotient_threeEC B π hcp hmin.2.2.1
  let M_all := Finset.univ.filter (IsMarkedGroup B o BF π)
  -- The three marked kinds are pairwise disjoint and partition `M_all`!
  let M5 := Finset.univ.filter fun g => mkG (π o) ≠ g ∧ IsPureGroup J FJ g 5
  let M6 := Finset.univ.filter fun g => mkG (π o) ≠ g ∧ IsPureGroup J FJ g 6
  let MP := Finset.univ.filter fun g => mkG (π o) ≠ g ∧ ∃ X z, IsPetalGroup J FJ g X z
  have hdisj56 : Disjoint M5 M6 := Finset.disjoint_left.mpr fun g h5 h6 => by
    have := (mem_filter.mp h5).2.2.1; have := (mem_filter.mp h6).2.2.1; omega
  have hdisj5P : Disjoint M5 MP := Finset.disjoint_left.mpr fun g h5 hP' => by
    obtain ⟨X, z, hpet⟩ := (mem_filter.mp hP').2.2
    have h3 := (mem_filter.mp h5).2.2.2 X hpet.1
    have h4 := hpet.2.1; omega
  have hdisj6P : Disjoint M6 MP := Finset.disjoint_left.mpr fun g h6 hP' => by
    obtain ⟨X, z, hpet⟩ := (mem_filter.mp hP').2.2
    have h3 := (mem_filter.mp h6).2.2.2 X hpet.1
    have h4 := hpet.2.1; omega
  have hMall_eq : M_all = M5 ∪ M6 ∪ MP := by
    ext g; simp only [M_all, M5, M6, MP, IsMarkedGroup, mem_union, mem_filter, mem_univ, true_and]; tauto
  have hMall_card : M_all.card = n5 + n6 + nP := by
    rw [hMall_eq, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj5P, hdisj6P⟩),
      card_union_of_disjoint hdisj56]
  have hdisj_Vg : ∀ g₁ g₂, g₁ ≠ g₂ → Disjoint (groupVertsStar E_exp g₁) (groupVertsStar E_exp g₂) := by
    intro g₁ g₂ hne; rw [Finset.disjoint_left]; intro w h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  -- Helper: given `M_prev ⊆ M_all` and `choice_prev` on `M_prev` (with `D_prev`), and a new `g ∈ M_all \ M_prev`,
  -- build `ChordlessCircuit (deleteEdges E_exp.Bstar D_prev) pl.k`!
  have hcircuit_lift : ∀ (M_prev : Finset _) (hsub : ∀ g' ∈ M_prev, IsMarkedGroup B o BF π g')
      (ch : ∀ g' ∈ M_prev, E_exp.Estar) (hch : ∀ g' (hg' : g' ∈ M_prev), ch g' hg' ∈ (plans g' (hsub g' hg')).eligEdges)
      (g : _) (hgM : IsMarkedGroup B o BF π g) (hgNot : g ∉ M_prev),
      let D_prev := M_prev.attach.image fun x => ch x.1 x.2
      let H_prev := Reduction.deleteEdges E_exp.Bstar D_prev
      let pl := plans g hgM
      ∃ C : ChordlessCircuit H_prev pl.k,
        C.vc = pl.vc ∧ ∀ i : Fin pl.k, (C.ec i).1 = pl.ec i := by
    intro M_prev hsub ch hch g hgM hgNot D_prev H_prev pl
    have hch_in : ∀ g' (hg' : g' ∈ M_prev), ch g' hg' ∈ E_exp.Bstar.edgesIn (groupVertsStar E_exp g') := by
      intro g' hg'
      rcases mem_image.mp (hch g' hg') with ⟨i, _, hi⟩
      rw [← hi]; exact (plans g' (hsub g' hg')).ec_in_Vg i
    have hD_not_Vg : ∀ e ∈ E_exp.Bstar.edgesIn (groupVertsStar E_exp g), e ∉ D_prev := by
      intro e heIn heD
      rcases mem_image.mp heD with ⟨⟨g', hg'⟩, _, rfl⟩
      have hne : g' ≠ g := fun h => hgNot (h ▸ hg')
      exact Finset.disjoint_left.mp (hdisj_Vg g' g hne)
        (mem_filter.mp (hch_in g' hg')).2.1 (mem_filter.mp heIn).2.1
    have hD_no_cross : ∀ e ∈ D_prev, mkG (E_exp.proj (E_exp.Bstar.u e)) = mkG (E_exp.proj (E_exp.Bstar.v e)) := by
      intro e heD
      rcases mem_image.mp heD with ⟨⟨g', hg'⟩, _, rfl⟩
      obtain ⟨hu, hv⟩ := (mem_filter.mp (hch_in g' hg')).2
      exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    have hec_notD : ∀ i : Fin pl.k, pl.ec i ∉ D_prev := fun i => hD_not_Vg _ (pl.ec_in_Vg i)
    -- `Vstar \ VC` is connected in `H_prev.edgesOut VC`!
    have hext_conn : ∀ x y : E_exp.Vstar, x ∉ Finset.univ.image pl.vc → y ∉ Finset.univ.image pl.vc →
        (H_prev.toSimpleGraph (H_prev.edgesOut (Finset.univ.image pl.vc))).Reachable x y := by
      let VC := Finset.univ.image pl.vc
      have hVC_sub : VC ⊆ groupVertsStar E_exp g := fun w hw => by
        rcases mem_image.mp hw with ⟨i, _, rfl⟩; exact pl.vc_in_Vg i
      -- Every other group `g' ≠ g` is internally connected in `H_prev.edgesOut VC`!
      have hother_conn : ∀ g', g' ≠ g → ∀ a ∈ groupVertsStar E_exp g', ∀ b ∈ groupVertsStar E_exp g',
          (H_prev.toSimpleGraph (H_prev.edgesOut VC)).Reachable a b := by
        intro g' hne a ha b hb
        have hdisj_VC : Disjoint (groupVertsStar E_exp g') VC := (hdisj_Vg g' g hne).mono_right hVC_sub
        have hD_inter : ∀ e ∈ E_exp.Bstar.edgesIn (groupVertsStar E_exp g'), e ∈ D_prev →
            ∃ hg' : g' ∈ M_prev, e = ch g' hg' := by
          intro e heIn heD
          rcases mem_image.mp heD with ⟨⟨g'', hg''⟩, _, rfl⟩
          have hgg : g'' = g' := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hdisj_Vg g'' g' hne')
              (mem_filter.mp (hch_in g'' hg'')).2.1 (mem_filter.mp heIn).2.1
          subst hgg; exact ⟨hg'', rfl⟩
        by_cases hg' : g' ∈ M_prev
        · have hr := (plans g' (hsub g' hg')).conn_minus (ch g' hg') (hch g' hg') a ha b hb
          refine hr.mono (show E_exp.Bstar.toSimpleGraph ((E_exp.Bstar.edgesIn (groupVertsStar E_exp g')).erase (ch g' hg')) ≤
              H_prev.toSimpleGraph (H_prev.edgesOut VC) from fun _ _ ⟨e, he, hp⟩ => ?_)
          obtain ⟨he_ne, heIn⟩ := mem_erase.mp he
          have heNotD : e ∉ D_prev := fun heD => by
            obtain ⟨_, heq⟩ := hD_inter e heIn heD; exact he_ne heq
          obtain ⟨hu, hv⟩ := (mem_filter.mp heIn).2
          exact ⟨⟨e, heNotD⟩, mem_filter.mpr ⟨mem_univ _, Finset.disjoint_left.mp hdisj_VC hu, Finset.disjoint_left.mp hdisj_VC hv⟩, hp⟩
        · have hr := (E_exp.group_connected_and_bridgeless g').2.1 a ha b hb
          refine hr.mono (show E_exp.Bstar.toSimpleGraph (E_exp.Bstar.edgesIn (groupVertsStar E_exp g')) ≤
              H_prev.toSimpleGraph (H_prev.edgesOut VC) from fun _ _ ⟨e, heIn, hp⟩ => ?_)
          have heNotD : e ∉ D_prev := fun heD => by
            obtain ⟨hm, _⟩ := hD_inter e heIn heD; exact hg' hm
          obtain ⟨hu, hv⟩ := (mem_filter.mp heIn).2
          exact ⟨⟨e, heNotD⟩, mem_filter.mpr ⟨mem_univ _, Finset.disjoint_left.mp hdisj_VC hu, Finset.disjoint_left.mp hdisj_VC hv⟩, hp⟩
      -- Any two vertices in groups `≠ g` are reachable in `H_prev.edgesOut VC` via `deleteVertex_connected_of_fiveEC Q hQ5 g`!
      have hdg_le6 : Q.deg Finset.univ g ≤ 6 := by
        rw [J.deg_quotient_univ mkG g]
        have h1 : J.fiber mkG g = J.compVerts FJ g := by ext p; simp [Coset.Multigraph.fiber, Coset.Multigraph.compVerts, mkG]
        rw [h1]
        have hex56 : (J.edgesCut (J.compVerts FJ g)).card = 5 ∨ (J.edgesCut (J.compVerts FJ g)).card = 6 := pl.exits_card
        omega
      have hQg_conn := deleteVertex_connected_of_fiveEC Q hQ5 g hdg_le6
      have hreach_not_g : ∀ a b : E_exp.Vstar, mkG (E_exp.proj a) ≠ g → mkG (E_exp.proj b) ≠ g →
          (H_prev.toSimpleGraph (H_prev.edgesOut VC)).Reachable a b := by
        intro a b ha hb
        obtain ⟨wk⟩ := hQg_conn ⟨mkG (E_exp.proj a), ha⟩ ⟨mkG (E_exp.proj b), hb⟩
        have hwalk : ∀ {g₁ g₂ : Coset.Multigraph.delVert g},
            ((Q.deleteVertex g).toSimpleGraph Finset.univ).Walk g₁ g₂ →
            ∀ (x' y' : E_exp.Vstar), x' ∈ groupVertsStar E_exp g₁.1 → y' ∈ groupVertsStar E_exp g₂.1 →
              (H_prev.toSimpleGraph (H_prev.edgesOut VC)).Reachable x' y' := by
          intro g₁ g₂ wk'
          induction wk' with
          | @nil u => intro x' y' hx' hy'; exact hother_conn u.1 u.2 x' hx' y' hy'
          | @cons g₁ g₂ g₃ hadj _ ih =>
            intro x' y' hx' hy'
            rcases hadj with ⟨eQ, _, hpair⟩
            let eB := (E_exp.embedEdge eQ.1.1).1
            have heB_notD : eB ∉ D_prev := fun heD => by
              have hsame := hD_no_cross eB heD
              rw [E_exp.embed_u, E_exp.embed_v] at hsame
              exact eQ.1.2 hsame
            have huNotVC : E_exp.Bstar.u eB ∉ VC := fun hm =>
              eQ.2.1 (by change mkG (J.u eQ.1.1) = g; rw [← E_exp.embed_u eQ.1.1]; exact (mem_filter.mp (hVC_sub hm)).2)
            have hvNotVC : E_exp.Bstar.v eB ∉ VC := fun hm =>
              eQ.2.2 (by change mkG (J.v eQ.1.1) = g; rw [← E_exp.embed_v eQ.1.1]; exact (mem_filter.mp (hVC_sub hm)).2)
            have hadjH : (H_prev.toSimpleGraph (H_prev.edgesOut VC)).Adj (E_exp.Bstar.u eB) (E_exp.Bstar.v eB) :=
              ⟨⟨eB, heB_notD⟩, mem_filter.mpr ⟨mem_univ _, huNotVC, hvNotVC⟩, Or.inl ⟨rfl, rfl⟩⟩
            rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have huIn : E_exp.Bstar.u eB ∈ groupVertsStar E_exp g₁.1 :=
                mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_u]; exact congrArg Subtype.val hu⟩
              have hvIn : E_exp.Bstar.v eB ∈ groupVertsStar E_exp g₂.1 :=
                mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_v]; exact congrArg Subtype.val hv⟩
              exact ((hother_conn g₁.1 g₁.2 x' hx' _ huIn).trans hadjH.reachable).trans (ih _ y' hvIn hy')
            · have hvIn : E_exp.Bstar.v eB ∈ groupVertsStar E_exp g₁.1 :=
                mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_v]; exact congrArg Subtype.val hv⟩
              have huIn : E_exp.Bstar.u eB ∈ groupVertsStar E_exp g₂.1 :=
                mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_u]; exact congrArg Subtype.val hu⟩
              exact ((hother_conn g₁.1 g₁.2 x' hx' _ hvIn).trans hadjH.symm.reachable).trans (ih _ y' huIn hy')
        exact hwalk wk a b (mem_filter.mpr ⟨mem_univ _, rfl⟩) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
      -- Finally, any `x ∉ VC` either already has `mkG (proj x) ≠ g`, OR lies in `Vg* \ VC` and has an exit edge in `edgesOut VC` to a group `≠ g`!
      have hto_not_g : ∀ x : E_exp.Vstar, x ∉ VC →
          ∃ z : E_exp.Vstar, mkG (E_exp.proj z) ≠ g ∧ (H_prev.toSimpleGraph (H_prev.edgesOut VC)).Reachable x z := by
        intro x hxNotVC
        by_cases hxg : mkG (E_exp.proj x) = g
        · obtain ⟨e, heCut, hinc⟩ := pl.rem_has_exit x (mem_filter.mpr ⟨mem_univ _, hxg⟩) hxNotVC
          have hcr : mkG (E_exp.proj (E_exp.Bstar.u e)) ≠ mkG (E_exp.proj (E_exp.Bstar.v e)) := by
            rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · intro h; exact hv (mem_filter.mpr ⟨mem_univ _, h.symm.trans (mem_filter.mp hu).2⟩)
            · intro h; exact hu (mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hv).2⟩)
          have heNotD : e ∉ D_prev := fun heD => hcr (hD_no_cross e heD)
          rcases hinc with hu | hv
          · have hvNotVg : E_exp.Bstar.v e ∉ groupVertsStar E_exp g :=
              (mem_filter.mp heCut).2.elim And.right (fun h => absurd (hu ▸ mem_filter.mpr ⟨mem_univ _, hxg⟩) h.1)
            have hvNotVC : E_exp.Bstar.v e ∉ VC := fun hm => hvNotVg (hVC_sub hm)
            have hvNe : mkG (E_exp.proj (E_exp.Bstar.v e)) ≠ g := fun h => hvNotVg (mem_filter.mpr ⟨mem_univ _, h⟩)
            have hadj : (H_prev.toSimpleGraph (H_prev.edgesOut VC)).Adj x (E_exp.Bstar.v e) :=
              ⟨⟨e, heNotD⟩, mem_filter.mpr ⟨mem_univ _, hu ▸ hxNotVC, hvNotVC⟩, Or.inl ⟨hu, rfl⟩⟩
            exact ⟨E_exp.Bstar.v e, hvNe, hadj.reachable⟩
          · have huNotVg : E_exp.Bstar.u e ∉ groupVertsStar E_exp g :=
              (mem_filter.mp heCut).2.elim (fun h => absurd (hv ▸ mem_filter.mpr ⟨mem_univ _, hxg⟩) h.2) And.left
            have huNotVC : E_exp.Bstar.u e ∉ VC := fun hm => huNotVg (hVC_sub hm)
            have huNe : mkG (E_exp.proj (E_exp.Bstar.u e)) ≠ g := fun h => huNotVg (mem_filter.mpr ⟨mem_univ _, h⟩)
            have hadj : (H_prev.toSimpleGraph (H_prev.edgesOut VC)).Adj x (E_exp.Bstar.u e) :=
              ⟨⟨e, heNotD⟩, mem_filter.mpr ⟨mem_univ _, huNotVC, hv ▸ hxNotVC⟩, Or.inr ⟨rfl, hv⟩⟩
            exact ⟨E_exp.Bstar.u e, huNe, hadj.reachable⟩
        · exact ⟨x, hxg, SimpleGraph.Reachable.refl x⟩
      intro x y hx hy
      obtain ⟨zx, hzx, hrx⟩ := hto_not_g x hx
      obtain ⟨zy, hzy, hry⟩ := hto_not_g y hy
      exact (hrx.trans (hreach_not_g zx zy hzx hzy)).trans hry.symm
    refine ⟨{
      hk := pl.hk
      vc := pl.vc
      ec := fun i => ⟨pl.ec i, hec_notD i⟩
      vc_inj := pl.vc_inj
      ec_inj := fun i j h => pl.ec_inj (congrArg Subtype.val h)
      ec_ends := pl.ec_ends
      chordless := by
        ext ⟨e, heNotD⟩
        simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and]
        constructor
        · intro hIn
          have hm : e ∈ Finset.univ.image pl.ec := pl.chordless_Bstar ▸ mem_filter.mpr ⟨mem_univ _, hIn⟩
          rcases mem_image.mp hm with ⟨i, _, rfl⟩
          exact mem_image_of_mem _ (mem_univ i)
        · intro hm
          rcases mem_image.mp hm with ⟨i, _, hi⟩
          have heq : pl.ec i = e := congrArg Subtype.val hi
          have hm' : e ∈ E_exp.Bstar.edgesIn (Finset.univ.image pl.vc) :=
            pl.chordless_Bstar.symm ▸ (heq ▸ mem_image_of_mem _ (mem_univ i))
          exact (mem_filter.mp hm').2
      deg_three := fun i => by
        -- No edge of `D_prev` is incident to `pl.vc i ∈ groupVertsStar E_exp g`!
        have hnoD : ∀ e ∈ D_prev, E_exp.Bstar.u e ≠ pl.vc i ∧ E_exp.Bstar.v e ≠ pl.vc i := by
          intro e heD
          rcases mem_image.mp heD with ⟨⟨g', hg'⟩, _, rfl⟩
          have hne : g' ≠ g := fun h => hgNot (h ▸ hg')
          obtain ⟨hu, hv⟩ := (mem_filter.mp (hch_in g' hg')).2
          exact ⟨fun h => Finset.disjoint_left.mp (hdisj_Vg g' g hne) hu (h ▸ pl.vc_in_Vg i),
            fun h => Finset.disjoint_left.mp (hdisj_Vg g' g hne) hv (h ▸ pl.vc_in_Vg i)⟩
        have hbij : H_prev.deg Finset.univ (pl.vc i) = E_exp.Bstar.deg Finset.univ (pl.vc i) := by
          unfold Coset.Multigraph.deg
          refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro e he; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
          · intro e he
            have heNotD : e ∉ D_prev := fun heD => by
              rcases (mem_filter.mp he).2 with hu | hv
              · exact (hnoD e heD).1 hu
              · exact (hnoD e heD).2 hv
            exact ⟨⟨e, heNotD⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, rfl⟩
        rw [hbij, E_exp.cubic]
      ext_conn := hext_conn
    }, rfl, fun _ => rfl⟩
  -- Telescoping induction over subsets `M ⊆ M_all`!
  have htelescope : ∀ (M : Finset _) (hM : M ⊆ M_all),
      ∃ (ch : ∀ g ∈ M, E_exp.Estar)
        (hch : ∀ g (hg : g ∈ M), ch g hg ∈ (plans g (mem_filter.mp (hM hg)).2).eligEdges),
        C_rat E_exp.Bstar ≤
          C_rat (Reduction.deleteEdges E_exp.Bstar (M.attach.image fun x => ch x.1 x.2)) +
            ∑ g ∈ M, if IsPureGroup J FJ g 6 then (3 / 32 : ℚ) else 1 / 16 := by
    intro M
    induction M using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _), ?_⟩
      rw [Finset.sum_empty, add_zero]
      have heq : C_rat (Reduction.deleteEdges E_exp.Bstar
          ((∅ : Finset (J.toSimpleGraph FJ).ConnectedComponent).attach.image fun x =>
            (absurd x.2 (notMem_empty _) : E_exp.Estar))) = C_rat E_exp.Bstar :=
        C_rat_eq_of_edgeEquiv _ _
          { toFun := Subtype.val
            invFun := fun e => ⟨e, by simp⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => rfl }
          (fun _ => rfl) (fun _ => rfl)
      exact le_of_eq heq.symm
    | @insert g M_prev hgNot ih =>
      intro hsub_ins
      have hgM : IsMarkedGroup B o BF π g := (mem_filter.mp (hsub_ins (mem_insert_self g M_prev))).2
      have hsub_prev : M_prev ⊆ M_all := fun g' hg' => hsub_ins (mem_insert_of_mem hg')
      obtain ⟨ch_prev, hch_prev, hC_prev⟩ := ih hsub_prev
      let D_prev := M_prev.attach.image fun x => ch_prev x.1 x.2
      let H_prev := Reduction.deleteEdges E_exp.Bstar D_prev
      let pl := plans g hgM
      obtain ⟨C_g, hC_vc, hC_ec⟩ := hcircuit_lift M_prev (fun g' hg' => (mem_filter.mp (hsub_prev hg')).2)
        ch_prev hch_prev g hgM hgNot
      obtain ⟨f_sub, hf_mem, hstep⟩ := exists_eligible_deletion_loss H_prev C_g pl.elig
        pl.elig_nodup pl.elig_ne pl.elig_lt pl.elig_bal6
      -- Show `f_sub.1 ∈ pl.eligEdges` and `insert f_sub.1 D_prev` equals the image on `insert g M_prev`!
      have hf1_elig : f_sub.1 ∈ pl.eligEdges := by
        rcases mem_image.mp hf_mem with ⟨i, hi, heq⟩
        rw [← heq, hC_ec i]
        exact mem_image_of_mem _ hi
      have hcard_elig : ((Finset.univ.filter fun i : Fin pl.k => i.val ∈ pl.elig).image C_g.ec).card = pl.elig.length := by
        rw [card_image_of_injective _ C_g.ec_inj, ← List.toFinset_card_of_nodup pl.elig_nodup]
        refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
        · intro i hi; exact List.mem_toFinset.mpr (mem_filter.mp hi).2
        · intro n hn; exact ⟨⟨n, pl.elig_lt n (List.mem_toFinset.mp hn)⟩, mem_filter.mpr ⟨mem_univ _, List.mem_toFinset.mp hn⟩, rfl⟩
      let ch_new : ∀ g' ∈ insert g M_prev, E_exp.Estar := fun g' hg' =>
        if h : g' = g then f_sub.1 else ch_prev g' ((mem_insert.mp hg').resolve_left h)
      have hch_new : ∀ g' (hg' : g' ∈ insert g M_prev),
          ch_new g' hg' ∈ (plans g' (mem_filter.mp (hsub_ins hg')).2).eligEdges := by
        intro g' hg'; dsimp only [ch_new]
        split_ifs with h
        · subst h; exact hf1_elig
        · exact hch_prev g' ((mem_insert.mp hg').resolve_left h)
      have hD_new : (insert g M_prev).attach.image (fun x => ch_new x.1 x.2) = insert f_sub.1 D_prev := by
        ext e; simp only [D_prev, ch_new, mem_image, mem_attach, true_and, mem_insert, Subtype.exists]
        constructor
        · rintro ⟨g', hg', rfl⟩
          split_ifs with h
          · exact Or.inl rfl
          · exact Or.inr ⟨g', hg'.resolve_left h, rfl⟩
        · rintro (rfl | ⟨g', hg', rfl⟩)
          · exact ⟨g, Or.inl rfl, by simp⟩
          · have hne : g' ≠ g := fun h => hgNot (h ▸ hg')
            exact ⟨g', Or.inr hg', by simp [hne]⟩
      refine ⟨ch_new, hch_new, ?_⟩
      rw [hD_new, Finset.sum_insert hgNot]
      have hC_ins : C_rat (Reduction.deleteEdges H_prev {f_sub}) =
          C_rat (Reduction.deleteEdges E_exp.Bstar (insert f_sub.1 D_prev)) :=
        C_rat_deleteEdges_insert E_exp.Bstar D_prev f_sub.1 f_sub.2
      rw [hC_ins, hcard_elig] at hstep
      have hloss := pl.loss_bound
      linarith
  -- Apply `htelescope` to `M_all`, then `deleted_subgraph_deg3_threeEC` + `C_rat_le_of_deg3_threeEC`!
  obtain ⟨ch_all, hch_all, hC_tele⟩ := htelescope M_all Subset.rfl
  let D_all := M_all.attach.image fun x => ch_all x.1 x.2
  let H_all := Reduction.deleteEdges E_exp.Bstar D_all
  obtain ⟨hHconn, hH23, hH3ec, hHcard3⟩ := deleted_subgraph_deg3_threeEC B hmin o BF π hcp hq E_exp plans
    M_all (fun g hg => (mem_filter.mp hg).2) ch_all hch_all
  have hC_Hall := C_rat_le_of_deg3_threeEC (Finset.univ.filter fun x : E_exp.Vstar => H_all.deg Finset.univ x = 2).card
    H_all hHconn hH23 hH3ec rfl
  have hsum_loss : (∑ g ∈ M_all, if IsPureGroup J FJ g 6 then (3 / 32 : ℚ) else 1 / 16) =
      ((n5 : ℚ) + (nP : ℚ)) / 16 + 3 * (n6 : ℚ) / 32 := by
    rw [hMall_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj5P, hdisj6P⟩),
      Finset.sum_union hdisj56]
    have hsum5 : (∑ g ∈ M5, if IsPureGroup J FJ g 6 then (3 / 32 : ℚ) else 1 / 16) = (n5 : ℚ) / 16 := by
      have : ∀ g ∈ M5, (if IsPureGroup J FJ g 6 then (3 / 32 : ℚ) else 1 / 16) = 1 / 16 := fun g hg => by
        have hnot6 : ¬ IsPureGroup J FJ g 6 := fun h6 => by
          have := (mem_filter.mp hg).2.2.1; have := h6.1; omega
        simp [hnot6]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    have hsum6 : (∑ g ∈ M6, if IsPureGroup J FJ g 6 then (3 / 32 : ℚ) else 1 / 16) = 3 * (n6 : ℚ) / 32 := by
      have : ∀ g ∈ M6, (if IsPureGroup J FJ g 6 then (3 / 32 : ℚ) else 1 / 16) = 3 / 32 := fun g hg => by
        simp [(mem_filter.mp hg).2.2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    have hsumP : (∑ g ∈ MP, if IsPureGroup J FJ g 6 then (3 / 32 : ℚ) else 1 / 16) = (nP : ℚ) / 16 := by
      have : ∀ g ∈ MP, (if IsPureGroup J FJ g 6 then (3 / 32 : ℚ) else 1 / 16) = 1 / 16 := fun g hg => by
        have hnot6 : ¬ IsPureGroup J FJ g 6 := fun h6 => by
          obtain ⟨X, z, hpet⟩ := (mem_filter.mp hg).2.2
          have := h6.2 X hpet.1; have := hpet.2.1; omega
        simp [hnot6]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsum5, hsum6, hsumP]; ring
  have hCJ := E_exp.C_J_le_C_Bstar
  have hVstar : Fintype.card E_exp.Vstar =
      2 * Fintype.card (B.Crossing π) - 2 * Fintype.card P + 2 * h :=
    E_exp.card_Vstar_eq hP hJ3
  have hcard3Q : ((Finset.univ.filter fun w : E_exp.Vstar => H_all.deg Finset.univ w = 3).card : ℚ) =
      (Fintype.card E_exp.Vstar : ℚ) - 2 * ((n5 : ℚ) + (n6 : ℚ) + (nP : ℚ)) := by
    have h1 : (Finset.univ.filter fun w : E_exp.Vstar => H_all.deg Finset.univ w = 3).card + 2 * (n5 + n6 + nP) =
        Fintype.card E_exp.Vstar := by rw [← hMall_card]; exact hHcard3
    have hQ := congrArg (Nat.cast (R := ℚ)) h1
    push_cast at hQ; linarith
  have hVstarQ : (Fintype.card E_exp.Vstar : ℚ) =
      2 * (Fintype.card (B.Crossing π) : ℚ) - 2 * (Fintype.card P : ℚ) + 2 * (h : ℚ) := by
    have hdeg2 : ∀ v : P, 2 ≤ J.deg Finset.univ v := fun v =>
      le_trans (by omega) (deg_ge_three_of_threeEC J hJ3 hP v)
    have h2m_ge : 2 * Fintype.card P ≤ 2 * Fintype.card (B.Crossing π) := by
      rw [← sum_deg_univ J]
      calc 2 * Fintype.card P = ∑ _v : P, 2 := by simp [mul_comm]
        _ ≤ ∑ v : P, J.deg Finset.univ v := sum_le_sum fun v _ => hdeg2 v
    have h1 : Fintype.card E_exp.Vstar + 2 * Fintype.card P = 2 * Fintype.card (B.Crossing π) + 2 * h := by
      omega
    have hQ := congrArg (Nat.cast (R := ℚ)) h1
    push_cast at hQ; linarith
  rw [hsum_loss] at hC_tele
  rw [hcard3Q, hVstarQ] at hC_Hall
  linarith

end SimultaneousReductions

/-! ## Section 6: Constructing `MarkedGroupPlan` for Pure & Petal Groups and Unconditional Lemma 9.1 -/

section PlanConstruction

variable {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
  [DecidableEq V] [DecidableEq E] [DecidableEq P]

/-- Every light vertex `p` (`deg = 3, deg_F = 2`) has a singleton fiber in `E_exp.Bstar`. -/
private lemma fiber_eq_singleton_of_light {E_J : Type*} [Fintype E_J] [DecidableEq E_J]
    {J : Coset.Multigraph P E_J} {FJ : Finset E_J}
    (E_exp : GroupCubicExpansion J FJ) (p : P)
    (hd3 : J.deg Finset.univ p = 3) (hf2 : J.deg FJ p = 2) :
    ∃ w : E_exp.Vstar, E_exp.Bstar.fiber E_exp.proj p = {w} := by
  apply Finset.card_eq_one.mp
  rw [E_exp.fiber_card p]
  have hne0 : J.deg FJ p ≠ 0 := by omega
  simp [hne0, hd3]

/-- Lifting an edge between two distinct singleton-fiber vertices preserves endpoints uniquely. -/
private lemma embed_pair_of_singletons {E_J : Type*} [Fintype E_J] [DecidableEq E_J]
    {J : Coset.Multigraph P E_J} {FJ : Finset E_J}
    (E_exp : GroupCubicExpansion J FJ) {p₁ p₂ : P} {w₁ w₂ : E_exp.Vstar}
    (h1 : E_exp.Bstar.fiber E_exp.proj p₁ = {w₁})
    (h2 : E_exp.Bstar.fiber E_exp.proj p₂ = {w₂})
    (e : E_J) (he : ({J.u e, J.v e} : Finset P) = {p₁, p₂}) :
    ({E_exp.Bstar.u (E_exp.embedEdge e).1, E_exp.Bstar.v (E_exp.embedEdge e).1} : Finset E_exp.Vstar) = {w₁, w₂} := by
  have hmem : ∀ (p : P) (w z : E_exp.Vstar), E_exp.Bstar.fiber E_exp.proj p = {w} → E_exp.proj z = p → z = w :=
    fun p w z hf hz => mem_singleton.mp (hf ▸ mem_filter.mpr ⟨mem_univ z, hz⟩)
  have hu : J.u e ∈ ({p₁, p₂} : Finset P) := he ▸ by simp
  have hv : J.v e ∈ ({p₁, p₂} : Finset P) := he ▸ by simp
  rcases mem_insert.mp hu with hu1 | hu2 <;> rcases mem_insert.mp hv with hv1 | hv2
  · exact absurd (hu1.trans hv1.symm) (J.loopless e)
  · have h1' := hmem p₁ w₁ _ h1 ((E_exp.embed_u e).trans hu1)
    have h2' := hmem p₂ w₂ _ h2 ((E_exp.embed_v e).trans (mem_singleton.mp hv2))
    rw [h1', h2']
  · have h1' := hmem p₂ w₂ _ h2 ((E_exp.embed_u e).trans (mem_singleton.mp hu2))
    have h2' := hmem p₁ w₁ _ h1 ((E_exp.embed_v e).trans hv1)
    rw [h1', h2', Finset.pair_comm]
  · exact absurd ((mem_singleton.mp hu2).trans (mem_singleton.mp hv2).symm) (J.loopless e)

/-- Lifting an edge between a 2-vertex fiber `{x₁, x₂}` and a singleton fiber `{w}` when we know
which vertex `y ∈ {x₁, x₂}` it touches. -/
private lemma embed_pair_of_light_and_pair {E_J : Type*} [Fintype E_J] [DecidableEq E_J]
    {J : Coset.Multigraph P E_J} {FJ : Finset E_J}
    (E_exp : GroupCubicExpansion J FJ) {X p : P} {x₁ x₂ y w : E_exp.Vstar}
    (hX : E_exp.Bstar.fiber E_exp.proj X = {x₁, x₂})
    (hp : E_exp.Bstar.fiber E_exp.proj p = {w}) (hy : y ∈ ({x₁, x₂} : Finset E_exp.Vstar))
    (e : E_J) (he : ({J.u e, J.v e} : Finset P) = {X, p})
    (hinc : E_exp.Bstar.u (E_exp.embedEdge e).1 = y ∨ E_exp.Bstar.v (E_exp.embedEdge e).1 = y) :
    ({E_exp.Bstar.u (E_exp.embedEdge e).1, E_exp.Bstar.v (E_exp.embedEdge e).1} : Finset E_exp.Vstar) = {y, w} := by
  have hy_f : y ∈ E_exp.Bstar.fiber E_exp.proj X := hX.symm ▸ hy
  have hy_proj : E_exp.proj y = X := (mem_filter.mp hy_f).2
  have hmem_p : ∀ z : E_exp.Vstar, E_exp.proj z = p → z = w := fun z hz =>
    mem_singleton.mp (hp ▸ mem_filter.mpr ⟨mem_univ z, hz⟩)
  have hu : J.u e ∈ ({X, p} : Finset P) := he ▸ by simp
  have hv : J.v e ∈ ({X, p} : Finset P) := he ▸ by simp
  rcases hinc with huy | hvy
  · have huX : J.u e = X := (E_exp.embed_u e).symm.trans (huy.symm ▸ hy_proj)
    have hvp : J.v e = p := mem_singleton.mp ((mem_insert.mp hv).resolve_left fun h => J.loopless e (huX.trans h.symm))
    rw [huy, hmem_p _ ((E_exp.embed_v e).trans hvp)]
  · have hvX : J.v e = X := (E_exp.embed_v e).symm.trans (hvy.symm ▸ hy_proj)
    have hup : J.u e = p := mem_singleton.mp ((mem_insert.mp hu).resolve_left fun h => J.loopless e (h.trans hvX.symm))
    rw [hvy, hmem_p _ ((E_exp.embed_u e).trans hup), Finset.pair_comm]

/-- In a chordless group (`J.edgesIn Vg ⊆ FJ`), every light vertex `p ∈ Vg` (`deg = 3, deg_F = 2`)
with singleton fiber `{w}` has EXACTLY ONE incident exit edge in `E_exp.Bstar.edgesCut Vg*`. -/
private lemma light_unique_exit {E_J : Type*} [Fintype E_J] [DecidableEq E_J]
    {J : Coset.Multigraph P E_J} {FJ : Finset E_J}
    (E_exp : GroupCubicExpansion J FJ) (g : (J.toSimpleGraph FJ).ConnectedComponent)
    (hchord : J.edgesIn (J.compVerts FJ g) ⊆ FJ)
    {p : P} {w : E_exp.Vstar} (hpVg : p ∈ J.compVerts FJ g)
    (hd3 : J.deg Finset.univ p = 3) (hf2 : J.deg FJ p = 2)
    (hfib : E_exp.Bstar.fiber E_exp.proj p = {w}) :
    ((E_exp.Bstar.edgesCut (groupVertsStar E_exp g)).filter fun e =>
      E_exp.Bstar.u e = w ∨ E_exp.Bstar.v e = w).card = 1 := by
  have hw_f : w ∈ E_exp.Bstar.fiber E_exp.proj p := hfib.symm ▸ mem_singleton_self w
  have hw_proj : E_exp.proj w = p := (mem_filter.mp hw_f).2
  have hmem_p : ∀ z : E_exp.Vstar, E_exp.proj z = p → z = w := fun z hz =>
    mem_singleton.mp (hfib ▸ mem_filter.mpr ⟨mem_univ z, hz⟩)
  -- In `J`, the edges of `J.edgesCut Vg` incident to `p` are EXACTLY `(J.starAt p) \ FJ`!
  have hJ_eq : (J.edgesCut (J.compVerts FJ g)).filter (fun e => J.u e = p ∨ J.v e = p) =
      (J.starAt p).filter (fun e => e ∉ FJ) := by
    ext e; simp only [Coset.Multigraph.edgesCut, Coset.Multigraph.starAt, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hcut, hinc⟩
      refine ⟨hinc, fun heF => ?_⟩
      have hmk : (J.toSimpleGraph FJ).connectedComponentMk (J.u e) = (J.toSimpleGraph FJ).connectedComponentMk (J.v e) :=
        SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩)
      rcases hcut with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (mem_filter.mpr ⟨mem_univ _, hmk.symm.trans (mem_filter.mp hu).2⟩)
      · exact hu (mem_filter.mpr ⟨mem_univ _, hmk.trans (mem_filter.mp hv).2⟩)
    · rintro ⟨hinc, hnotF⟩
      refine ⟨?_, hinc⟩
      rcases hinc with rfl | rfl
      · left; refine ⟨hpVg, fun hv => hnotF (hchord (mem_filter.mpr ⟨mem_univ _, hpVg, hv⟩))⟩
      · right; refine ⟨fun hu => hnotF (hchord (mem_filter.mpr ⟨mem_univ _, hu, hpVg⟩)), hpVg⟩
  have hJ_card : ((J.edgesCut (J.compVerts FJ g)).filter fun e => J.u e = p ∨ J.v e = p).card = 1 := by
    rw [hJ_eq]
    have hpart : ((J.starAt p).filter fun e => e ∈ FJ).card +
        ((J.starAt p).filter fun e => e ∉ FJ).card = (J.starAt p).card :=
      Finset.card_filter_add_card_filter_not (s := J.starAt p) (p := fun e => e ∈ FJ)
    have h1 : ((J.starAt p).filter fun e => e ∈ FJ).card = J.deg FJ p := by
      unfold Coset.Multigraph.deg Coset.Multigraph.starAt
      congr 1; ext e; simp only [mem_filter, mem_univ, true_and]; exact and_comm
    rw [h1, J.card_starAt p, hd3, hf2] at hpart; omega
  -- Biject `((J.edgesCut Vg).filter inc_p)` onto `((Bstar.edgesCut Vg*).filter inc_w)` via `embedEdge`!
  rw [← hJ_card]
  refine (Finset.card_bij (fun e _ => (E_exp.embedEdge e).1) ?_ ?_ ?_).symm
  · intro e he
    obtain ⟨heCut, hinc⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left; exact ⟨mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_u]; exact (mem_filter.mp hu).2⟩,
          fun h => hv (mem_filter.mpr ⟨mem_univ _, by rw [← E_exp.embed_v e]; exact (mem_filter.mp h).2⟩)⟩
      · right; exact ⟨fun h => hu (mem_filter.mpr ⟨mem_univ _, by rw [← E_exp.embed_u e]; exact (mem_filter.mp h).2⟩),
          mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_v]; exact (mem_filter.mp hv).2⟩⟩
    · rcases hinc with hu | hv
      · left; exact hmem_p _ ((E_exp.embed_u e).trans hu)
      · right; exact hmem_p _ ((E_exp.embed_v e).trans hv)
  · intro e₁ _ e₂ _ h; exact E_exp.embedEdge.injective (Subtype.ext h)
  · intro e he
    obtain ⟨heCut, hinc⟩ := mem_filter.mp he
    have hcr : E_exp.proj (E_exp.Bstar.u e) ≠ E_exp.proj (E_exp.Bstar.v e) := by
      intro h; rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (mem_filter.mpr ⟨mem_univ _, by rw [← h]; exact (mem_filter.mp hu).2⟩)
      · exact hu (mem_filter.mpr ⟨mem_univ _, by rw [h]; exact (mem_filter.mp hv).2⟩)
    let eJ := E_exp.embedEdge.symm ⟨e, hcr⟩
    have heJ : (E_exp.embedEdge eJ).1 = e := congrArg Subtype.val (E_exp.embedEdge.apply_symm_apply _)
    refine ⟨eJ, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, heJ⟩
    · rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left; exact ⟨mem_filter.mpr ⟨mem_univ _, by rw [← E_exp.embed_u eJ, heJ]; exact (mem_filter.mp hu).2⟩,
          fun h => hv (mem_filter.mpr ⟨mem_univ _, by rw [← heJ, E_exp.embed_v eJ]; exact (mem_filter.mp h).2⟩)⟩
      · right; exact ⟨fun h => hu (mem_filter.mpr ⟨mem_univ _, by rw [← heJ, E_exp.embed_u eJ]; exact (mem_filter.mp h).2⟩),
          mem_filter.mpr ⟨mem_univ _, by rw [← E_exp.embed_v eJ, heJ]; exact (mem_filter.mp hv).2⟩⟩
    · rcases hinc with hu | hv
      · left; rw [← E_exp.embed_u eJ, heJ, hu, hw_proj]
      · right; rw [← E_exp.embed_v eJ, heJ, hv, hw_proj]

/-- If `L ⊆ Vg*` is the set of vertices emitting 1 exit each and every `w ∈ Vg* \ L` emits 0 exits,
then for any `S`, `|exS| = |L ∩ S|` and `|exT| = |L \ S|`. -/
private lemma card_exS_eq_light_count {E_J : Type*} [Fintype E_J] [DecidableEq E_J]
    {J : Coset.Multigraph P E_J} {FJ : Finset E_J}
    (E_exp : GroupCubicExpansion J FJ) (g : (J.toSimpleGraph FJ).ConnectedComponent)
    (L : Finset E_exp.Vstar) (hL_sub : L ⊆ groupVertsStar E_exp g)
    (hL1 : ∀ w ∈ L, ((E_exp.Bstar.edgesCut (groupVertsStar E_exp g)).filter fun e =>
      E_exp.Bstar.u e = w ∨ E_exp.Bstar.v e = w).card = 1)
    (hL0 : ∀ w ∈ groupVertsStar E_exp g, w ∉ L →
      ∀ e ∈ E_exp.Bstar.edgesCut (groupVertsStar E_exp g), E_exp.Bstar.u e ≠ w ∧ E_exp.Bstar.v e ≠ w)
    (S : Finset E_exp.Vstar) :
    let exS := (E_exp.Bstar.edgesCut (groupVertsStar E_exp g)).filter fun e =>
      (E_exp.Bstar.u e ∈ groupVertsStar E_exp g ∧ E_exp.Bstar.u e ∈ S) ∨
      (E_exp.Bstar.v e ∈ groupVertsStar E_exp g ∧ E_exp.Bstar.v e ∈ S)
    exS.card = (L ∩ S).card ∧
    (E_exp.Bstar.edgesCut (groupVertsStar E_exp g) \ exS).card = (L \ S).card ∧
    (∀ e ∈ exS, ∃ w ∈ L ∩ S, E_exp.Bstar.u e = w ∨ E_exp.Bstar.v e = w) := by
  intro exS
  let Vgstar := groupVertsStar E_exp g
  -- Each `e ∈ edgesCut Vg*` has a UNIQUE endpoint in `Vg*`, and it lies in `L`!
  let endIn (e : E_exp.Estar) : E_exp.Vstar :=
    if E_exp.Bstar.u e ∈ Vgstar then E_exp.Bstar.u e else E_exp.Bstar.v e
  have hendIn_spec : ∀ e ∈ E_exp.Bstar.edgesCut Vgstar,
      endIn e ∈ L ∧ (E_exp.Bstar.u e = endIn e ∨ E_exp.Bstar.v e = endIn e) ∧
      (endIn e ∈ S ↔ e ∈ exS) := by
    intro e he
    rcases (mem_filter.mp he).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have heq : endIn e = E_exp.Bstar.u e := by dsimp only [endIn]; simp [hu]
      have hL : endIn e ∈ L := by
        by_contra hnot; exact (hL0 _ (heq.symm ▸ hu) hnot e he).1 heq.symm
      refine ⟨hL, Or.inl heq.symm, ?_⟩
      simp only [exS, mem_filter, heq]
      exact ⟨fun h => ⟨he, Or.inl ⟨hu, h⟩⟩, fun h => h.2.elim And.right (fun h' => absurd h'.1 hv)⟩
    · have heq : endIn e = E_exp.Bstar.v e := by dsimp only [endIn]; simp [hu]
      have hL : endIn e ∈ L := by
        by_contra hnot; exact (hL0 _ (heq.symm ▸ hv) hnot e he).2 heq.symm
      refine ⟨hL, Or.inr heq.symm, ?_⟩
      simp only [exS, mem_filter, heq]
      exact ⟨fun h => ⟨he, Or.inr ⟨hv, h⟩⟩, fun h => h.2.elim (fun h' => absurd h'.1 hu) And.right⟩
  have hbij_gen : ∀ (A : Finset E_exp.Estar) (B : Finset E_exp.Vstar),
      A ⊆ E_exp.Bstar.edgesCut Vgstar → B ⊆ L →
      (∀ e ∈ E_exp.Bstar.edgesCut Vgstar, e ∈ A ↔ endIn e ∈ B) → A.card = B.card := by
    intro A B hA hB hiff
    refine Finset.card_bij (fun e _ => endIn e) ?_ ?_ ?_
    · intro e he; exact (hiff e (hA he)).mp he
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := hendIn_spec e₁ (hA he₁)
      have h2 := hendIn_spec e₂ (hA he₂)
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (hL1 (endIn e₁) h1.1)
      have m1 : e₁ = e₀ := mem_singleton.mp (he₀ ▸ mem_filter.mpr ⟨hA he₁, h1.2.1⟩)
      have m2 : e₂ = e₀ := mem_singleton.mp (he₀ ▸ mem_filter.mpr ⟨hA he₂, heq ▸ h2.2.1⟩)
      exact m1.trans m2.symm
    · intro w hw
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (hL1 w (hB hw))
      have hm : e₀ ∈ (E_exp.Bstar.edgesCut Vgstar).filter (fun e => E_exp.Bstar.u e = w ∨ E_exp.Bstar.v e = w) :=
        he₀ ▸ mem_singleton_self e₀
      obtain ⟨heCut, hinc⟩ := mem_filter.mp hm
      have hend : endIn e₀ = w := by
        rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [show endIn e₀ = E_exp.Bstar.u e₀ by dsimp only [endIn]; simp [hu]]
          exact hinc.resolve_right (fun h => hv (h ▸ hL_sub (hB hw)))
        · rw [show endIn e₀ = E_exp.Bstar.v e₀ by dsimp only [endIn]; simp [hu]]
          exact hinc.resolve_left (fun h => hu (h ▸ hL_sub (hB hw)))
      exact ⟨e₀, (hiff e₀ heCut).mpr (hend.symm ▸ hw), hend⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hbij_gen exS (L ∩ S) (filter_subset _ _) inter_subset_left fun e he => by
      have hs := hendIn_spec e he; simp [mem_inter, hs.1, hs.2.2]
  · exact hbij_gen (E_exp.Bstar.edgesCut Vgstar \ exS) (L \ S) sdiff_subset sdiff_subset fun e he => by
      have hs := hendIn_spec e he; simp [mem_sdiff, he, hs.1, hs.2.2]
  · intro e he
    have hs := hendIn_spec e (filter_subset _ _ he)
    exact ⟨endIn e, mem_inter.mpr ⟨hs.1, hs.2.2.mpr he⟩, hs.2.1⟩

/-- Parity lemma along any edge chain `w 0 —(e 0)— w 1 — ... —(e (m-1))— w m`:
the number of cut edges along the chain is even iff `w 0 ∈ S ↔ w m ∈ S`! -/
private lemma cut_chain_parity {V₀ E₀ : Type*} [Fintype V₀] [Fintype E₀]
    [DecidableEq V₀] [DecidableEq E₀]
    (H : Coset.Multigraph V₀ E₀) (S : Finset V₀) :
    ∀ (m : ℕ) (w : Fin (m + 1) → V₀) (e : Fin m → E₀),
      (∀ i : Fin m, ({H.u (e i), H.v (e i)} : Finset V₀) = {w i.castSucc, w i.succ}) →
      ((Finset.univ.filter fun i : Fin m => e i ∈ H.edgesCut S).card % 2 = 0 ↔
        (w 0 ∈ S ↔ w (Fin.last m) ∈ S)) := by
  intro m
  induction m with
  | zero =>
    intro w e _; simp [Fin.last]
  | succ m ih =>
    intro w e hends
    let w' : Fin (m + 1) → V₀ := fun i => w i.castSucc
    let e' : Fin m → E₀ := fun i => e i.castSucc
    have hends' : ∀ i : Fin m, ({H.u (e' i), H.v (e' i)} : Finset V₀) = {w' i.castSucc, w' i.succ} :=
      fun i => hends i.castSucc
    have hih := ih w' e' hends'
    have hlast_cut : e (Fin.last m) ∈ H.edgesCut S ↔ ¬ (w (Fin.last m).castSucc ∈ S ↔ w (Fin.last m).succ ∈ S) := by
      have hp := hends (Fin.last m)
      have hu : H.u (e (Fin.last m)) ∈ ({w (Fin.last m).castSucc, w (Fin.last m).succ} : Finset V₀) := hp ▸ by simp
      have hv : H.v (e (Fin.last m)) ∈ ({w (Fin.last m).castSucc, w (Fin.last m).succ} : Finset V₀) := hp ▸ by simp
      simp only [Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and]
      rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
      · exact absurd (h1.trans h2.symm) (H.loopless _)
      · rw [h1, mem_singleton.mp h2]; tauto
      · rw [mem_singleton.mp h1, h2]; tauto
      · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) (H.loopless _)
    have hcard_split : (Finset.univ.filter fun i : Fin (m + 1) => e i ∈ H.edgesCut S).card =
        (Finset.univ.filter fun i : Fin m => e' i ∈ H.edgesCut S).card +
          if e (Fin.last m) ∈ H.edgesCut S then 1 else 0 := by
      let A := Finset.univ.filter fun i : Fin (m + 1) => e i ∈ H.edgesCut S
      let A' := (Finset.univ.filter fun i : Fin m => e' i ∈ H.edgesCut S).image Fin.castSucc
      have hcardA' : A'.card = (Finset.univ.filter fun i : Fin m => e' i ∈ H.edgesCut S).card :=
        card_image_of_injective _ (Fin.castSucc_injective m)
      have hnot : Fin.last m ∉ A' := by
        intro hm; rcases mem_image.mp hm with ⟨i, _, hi⟩
        exact Fin.castSucc_ne_last i hi
      by_cases hcut : e (Fin.last m) ∈ H.edgesCut S
      · have hEq : A = insert (Fin.last m) A' := by
          ext i; simp only [A, A', mem_insert, mem_image, mem_filter, mem_univ, true_and]
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [hcut]
          · simp [Fin.castSucc_ne_last j, e']
        change A.card = _
        simp only [hcut, ↓reduceIte]
        rw [hEq, card_insert_of_notMem hnot, hcardA', add_comm]
      · have hEq : A = A' := by
          ext i; simp only [A, A', mem_image, mem_filter, mem_univ, true_and]
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [hcut, Fin.castSucc_ne_last]
          · simp [e']
        change A.card = _
        simp only [hcut, ↓reduceIte, add_zero]
        rw [hEq, hcardA']
    rw [hcard_split]
    have h0 : w' 0 = w 0 := rfl
    have hm : w' (Fin.last m) = w (Fin.last m).castSucc := rfl
    have hms : w (Fin.last m).succ = w (Fin.last (m + 1)) := rfl
    rw [h0, hm] at hih; rw [hms] at hlast_cut
    by_cases hcut : e (Fin.last m) ∈ H.edgesCut S
    · simp only [hcut, ↓reduceIte]
      have hnot := hlast_cut.mp hcut
      constructor
      · intro hev; have hodd : (Finset.univ.filter fun i : Fin m => e' i ∈ H.edgesCut S).card % 2 ≠ 0 := by omega
        have hiff := mt hih.mpr hodd; tauto
      · intro hsame; have hiff : ¬ (w 0 ∈ S ↔ w (Fin.last m).castSucc ∈ S) := by tauto
        have hodd := mt hih.mp hiff; omega
    · simp only [hcut, ↓reduceIte, add_zero]
      have hsame : w (Fin.last m).castSucc ∈ S ↔ w (Fin.last (m + 1)) ∈ S := by tauto
      exact hih.trans (by tauto)

/-- Path 1-cut split lemma: if a chain `w 0 —(e 0)— ... —(e (m-1))— w m` has EXACTLY 1 cut edge,
then there is a unique index `t₀ : Fin m` separating `w 0..t₀` from `w (t₀+1)..m`! -/
private lemma path_cut_one_split {V₀ E₀ : Type*} [Fintype V₀] [Fintype E₀]
    [DecidableEq V₀] [DecidableEq E₀]
    (H : Coset.Multigraph V₀ E₀) (S : Finset V₀)
    {m : ℕ} (w : Fin (m + 1) → V₀) (e : Fin m → E₀)
    (hends : ∀ i : Fin m, ({H.u (e i), H.v (e i)} : Finset V₀) = {w i.castSucc, w i.succ})
    (h1 : (Finset.univ.filter fun i : Fin m => e i ∈ H.edgesCut S).card = 1) :
    ∃ t₀ : Fin m,
      (∀ j : Fin (m + 1), j.val ≤ t₀.val → (w j ∈ S ↔ w 0 ∈ S)) ∧
      (∀ j : Fin (m + 1), t₀.val < j.val → (w j ∈ S ↔ w 0 ∉ S)) := by
  obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp h1
  have hcut_iff : ∀ i : Fin m, ¬ (w i.castSucc ∈ S ↔ w i.succ ∈ S) ↔ i = t₀ := fun i => by
    have hmem : e i ∈ H.edgesCut S ↔ i = t₀ := by
      have : i ∈ Finset.univ.filter (fun j : Fin m => e j ∈ H.edgesCut S) ↔ i = t₀ := by
        rw [ht₀, mem_singleton]
      simpa using this
    have hp := hends i
    have hu : H.u (e i) ∈ ({w i.castSucc, w i.succ} : Finset V₀) := hp ▸ by simp
    have hv : H.v (e i) ∈ ({w i.castSucc, w i.succ} : Finset V₀) := hp ▸ by simp
    have hec : e i ∈ H.edgesCut S ↔ ¬ (w i.castSucc ∈ S ↔ w i.succ ∈ S) := by
      simp only [Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and]
      rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
      · exact absurd (h1.trans h2.symm) (H.loopless _)
      · rw [h1, mem_singleton.mp h2]; tauto
      · rw [mem_singleton.mp h1, h2]; tauto
      · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) (H.loopless _)
    exact hec.symm.trans hmem
  refine ⟨t₀, ?_, ?_⟩
  · suffices ∀ (n : ℕ) (hn : n < m + 1), n ≤ t₀.val → (w ⟨n, hn⟩ ∈ S ↔ w 0 ∈ S) from
      fun j hj => this j.val j.isLt hj
    intro n
    induction n with
    | zero => intro _ _; exact Iff.rfl
    | succ n ih =>
      intro hn hle
      have hne : (⟨n, by omega⟩ : Fin m) ≠ t₀ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hstep : w (⟨n, by omega⟩ : Fin m).castSucc ∈ S ↔ w (⟨n, by omega⟩ : Fin m).succ ∈ S := by
        by_contra hnot; exact hne ((hcut_iff ⟨n, by omega⟩).mp hnot)
      exact hstep.symm.trans (ih (by omega) (by omega))
  · suffices ∀ (n : ℕ) (hn : n < m + 1), t₀.val < n → (w ⟨n, hn⟩ ∈ S ↔ w 0 ∉ S) from
      fun j hj => this j.val j.isLt hj
    have hpre : w t₀.castSucc ∈ S ↔ w 0 ∈ S := by
      suffices ∀ (n : ℕ) (hn : n < m + 1), n ≤ t₀.val → (w ⟨n, hn⟩ ∈ S ↔ w 0 ∈ S) from
        this t₀.val (by omega) le_rfl
      intro n
      induction n with
      | zero => intro _ _; exact Iff.rfl
      | succ n ih =>
        intro hn hle
        have hne : (⟨n, by omega⟩ : Fin m) ≠ t₀ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hstep : w (⟨n, by omega⟩ : Fin m).castSucc ∈ S ↔ w (⟨n, by omega⟩ : Fin m).succ ∈ S := by
          by_contra hnot; exact hne ((hcut_iff ⟨n, by omega⟩).mp hnot)
        exact hstep.symm.trans (ih (by omega) (by omega))
    have hflip : w t₀.succ ∈ S ↔ w 0 ∉ S := by
      have hnot := (hcut_iff t₀).mpr rfl; tauto
    intro n
    induction n with
    | zero => intro _ hlt; omega
    | succ n ih =>
      intro hn hlt
      by_cases hbase : n = t₀.val
      · have hEq : (⟨n + 1, hn⟩ : Fin (m + 1)) = t₀.succ := Fin.ext (by dsimp; omega)
        rw [hEq]; exact hflip
      · have hne : (⟨n, by omega⟩ : Fin m) ≠ t₀ := fun h => hbase (congrArg Fin.val h)
        have hstep : w (⟨n, by omega⟩ : Fin m).castSucc ∈ S ↔ w (⟨n, by omega⟩ : Fin m).succ ∈ S := by
          by_contra hnot; exact hne ((hcut_iff ⟨n, by omega⟩).mp hnot)
        exact hstep.symm.trans (ih (by omega) (by omega))

set_option maxHeartbeats 600000 in
/-- **Constructor 1 (`pureGroupPlan`)**: Builds a `MarkedGroupPlan` for any pure pentagon (`k = 5`)
or pure hexagon (`k = 6`, with opposite-pair exclusion via `hexagon_excluded_pair_unique`). -/
private noncomputable def pureGroupPlan
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π)
    (hq : 2 ≤ Fintype.card ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    {k : ℕ} (hk : k = 5 ∨ k = 6)
    (hpure : IsPureGroup (B.quotient π) (B.proj π BF.edges) g k) :
    MarkedGroupPlan B o BF π E_exp g := by
  classical
  let J := B.quotient π
  let FJ := B.proj π BF.edges
  let mkG := (J.toSimpleGraph FJ).connectedComponentMk
  let Q := J.quotient mkG
  let Vg := J.compVerts FJ g
  let Vgstar := groupVertsStar E_exp g
  have hQ5 : IsKEdgeConnected Q 5 := group_quotient_fiveEC B o BF π hcp
  have hP : 2 ≤ Fintype.card P := by
    have hle : k ≤ Fintype.card P := by rw [← hpure.1]; exact card_le_univ _
    omega
  have hstr := pure_group_structure B o BF π hcp hq g hk hpure
  have hsubFJ : J.edgesIn Vg ⊆ FJ := hstr.1
  have hcut_k : (J.edgesCut Vg).card = k := hstr.2.1
  let v : Fin k → P := Classical.choose hstr.2.2
  have hv_ex := Classical.choose_spec hstr.2.2
  let e : Fin k → B.Crossing π := Classical.choose hv_ex
  have hve := Classical.choose_spec hv_ex
  have hv_inj : Function.Injective v := hve.1
  have he_inj : Function.Injective e := hve.2.1
  have hv_im : Finset.univ.image v = Vg := hve.2.2.1
  have he_im : Finset.univ.image e = J.edgesIn Vg := hve.2.2.2.1
  have he_ends : ∀ i : Fin k, ({J.u (e i), J.v (e i)} : Finset P) = {v i, v (nextMod (by omega) i)} := hve.2.2.2.2
  -- Unique lift `vc i` of each light vertex `v i`:
  have hvi_Vg : ∀ i : Fin k, v i ∈ Vg := fun i => hv_im ▸ mem_image_of_mem v (mem_univ i)
  have hvi_d3 : ∀ i : Fin k, J.deg Finset.univ (v i) = 3 := fun i => hpure.2 (v i) (hvi_Vg i)
  have hvi_f2 : ∀ i : Fin k, J.deg FJ (v i) = 2 := fun i => light_factor_deg_two B o BF π hcp hP (v i) (hvi_d3 i)
  have hfib_ex : ∀ i : Fin k, ∃ w : E_exp.Vstar, E_exp.Bstar.fiber E_exp.proj (v i) = {w} :=
    fun i => fiber_eq_singleton_of_light E_exp (v i) (hvi_d3 i) (hvi_f2 i)
  let vc : Fin k → E_exp.Vstar := fun i => Classical.choose (hfib_ex i)
  have hvc_fib : ∀ i : Fin k, E_exp.Bstar.fiber E_exp.proj (v i) = {vc i} :=
    fun i => Classical.choose_spec (hfib_ex i)
  have hvc_proj : ∀ i : Fin k, E_exp.proj (vc i) = v i := fun i => by
    have hf : vc i ∈ E_exp.Bstar.fiber E_exp.proj (v i) := (hvc_fib i).symm ▸ mem_singleton_self (vc i)
    exact (mem_filter.mp hf).2
  have hvc_inj : Function.Injective vc := fun i j h => hv_inj ((hvc_proj i).symm.trans ((congrArg E_exp.proj h).trans (hvc_proj j)))
  let ec : Fin k → E_exp.Estar := fun i => (E_exp.embedEdge (e i)).1
  have hec_inj : Function.Injective ec := fun i j h => he_inj (E_exp.embedEdge.injective (Subtype.ext h))
  have hec_ends : ∀ i : Fin k,
      ({E_exp.Bstar.u (ec i), E_exp.Bstar.v (ec i)} : Finset E_exp.Vstar) =
        {vc i, vc (nextMod (by omega) i)} := fun i =>
    embed_pair_of_singletons E_exp (hvc_fib i) (hvc_fib _) (e i) (he_ends i)
  have hvc_Vg : ∀ i : Fin k, vc i ∈ Vgstar := fun i =>
    mem_filter.mpr ⟨mem_univ _, (congrArg mkG (hvc_proj i)).trans (mem_filter.mp (hvi_Vg i)).2⟩
  have hVgstar_eq : Vgstar = Finset.univ.image vc := by
    ext w; simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hw
      have hp : E_exp.proj w ∈ Vg := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
      rw [← hv_im] at hp
      rcases mem_image.mp hp with ⟨i, _, hi⟩
      exact ⟨i, (mem_singleton.mp (hvc_fib i ▸ mem_filter.mpr ⟨mem_univ w, hi.symm⟩)).symm⟩
    · rintro ⟨i, rfl⟩; exact hvc_Vg i
  have hec_Vg : ∀ i : Fin k, ec i ∈ E_exp.Bstar.edgesIn Vgstar := fun i => by
    have hp := hec_ends i
    have hu : E_exp.Bstar.u (ec i) ∈ ({vc i, vc (nextMod (by omega) i)} : Finset _) := hp ▸ by simp
    have hv : E_exp.Bstar.v (ec i) ∈ ({vc i, vc (nextMod (by omega) i)} : Finset _) := hp ▸ by simp
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rcases mem_insert.mp hu with h | h; exact h ▸ hvc_Vg i; exact (mem_singleton.mp h) ▸ hvc_Vg _
    · rcases mem_insert.mp hv with h | h; exact h ▸ hvc_Vg i; exact (mem_singleton.mp h) ▸ hvc_Vg _
  have hedges_eq : E_exp.Bstar.edgesIn Vgstar = Finset.univ.image ec := by
    ext f; simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hf
      obtain ⟨hu, hv⟩ := (mem_filter.mp hf).2
      rw [hVgstar_eq] at hu hv
      rcases mem_image.mp hu with ⟨i, _, hi⟩
      rcases mem_image.mp hv with ⟨j, _, hj⟩
      have hij : i ≠ j := fun h => E_exp.Bstar.loopless f (hi.symm.trans ((congrArg vc h).trans hj))
      have hcr : E_exp.proj (E_exp.Bstar.u f) ≠ E_exp.proj (E_exp.Bstar.v f) := by
        rw [← hi, ← hj, hvc_proj, hvc_proj]; exact fun h => hij (hv_inj h)
      let eJ := E_exp.embedEdge.symm ⟨f, hcr⟩
      have heJ : (E_exp.embedEdge eJ).1 = f := congrArg Subtype.val (E_exp.embedEdge.apply_symm_apply _)
      have heJ_in : eJ ∈ J.edgesIn Vg := by
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · rw [← E_exp.embed_u eJ, heJ, ← hi, hvc_proj]; exact hvi_Vg i
        · rw [← E_exp.embed_v eJ, heJ, ← hj, hvc_proj]; exact hvi_Vg j
      rw [← he_im] at heJ_in
      rcases mem_image.mp heJ_in with ⟨r, _, hr⟩
      exact ⟨r, by dsimp only [ec]; rw [hr, heJ]⟩
    · rintro ⟨i, rfl⟩; exact hec_Vg i
  -- Every `vc i` has 1 exit in `Bstar.edgesCut Vg*`, so `exS.card = (Vg* ∩ S).card`!
  have hlight1 : ∀ w ∈ Vgstar, ((E_exp.Bstar.edgesCut Vgstar).filter fun f =>
      E_exp.Bstar.u f = w ∨ E_exp.Bstar.v f = w).card = 1 := fun w hw => by
    rw [hVgstar_eq] at hw; rcases mem_image.mp hw with ⟨i, _, rfl⟩
    exact light_unique_exit E_exp g hsubFJ (hvi_Vg i) (hvi_d3 i) (hvi_f2 i) (hvc_fib i)
  -- For `k = 6`, define the consecutive 3-exit subset `tripleQ j` for `j : Fin 6`, and decide if ANY is a separator triple!
  let tripleQ (hk6 : k = 6) (j : Fin 6) : Finset (J.Crossing mkG) :=
    (Q.starAt g).filter fun eQ =>
      let j1 : Fin 6 := ⟨(j.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
      let j2 : Fin 6 := ⟨(j.val + 2) % 6, Nat.mod_lt _ (by omega)⟩
      J.u eQ.1 ∈ ({v (Fin.cast hk6.symm j), v (Fin.cast hk6.symm j1), v (Fin.cast hk6.symm j2)} : Finset P) ∨
      J.v eQ.1 ∈ ({v (Fin.cast hk6.symm j), v (Fin.cast hk6.symm j1), v (Fin.cast hk6.symm j2)} : Finset P)
  let elig : List ℕ :=
    if hk6 : k = 6 then
      if hex : ∃ j : Fin 6, IsHexSeparatorTriple Q g (tripleQ hk6 j) then
        let r₀ := ((Classical.choose hex).val + 2) % 6
        if r₀ % 3 = 0 then [1, 2, 4, 5]
        else if r₀ % 3 = 1 then [0, 2, 3, 5]
        else [0, 1, 3, 4]
      else [0, 1, 2, 3, 4, 5]
    else [0, 1, 2, 3, 4]
  -- Helper: recover the unique cycle index `r : Fin k` for `f ∈ eligEdges`:
  have hrec : ∀ f ∈ (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image ec,
      ∃ r : Fin k, r.val ∈ elig ∧ ec r = f := fun f hf => by
    rcases mem_image.mp hf with ⟨r, hr, hrf⟩
    exact ⟨r, (mem_filter.mp hr).2, hrf⟩
  let idxOf (f : E_exp.Estar) (hf : f ∈ (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image ec) : Fin k :=
    Classical.choose (hrec f hf)
  have hidx_elig : ∀ f hf, (idxOf f hf).val ∈ elig := fun f hf => (Classical.choose_spec (hrec f hf)).1
  have hidx_ec : ∀ f hf, ec (idxOf f hf) = f := fun f hf => (Classical.choose_spec (hrec f hf)).2
  let assignEnd (f : E_exp.Estar) (hf : f ∈ (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image ec)
      (endV : E_exp.Vstar) : E_exp.Vstar :=
    let r := idxOf f hf
    if endV = vc r then vc (prevMod (by omega) r) else vc (nextMod (by omega) (nextMod (by omega) r))
  -- Build the `MarkedGroupPlan`!
  refine {
    k := k
    hk := Or.inr hk
    vc := vc
    ec := ec
    vc_inj := hvc_inj
    ec_inj := hec_inj
    ec_ends := hec_ends
    vc_in_Vg := hvc_Vg
    ec_in_Vg := hec_Vg
    chordless_Bstar := by rw [← hVgstar_eq]; exact hedges_eq
    rem_has_exit := fun w hw hnot => absurd (hVgstar_eq ▸ hw) hnot
    elig := elig
    elig_nodup := by dsimp only [elig]; split_ifs <;> decide
    elig_ne := by dsimp only [elig]; split_ifs <;> decide
    elig_lt := fun i hi => by
      dsimp only [elig] at hi
      split_ifs at hi with hk6
      · subst hk6; revert i hi; decide
      · subst hk6; revert i hi; decide
      · subst hk6; revert i hi; decide
      · subst hk6; revert i hi; decide
      · have hk5 : k = 5 := hk.resolve_right hk6
        subst hk5; revert i hi; decide
    elig_bal6 := fun hk6 => by dsimp only [elig]; simp only [hk6, ↓reduceDIte]; split_ifs <;> decide
    loss_bound := by
      dsimp only [elig]
      rcases hk with rfl | rfl
      · have hnot6 : ¬ IsPureGroup (B.quotient π) (B.proj π BF.edges) g 6 := fun h6 => by
          have h1 := hpure.1; have h2 := h6.1; omega
        simp only [show ¬ (5 = 6) by decide, ↓reduceDIte, hnot6, ↓reduceIte]
        rw [loss_table_pentagon]; norm_num
      · have hp6 : IsPureGroup (B.quotient π) (B.proj π BF.edges) g 6 := hpure
        simp only [↓reduceDIte, hp6, ↓reduceIte]
        split_ifs with hex h0 h1
        · rw [loss_table_hexagon_excl03]; norm_num
        · rw [loss_table_hexagon_excl14]; norm_num
        · rw [loss_table_hexagon_excl25]; norm_num
        · rw [loss_table_hexagon_all]; norm_num
    exits_card := by rcases hk with rfl | rfl <;> [exact Or.inl hcut_k; exact Or.inr hcut_k]
    conn_minus := fun f hf x hx y hy => by
      let r := idxOf f hf
      have hrf : ec r = f := hidx_ec f hf
      let wPath (t : ℕ) : E_exp.Vstar := vc ⟨(r.val + 1 + t) % k, Nat.mod_lt _ (by omega)⟩
      have hreach_path : ∀ t : ℕ, t < k →
          (E_exp.Bstar.toSimpleGraph ((E_exp.Bstar.edgesIn Vgstar).erase f)).Reachable (wPath 0) (wPath t) := by
        intro t
        induction t with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ t ih =>
          intro hlt
          let idx : Fin k := ⟨(r.val + 1 + t) % k, Nat.mod_lt _ (by omega)⟩
          have hidx_ne : idx ≠ r := fun h => by
            have hv := congrArg Fin.val h; dsimp only [idx] at hv
            have : (r.val + 1 + t) % k ≠ r.val := by rcases hk with rfl | rfl <;> omega
            exact this hv
          have hec_mem : ec idx ∈ (E_exp.Bstar.edgesIn Vgstar).erase f :=
            mem_erase.mpr ⟨fun h => hidx_ne (hec_inj (h.trans hrf.symm)), hec_Vg idx⟩
          have hnx_eq : nextMod (by omega) idx = ⟨(r.val + 1 + (t + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp only [nextMod, idx]; rcases hk with rfl | rfl <;> omega
          have hadj : (E_exp.Bstar.toSimpleGraph ((E_exp.Bstar.edgesIn Vgstar).erase f)).Adj (wPath t) (wPath (t + 1)) := by
            have hp := hec_ends idx
            rw [hnx_eq] at hp
            have hu : E_exp.Bstar.u (ec idx) ∈ ({wPath t, wPath (t + 1)} : Finset _) := hp ▸ by simp
            have hv : E_exp.Bstar.v (ec idx) ∈ ({wPath t, wPath (t + 1)} : Finset _) := hp ▸ by simp
            refine ⟨ec idx, hec_mem, ?_⟩
            rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
            · exact absurd (h1.trans h2.symm) (E_exp.Bstar.loopless _)
            · exact Or.inl ⟨h1, mem_singleton.mp h2⟩
            · exact Or.inr ⟨mem_singleton.mp h1, h2⟩
            · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) (E_exp.Bstar.loopless _)
          exact (ih (by omega)).trans hadj.reachable
      have hto_start : ∀ z ∈ Vgstar,
          (E_exp.Bstar.toSimpleGraph ((E_exp.Bstar.edgesIn Vgstar).erase f)).Reachable (wPath 0) z := by
        intro z hz; rw [hVgstar_eq] at hz
        rcases mem_image.mp hz with ⟨i, _, rfl⟩
        let t := (i.val + k - (r.val + 1) % k) % k
        have ht_lt : t < k := Nat.mod_lt _ (by omega)
        have hw_eq : wPath t = vc i := by
          dsimp only [wPath]; congr 1; ext; dsimp only [t]; rcases hk with rfl | rfl <;> omega
        rw [← hw_eq]; exact hreach_path t ht_lt
      exact (hto_start x hx).symm.trans (hto_start y hy)
    assign_u := fun f hf => assignEnd f hf (E_exp.Bstar.u f)
    assign_v := fun f hf => assignEnd f hf (E_exp.Bstar.v f)
    assign_spec := fun f hf => by
      let r := idxOf f hf
      have hrf : ec r = f := hidx_ec f hf
      have hpf : ({E_exp.Bstar.u f, E_exp.Bstar.v f} : Finset E_exp.Vstar) =
          {vc r, vc (nextMod (by omega) r)} := hrf ▸ hec_ends r
      have hnx1 := nextMod_val_eq (by omega) r
      have hnx2 := nextMod_val_eq (by omega) (nextMod (by omega) r)
      have hpr1 := prevMod_val_eq (by omega) r
      have hne_pr_r : prevMod (by omega) r ≠ r := fun h => by have := congrArg Fin.val h; split_ifs at hpr1 <;> omega
      have hne_pr_nx : prevMod (by omega) r ≠ nextMod (by omega) r := fun h => by have := congrArg Fin.val h; split_ifs at hpr1 hnx1 <;> omega
      have hne_nx2_r : nextMod (by omega) (nextMod (by omega) r) ≠ r := fun h => by have := congrArg Fin.val h; split_ifs at hnx1 hnx2 <;> omega
      have hne_nx2_nx : nextMod (by omega) (nextMod (by omega) r) ≠ nextMod (by omega) r := fun h => by have := congrArg Fin.val h; split_ifs at hnx1 hnx2 <;> omega
      have hne_nx_r : nextMod (by omega) r ≠ r := fun h => by have := congrArg Fin.val h; split_ifs at hnx1 <;> omega
      have hnx_pr : nextMod (by omega) (prevMod (by omega) r) = r := by
        ext; have h2 := nextMod_val_eq (by omega) (prevMod (by omega) r); split_ifs at hpr1 h2 <;> omega
      have hend_cases : (E_exp.Bstar.u f = vc r ∧ E_exp.Bstar.v f = vc (nextMod (by omega) r)) ∨
          (E_exp.Bstar.u f = vc (nextMod (by omega) r) ∧ E_exp.Bstar.v f = vc r) := by
        have hu : E_exp.Bstar.u f ∈ ({vc r, vc (nextMod (by omega) r)} : Finset _) := hpf ▸ by simp
        have hv : E_exp.Bstar.v f ∈ ({vc r, vc (nextMod (by omega) r)} : Finset _) := hpf ▸ by simp
        rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
        · exact absurd (h1.trans h2.symm) (E_exp.Bstar.loopless _)
        · exact Or.inl ⟨h1, mem_singleton.mp h2⟩
        · exact Or.inr ⟨mem_singleton.mp h1, h2⟩
        · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) (E_exp.Bstar.loopless _)
      have hAE1 : assignEnd f hf (vc r) = vc (prevMod (by omega) r) := by
        change (if vc r = vc r then _ else _) = _; simp [r]
      have hne_vc : vc (nextMod (by omega) r) ≠ vc r := fun h => hne_nx_r (hvc_inj h)
      have hAE2 : assignEnd f hf (vc (nextMod (by omega) r)) = vc (nextMod (by omega) (nextMod (by omega) r)) := by
        change (if vc (nextMod (by omega) r) = vc r then _ else _) = _; simp [hne_vc, r]
      have haux : ∀ w ∈ ({vc r, vc (nextMod (by omega) r)} : Finset E_exp.Vstar),
          assignEnd f hf w ∈ Vgstar ∧
          assignEnd f hf w ≠ vc r ∧ assignEnd f hf w ≠ vc (nextMod (by omega) r) ∧
          ∃ e' ∈ (E_exp.Bstar.edgesIn Vgstar).erase f,
            ({E_exp.Bstar.u e', E_exp.Bstar.v e'} : Finset E_exp.Vstar) = {w, assignEnd f hf w} := by
        intro w hw; rcases mem_insert.mp hw with rfl | hw
        · rw [hAE1]
          refine ⟨hvc_Vg _, fun h => hne_pr_r (hvc_inj h), fun h => hne_pr_nx (hvc_inj h),
            ec (prevMod (by omega) r), mem_erase.mpr ⟨fun h => hne_pr_r (hec_inj (h.trans hrf.symm)), hec_Vg _⟩, ?_⟩
          rw [hec_ends, hnx_pr, Finset.pair_comm]
        · rw [mem_singleton.mp hw, hAE2]
          refine ⟨hvc_Vg _, fun h => hne_nx2_r (hvc_inj h), fun h => hne_nx2_nx (hvc_inj h),
            ec (nextMod (by omega) r), mem_erase.mpr ⟨fun h => hne_nx_r (hec_inj (h.trans hrf.symm)), hec_Vg _⟩, ?_⟩
          rw [hec_ends]
      rcases hend_cases with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have h1 := haux (E_exp.Bstar.u f) (hu ▸ by simp)
        have h2 := haux (E_exp.Bstar.v f) (hv ▸ by simp)
        exact ⟨h1.1, h2.1, hu.symm ▸ h1.2.1, hv.symm ▸ h1.2.2.1, hu.symm ▸ h2.2.1, hv.symm ▸ h2.2.2.1, h1.2.2.2, h2.2.2.2⟩
      · have h1 := haux (E_exp.Bstar.u f) (hu ▸ by simp)
        have h2 := haux (E_exp.Bstar.v f) (hv ▸ by simp)
        exact ⟨h1.1, h2.1, hu.symm ▸ h1.2.2.1, hv.symm ▸ h1.2.1, hu.symm ▸ h2.2.2.1, hv.symm ▸ h2.2.1, h1.2.2.2, h2.2.2.2⟩
    cut_props := fun f hf S hne1 hne2 hnu hnv => by
      let r := idxOf f hf
      have hrf : ec r = f := hidx_ec f hf
      have hrelig : r.val ∈ elig := hidx_elig f hf
      let exS := (E_exp.Bstar.edgesCut Vgstar).filter fun e =>
        (E_exp.Bstar.u e ∈ Vgstar ∧ E_exp.Bstar.u e ∈ S) ∨
        (E_exp.Bstar.v e ∈ Vgstar ∧ E_exp.Bstar.v e ∈ S)
      let exT := E_exp.Bstar.edgesCut Vgstar \ exS
      -- Exit counts equal vertex counts in `Vg*`!
      have hcnt := card_exS_eq_light_count E_exp g Vgstar Subset.rfl hlight1 (fun _ hw hnot => absurd hw hnot) S
      have hexS_card : exS.card = (Vgstar ∩ S).card := hcnt.1
      have hexT_card : exT.card = (Vgstar \ S).card := hcnt.2.1
      -- Parameterize the path `C - f` of length `m = k - 1`!
      let m := k - 1
      have hmk : m + 1 = k := by omega
      let idxP (t : Fin (m + 1)) : Fin k := ⟨(r.val + 1 + t.val) % k, Nat.mod_lt _ (by omega)⟩
      let wP (t : Fin (m + 1)) : E_exp.Vstar := vc (idxP t)
      let eP (t : Fin m) : E_exp.Estar := ec (idxP t.castSucc)
      have hidxP_inj : Function.Injective idxP := fun a b h => by
        have hv := congrArg Fin.val h; dsimp only [idxP] at hv; ext
        have hm1 : a.val < k := by omega
        have hm2 : b.val < k := by omega
        rcases hk with hk' | hk' <;> (simp only [hk'] at hv hm1 hm2 ⊢; omega)
      have hwP_inj : Function.Injective wP := fun a b h => hidxP_inj (hvc_inj h)
      have heP_inj : Function.Injective eP := fun a b h => Fin.castSucc_injective m (hidxP_inj (hec_inj h))
      have heP_ends : ∀ t : Fin m, ({E_exp.Bstar.u (eP t), E_exp.Bstar.v (eP t)} : Finset E_exp.Vstar) =
          {wP t.castSucc, wP t.succ} := fun t => by
        have h1 := hec_ends (idxP t.castSucc)
        have hnx : nextMod (by omega) (idxP t.castSucc) = idxP t.succ := by
          ext; dsimp only [nextMod, idxP]; simp only [Fin.val_castSucc, Fin.val_succ]
          rcases hk with hk' | hk' <;> (simp only [hk']; omega)
        rw [hnx] at h1; exact h1
      -- `(edgesIn Vg*).erase f` is EXACTLY `univ.image eP`!
      have her_eq : (E_exp.Bstar.edgesIn Vgstar).erase f = Finset.univ.image eP := by
        rw [hedges_eq, ← hrf]; ext x
        simp only [mem_erase, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨hne, ⟨i, rfl⟩⟩
          have hir : i ≠ r := fun h => hne (congrArg ec h)
          let tval := (i.val + k - (r.val + 1) % k) % k
          have htlt : tval < m := by
            have h1 : tval < k := Nat.mod_lt _ (by omega)
            have hne_last : tval ≠ k - 1 := by
              intro h; apply hir; ext; dsimp only [tval] at h
              have hi := i.isLt; have hr := r.isLt
              rcases hk with hk' | hk' <;> (simp only [hk'] at h hi hr ⊢; omega)
            omega
          refine ⟨⟨tval, htlt⟩, ?_⟩
          dsimp only [eP]; congr 1; ext; dsimp only [idxP, tval]; simp only [Fin.val_castSucc]
          have hi := i.isLt; have hr := r.isLt
          rcases hk with hk' | hk' <;> (simp only [hk'] at hi hr ⊢; omega)
        · rintro ⟨t, rfl⟩
          refine ⟨fun h => ?_, ⟨idxP t.castSucc, rfl⟩⟩
          have heq := congrArg Fin.val (hec_inj h); dsimp only [idxP] at heq; simp only [Fin.val_castSucc] at heq
          have ht := t.isLt; have hr := r.isLt
          rcases hk with hk' | hk' <;> (simp only [hk'] at heq ht hr m ⊢; omega)
      have hIcut_eq : ((E_exp.Bstar.edgesIn Vgstar).erase f ∩ E_exp.Bstar.edgesCut S).card =
          (Finset.univ.filter fun t : Fin m => eP t ∈ E_exp.Bstar.edgesCut S).card := by
        rw [her_eq]
        refine (Finset.card_bij (fun t _ => eP t) ?_ (fun _ _ _ _ h => heP_inj h) ?_).symm
        · intro t ht; exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ t), (mem_filter.mp ht).2⟩
        · intro x hx
          obtain ⟨him, hcut⟩ := mem_inter.mp hx
          rcases mem_image.mp him with ⟨t, _, rfl⟩
          exact ⟨t, mem_filter.mpr ⟨mem_univ t, hcut⟩, rfl⟩
      -- Normalization at the two ends of the path: `wP 0 ∈ S ↔ wP 1 ∈ S` and `wP (m-1) ∈ S ↔ wP m ∈ S`!
      have hpf : ({E_exp.Bstar.u f, E_exp.Bstar.v f} : Finset E_exp.Vstar) =
          {vc r, vc (nextMod (by omega) r)} :=
        (congrArg (fun x => ({E_exp.Bstar.u x, E_exp.Bstar.v x} : Finset E_exp.Vstar)) hrf.symm).trans (hec_ends r)
      have hne_vc : vc (nextMod (by omega) r) ≠ vc r := fun h => by
        have h1 := congrArg Fin.val (hvc_inj h)
        have h2 : (nextMod (by omega) r).val = (r.val + 1) % k := rfl
        have hr := r.isLt
        rcases hk with hk' | hk' <;> (simp only [hk'] at h1 h2 hr; omega)
      have hAE1 : assignEnd f hf (vc r) = vc (prevMod (by omega) r) := by
        change (if vc r = vc r then _ else _) = _; simp [r]
      have hAE2 : assignEnd f hf (vc (nextMod (by omega) r)) = vc (nextMod (by omega) (nextMod (by omega) r)) := by
        change (if vc (nextMod (by omega) r) = vc r then _ else _) = _; simp [hne_vc, r]
      have hnorm_end0 : wP 0 ∈ S ↔ wP ⟨1, by omega⟩ ∈ S := by
        have h0 : wP 0 = vc (nextMod (by omega) r) := by
          dsimp only [wP]; congr 1
        have h1 : wP ⟨1, by omega⟩ = vc (nextMod (by omega) (nextMod (by omega) r)) := by
          dsimp only [wP]; congr 1; ext; dsimp only [idxP, nextMod]
          have hr := r.isLt; rcases hk with hk' | hk' <;> (simp only [hk'] at hr ⊢; omega)
        have hm : vc (nextMod (by omega) r) ∈ ({E_exp.Bstar.u f, E_exp.Bstar.v f} : Finset _) := hpf.symm ▸ by simp
        rw [h0, h1]
        rcases mem_insert.mp hm with hu | hv
        · rw [← hu] at hnu; rw [hAE2] at hnu; exact hnu
        · have hv' := mem_singleton.mp hv; rw [← hv'] at hnv; rw [hAE2] at hnv; exact hnv
      have hnorm_end1 : wP ⟨m, by omega⟩ ∈ S ↔ wP ⟨m - 1, by omega⟩ ∈ S := by
        have hm0 : wP ⟨m, by omega⟩ = vc r := by
          dsimp only [wP]; congr 1; ext; dsimp only [idxP]
          have hr := r.isLt; rcases hk with hk' | hk' <;> (simp only [hk'] at hr m ⊢; omega)
        have hm1 : wP ⟨m - 1, by omega⟩ = vc (prevMod (by omega) r) := by
          dsimp only [wP]; congr 1; ext; dsimp only [idxP, prevMod]
          have hr := r.isLt; rcases hk with hk' | hk' <;> (simp only [hk'] at hr m ⊢; omega)
        have hm : vc r ∈ ({E_exp.Bstar.u f, E_exp.Bstar.v f} : Finset _) := hpf.symm ▸ by simp
        rw [hm0, hm1]
        rcases mem_insert.mp hm with hu | hv
        · rw [← hu] at hnu; rw [hAE1] at hnu; exact hnu
        · have hv' := mem_singleton.mp hv; rw [← hv'] at hnv; rw [hAE1] at hnv; exact hnv
      -- Helper: for any `I_cut = 1`, get the cut index `t₀ : Fin m` with `1 ≤ t₀.val ≤ m - 2`!
      have hsplit1 : ((E_exp.Bstar.edgesIn Vgstar).erase f ∩ E_exp.Bstar.edgesCut S).card = 1 →
          ∃ t₀ : Fin m, 1 ≤ t₀.val ∧ t₀.val ≤ m - 2 ∧
            (∀ j : Fin (m + 1), j.val ≤ t₀.val → (wP j ∈ S ↔ wP 0 ∈ S)) ∧
            (∀ j : Fin (m + 1), t₀.val < j.val → (wP j ∈ S ↔ wP 0 ∉ S)) ∧
            (Vgstar ∩ S).card = (if wP 0 ∈ S then t₀.val + 1 else k - (t₀.val + 1)) ∧
            (Vgstar \ S).card = (if wP 0 ∈ S then k - (t₀.val + 1) else t₀.val + 1) := by
        intro hI1
        rw [hIcut_eq] at hI1
        obtain ⟨t₀, hpre, hsuf⟩ := path_cut_one_split E_exp.Bstar S wP eP heP_ends hI1
        have ht0_ge1 : 1 ≤ t₀.val := by
          by_contra h0; have hz : t₀.val = 0 := by omega
          have h1 := hsuf ⟨1, by omega⟩ (by dsimp; omega)
          by_cases hw0 : wP 0 ∈ S
          · exact (h1.mp (hnorm_end0.mp hw0)) hw0
          · exact hw0 (hnorm_end0.mpr (h1.mpr hw0))
        have ht0_le : t₀.val ≤ m - 2 := by
          by_contra hhi; have hlast : t₀.val = m - 1 := by omega
          have h1 := hpre ⟨m - 1, by omega⟩ (by dsimp; omega)
          have h2 := hsuf ⟨m, by omega⟩ (by dsimp; omega)
          by_cases hw0 : wP 0 ∈ S
          · exact (h2.mp (hnorm_end1.mpr (h1.mpr hw0))) hw0
          · exact hw0 (h1.mp (hnorm_end1.mp (h2.mpr hw0)))
        -- Compute `(Vg* ∩ S).card` and `(Vg* \ S).card` via bijection with `Fin (m + 1)`!
        have hwP_im : Finset.univ.image wP = Vgstar := by
          rw [hVgstar_eq]; ext z; simp only [mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨t, rfl⟩; exact ⟨idxP t, rfl⟩
          · rintro ⟨i, rfl⟩
            refine ⟨⟨(i.val + k - (r.val + 1) % k) % k, by have := Nat.mod_lt (i.val + k - (r.val + 1) % k) (show 0 < k by omega); omega⟩, ?_⟩
            dsimp only [wP]; congr 1; ext; dsimp only [idxP]
            have hi := i.isLt; have hr := r.isLt; rcases hk with hk' | hk' <;> (simp only [hk'] at hi hr ⊢; omega)
        have hcard_pre : (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ t₀.val).card = t₀.val + 1 := by
          have hbij : (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ t₀.val).card = (Finset.range (t₀.val + 1)).card :=
            Finset.card_bij (fun j _ => j.val)
              (fun j hj => Finset.mem_range.mpr (by have := (mem_filter.mp hj).2; omega))
              (fun _ _ _ _ h => Fin.ext h)
              (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
                mem_filter.mpr ⟨mem_univ _, by have := Finset.mem_range.mp hn; dsimp; omega⟩, rfl⟩)
          rw [hbij, Finset.card_range]
        have hcard_suf : (Finset.univ.filter fun j : Fin (m + 1) => t₀.val < j.val).card = k - (t₀.val + 1) := by
          have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 1))))
            (p := fun j : Fin (m + 1) => j.val ≤ t₀.val)
          have hneg : (Finset.univ.filter fun j : Fin (m + 1) => ¬ j.val ≤ t₀.val) =
              Finset.univ.filter fun j : Fin (m + 1) => t₀.val < j.val := by
            ext j; simp [not_le]
          rw [hneg, hcard_pre, card_univ, Fintype.card_fin] at hpart; omega
        have hcard_S : (Vgstar ∩ S).card = (Finset.univ.filter fun j : Fin (m + 1) => wP j ∈ S).card := by
          rw [← hwP_im]
          refine (Finset.card_bij (fun j _ => wP j) ?_ (fun _ _ _ _ h => hwP_inj h) ?_).symm
          · intro j hj; exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ j), (mem_filter.mp hj).2⟩
          · intro z hz; obtain ⟨him, hzS⟩ := mem_inter.mp hz
            rcases mem_image.mp him with ⟨j, _, rfl⟩
            exact ⟨j, mem_filter.mpr ⟨mem_univ j, hzS⟩, rfl⟩
        have hcard_T : (Vgstar \ S).card = (Finset.univ.filter fun j : Fin (m + 1) => wP j ∉ S).card := by
          rw [← hwP_im]
          refine (Finset.card_bij (fun j _ => wP j) ?_ (fun _ _ _ _ h => hwP_inj h) ?_).symm
          · intro j hj; exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ j), (mem_filter.mp hj).2⟩
          · intro z hz; obtain ⟨him, hzS⟩ := mem_sdiff.mp hz
            rcases mem_image.mp him with ⟨j, _, rfl⟩
            exact ⟨j, mem_filter.mpr ⟨mem_univ j, hzS⟩, rfl⟩
        refine ⟨t₀, ht0_ge1, ht0_le, hpre, hsuf, ?_, ?_⟩
        · rw [hcard_S]; split_ifs with h0
          · rw [← hcard_pre]; congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
            constructor
            · intro hj; by_contra hgt; exact ((hsuf j (by omega)).mp hj) h0
            · intro hle; exact (hpre j hle).mpr h0
          · rw [← hcard_suf]; congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
            constructor
            · intro hj; by_contra hle; exact h0 ((hpre j (by omega)).mp hj)
            · intro hgt; exact (hsuf j hgt).mpr h0
        · rw [hcard_T]; split_ifs with h0
          · rw [← hcard_suf]; congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
            constructor
            · intro hj; by_contra hle; exact hj ((hpre j (by omega)).mpr h0)
            · intro hgt; exact fun hjS => ((hsuf j hgt).mp hjS) h0
          · rw [← hcard_pre]; congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
            constructor
            · intro hj; by_contra hgt; exact hj ((hsuf j (by omega)).mpr h0)
            · intro hle; exact mt (hpre j hle).mp h0
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- (L1) `I_cut = 1 → 2 ≤ exS.card ∧ 2 ≤ exT.card`
        intro hI1
        obtain ⟨t₀, hge1, hle, _, _, hS, hT⟩ := hsplit1 hI1
        rw [hexS_card, hexT_card, hS, hT]; split_ifs <;> omega
      · -- (L2) `I_cut = 2 → 1 ≤ exS.card ∧ 1 ≤ exT.card`
        intro _
        rw [hexS_card, hexT_card]
        exact ⟨card_pos.mpr hne1, card_pos.mpr hne2⟩
      · -- (L3a) `I_cut = 1 ∧ exS.card = 2 →` 2 consecutive lights along `FJ` emit `exS`!
        intro hI1 hex2
        obtain ⟨t₀, hge1, hle, hpre, hsuf, hS, _⟩ := hsplit1 hI1
        rw [hexS_card, hS] at hex2
        by_cases h0 : wP 0 ∈ S
        · simp only [h0, ↓reduceIte] at hex2
          have ht0_1 : t₀.val = 1 := by omega
          have hS_sub : ∀ w ∈ Vgstar ∩ S, E_exp.proj w ∈ ({v (idxP 0), v (idxP ⟨1, by omega⟩)} : Finset P) := by
            intro w hw
            obtain ⟨hwV, hwS⟩ := mem_inter.mp hw
            rw [hVgstar_eq] at hwV; rcases mem_image.mp hwV with ⟨i, _, rfl⟩
            let j : Fin (m + 1) := ⟨(i.val + k - (r.val + 1) % k) % k, by have := Nat.mod_lt (i.val + k - (r.val + 1) % k) (show 0 < k by omega); omega⟩
            have hwj : wP j = vc i := by
              dsimp only [wP]; congr 1; ext; dsimp only [idxP, j]
              have hi := i.isLt; have hr := r.isLt; rcases hk with hk' | hk' <;> (simp only [hk'] at hi hr ⊢; omega)
            have hjle : j.val ≤ 1 := by by_contra hgt; exact ((hsuf j (by omega)).mp (hwj.symm ▸ hwS)) h0
            rw [hvc_proj]
            have hji : idxP j = i := hvc_inj hwj
            rw [← hji]
            by_cases hj0 : j.val = 0
            · exact (Fin.ext hj0 : j = 0) ▸ by simp
            · have hj1 : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hj1]; simp
          have hnx0 : nextMod (by omega) (idxP 0) = idxP ⟨1, by omega⟩ := by
            ext; dsimp only [nextMod, idxP]; simp only [Fin.val_zero, add_zero]
            have hr := r.isLt; rcases hk with hk' | hk' <;> (simp only [hk'] at hr ⊢; omega)
          refine ⟨v (idxP 0), v (idxP ⟨1, by omega⟩), e (idxP 0),
            fun h => by have := congrArg Fin.val (hidxP_inj (hv_inj h)); dsimp at this; omega,
            hvi_Vg _, hvi_Vg _, hvi_d3 _, hvi_d3 _,
            hsubFJ (he_im ▸ mem_image_of_mem _ (mem_univ _)), by rw [he_ends, hnx0],
            fun f' hf' => by
              obtain ⟨w, hw, hinc⟩ := hcnt.2.2 f' hf'
              rcases hinc with hu | hv
              · left; rw [hu]; exact hS_sub w hw
              · right; rw [hv]; exact hS_sub w hw⟩
        · simp only [h0, ↓reduceIte] at hex2
          have ht0_eq : t₀.val = m - 2 := by omega
          have hS_sub : ∀ w ∈ Vgstar ∩ S, E_exp.proj w ∈ ({v (idxP ⟨m - 1, by omega⟩), v (idxP ⟨m, by omega⟩)} : Finset P) := by
            intro w hw
            obtain ⟨hwV, hwS⟩ := mem_inter.mp hw
            rw [hVgstar_eq] at hwV; rcases mem_image.mp hwV with ⟨i, _, rfl⟩
            let j : Fin (m + 1) := ⟨(i.val + k - (r.val + 1) % k) % k, by have := Nat.mod_lt (i.val + k - (r.val + 1) % k) (show 0 < k by omega); omega⟩
            have hwj : wP j = vc i := by
              dsimp only [wP]; congr 1; ext; dsimp only [idxP, j]
              have hi := i.isLt; have hr := r.isLt; rcases hk with hk' | hk' <;> (simp only [hk'] at hi hr ⊢; omega)
            have hjgt : m - 2 < j.val := by by_contra hle'; exact h0 ((hpre j (by omega)).mp (hwj.symm ▸ hwS))
            rw [hvc_proj]
            have hji : idxP j = i := hvc_inj hwj
            rw [← hji]
            by_cases hjm : j.val = m - 1
            · have hje : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hje]; simp
            · have hje : j = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hje]; simp
          have hnxm : nextMod (by omega) (idxP ⟨m - 1, by omega⟩) = idxP ⟨m, by omega⟩ := by
            ext; dsimp only [nextMod, idxP]
            have hr := r.isLt; rcases hk with hk' | hk' <;> (simp only [hk'] at hr m ⊢; omega)
          refine ⟨v (idxP ⟨m - 1, by omega⟩), v (idxP ⟨m, by omega⟩), e (idxP ⟨m - 1, by omega⟩),
            fun h => by have := congrArg Fin.val (hidxP_inj (hv_inj h)); dsimp at this; omega,
            hvi_Vg _, hvi_Vg _, hvi_d3 _, hvi_d3 _,
            hsubFJ (he_im ▸ mem_image_of_mem _ (mem_univ _)), by rw [he_ends, hnxm],
            fun f' hf' => by
              obtain ⟨w, hw, hinc⟩ := hcnt.2.2 f' hf'
              rcases hinc with hu | hv
              · left; rw [hu]; exact hS_sub w hw
              · right; rw [hv]; exact hS_sub w hw⟩
      · -- (L3b) `I_cut = 1 ∧ exS.card = 3 →` 3-vertex light path AND (if `k = 6`) NOT `IsHexSeparatorTriple`!
        intro hI1 hex3
        obtain ⟨t₀, hge1, hle, hpre, hsuf, hS, _⟩ := hsplit1 hI1
        rw [hexS_card, hS] at hex3
        -- Determine the starting offset `start : ℕ` (`0` if `wP 0 ∈ S`, else `k - 3`) of the 3-vertex arc!
        have h3arc : ∃ (st : ℕ) (hst : st = 0 ∨ st = k - 3),
            ∀ w ∈ Vgstar, (w ∈ S ↔ ∃ a : Fin 3, w = wP ⟨st + a.val, by rcases hst with rfl | rfl <;> omega⟩) := by
          by_cases h0 : wP 0 ∈ S
          · simp only [h0, ↓reduceIte] at hex3
            have ht0_2 : t₀.val = 2 := by omega
            refine ⟨0, Or.inl rfl, fun w hw => ?_⟩
            rw [hVgstar_eq] at hw; rcases mem_image.mp hw with ⟨i, _, rfl⟩
            let j : Fin (m + 1) := ⟨(i.val + k - (r.val + 1) % k) % k, by have := Nat.mod_lt (i.val + k - (r.val + 1) % k) (show 0 < k by omega); omega⟩
            have hwj : wP j = vc i := by
              dsimp only [wP]; congr 1; ext; dsimp only [idxP, j]
              have hi := i.isLt; have hr := r.isLt; rcases hk with hk' | hk' <;> (simp only [hk'] at hi hr ⊢; omega)
            constructor
            · intro hwS
              have hjle : j.val ≤ 2 := by by_contra hgt; exact ((hsuf j (by omega)).mp (hwj.symm ▸ hwS)) h0
              exact ⟨⟨j.val, by omega⟩, hwj.symm.trans (by congr 1; ext; dsimp; omega)⟩
            · rintro ⟨a, ha⟩
              rw [ha]; exact (hpre ⟨0 + a.val, by omega⟩ (by dsimp; omega)).mpr h0
          · simp only [h0, ↓reduceIte] at hex3
            have ht0_eq : t₀.val = k - 4 := by omega
            refine ⟨k - 3, Or.inr rfl, fun w hw => ?_⟩
            rw [hVgstar_eq] at hw; rcases mem_image.mp hw with ⟨i, _, rfl⟩
            let j : Fin (m + 1) := ⟨(i.val + k - (r.val + 1) % k) % k, by have := Nat.mod_lt (i.val + k - (r.val + 1) % k) (show 0 < k by omega); omega⟩
            have hwj : wP j = vc i := by
              dsimp only [wP]; congr 1; ext; dsimp only [idxP, j]
              have hi := i.isLt; have hr := r.isLt; rcases hk with hk' | hk' <;> (simp only [hk'] at hi hr ⊢; omega)
            constructor
            · intro hwS
              have hjgt : k - 4 < j.val := by by_contra hle'; exact h0 ((hpre j (by omega)).mp (hwj.symm ▸ hwS))
              exact ⟨⟨j.val - (k - 3), by omega⟩, hwj.symm.trans (by congr 1; ext; dsimp; omega)⟩
            · rintro ⟨a, ha⟩
              rw [ha]; exact (hsuf ⟨k - 3 + a.val, by omega⟩ (by dsimp; omega)).mpr h0
        obtain ⟨st, hst0, hS_iff⟩ := h3arc
        have hst_bound : st + 2 < m + 1 := by rcases hst0 with rfl | rfl <;> omega
        let p3 : Fin 3 → P := fun a => v (idxP ⟨st + a.val, by omega⟩)
        have hp3_inj : Function.Injective p3 := fun a b h => by
          have := congrArg Fin.val (hidxP_inj (hv_inj h)); dsimp at this; ext; omega
        have hnx01 : nextMod (by omega) (idxP ⟨st + 0, by omega⟩) = idxP ⟨st + 1, by omega⟩ := by
          ext; dsimp only [nextMod, idxP]
          have hr := r.isLt; rcases hk with hk' | hk' <;> (simp only [hk'] at hr hst0 ⊢; omega)
        have hnx12 : nextMod (by omega) (idxP ⟨st + 1, by omega⟩) = idxP ⟨st + 2, by omega⟩ := by
          ext; dsimp only [nextMod, idxP]
          have hr := r.isLt; rcases hk with hk' | hk' <;> (simp only [hk'] at hr hst0 ⊢; omega)
        constructor
        · refine ⟨p3, e (idxP ⟨st + 0, by omega⟩), e (idxP ⟨st + 1, by omega⟩),
            hp3_inj, fun a => ⟨hvi_Vg _, hvi_d3 _⟩,
            hsubFJ (he_im ▸ mem_image_of_mem _ (mem_univ _)),
            hsubFJ (he_im ▸ mem_image_of_mem _ (mem_univ _)),
            by rw [he_ends, hnx01]; rfl, by rw [he_ends, hnx12]; rfl,
            fun f' hf' => by
              obtain ⟨w, hw, hinc⟩ := hcnt.2.2 f' hf'
              obtain ⟨a, rfl⟩ := (hS_iff w (mem_inter.mp hw).1).mp (mem_inter.mp hw).2
              rcases hinc with hu | hv
              · left; rw [hu]; dsimp only [wP]; rw [hvc_proj]; exact mem_image_of_mem p3 (mem_univ a)
              · right; rw [hv]; dsimp only [wP]; rw [hvc_proj]; exact mem_image_of_mem p3 (mem_univ a)⟩
        · -- Hexagon opposite-pair exclusion!
          intro hd6 hsep
          have hk6 : k = 6 := by omega
          let jS : Fin 6 := ⟨(r.val + 1 + st) % 6, Nat.mod_lt _ (by omega)⟩
          -- Show `univ.filter (fun eQ => (embedEdge eQ.1).1 ∈ exS) = tripleQ hk6 jS`!
          have hT_eq : (Finset.univ.filter fun eQ : J.Crossing mkG => (E_exp.embedEdge eQ.1).1 ∈ exS) = tripleQ hk6 jS := by
            ext eQ; simp only [tripleQ, mem_filter, mem_univ, true_and]
            have hstar_iff : (E_exp.embedEdge eQ.1).1 ∈ E_exp.Bstar.edgesCut Vgstar ↔ eQ ∈ Q.starAt g := by
              simp only [Coset.Multigraph.edgesCut, Coset.Multigraph.starAt, Vgstar, groupVertsStar,
                mem_filter, mem_univ, true_and, E_exp.embed_u, E_exp.embed_v]
              have hne : mkG (J.u eQ.1) ≠ mkG (J.v eQ.1) := eQ.2
              constructor
              · rintro (⟨hu, _⟩ | ⟨_, hv⟩) <;> [exact Or.inl hu; exact Or.inr hv]
              · rintro (hu | hv)
                · exact Or.inl ⟨hu, fun hv => hne (hu.trans hv.symm)⟩
                · exact Or.inr ⟨fun hu => hne (hu.trans hv.symm), hv⟩
            have hc0 : Fin.cast hk6.symm jS = idxP ⟨st + 0, by omega⟩ := by
              ext; simp only [Fin.val_cast, jS, idxP, hk6]; omega
            have hc1 : Fin.cast hk6.symm ⟨(jS.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ = idxP ⟨st + 1, by omega⟩ := by
              ext; simp only [Fin.val_cast, jS, idxP, hk6]; omega
            have hc2 : Fin.cast hk6.symm ⟨(jS.val + 2) % 6, Nat.mod_lt _ (by omega)⟩ = idxP ⟨st + 2, by omega⟩ := by
              ext; simp only [Fin.val_cast, jS, idxP, hk6]; omega
            have hp3_eq : ({v (Fin.cast hk6.symm jS),
                v (Fin.cast hk6.symm ⟨(jS.val + 1) % 6, Nat.mod_lt _ (by omega)⟩),
                v (Fin.cast hk6.symm ⟨(jS.val + 2) % 6, Nat.mod_lt _ (by omega)⟩)} : Finset P) = Finset.univ.image p3 := by
              rw [hc0, hc1, hc2]
              ext z; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
              constructor
              · rintro (rfl | rfl | rfl)
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩
              · rintro ⟨a, rfl⟩
                fin_cases a <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
            rw [hp3_eq]
            constructor
            · intro hm
              have hcut := (mem_filter.mp hm).1
              refine ⟨hstar_iff.mp hcut, ?_⟩
              obtain ⟨w, hw, hinc⟩ := hcnt.2.2 _ hm
              obtain ⟨a, rfl⟩ := (hS_iff w (mem_inter.mp hw).1).mp (mem_inter.mp hw).2
              rcases hinc with hu | hv
              · left; rw [← E_exp.embed_u eQ.1, hu]; dsimp only [wP]; rw [hvc_proj]; exact mem_image_of_mem p3 (mem_univ a)
              · right; rw [← E_exp.embed_v eQ.1, hv]; dsimp only [wP]; rw [hvc_proj]; exact mem_image_of_mem p3 (mem_univ a)
            · rintro ⟨hstar, hinc⟩
              have hcut : (E_exp.embedEdge eQ.1).1 ∈ E_exp.Bstar.edgesCut Vgstar := hstar_iff.mpr hstar
              refine mem_filter.mpr ⟨hcut, ?_⟩
              rcases hinc with hu | hv
              · rcases mem_image.mp hu with ⟨a, _, ha⟩
                have huV : E_exp.Bstar.u (E_exp.embedEdge eQ.1).1 = wP ⟨st + a.val, by omega⟩ :=
                  mem_singleton.mp (hvc_fib (idxP ⟨st + a.val, by omega⟩) ▸
                    mem_filter.mpr ⟨mem_univ _, (E_exp.embed_u eQ.1).trans ha.symm⟩)
                left; exact ⟨huV ▸ hvc_Vg _, huV ▸ (hS_iff _ (hvc_Vg _)).mpr ⟨a, rfl⟩⟩
              · rcases mem_image.mp hv with ⟨a, _, ha⟩
                have hvV : E_exp.Bstar.v (E_exp.embedEdge eQ.1).1 = wP ⟨st + a.val, by omega⟩ :=
                  mem_singleton.mp (hvc_fib (idxP ⟨st + a.val, by omega⟩) ▸
                    mem_filter.mpr ⟨mem_univ _, (E_exp.embed_v eQ.1).trans ha.symm⟩)
                right; exact ⟨hvV ▸ hvc_Vg _, hvV ▸ (hS_iff _ (hvc_Vg _)).mpr ⟨a, rfl⟩⟩
          rw [hT_eq] at hsep
          -- Now apply `hexagon_excluded_pair_unique`!
          have hex : ∃ j : Fin 6, IsHexSeparatorTriple Q g (tripleQ hk6 j) := ⟨jS, hsep⟩
          let j₀ := Classical.choose hex
          have hj₀ : IsHexSeparatorTriple Q g (tripleQ hk6 j₀) := Classical.choose_spec hex
          have hdg6 : Q.deg Finset.univ g = 6 := by
            rw [J.deg_quotient_univ mkG g]; exact hd6
          have huniq := hexagon_excluded_pair_unique Q hQ5 g hdg6 hj₀ hsep
          -- Helper: for any `i : Fin 6`, there is a unique exit `eQ ∈ Q.starAt g` touching `v (cast i)`!
          have hex_exit : ∀ a : Fin 6, ∃ eQ ∈ Q.starAt g,
              J.u eQ.1 = v (Fin.cast hk6.symm a) ∨ J.v eQ.1 = v (Fin.cast hk6.symm a) := fun a => by
            have h1 := hlight1 (vc (Fin.cast hk6.symm a)) (hvc_Vg _)
            obtain ⟨f', hf'⟩ := Finset.card_eq_one.mp h1
            have hm : f' ∈ (E_exp.Bstar.edgesCut Vgstar).filter _ := hf' ▸ mem_singleton_self f'
            obtain ⟨hcut, hinc⟩ := mem_filter.mp hm
            have hcr : E_exp.proj (E_exp.Bstar.u f') ≠ E_exp.proj (E_exp.Bstar.v f') := by
              intro h; rcases (mem_filter.mp hcut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · exact hv (mem_filter.mpr ⟨mem_univ _, by rw [← h]; exact (mem_filter.mp hu).2⟩)
              · exact hu (mem_filter.mpr ⟨mem_univ _, by rw [h]; exact (mem_filter.mp hv).2⟩)
            let eJ := E_exp.embedEdge.symm ⟨f', hcr⟩
            have heJ : (E_exp.embedEdge eJ).1 = f' := congrArg Subtype.val (E_exp.embedEdge.apply_symm_apply _)
            have hmk : mkG (J.u eJ) ≠ mkG (J.v eJ) := by
              rw [← E_exp.embed_u eJ, ← E_exp.embed_v eJ, heJ]
              rcases (mem_filter.mp hcut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · intro h; exact hv (mem_filter.mpr ⟨mem_univ _, h.symm.trans (mem_filter.mp hu).2⟩)
              · intro h; exact hu (mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hv).2⟩)
            refine ⟨⟨eJ, hmk⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · rcases (mem_filter.mp hcut).2 with ⟨hu, _⟩ | ⟨_, hv⟩
              · left; change mkG (J.u eJ) = g; rw [← E_exp.embed_u eJ, heJ]; exact (mem_filter.mp hu).2
              · right; change mkG (J.v eJ) = g; rw [← E_exp.embed_v eJ, heJ]; exact (mem_filter.mp hv).2
            · rcases hinc with hu | hv
              · left; rw [← E_exp.embed_u eJ, heJ, hu, hvc_proj]
              · right; rw [← E_exp.embed_v eJ, heJ, hv, hvc_proj]
          -- Show `jS.val % 3 = j₀.val % 3` from `huniq`!
          have hmod3 : jS.val % 3 = j₀.val % 3 := by
            have hmem_tri : ∀ (a b : Fin 6), ∀ eQ ∈ Q.starAt g,
                (J.u eQ.1 = v (Fin.cast hk6.symm a) ∨ J.v eQ.1 = v (Fin.cast hk6.symm a)) →
                (eQ ∈ tripleQ hk6 b ↔ a.val = b.val ∨ a.val = (b.val + 1) % 6 ∨ a.val = (b.val + 2) % 6) := by
              intro a b eQ hstar hinc
              simp only [tripleQ, mem_filter, hstar, true_and, mem_insert, mem_singleton]
              -- The OTHER endpoint of `eQ` is NOT in `Vg` (hence not any `v c`)!
              have hnot_other : ∀ (p₀ : P), p₀ ∈ Vg → (J.u eQ.1 = p₀ → J.v eQ.1 ∉ Vg) ∧ (J.v eQ.1 = p₀ → J.u eQ.1 ∉ Vg) := by
                intro p₀ hp₀
                have hpg : mkG p₀ = g := (mem_filter.mp hp₀).2
                exact ⟨fun hu hv => eQ.2 ((congrArg mkG hu).trans (hpg.trans (mem_filter.mp hv).2.symm)),
                  fun hv hu => eQ.2 ((mem_filter.mp hu).2.trans (hpg.symm.trans (congrArg mkG hv).symm))⟩
              have hmatch : ∀ c : Fin 6, (J.u eQ.1 = v (Fin.cast hk6.symm c) ∨ J.v eQ.1 = v (Fin.cast hk6.symm c)) ↔ a.val = c.val := by
                intro c; constructor
                · intro hc
                  rcases hinc with hua | hva <;> rcases hc with huc | hvc
                  · simpa only [Fin.val_cast] using congrArg Fin.val (hv_inj (hua.symm.trans huc))
                  · exact absurd (hvc ▸ hvi_Vg _) ((hnot_other _ (hvi_Vg _)).1 hua)
                  · exact absurd (huc ▸ hvi_Vg _) ((hnot_other _ (hvi_Vg _)).2 hva)
                  · simpa only [Fin.val_cast] using congrArg Fin.val (hv_inj (hva.symm.trans hvc))
                · intro heq; have hca : c = a := Fin.ext heq.symm; rw [hca]; exact hinc
              constructor
              · intro h; rcases h with (h | h | h) | (h | h | h)
                · exact Or.inl ((hmatch b).mp (Or.inl h))
                · exact Or.inr (Or.inl ((hmatch ⟨(b.val + 1) % 6, _⟩).mp (Or.inl h)))
                · exact Or.inr (Or.inr ((hmatch ⟨(b.val + 2) % 6, _⟩).mp (Or.inl h)))
                · exact Or.inl ((hmatch b).mp (Or.inr h))
                · exact Or.inr (Or.inl ((hmatch ⟨(b.val + 1) % 6, _⟩).mp (Or.inr h)))
                · exact Or.inr (Or.inr ((hmatch ⟨(b.val + 2) % 6, _⟩).mp (Or.inr h)))
              · rintro (h | h | h)
                · rcases (hmatch b).mpr h with hu | hv; exact Or.inl (Or.inl hu); exact Or.inr (Or.inl hv)
                · rcases (hmatch ⟨(b.val + 1) % 6, _⟩).mpr h with hu | hv; exact Or.inl (Or.inr (Or.inl hu)); exact Or.inr (Or.inr (Or.inl hv))
                · rcases (hmatch ⟨(b.val + 2) % 6, _⟩).mpr h with hu | hv; exact Or.inl (Or.inr (Or.inr hu)); exact Or.inr (Or.inr (Or.inr hv))
            have hsame_set : ∀ a : Fin 6,
                (a.val = jS.val ∨ a.val = (jS.val + 1) % 6 ∨ a.val = (jS.val + 2) % 6) ↔
                if tripleQ hk6 j₀ = tripleQ hk6 jS then
                  (a.val = j₀.val ∨ a.val = (j₀.val + 1) % 6 ∨ a.val = (j₀.val + 2) % 6)
                else
                  ¬ (a.val = j₀.val ∨ a.val = (j₀.val + 1) % 6 ∨ a.val = (j₀.val + 2) % 6) := by
              intro a
              obtain ⟨eQ, hstar, hinc⟩ := hex_exit a
              rw [← hmem_tri a jS eQ hstar hinc, ← hmem_tri a j₀ eQ hstar hinc]
              split_ifs with heq
              · rw [heq]
              · have hcomp := huniq.resolve_left heq
                rw [hcomp, mem_sdiff]; simp [hstar]
            have h0 := hsame_set 0; have h1 := hsame_set 1; have h2 := hsame_set 2
            have h3 := hsame_set 3; have h4 := hsame_set 4; have h5 := hsame_set 5
            split_ifs at h0 h1 h2 h3 h4 h5 <;> omega
          -- Contradicts `r.val ∈ elig` because `elig` excludes all `i` with `i % 3 = ((j₀.val + 2) % 6) % 3`!
          have hr_mod : r.val % 3 = ((j₀.val + 2) % 6) % 3 := by
            dsimp only [jS] at hmod3; rcases hst0 with rfl | rfl <;> omega
          dsimp only [elig] at hrelig
          simp only [hk6, hex, ↓reduceDIte] at hrelig
          change r.val ∈ (if ((j₀.val + 2) % 6) % 3 = 0 then [1, 2, 4, 5]
            else if ((j₀.val + 2) % 6) % 3 = 1 then [0, 2, 3, 5]
            else [0, 1, 3, 4]) at hrelig
          split_ifs at hrelig with h0 h1
          · have : r.val = 1 ∨ r.val = 2 ∨ r.val = 4 ∨ r.val = 5 := by simpa using hrelig
            omega
          · have : r.val = 0 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 5 := by simpa using hrelig
            omega
          · have : r.val = 0 ∨ r.val = 1 ∨ r.val = 3 ∨ r.val = 4 := by simpa using hrelig
            omega
  }

/-- Local cut properties `(L1)–(L3)` for Petal Pair A (`t₁ = 2, r = 0`). -/
private lemma petal_cut_pairA
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o) (π : V → P)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    {X : P} {z t₁ t₂ : ℕ}
    (hpet : IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z)
    (hsubFJ : (B.quotient π).edgesIn ((B.quotient π).compVerts (B.proj π BF.edges) g) ⊆ B.proj π BF.edges)
    (hcut_z : ((B.quotient π).edgesCut ((B.quotient π).compVerts (B.proj π BF.edges) g)).card = z)
    (ht1 : t₁ = 2) (ht2_34 : t₂ = 3 ∨ t₂ = 4)
    (a : Fin t₁ → P) (b : Fin t₂ → P)
    (ea : Fin (t₁ + 1) → B.Crossing π) (eb : Fin (t₂ + 1) → B.Crossing π)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hdisj_ab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (hun_ab : Finset.univ.image a ∪ Finset.univ.image b = ((B.quotient π).compVerts (B.proj π BF.edges) g).erase X)
    (hun_eab : Finset.univ.image ea ∪ Finset.univ.image eb = (B.quotient π).edgesIn ((B.quotient π).compVerts (B.proj π BF.edges) g))
    (hea_mid : ∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
      ({(B.quotient π).u (ea ⟨i.val + 1, by omega⟩), (B.quotient π).v (ea ⟨i.val + 1, by omega⟩)} : Finset P) = {a i, a ⟨i.val + 1, hi⟩})
    (heb_mid : ∀ (i : Fin t₂) (hi : i.val + 1 < t₂),
      ({(B.quotient π).u (eb ⟨i.val + 1, by omega⟩), (B.quotient π).v (eb ⟨i.val + 1, by omega⟩)} : Finset P) = {b i, b ⟨i.val + 1, hi⟩})
    (x₁ x₂ : E_exp.Vstar) (e_link : E_exp.Estar)
    (aS : Fin t₁ → E_exp.Vstar) (bS : Fin t₂ → E_exp.Vstar)
    (eaS : Fin (t₁ + 1) → E_exp.Estar)
    (haS_proj : ∀ i : Fin t₁, E_exp.proj (aS i) = a i)
    (hbS_proj : ∀ j : Fin t₂, E_exp.proj (bS j) = b j)
    (haS_inj : Function.Injective aS) (hbS_inj : Function.Injective bS)
    (haS_ne_bS : ∀ i j, aS i ≠ bS j)
    (heaS_mid : ∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
      ({E_exp.Bstar.u (eaS ⟨i.val + 1, by omega⟩), E_exp.Bstar.v (eaS ⟨i.val + 1, by omega⟩)} : Finset E_exp.Vstar) = {aS i, aS ⟨i.val + 1, hi⟩})
    (heaS_last : ({E_exp.Bstar.u (eaS ⟨t₁, by omega⟩), E_exp.Bstar.v (eaS ⟨t₁, by omega⟩)} : Finset E_exp.Vstar) = {aS ⟨t₁ - 1, by omega⟩, x₂})
    (S : Finset E_exp.Vstar) (rVal I_cut cLink cB : ℕ) (exS exT : Finset E_exp.Estar)
    (hr0 : rVal = 0)
    (hcnt_ex : ∀ e ∈ exS, ∃ w ∈ (Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S, E_exp.Bstar.u e = w ∨ E_exp.Bstar.v e = w)
    (hexS_card : exS.card = ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card)
    (hexT_card : exT.card = ((Finset.univ.image aS ∪ Finset.univ.image bS) \ S).card)
    (hcut_pair : ∀ (e : E_exp.Estar) (p q : E_exp.Vstar),
      ({E_exp.Bstar.u e, E_exp.Bstar.v e} : Finset E_exp.Vstar) = {p, q} →
      (e ∈ E_exp.Bstar.edgesCut S ↔ ¬ (p ∈ S ↔ q ∈ S)))
    (hcB_par : cB % 2 = 0 ↔ (x₁ ∈ S ↔ x₂ ∈ S))
    (hlink_cut : e_link ∈ E_exp.Bstar.edgesCut S ↔ ¬ (x₁ ∈ S ↔ x₂ ∈ S))
    (hcLink_def : cLink = if e_link ∈ E_exp.Bstar.edgesCut S then 1 else 0)
    (hcB_zero_all : cB = 0 → ∀ j : Fin t₂, bS j ∈ S ↔ x₁ ∈ S)
    (hIcut_decomp : I_cut = cLink + cB + (Finset.univ.filter fun i : Fin (t₁ + 1) => i.val ≠ rVal ∧ eaS i ∈ E_exp.Bstar.edgesCut S).card)
    (hboth_light : (∃ w₁ ∈ Finset.univ.image aS ∪ Finset.univ.image bS, w₁ ∈ S ↔ x₁ ∈ S) →
      (∃ w₂ ∈ Finset.univ.image aS ∪ Finset.univ.image bS, w₂ ∈ S ↔ x₂ ∈ S) →
      1 ≤ ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card ∧ 1 ≤ ((Finset.univ.image aS ∪ Finset.univ.image bS) \ S).card)
    (hL_split : ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card =
      (Finset.univ.filter fun i : Fin t₁ => aS i ∈ S).card + (Finset.univ.filter fun j : Fin t₂ => bS j ∈ S).card)
    (ha01 : aS ⟨0, by omega⟩ ∈ S ↔ aS ⟨1, by omega⟩ ∈ S)
    (hx12S : x₁ ∈ S ↔ x₂ ∈ S) :
    (I_cut = 1 → 2 ≤ exS.card ∧ 2 ≤ exT.card) ∧
    (I_cut = 2 → 1 ≤ exS.card ∧ 1 ≤ exT.card) ∧
    (I_cut = 1 → exS.card = 2 →
      ∃ (p₁ p₂ : P) (eF : B.Crossing π),
        p₁ ≠ p₂ ∧ p₁ ∈ (B.quotient π).compVerts (B.proj π BF.edges) g ∧ p₂ ∈ (B.quotient π).compVerts (B.proj π BF.edges) g ∧
        (B.quotient π).deg Finset.univ p₁ = 3 ∧ (B.quotient π).deg Finset.univ p₂ = 3 ∧
        eF ∈ B.proj π BF.edges ∧ ({(B.quotient π).u eF, (B.quotient π).v eF} : Finset P) = {p₁, p₂} ∧
        ∀ e ∈ exS, E_exp.proj (E_exp.Bstar.u e) ∈ ({p₁, p₂} : Finset P) ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ ({p₁, p₂} : Finset P)) ∧
    (I_cut = 1 → exS.card = 3 →
      (∃ (p : Fin 3 → P) (e01 e12 : B.Crossing π),
        Function.Injective p ∧
        (∀ i : Fin 3, p i ∈ (B.quotient π).compVerts (B.proj π BF.edges) g ∧ (B.quotient π).deg Finset.univ (p i) = 3) ∧
        e01 ∈ B.proj π BF.edges ∧ e12 ∈ B.proj π BF.edges ∧
        ({(B.quotient π).u e01, (B.quotient π).v e01} : Finset P) = {p 0, p 1} ∧
        ({(B.quotient π).u e12, (B.quotient π).v e12} : Finset P) = {p 1, p 2} ∧
        ∀ e ∈ exS, E_exp.proj (E_exp.Bstar.u e) ∈ Finset.univ.image p ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ Finset.univ.image p) ∧
      (((B.quotient π).edgesCut ((B.quotient π).compVerts (B.proj π BF.edges) g)).card = 6 →
        ¬ IsHexSeparatorTriple
          ((B.quotient π).quotient ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk)
          g
          (Finset.univ.filter fun eQ => (E_exp.embedEdge eQ.1).1 ∈ exS))) := by
  have ha_er : ∀ i : Fin t₁, a i ∈ ((B.quotient π).compVerts (B.proj π BF.edges) g).erase X :=
    fun i => hun_ab ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hb_er : ∀ j : Fin t₂, b j ∈ ((B.quotient π).compVerts (B.proj π BF.edges) g).erase X :=
    fun j => hun_ab ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  have ha_d3 : ∀ i : Fin t₁, (B.quotient π).deg Finset.univ (a i) = 3 := fun i => hpet.2.2.2.2.2 _ (ha_er i)
  have hb_d3 : ∀ j : Fin t₂, (B.quotient π).deg Finset.univ (b j) = 3 := fun j => hpet.2.2.2.2.2 _ (hb_er j)
  have hlink0 : cLink = 0 := by rw [hcLink_def]; simp [hlink_cut, hx12S]
  have hea1_uncut : eaS ⟨1, by omega⟩ ∉ E_exp.Bstar.edgesCut S := by
    rw [hcut_pair _ _ _ (heaS_mid ⟨0, by omega⟩ (by dsimp; omega))]; exact not_not.mpr ha01
  have hcA_eq : (Finset.univ.filter fun i : Fin (t₁ + 1) => i.val ≠ rVal ∧ eaS i ∈ E_exp.Bstar.edgesCut S).card =
      if eaS ⟨2, by omega⟩ ∈ E_exp.Bstar.edgesCut S then 1 else 0 := by
    have hsub : (Finset.univ.filter fun i : Fin (t₁ + 1) => i.val ≠ rVal ∧ eaS i ∈ E_exp.Bstar.edgesCut S) =
        ({⟨2, by omega⟩} : Finset (Fin (t₁ + 1))).filter (fun i => eaS i ∈ E_exp.Bstar.edgesCut S) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hne, hc⟩; refine ⟨Fin.ext ?_, hc⟩
        have hi := i.isLt; by_cases hi1 : i.val = 1
        · exfalso; exact hea1_uncut ((Fin.ext hi1 : i = ⟨1, by omega⟩) ▸ hc)
        · dsimp; omega
      · rintro ⟨rfl, hc⟩; exact ⟨by dsimp; omega, hc⟩
    rw [hsub, Finset.filter_singleton]; split_ifs <;> simp
  have hI_eq : I_cut = cB + if eaS ⟨2, by omega⟩ ∈ E_exp.Bstar.edgesCut S then 1 else 0 := by
    rw [hIcut_decomp, hlink0, zero_add, hcA_eq]
  have hcB_ev : cB % 2 = 0 := hcB_par.mpr hx12S
  have hea2_cut : eaS ⟨2, by omega⟩ ∈ E_exp.Bstar.edgesCut S ↔ ¬ (aS ⟨1, by omega⟩ ∈ S ↔ x₂ ∈ S) := by
    have h1 : (⟨2, by omega⟩ : Fin (t₁ + 1)) = ⟨t₁, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨1, by omega⟩ : Fin t₁) = ⟨t₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2]; exact hcut_pair _ _ _ heaS_last
  rw [hI_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hI1
    have hcB0 : cB = 0 := by split_ifs at hI1 <;> omega
    have hea2c : eaS ⟨2, by omega⟩ ∈ E_exp.Bstar.edgesCut S := by by_contra hnot; simp [hnot] at hI1; omega
    have hall_b := hcB_zero_all hcB0
    have ha_opp : aS ⟨0, by omega⟩ ∈ S ↔ x₁ ∉ S := by
      have hnot := hea2_cut.mp hea2c
      constructor
      · intro h0 hx1; exact hnot ⟨fun _ => hx12S.mp hx1, fun _ => ha01.mp h0⟩
      · intro hnx1; by_contra hna0; exact hnot ⟨fun h1 => absurd (ha01.mpr h1) hna0, fun hx2 => absurd (hx12S.mpr hx2) hnx1⟩
    have ha_cnt : (Finset.univ.filter fun i : Fin t₁ => aS i ∈ S).card = if x₁ ∈ S then 0 else 2 := by
      split_ifs with hx1
      · apply card_eq_zero.mpr; ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have hi := i.isLt; by_cases h0 : i.val = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; exact fun h => (ha_opp.mp h) hx1
        · have : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega); rw [this]; exact fun h => (ha_opp.mp (ha01.mpr h)) hx1
      · have heq : (Finset.univ.filter fun i : Fin t₁ => aS i ∈ S) = Finset.univ := by
          ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
          have hi := i.isLt; by_cases h0 : i.val = 0
          · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; exact ha_opp.mpr hx1
          · have : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega); rw [this]; exact ha01.mp (ha_opp.mpr hx1)
        rw [heq, card_univ, Fintype.card_fin, ht1]
    have hb_cnt : (Finset.univ.filter fun j : Fin t₂ => bS j ∈ S).card = if x₁ ∈ S then t₂ else 0 := by
      split_ifs with hx1
      · have heq : (Finset.univ.filter fun j : Fin t₂ => bS j ∈ S) = Finset.univ := by
          ext j; simp only [mem_filter, mem_univ, true_and, iff_true]; exact (hall_b j).mpr hx1
        rw [heq, card_univ, Fintype.card_fin]
      · apply card_eq_zero.mpr; ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact mt (hall_b j).mp hx1
    have hLcard : ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card +
        ((Finset.univ.image aS ∪ Finset.univ.image bS) \ S).card = t₁ + t₂ := by
      rw [card_inter_add_card_sdiff]
      have hd_abS : Disjoint (Finset.univ.image aS) (Finset.univ.image bS) := Finset.disjoint_left.mpr fun w h1 h2 => by
        rcases mem_image.mp h1 with ⟨i, _, rfl⟩; rcases mem_image.mp h2 with ⟨j, _, hj⟩; exact haS_ne_bS i j hj.symm
      rw [card_union_of_disjoint hd_abS, card_image_of_injective _ haS_inj, card_image_of_injective _ hbS_inj, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
    rw [hexS_card, hexT_card]; rw [hL_split, ha_cnt, hb_cnt] at hLcard ⊢
    split_ifs at hLcard ⊢ <;> omega
  · intro hI2
    have hea2_nc : eaS ⟨2, by omega⟩ ∉ E_exp.Bstar.edgesCut S := by by_contra hc; simp [hc] at hI2; omega
    have ha_same : aS ⟨1, by omega⟩ ∈ S ↔ x₂ ∈ S := by by_contra hnot; exact hea2_nc (hea2_cut.mpr hnot)
    rw [hexS_card, hexT_card]
    exact hboth_light ⟨aS ⟨0, by omega⟩, mem_union_left _ (mem_image_of_mem _ (mem_univ _)), ha01.trans (ha_same.trans hx12S.symm)⟩
      ⟨aS ⟨1, by omega⟩, mem_union_left _ (mem_image_of_mem _ (mem_univ _)), ha_same⟩
  · intro hI1 hex2
    have hcB0 : cB = 0 := by split_ifs at hI1 <;> omega
    have hall_b := hcB_zero_all hcB0
    have hx1Not : x₁ ∉ S := by
      intro hx1
      have hb_all : Finset.univ.image bS ⊆ (Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S := fun w hw => by
        rcases mem_image.mp hw with ⟨j, _, rfl⟩
        exact mem_inter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ j)), (hall_b j).mpr hx1⟩
      have h3 : t₂ ≤ exS.card := by
        rw [hexS_card]; calc t₂ = (Finset.univ.image bS).card := by rw [card_image_of_injective _ hbS_inj, card_univ, Fintype.card_fin]
          _ ≤ ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card := card_le_card hb_all
      omega
    refine ⟨a ⟨0, by omega⟩, a ⟨1, by omega⟩, ea ⟨1, by omega⟩,
      fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega,
      (mem_erase.mp (ha_er _)).2, (mem_erase.mp (ha_er _)).2, ha_d3 _, ha_d3 _,
      hsubFJ (hun_eab ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ _))), hea_mid ⟨0, by omega⟩ (by dsimp; omega),
      fun f' hf' => by
        obtain ⟨w, hw, hinc⟩ := hcnt_ex f' hf'
        have hw_a : E_exp.proj w ∈ ({a ⟨0, by omega⟩, a ⟨1, by omega⟩} : Finset P) := by
          rcases mem_union.mp (mem_inter.mp hw).1 with ha | hb
          · rcases mem_image.mp ha with ⟨i, _, rfl⟩; rw [haS_proj]
            have hi := i.isLt; by_cases h0 : i.val = 0
            · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; simp
            · have : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega); rw [this]; simp
          · exfalso; rcases mem_image.mp hb with ⟨j, _, rfl⟩
            exact hx1Not ((hall_b j).mp (mem_inter.mp hw).2)
        rcases hinc with hu | hv
        · left; rw [hu]; exact hw_a
        · right; rw [hv]; exact hw_a⟩
  · intro hI1 hex3
    have hcB0 : cB = 0 := by split_ifs at hI1 <;> omega
    have hea2c : eaS ⟨2, by omega⟩ ∈ E_exp.Bstar.edgesCut S := by by_contra hnot; simp [hnot] at hI1; omega
    have hall_b := hcB_zero_all hcB0
    have ha_opp : aS ⟨0, by omega⟩ ∈ S ↔ x₁ ∉ S := by
      have hnot := hea2_cut.mp hea2c
      constructor
      · intro h0 hx1; exact hnot ⟨fun _ => hx12S.mp hx1, fun _ => ha01.mp h0⟩
      · intro hnx1; by_contra hna0; exact hnot ⟨fun h1 => absurd (ha01.mpr h1) hna0, fun hx2 => absurd (hx12S.mpr hx2) hnx1⟩
    have hx1In : x₁ ∈ S := by
      by_contra hx1Not
      have hsub : (Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S ⊆ Finset.univ.image aS := fun w hw => by
        rcases mem_union.mp (mem_inter.mp hw).1 with ha | hb
        · exact ha
        · rcases mem_image.mp hb with ⟨j, _, rfl⟩; exact absurd ((hall_b j).mp (mem_inter.mp hw).2) hx1Not
      have hle2 : exS.card ≤ 2 := by
        rw [hexS_card]; calc ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card ≤ (Finset.univ.image aS).card := card_le_card hsub
          _ = 2 := by rw [card_image_of_injective _ haS_inj, card_univ, Fintype.card_fin, ht1]
      omega
    have ht2_3 : t₂ = 3 := by
      have hb_all : Finset.univ.image bS ⊆ (Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S := fun w hw => by
        rcases mem_image.mp hw with ⟨j, _, rfl⟩
        exact mem_inter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ j)), (hall_b j).mpr hx1In⟩
      have hle : t₂ ≤ 3 := by
        rw [← hex3, hexS_card]
        calc t₂ = (Finset.univ.image bS).card := by rw [card_image_of_injective _ hbS_inj, card_univ, Fintype.card_fin]
          _ ≤ ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card := card_le_card hb_all
      omega
    have hz5 : z = 5 := by
      have hc := congrArg Finset.card hun_ab
      rw [card_union_of_disjoint hdisj_ab, card_image_of_injective _ ha_inj, card_image_of_injective _ hb_inj,
        card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, hpet.2.2.2.2.1] at hc
      omega
    constructor
    · let p3 : Fin 3 → P := fun j => b (Fin.cast ht2_3.symm j)
      refine ⟨p3, eb ⟨1, by omega⟩, eb ⟨2, by omega⟩,
        fun i j h => Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (hb_inj h)),
        fun j => ⟨(mem_erase.mp (hb_er _)).2, hb_d3 _⟩,
        hsubFJ (hun_eab ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ _))),
        hsubFJ (hun_eab ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ _))),
        (by
          have h := heb_mid ⟨0, by omega⟩ (by dsimp; omega)
          have h0 : b ⟨0, by omega⟩ = p3 0 := congrArg b (Fin.ext (by simp))
          have h1 : b ⟨0 + 1, by omega⟩ = p3 1 := congrArg b (Fin.ext (by simp))
          rw [h0, h1] at h; exact h),
        (by
          have h := heb_mid ⟨1, by omega⟩ (by dsimp; omega)
          have h1 : b ⟨1, by omega⟩ = p3 1 := congrArg b (Fin.ext (by simp))
          have h2 : b ⟨1 + 1, by omega⟩ = p3 2 := congrArg b (Fin.ext (by simp))
          rw [h1, h2] at h; exact h),
        fun f' hf' => by
          obtain ⟨w, hw, hinc⟩ := hcnt_ex f' hf'
          have hw_b : E_exp.proj w ∈ Finset.univ.image p3 := by
            rcases mem_union.mp (mem_inter.mp hw).1 with ha | hb
            · exfalso; rcases mem_image.mp ha with ⟨i, _, rfl⟩
              have hi := i.isLt; by_cases h0 : i.val = 0
              · exact (ha_opp.mp ((Fin.ext h0 : i = ⟨0, by omega⟩) ▸ (mem_inter.mp hw).2)) hx1In
              · exact (ha_opp.mp (ha01.mpr ((Fin.ext (by dsimp; omega) : i = ⟨1, by omega⟩) ▸ (mem_inter.mp hw).2))) hx1In
            · rcases mem_image.mp hb with ⟨j, _, rfl⟩; rw [hbS_proj]
              exact mem_image.mpr ⟨Fin.cast ht2_3 j, mem_univ _, by simp [p3]⟩
          rcases hinc with hu | hv
          · left; rw [hu]; exact hw_b
          · right; rw [hv]; exact hw_b⟩
    · intro hd6; omega

/-- Local cut properties `(L1)–(L3)` for Petal Pair B (`t₁ = 2, r = 1`). -/
private lemma petal_cut_pairB
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o) (π : V → P)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    {t₁ t₂ : ℕ} (ht1 : t₁ = 2)
    (x₁ x₂ : E_exp.Vstar)
    (aS : Fin t₁ → E_exp.Vstar) (bS : Fin t₂ → E_exp.Vstar) (eaS : Fin (t₁ + 1) → E_exp.Estar)
    (heaS_0 : ({E_exp.Bstar.u (eaS ⟨0, by omega⟩), E_exp.Bstar.v (eaS ⟨0, by omega⟩)} : Finset E_exp.Vstar) = {x₁, aS ⟨0, by omega⟩})
    (heaS_last : ({E_exp.Bstar.u (eaS ⟨t₁, by omega⟩), E_exp.Bstar.v (eaS ⟨t₁, by omega⟩)} : Finset E_exp.Vstar) = {aS ⟨t₁ - 1, by omega⟩, x₂})
    (S : Finset E_exp.Vstar) (rVal I_cut cLink cB : ℕ) (exS exT : Finset E_exp.Estar)
    (hr1 : rVal = 1)
    (hexS_card : exS.card = ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card)
    (hexT_card : exT.card = ((Finset.univ.image aS ∪ Finset.univ.image bS) \ S).card)
    (hcut_pair : ∀ (e : E_exp.Estar) (p q : E_exp.Vstar),
      ({E_exp.Bstar.u e, E_exp.Bstar.v e} : Finset E_exp.Vstar) = {p, q} →
      (e ∈ E_exp.Bstar.edgesCut S ↔ ¬ (p ∈ S ↔ q ∈ S)))
    (hcCyc_even : (cLink + cB) % 2 = 0)
    (hIcut_decomp : I_cut = cLink + cB + (Finset.univ.filter fun i : Fin (t₁ + 1) => i.val ≠ rVal ∧ eaS i ∈ E_exp.Bstar.edgesCut S).card)
    (hboth_light : (∃ w₁ ∈ Finset.univ.image aS ∪ Finset.univ.image bS, w₁ ∈ S ↔ x₁ ∈ S) →
      (∃ w₂ ∈ Finset.univ.image aS ∪ Finset.univ.image bS, w₂ ∈ S ↔ x₂ ∈ S) →
      1 ≤ ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card ∧ 1 ≤ ((Finset.univ.image aS ∪ Finset.univ.image bS) \ S).card)
    (ha0x1 : aS ⟨0, by omega⟩ ∈ S ↔ x₁ ∈ S)
    (ha1x2 : aS ⟨1, by omega⟩ ∈ S ↔ x₂ ∈ S) :
    (I_cut = 1 → 2 ≤ exS.card ∧ 2 ≤ exT.card) ∧
    (I_cut = 2 → 1 ≤ exS.card ∧ 1 ≤ exT.card) ∧
    (I_cut = 1 → exS.card = 2 →
      ∃ (p₁ p₂ : P) (eF : B.Crossing π),
        p₁ ≠ p₂ ∧ p₁ ∈ (B.quotient π).compVerts (B.proj π BF.edges) g ∧ p₂ ∈ (B.quotient π).compVerts (B.proj π BF.edges) g ∧
        (B.quotient π).deg Finset.univ p₁ = 3 ∧ (B.quotient π).deg Finset.univ p₂ = 3 ∧
        eF ∈ B.proj π BF.edges ∧ ({(B.quotient π).u eF, (B.quotient π).v eF} : Finset P) = {p₁, p₂} ∧
        ∀ e ∈ exS, E_exp.proj (E_exp.Bstar.u e) ∈ ({p₁, p₂} : Finset P) ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ ({p₁, p₂} : Finset P)) ∧
    (I_cut = 1 → exS.card = 3 →
      (∃ (p : Fin 3 → P) (e01 e12 : B.Crossing π),
        Function.Injective p ∧
        (∀ i : Fin 3, p i ∈ (B.quotient π).compVerts (B.proj π BF.edges) g ∧ (B.quotient π).deg Finset.univ (p i) = 3) ∧
        e01 ∈ B.proj π BF.edges ∧ e12 ∈ B.proj π BF.edges ∧
        ({(B.quotient π).u e01, (B.quotient π).v e01} : Finset P) = {p 0, p 1} ∧
        ({(B.quotient π).u e12, (B.quotient π).v e12} : Finset P) = {p 1, p 2} ∧
        ∀ e ∈ exS, E_exp.proj (E_exp.Bstar.u e) ∈ Finset.univ.image p ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ Finset.univ.image p) ∧
      (((B.quotient π).edgesCut ((B.quotient π).compVerts (B.proj π BF.edges) g)).card = 6 →
        ¬ IsHexSeparatorTriple
          ((B.quotient π).quotient ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk)
          g
          (Finset.univ.filter fun eQ => (E_exp.embedEdge eQ.1).1 ∈ exS))) := by
  have hea0_uncut : eaS ⟨0, by omega⟩ ∉ E_exp.Bstar.edgesCut S := by
    rw [hcut_pair _ _ _ heaS_0]; exact not_not.mpr ha0x1.symm
  have hea2_uncut : eaS ⟨2, by omega⟩ ∉ E_exp.Bstar.edgesCut S := by
    have h1 : (⟨2, by omega⟩ : Fin (t₁ + 1)) = ⟨t₁, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨1, by omega⟩ : Fin t₁) = ⟨t₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, hcut_pair _ _ _ heaS_last, ← h2]; exact not_not.mpr ha1x2
  have hcA0 : (Finset.univ.filter fun i : Fin (t₁ + 1) => i.val ≠ rVal ∧ eaS i ∈ E_exp.Bstar.edgesCut S).card = 0 := by
    apply card_eq_zero.mpr; ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
    intro hne hc; have hi := i.isLt
    by_cases h0 : i.val = 0
    · exact hea0_uncut ((Fin.ext h0 : i = ⟨0, by omega⟩) ▸ hc)
    · exact hea2_uncut ((Fin.ext (by dsimp; omega) : i = ⟨2, by omega⟩) ▸ hc)
  rw [hIcut_decomp, hcA0, add_zero]
  refine ⟨fun hI1 => by omega, fun _ => ?_, fun hI1 => by omega, fun hI1 => by omega⟩
  rw [hexS_card, hexT_card]
  exact hboth_light ⟨aS ⟨0, by omega⟩, mem_union_left _ (mem_image_of_mem _ (mem_univ _)), ha0x1⟩
    ⟨aS ⟨1, by omega⟩, mem_union_left _ (mem_image_of_mem _ (mem_univ _)), ha1x2⟩

/-- Local cut properties `(L1)–(L3)` for Petal Pair C (`t₁ = 3, t₂ = 3, r = 1`). -/
private lemma petal_cut_pairC
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o) (π : V → P)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    {X : P} {z t₁ t₂ : ℕ}
    (hpet : IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z)
    (hsubFJ : (B.quotient π).edgesIn ((B.quotient π).compVerts (B.proj π BF.edges) g) ⊆ B.proj π BF.edges)
    (ht1 : t₁ = 3) (ht2_3 : t₂ = 3)
    (a : Fin t₁ → P) (b : Fin t₂ → P)
    (ea : Fin (t₁ + 1) → B.Crossing π) (eb : Fin (t₂ + 1) → B.Crossing π)
    (ha_inj : Function.Injective a)
    (hun_ab : Finset.univ.image a ∪ Finset.univ.image b = ((B.quotient π).compVerts (B.proj π BF.edges) g).erase X)
    (hun_eab : Finset.univ.image ea ∪ Finset.univ.image eb = (B.quotient π).edgesIn ((B.quotient π).compVerts (B.proj π BF.edges) g))
    (hea_mid : ∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
      ({(B.quotient π).u (ea ⟨i.val + 1, by omega⟩), (B.quotient π).v (ea ⟨i.val + 1, by omega⟩)} : Finset P) = {a i, a ⟨i.val + 1, hi⟩})
    (x₁ x₂ : E_exp.Vstar)
    (aS : Fin t₁ → E_exp.Vstar) (bS : Fin t₂ → E_exp.Vstar) (eaS : Fin (t₁ + 1) → E_exp.Estar)
    (haS_proj : ∀ i : Fin t₁, E_exp.proj (aS i) = a i)
    (haS_inj : Function.Injective aS) (hbS_inj : Function.Injective bS)
    (haS_ne_bS : ∀ i j, aS i ≠ bS j)
    (heaS_0 : ({E_exp.Bstar.u (eaS ⟨0, by omega⟩), E_exp.Bstar.v (eaS ⟨0, by omega⟩)} : Finset E_exp.Vstar) = {x₁, aS ⟨0, by omega⟩})
    (heaS_mid : ∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
      ({E_exp.Bstar.u (eaS ⟨i.val + 1, by omega⟩), E_exp.Bstar.v (eaS ⟨i.val + 1, by omega⟩)} : Finset E_exp.Vstar) = {aS i, aS ⟨i.val + 1, hi⟩})
    (heaS_last : ({E_exp.Bstar.u (eaS ⟨t₁, by omega⟩), E_exp.Bstar.v (eaS ⟨t₁, by omega⟩)} : Finset E_exp.Vstar) = {aS ⟨t₁ - 1, by omega⟩, x₂})
    (S : Finset E_exp.Vstar) (rVal I_cut cLink cB : ℕ) (exS exT : Finset E_exp.Estar)
    (hr1 : rVal = 1)
    (hcnt_ex : ∀ e ∈ exS, ∃ w ∈ (Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S, E_exp.Bstar.u e = w ∨ E_exp.Bstar.v e = w)
    (hexS_card : exS.card = ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card)
    (hexT_card : exT.card = ((Finset.univ.image aS ∪ Finset.univ.image bS) \ S).card)
    (hcut_pair : ∀ (e : E_exp.Estar) (p q : E_exp.Vstar),
      ({E_exp.Bstar.u e, E_exp.Bstar.v e} : Finset E_exp.Vstar) = {p, q} →
      (e ∈ E_exp.Bstar.edgesCut S ↔ ¬ (p ∈ S ↔ q ∈ S)))
    (hcB_par : cB % 2 = 0 ↔ (x₁ ∈ S ↔ x₂ ∈ S))
    (hcCyc_even : (cLink + cB) % 2 = 0)
    (hcB_zero_all : cB = 0 → ∀ j : Fin t₂, bS j ∈ S ↔ x₁ ∈ S)
    (hIcut_decomp : I_cut = cLink + cB + (Finset.univ.filter fun i : Fin (t₁ + 1) => i.val ≠ rVal ∧ eaS i ∈ E_exp.Bstar.edgesCut S).card)
    (hboth_light : (∃ w₁ ∈ Finset.univ.image aS ∪ Finset.univ.image bS, w₁ ∈ S ↔ x₁ ∈ S) →
      (∃ w₂ ∈ Finset.univ.image aS ∪ Finset.univ.image bS, w₂ ∈ S ↔ x₂ ∈ S) →
      1 ≤ ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card ∧ 1 ≤ ((Finset.univ.image aS ∪ Finset.univ.image bS) \ S).card)
    (hL_split : ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card =
      (Finset.univ.filter fun i : Fin t₁ => aS i ∈ S).card + (Finset.univ.filter fun j : Fin t₂ => bS j ∈ S).card)
    (ha0x1 : aS ⟨0, by omega⟩ ∈ S ↔ x₁ ∈ S)
    (ha12 : aS ⟨1, by omega⟩ ∈ S ↔ aS ⟨2, by omega⟩ ∈ S) :
    (I_cut = 1 → 2 ≤ exS.card ∧ 2 ≤ exT.card) ∧
    (I_cut = 2 → 1 ≤ exS.card ∧ 1 ≤ exT.card) ∧
    (I_cut = 1 → exS.card = 2 →
      ∃ (p₁ p₂ : P) (eF : B.Crossing π),
        p₁ ≠ p₂ ∧ p₁ ∈ (B.quotient π).compVerts (B.proj π BF.edges) g ∧ p₂ ∈ (B.quotient π).compVerts (B.proj π BF.edges) g ∧
        (B.quotient π).deg Finset.univ p₁ = 3 ∧ (B.quotient π).deg Finset.univ p₂ = 3 ∧
        eF ∈ B.proj π BF.edges ∧ ({(B.quotient π).u eF, (B.quotient π).v eF} : Finset P) = {p₁, p₂} ∧
        ∀ e ∈ exS, E_exp.proj (E_exp.Bstar.u e) ∈ ({p₁, p₂} : Finset P) ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ ({p₁, p₂} : Finset P)) ∧
    (I_cut = 1 → exS.card = 3 →
      (∃ (p : Fin 3 → P) (e01 e12 : B.Crossing π),
        Function.Injective p ∧
        (∀ i : Fin 3, p i ∈ (B.quotient π).compVerts (B.proj π BF.edges) g ∧ (B.quotient π).deg Finset.univ (p i) = 3) ∧
        e01 ∈ B.proj π BF.edges ∧ e12 ∈ B.proj π BF.edges ∧
        ({(B.quotient π).u e01, (B.quotient π).v e01} : Finset P) = {p 0, p 1} ∧
        ({(B.quotient π).u e12, (B.quotient π).v e12} : Finset P) = {p 1, p 2} ∧
        ∀ e ∈ exS, E_exp.proj (E_exp.Bstar.u e) ∈ Finset.univ.image p ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ Finset.univ.image p) ∧
      (((B.quotient π).edgesCut ((B.quotient π).compVerts (B.proj π BF.edges) g)).card = 6 →
        ¬ IsHexSeparatorTriple
          ((B.quotient π).quotient ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk)
          g
          (Finset.univ.filter fun eQ => (E_exp.embedEdge eQ.1).1 ∈ exS))) := by
  have ha_er : ∀ i : Fin t₁, a i ∈ ((B.quotient π).compVerts (B.proj π BF.edges) g).erase X :=
    fun i => hun_ab ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have ha_d3 : ∀ i : Fin t₁, (B.quotient π).deg Finset.univ (a i) = 3 := fun i => hpet.2.2.2.2.2 _ (ha_er i)
  have hea0_uncut : eaS ⟨0, by omega⟩ ∉ E_exp.Bstar.edgesCut S := by
    rw [hcut_pair _ _ _ heaS_0]; exact not_not.mpr ha0x1.symm
  have hea2_uncut : eaS ⟨2, by omega⟩ ∉ E_exp.Bstar.edgesCut S := by
    rw [hcut_pair _ _ _ (heaS_mid ⟨1, by omega⟩ (by dsimp; omega))]; exact not_not.mpr ha12
  have hcA_eq : (Finset.univ.filter fun i : Fin (t₁ + 1) => i.val ≠ rVal ∧ eaS i ∈ E_exp.Bstar.edgesCut S).card =
      if eaS ⟨3, by omega⟩ ∈ E_exp.Bstar.edgesCut S then 1 else 0 := by
    have hsub : (Finset.univ.filter fun i : Fin (t₁ + 1) => i.val ≠ rVal ∧ eaS i ∈ E_exp.Bstar.edgesCut S) =
        ({⟨3, by omega⟩} : Finset (Fin (t₁ + 1))).filter (fun i => eaS i ∈ E_exp.Bstar.edgesCut S) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hne, hc⟩; refine ⟨Fin.ext ?_, hc⟩
        have hi := i.isLt; by_cases h0 : i.val = 0
        · exfalso; exact hea0_uncut ((Fin.ext h0 : i = ⟨0, by omega⟩) ▸ hc)
        · by_cases h2 : i.val = 2
          · exfalso; exact hea2_uncut ((Fin.ext h2 : i = ⟨2, by omega⟩) ▸ hc)
          · dsimp; omega
      · rintro ⟨rfl, hc⟩; exact ⟨by dsimp; omega, hc⟩
    rw [hsub, Finset.filter_singleton]; split_ifs <;> simp
  have hea3_cut : eaS ⟨3, by omega⟩ ∈ E_exp.Bstar.edgesCut S ↔ ¬ (aS ⟨2, by omega⟩ ∈ S ↔ x₂ ∈ S) := by
    have h1 : (⟨3, by omega⟩ : Fin (t₁ + 1)) = ⟨t₁, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨2, by omega⟩ : Fin t₁) = ⟨t₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2]; exact hcut_pair _ _ _ heaS_last
  rw [hIcut_decomp, hcA_eq]
  have hI1_counts : cLink + cB + (if eaS ⟨3, by omega⟩ ∈ E_exp.Bstar.edgesCut S then 1 else 0) = 1 →
      (∀ j : Fin t₂, bS j ∈ S ↔ x₁ ∈ S) ∧ (aS ⟨1, by omega⟩ ∈ S ↔ x₁ ∉ S) ∧
      exS.card = (if x₁ ∈ S then 4 else 2) ∧ exT.card = (if x₁ ∈ S then 2 else 4) := by
    intro hI1
    have hcCyc0 : cLink + cB = 0 := by split_ifs at hI1 <;> omega
    have hea3c : eaS ⟨3, by omega⟩ ∈ E_exp.Bstar.edgesCut S := by by_contra hnot; simp [hnot] at hI1; omega
    have hx12S : x₁ ∈ S ↔ x₂ ∈ S := hcB_par.mp (by omega)
    have hall_b := hcB_zero_all (by omega)
    have ha1_opp : aS ⟨1, by omega⟩ ∈ S ↔ x₁ ∉ S := by
      have hnot := hea3_cut.mp hea3c
      constructor
      · intro h1 hx1; exact hnot ⟨fun _ => hx12S.mp hx1, fun _ => ha12.mp h1⟩
      · intro hnx1; by_contra hna1; exact hnot ⟨fun h2 => absurd (ha12.mpr h2) hna1, fun hx2 => absurd (hx12S.mpr hx2) hnx1⟩
    have ha_cnt : (Finset.univ.filter fun i : Fin t₁ => aS i ∈ S).card = if x₁ ∈ S then 1 else 2 := by
      split_ifs with hx1
      · have heq : (Finset.univ.filter fun i : Fin t₁ => aS i ∈ S) = {⟨0, by omega⟩} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro hiS; apply Fin.ext; dsimp; have hi := i.isLt; by_contra h0
            by_cases h1 : i.val = 1
            · exact (ha1_opp.mp ((Fin.ext h1 : i = ⟨1, by omega⟩) ▸ hiS)) hx1
            · exact (ha1_opp.mp (ha12.mpr ((Fin.ext (by dsimp; omega) : i = ⟨2, by omega⟩) ▸ hiS))) hx1
          · rintro rfl; exact ha0x1.mpr hx1
        rw [heq, card_singleton]
      · have heq : (Finset.univ.filter fun i : Fin t₁ => aS i ∈ S) = {⟨1, by omega⟩, ⟨2, by omega⟩} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · intro hiS; have hi := i.isLt; by_cases h0 : i.val = 0
            · exact absurd (ha0x1.mp ((Fin.ext h0 : i = ⟨0, by omega⟩) ▸ hiS)) hx1
            · by_cases h1 : i.val = 1
              · exact Or.inl (Fin.ext h1)
              · exact Or.inr (Fin.ext (by dsimp; omega))
          · rintro (rfl | rfl); exact ha1_opp.mpr hx1; exact ha12.mp (ha1_opp.mpr hx1)
        rw [heq, card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    have hb_cnt : (Finset.univ.filter fun j : Fin t₂ => bS j ∈ S).card = if x₁ ∈ S then 3 else 0 := by
      split_ifs with hx1
      · have heq : (Finset.univ.filter fun j : Fin t₂ => bS j ∈ S) = Finset.univ := by
          ext j; simp only [mem_filter, mem_univ, true_and, iff_true]; exact (hall_b j).mpr hx1
        rw [heq, card_univ, Fintype.card_fin, ht2_3]
      · apply card_eq_zero.mpr; ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact mt (hall_b j).mp hx1
    have hLcard : ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card +
        ((Finset.univ.image aS ∪ Finset.univ.image bS) \ S).card = 6 := by
      rw [card_inter_add_card_sdiff]
      have hd_abS : Disjoint (Finset.univ.image aS) (Finset.univ.image bS) := Finset.disjoint_left.mpr fun w h1 h2 => by
        rcases mem_image.mp h1 with ⟨i, _, rfl⟩; rcases mem_image.mp h2 with ⟨j, _, hj⟩; exact haS_ne_bS i j hj.symm
      rw [card_union_of_disjoint hd_abS, card_image_of_injective _ haS_inj, card_image_of_injective _ hbS_inj, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, ht1, ht2_3]
    refine ⟨hall_b, ha1_opp, ?_, ?_⟩
    · rw [hexS_card, hL_split, ha_cnt, hb_cnt]; split_ifs <;> omega
    · rw [hexT_card]; rw [hL_split, ha_cnt, hb_cnt] at hLcard; split_ifs at hLcard ⊢ <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hI1; obtain ⟨_, _, hS, hT⟩ := hI1_counts hI1; rw [hS, hT]; split_ifs <;> omega
  · intro hI2
    have hea3_nc : eaS ⟨3, by omega⟩ ∉ E_exp.Bstar.edgesCut S := by by_contra hc; simp [hc] at hI2; omega
    have ha2x2 : aS ⟨2, by omega⟩ ∈ S ↔ x₂ ∈ S := by by_contra hnot; exact hea3_nc (hea3_cut.mpr hnot)
    rw [hexS_card, hexT_card]
    exact hboth_light ⟨aS ⟨0, by omega⟩, mem_union_left _ (mem_image_of_mem _ (mem_univ _)), ha0x1⟩
      ⟨aS ⟨2, by omega⟩, mem_union_left _ (mem_image_of_mem _ (mem_univ _)), ha2x2⟩
  · intro hI1 hex2
    obtain ⟨hall_b, _, hS, _⟩ := hI1_counts hI1
    have hx1Not : x₁ ∉ S := by rw [hS] at hex2; split_ifs at hex2 with h; omega; exact h
    refine ⟨a ⟨1, by omega⟩, a ⟨2, by omega⟩, ea ⟨2, by omega⟩,
      fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega,
      (mem_erase.mp (ha_er _)).2, (mem_erase.mp (ha_er _)).2, ha_d3 _, ha_d3 _,
      hsubFJ (hun_eab ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ _))), hea_mid ⟨1, by omega⟩ (by dsimp; omega),
      fun f' hf' => by
        obtain ⟨w, hw, hinc⟩ := hcnt_ex f' hf'
        have hw_a : E_exp.proj w ∈ ({a ⟨1, by omega⟩, a ⟨2, by omega⟩} : Finset P) := by
          rcases mem_union.mp (mem_inter.mp hw).1 with ha | hb
          · rcases mem_image.mp ha with ⟨i, _, rfl⟩; rw [haS_proj]
            have hi := i.isLt; by_cases h0 : i.val = 0
            · exact absurd (ha0x1.mp ((Fin.ext h0 : i = ⟨0, by omega⟩) ▸ (mem_inter.mp hw).2)) hx1Not
            · by_cases h1 : i.val = 1
              · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; simp
              · have : i = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega); rw [this]; simp
          · exfalso; rcases mem_image.mp hb with ⟨j, _, rfl⟩
            exact hx1Not ((hall_b j).mp (mem_inter.mp hw).2)
        rcases hinc with hu | hv
        · left; rw [hu]; exact hw_a
        · right; rw [hv]; exact hw_a⟩
  · intro hI1 hex3
    obtain ⟨_, _, hS, _⟩ := hI1_counts hI1
    rw [hS] at hex3; split_ifs at hex3 <;> omega

/-- Local cut properties `(L1)–(L3)` for Petal Pair D (`t₁ = 3, t₂ = 3, r = 2`). -/
private lemma petal_cut_pairD
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o) (π : V → P)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    {X : P} {z t₁ t₂ : ℕ}
    (hpet : IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z)
    (hsubFJ : (B.quotient π).edgesIn ((B.quotient π).compVerts (B.proj π BF.edges) g) ⊆ B.proj π BF.edges)
    (ht1 : t₁ = 3) (ht2_3 : t₂ = 3)
    (a : Fin t₁ → P) (b : Fin t₂ → P)
    (ea : Fin (t₁ + 1) → B.Crossing π) (eb : Fin (t₂ + 1) → B.Crossing π)
    (ha_inj : Function.Injective a)
    (hun_ab : Finset.univ.image a ∪ Finset.univ.image b = ((B.quotient π).compVerts (B.proj π BF.edges) g).erase X)
    (hun_eab : Finset.univ.image ea ∪ Finset.univ.image eb = (B.quotient π).edgesIn ((B.quotient π).compVerts (B.proj π BF.edges) g))
    (hea_mid : ∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
      ({(B.quotient π).u (ea ⟨i.val + 1, by omega⟩), (B.quotient π).v (ea ⟨i.val + 1, by omega⟩)} : Finset P) = {a i, a ⟨i.val + 1, hi⟩})
    (x₁ x₂ : E_exp.Vstar)
    (aS : Fin t₁ → E_exp.Vstar) (bS : Fin t₂ → E_exp.Vstar) (eaS : Fin (t₁ + 1) → E_exp.Estar)
    (haS_proj : ∀ i : Fin t₁, E_exp.proj (aS i) = a i)
    (haS_inj : Function.Injective aS) (hbS_inj : Function.Injective bS)
    (haS_ne_bS : ∀ i j, aS i ≠ bS j)
    (heaS_0 : ({E_exp.Bstar.u (eaS ⟨0, by omega⟩), E_exp.Bstar.v (eaS ⟨0, by omega⟩)} : Finset E_exp.Vstar) = {x₁, aS ⟨0, by omega⟩})
    (heaS_mid : ∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
      ({E_exp.Bstar.u (eaS ⟨i.val + 1, by omega⟩), E_exp.Bstar.v (eaS ⟨i.val + 1, by omega⟩)} : Finset E_exp.Vstar) = {aS i, aS ⟨i.val + 1, hi⟩})
    (heaS_last : ({E_exp.Bstar.u (eaS ⟨t₁, by omega⟩), E_exp.Bstar.v (eaS ⟨t₁, by omega⟩)} : Finset E_exp.Vstar) = {aS ⟨t₁ - 1, by omega⟩, x₂})
    (S : Finset E_exp.Vstar) (rVal I_cut cLink cB : ℕ) (exS exT : Finset E_exp.Estar)
    (hr2 : rVal = 2)
    (hcnt_ex : ∀ e ∈ exS, ∃ w ∈ (Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S, E_exp.Bstar.u e = w ∨ E_exp.Bstar.v e = w)
    (hexS_card : exS.card = ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card)
    (hexT_card : exT.card = ((Finset.univ.image aS ∪ Finset.univ.image bS) \ S).card)
    (hcut_pair : ∀ (e : E_exp.Estar) (p q : E_exp.Vstar),
      ({E_exp.Bstar.u e, E_exp.Bstar.v e} : Finset E_exp.Vstar) = {p, q} →
      (e ∈ E_exp.Bstar.edgesCut S ↔ ¬ (p ∈ S ↔ q ∈ S)))
    (hcB_par : cB % 2 = 0 ↔ (x₁ ∈ S ↔ x₂ ∈ S))
    (hcCyc_even : (cLink + cB) % 2 = 0)
    (hcB_zero_all : cB = 0 → ∀ j : Fin t₂, bS j ∈ S ↔ x₁ ∈ S)
    (hIcut_decomp : I_cut = cLink + cB + (Finset.univ.filter fun i : Fin (t₁ + 1) => i.val ≠ rVal ∧ eaS i ∈ E_exp.Bstar.edgesCut S).card)
    (hboth_light : (∃ w₁ ∈ Finset.univ.image aS ∪ Finset.univ.image bS, w₁ ∈ S ↔ x₁ ∈ S) →
      (∃ w₂ ∈ Finset.univ.image aS ∪ Finset.univ.image bS, w₂ ∈ S ↔ x₂ ∈ S) →
      1 ≤ ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card ∧ 1 ≤ ((Finset.univ.image aS ∪ Finset.univ.image bS) \ S).card)
    (hL_split : ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card =
      (Finset.univ.filter fun i : Fin t₁ => aS i ∈ S).card + (Finset.univ.filter fun j : Fin t₂ => bS j ∈ S).card)
    (ha01 : aS ⟨1, by omega⟩ ∈ S ↔ aS ⟨0, by omega⟩ ∈ S)
    (ha2x2 : aS ⟨2, by omega⟩ ∈ S ↔ x₂ ∈ S) :
    (I_cut = 1 → 2 ≤ exS.card ∧ 2 ≤ exT.card) ∧
    (I_cut = 2 → 1 ≤ exS.card ∧ 1 ≤ exT.card) ∧
    (I_cut = 1 → exS.card = 2 →
      ∃ (p₁ p₂ : P) (eF : B.Crossing π),
        p₁ ≠ p₂ ∧ p₁ ∈ (B.quotient π).compVerts (B.proj π BF.edges) g ∧ p₂ ∈ (B.quotient π).compVerts (B.proj π BF.edges) g ∧
        (B.quotient π).deg Finset.univ p₁ = 3 ∧ (B.quotient π).deg Finset.univ p₂ = 3 ∧
        eF ∈ B.proj π BF.edges ∧ ({(B.quotient π).u eF, (B.quotient π).v eF} : Finset P) = {p₁, p₂} ∧
        ∀ e ∈ exS, E_exp.proj (E_exp.Bstar.u e) ∈ ({p₁, p₂} : Finset P) ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ ({p₁, p₂} : Finset P)) ∧
    (I_cut = 1 → exS.card = 3 →
      (∃ (p : Fin 3 → P) (e01 e12 : B.Crossing π),
        Function.Injective p ∧
        (∀ i : Fin 3, p i ∈ (B.quotient π).compVerts (B.proj π BF.edges) g ∧ (B.quotient π).deg Finset.univ (p i) = 3) ∧
        e01 ∈ B.proj π BF.edges ∧ e12 ∈ B.proj π BF.edges ∧
        ({(B.quotient π).u e01, (B.quotient π).v e01} : Finset P) = {p 0, p 1} ∧
        ({(B.quotient π).u e12, (B.quotient π).v e12} : Finset P) = {p 1, p 2} ∧
        ∀ e ∈ exS, E_exp.proj (E_exp.Bstar.u e) ∈ Finset.univ.image p ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ Finset.univ.image p) ∧
      (((B.quotient π).edgesCut ((B.quotient π).compVerts (B.proj π BF.edges) g)).card = 6 →
        ¬ IsHexSeparatorTriple
          ((B.quotient π).quotient ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk)
          g
          (Finset.univ.filter fun eQ => (E_exp.embedEdge eQ.1).1 ∈ exS))) := by
  have ha_er : ∀ i : Fin t₁, a i ∈ ((B.quotient π).compVerts (B.proj π BF.edges) g).erase X :=
    fun i => hun_ab ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have ha_d3 : ∀ i : Fin t₁, (B.quotient π).deg Finset.univ (a i) = 3 := fun i => hpet.2.2.2.2.2 _ (ha_er i)
  have hea1_uncut : eaS ⟨1, by omega⟩ ∉ E_exp.Bstar.edgesCut S := by
    rw [hcut_pair _ _ _ (heaS_mid ⟨0, by omega⟩ (by dsimp; omega))]; exact not_not.mpr ha01.symm
  have hea3_uncut : eaS ⟨3, by omega⟩ ∉ E_exp.Bstar.edgesCut S := by
    have h1 : (⟨3, by omega⟩ : Fin (t₁ + 1)) = ⟨t₁, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨2, by omega⟩ : Fin t₁) = ⟨t₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, hcut_pair _ _ _ heaS_last, ← h2]; exact not_not.mpr ha2x2
  have hcA_eq : (Finset.univ.filter fun i : Fin (t₁ + 1) => i.val ≠ rVal ∧ eaS i ∈ E_exp.Bstar.edgesCut S).card =
      if eaS ⟨0, by omega⟩ ∈ E_exp.Bstar.edgesCut S then 1 else 0 := by
    have hsub : (Finset.univ.filter fun i : Fin (t₁ + 1) => i.val ≠ rVal ∧ eaS i ∈ E_exp.Bstar.edgesCut S) =
        ({⟨0, by omega⟩} : Finset (Fin (t₁ + 1))).filter (fun i => eaS i ∈ E_exp.Bstar.edgesCut S) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hne, hc⟩; refine ⟨Fin.ext ?_, hc⟩
        have hi := i.isLt; by_cases h1 : i.val = 1
        · exfalso; exact hea1_uncut ((Fin.ext h1 : i = ⟨1, by omega⟩) ▸ hc)
        · by_cases h3 : i.val = 3
          · exfalso; exact hea3_uncut ((Fin.ext h3 : i = ⟨3, by omega⟩) ▸ hc)
          · dsimp; omega
      · rintro ⟨rfl, hc⟩; exact ⟨by dsimp; omega, hc⟩
    rw [hsub, Finset.filter_singleton]; split_ifs <;> simp
  have hea0_cut : eaS ⟨0, by omega⟩ ∈ E_exp.Bstar.edgesCut S ↔ ¬ (x₁ ∈ S ↔ aS ⟨0, by omega⟩ ∈ S) :=
    hcut_pair _ _ _ heaS_0
  rw [hIcut_decomp, hcA_eq]
  have hI1_counts : cLink + cB + (if eaS ⟨0, by omega⟩ ∈ E_exp.Bstar.edgesCut S then 1 else 0) = 1 →
      (∀ j : Fin t₂, bS j ∈ S ↔ x₁ ∈ S) ∧ (x₁ ∈ S ↔ x₂ ∈ S) ∧ (aS ⟨0, by omega⟩ ∈ S ↔ x₁ ∉ S) ∧
      exS.card = (if x₁ ∈ S then 4 else 2) ∧ exT.card = (if x₁ ∈ S then 2 else 4) := by
    intro hI1
    have hcCyc0 : cLink + cB = 0 := by split_ifs at hI1 <;> omega
    have hea0c : eaS ⟨0, by omega⟩ ∈ E_exp.Bstar.edgesCut S := by split_ifs at hI1 with hc; exact hc; omega
    have hx12S : x₁ ∈ S ↔ x₂ ∈ S := hcB_par.mp (by omega)
    have hall_b := hcB_zero_all (by omega)
    have ha0_opp : aS ⟨0, by omega⟩ ∈ S ↔ x₁ ∉ S := by
      have hnot := hea0_cut.mp hea0c
      constructor
      · intro h0 hx1; exact hnot ⟨fun _ => h0, fun _ => hx1⟩
      · intro hnx1; by_contra hna0; exact hnot ⟨fun hx1 => absurd hx1 hnx1, fun h0 => absurd h0 hna0⟩
    have ha_cnt : (Finset.univ.filter fun i : Fin t₁ => aS i ∈ S).card = if x₁ ∈ S then 1 else 2 := by
      split_ifs with hx1
      · have heq : (Finset.univ.filter fun i : Fin t₁ => aS i ∈ S) = {⟨2, by omega⟩} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro hiS; apply Fin.ext; dsimp; have hi := i.isLt; by_contra h2
            by_cases h0 : i.val = 0
            · exact (ha0_opp.mp ((Fin.ext h0 : i = ⟨0, by omega⟩) ▸ hiS)) hx1
            · exact (ha0_opp.mp (ha01.mp ((Fin.ext (by dsimp; omega) : i = ⟨1, by omega⟩) ▸ hiS))) hx1
          · rintro rfl; exact ha2x2.mpr (hx12S.mp hx1)
        rw [heq, card_singleton]
      · have heq : (Finset.univ.filter fun i : Fin t₁ => aS i ∈ S) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · intro hiS; have hi := i.isLt; by_cases h2 : i.val = 2
            · exact absurd (hx12S.mpr (ha2x2.mp ((Fin.ext h2 : i = ⟨2, by omega⟩) ▸ hiS))) hx1
            · by_cases h0 : i.val = 0
              · exact Or.inl (Fin.ext h0)
              · exact Or.inr (Fin.ext (by dsimp; omega))
          · rintro (rfl | rfl); exact ha0_opp.mpr hx1; exact ha01.mpr (ha0_opp.mpr hx1)
        rw [heq, card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    have hb_cnt : (Finset.univ.filter fun j : Fin t₂ => bS j ∈ S).card = if x₁ ∈ S then 3 else 0 := by
      split_ifs with hx1
      · have heq : (Finset.univ.filter fun j : Fin t₂ => bS j ∈ S) = Finset.univ := by
          ext j; simp only [mem_filter, mem_univ, true_and, iff_true]; exact (hall_b j).mpr hx1
        rw [heq, card_univ, Fintype.card_fin, ht2_3]
      · apply card_eq_zero.mpr; ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact mt (hall_b j).mp hx1
    have hLcard : ((Finset.univ.image aS ∪ Finset.univ.image bS) ∩ S).card +
        ((Finset.univ.image aS ∪ Finset.univ.image bS) \ S).card = 6 := by
      rw [card_inter_add_card_sdiff]
      have hd_abS : Disjoint (Finset.univ.image aS) (Finset.univ.image bS) := Finset.disjoint_left.mpr fun w h1 h2 => by
        rcases mem_image.mp h1 with ⟨i, _, rfl⟩; rcases mem_image.mp h2 with ⟨j, _, hj⟩; exact haS_ne_bS i j hj.symm
      rw [card_union_of_disjoint hd_abS, card_image_of_injective _ haS_inj, card_image_of_injective _ hbS_inj, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, ht1, ht2_3]
    refine ⟨hall_b, hx12S, ha0_opp, ?_, ?_⟩
    · rw [hexS_card, hL_split, ha_cnt, hb_cnt]; split_ifs <;> omega
    · rw [hexT_card]; rw [hL_split, ha_cnt, hb_cnt] at hLcard; split_ifs at hLcard ⊢ <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hI1; obtain ⟨_, _, _, hS, hT⟩ := hI1_counts hI1; rw [hS, hT]; split_ifs <;> omega
  · intro hI2
    have hea0_nc : eaS ⟨0, by omega⟩ ∉ E_exp.Bstar.edgesCut S := fun hc => by split_ifs at hI2; omega
    have ha0x1 : aS ⟨0, by omega⟩ ∈ S ↔ x₁ ∈ S := by by_contra hnot; exact hea0_nc (hea0_cut.mpr fun h => hnot h.symm)
    rw [hexS_card, hexT_card]
    exact hboth_light ⟨aS ⟨0, by omega⟩, mem_union_left _ (mem_image_of_mem _ (mem_univ _)), ha0x1⟩
      ⟨aS ⟨2, by omega⟩, mem_union_left _ (mem_image_of_mem _ (mem_univ _)), ha2x2⟩
  · intro hI1 hex2
    obtain ⟨hall_b, hx12S, _, hS, _⟩ := hI1_counts hI1
    have hx1Not : x₁ ∉ S := by rw [hS] at hex2; split_ifs at hex2 with h; omega; exact h
    refine ⟨a ⟨0, by omega⟩, a ⟨1, by omega⟩, ea ⟨1, by omega⟩,
      fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega,
      (mem_erase.mp (ha_er _)).2, (mem_erase.mp (ha_er _)).2, ha_d3 _, ha_d3 _,
      hsubFJ (hun_eab ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ _))), hea_mid ⟨0, by omega⟩ (by dsimp; omega),
      fun f' hf' => by
        obtain ⟨w, hw, hinc⟩ := hcnt_ex f' hf'
        have hw_a : E_exp.proj w ∈ ({a ⟨0, by omega⟩, a ⟨1, by omega⟩} : Finset P) := by
          rcases mem_union.mp (mem_inter.mp hw).1 with ha | hb
          · rcases mem_image.mp ha with ⟨i, _, rfl⟩; rw [haS_proj]
            have hi := i.isLt; by_cases h2 : i.val = 2
            · exact absurd (hx12S.mpr (ha2x2.mp ((Fin.ext h2 : i = ⟨2, by omega⟩) ▸ (mem_inter.mp hw).2))) hx1Not
            · by_cases h0 : i.val = 0
              · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; simp
              · have : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega); rw [this]; simp
          · exfalso; rcases mem_image.mp hb with ⟨j, _, rfl⟩
            exact hx1Not ((hall_b j).mp (mem_inter.mp hw).2)
        rcases hinc with hu | hv
        · left; rw [hu]; exact hw_a
        · right; rw [hv]; exact hw_a⟩
  · intro hI1 hex3
    obtain ⟨_, _, _, hS, _⟩ := hI1_counts hI1
    rw [hS] at hex3; split_ifs at hex3 <;> omega

/-- Generic cut-membership characterization for an edge with known unordered endpoints `{p, q}`. -/
private lemma mem_edgesCut_iff_of_pair {V₀ E₀ : Type*} [Fintype V₀] [Fintype E₀]
    [DecidableEq V₀] [DecidableEq E₀]
    (H : Coset.Multigraph V₀ E₀) (S : Finset V₀) (e : E₀) (p q : V₀)
    (hp : ({H.u e, H.v e} : Finset V₀) = {p, q}) :
    e ∈ H.edgesCut S ↔ ¬ (p ∈ S ↔ q ∈ S) := by
  have hu : H.u e ∈ ({p, q} : Finset _) := hp ▸ by simp
  have hv : H.v e ∈ ({p, q} : Finset _) := hp ▸ by simp
  simp only [Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and]
  rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
  · exact absurd (h1.trans h2.symm) (H.loopless _)
  · rw [h1, mem_singleton.mp h2]
    constructor
    · intro h hiff; exact h.elim (fun ⟨u, v⟩ => v (hiff.mp u)) (fun ⟨u, v⟩ => u (hiff.mpr v))
    · intro h
      rcases Classical.em (p ∈ S) with hpS | hpS
      · exact Or.inl ⟨hpS, fun hq => h ⟨fun _ => hq, fun _ => hpS⟩⟩
      · rcases Classical.em (q ∈ S) with hqS | hqS
        · exact Or.inr ⟨hpS, hqS⟩
        · exact absurd ⟨fun hp' => absurd hp' hpS, fun hq' => absurd hq' hqS⟩ h
  · rw [mem_singleton.mp h1, h2]
    constructor
    · intro h hiff; exact h.elim (fun ⟨u, v⟩ => v (hiff.mpr u)) (fun ⟨u, v⟩ => u (hiff.mp v))
    · intro h
      rcases Classical.em (q ∈ S) with hqS | hqS
      · exact Or.inl ⟨hqS, fun hp' => h ⟨fun _ => hqS, fun _ => hp'⟩⟩
      · rcases Classical.em (p ∈ S) with hpS | hpS
        · exact Or.inr ⟨hqS, hpS⟩
        · exact absurd ⟨fun hp' => absurd hp' hpS, fun hq' => absurd hq' hqS⟩ h
  · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) (H.loopless _)

/-- Generic cardinality decomposition of `(insert e₀ (image ea ∪ image eb)).erase f ∩ C`
for disjoint injective families `ea`, `eb` not hitting `e₀` with `ea r = f`. -/
private lemma card_insert_union_erase_inter_eq {α : Type*} [DecidableEq α]
    {m n : ℕ} (C : Finset α) (e₀ f : α)
    (ea : Fin m → α) (eb : Fin n → α)
    (hea_inj : Function.Injective ea) (heb_inj : Function.Injective eb)
    (hne_a : ∀ i, e₀ ≠ ea i) (hne_b : ∀ j, e₀ ≠ eb j)
    (hdisj_ab : ∀ i j, ea i ≠ eb j)
    (r : Fin m) (hrf : ea r = f) :
    ((insert e₀ (Finset.univ.image ea ∪ Finset.univ.image eb)).erase f ∩ C).card =
      (if e₀ ∈ C then 1 else 0) +
      (Finset.univ.filter fun j : Fin n => eb j ∈ C).card +
      (Finset.univ.filter fun i : Fin m => i.val ≠ r.val ∧ ea i ∈ C).card := by
  let E1 : Finset α := ({e₀} : Finset α).filter (· ∈ C)
  let E2 : Finset α := (Finset.univ.image eb).filter (· ∈ C)
  let E3 : Finset α := ((Finset.univ.image ea).erase f).filter (· ∈ C)
  have hEq : (insert e₀ (Finset.univ.image ea ∪ Finset.univ.image eb)).erase f ∩ C = E1 ∪ E2 ∪ E3 := by
    ext e
    simp only [E1, E2, E3, mem_inter, mem_erase, mem_insert, mem_union, mem_filter, mem_singleton, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hne, he | ⟨i, hi⟩ | ⟨j, hj⟩⟩, hc⟩
      · exact Or.inl (Or.inl ⟨he, hc⟩)
      · exact Or.inr ⟨⟨hne, ⟨i, hi⟩⟩, hc⟩
      · exact Or.inl (Or.inr ⟨⟨j, hj⟩, hc⟩)
    · rintro ((⟨he, hc⟩ | ⟨⟨j, hj⟩, hc⟩) | ⟨⟨hne, ⟨i, hi⟩⟩, hc⟩)
      · exact ⟨⟨fun h => hne_a r (he.symm.trans (h.trans hrf.symm)), Or.inl he⟩, hc⟩
      · exact ⟨⟨fun h => hdisj_ab r j (hrf.trans (h.symm.trans hj.symm)), Or.inr (Or.inr ⟨j, hj⟩)⟩, hc⟩
      · exact ⟨⟨hne, Or.inr (Or.inl ⟨i, hi⟩)⟩, hc⟩
  have hd12 : Disjoint E1 E2 := Finset.disjoint_left.mpr fun e h1 h2 => by
    have he0 : e = e₀ := mem_singleton.mp (mem_filter.mp h1).1
    rcases mem_image.mp (mem_filter.mp h2).1 with ⟨j, _, hj⟩
    exact hne_b j (he0.symm.trans hj.symm)
  have hd13 : Disjoint E1 E3 := Finset.disjoint_left.mpr fun e h1 h3 => by
    have he0 : e = e₀ := mem_singleton.mp (mem_filter.mp h1).1
    rcases mem_image.mp (mem_erase.mp (mem_filter.mp h3).1).2 with ⟨i, _, hi⟩
    exact hne_a i (he0.symm.trans hi.symm)
  have hd23 : Disjoint E2 E3 := Finset.disjoint_left.mpr fun e h2 h3 => by
    rcases mem_image.mp (mem_filter.mp h2).1 with ⟨j, _, hj⟩
    rcases mem_image.mp (mem_erase.mp (mem_filter.mp h3).1).2 with ⟨i, _, hi⟩
    exact hdisj_ab i j (hi.trans hj.symm)
  have hc1 : E1.card = if e₀ ∈ C then 1 else 0 := by
    dsimp only [E1]; split_ifs with hc
    · simp only [Finset.filter_singleton, hc, ↓reduceIte, card_singleton]
    · simp only [Finset.filter_singleton, hc, ↓reduceIte, card_empty]
  have hc2 : E2.card = (Finset.univ.filter fun j : Fin n => eb j ∈ C).card := by
    refine (Finset.card_bij (fun j _ => eb j) ?_ (fun _ _ _ _ h => heb_inj h) ?_).symm
    · intro j hj; exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j), (mem_filter.mp hj).2⟩
    · intro e he; obtain ⟨him, hcut⟩ := mem_filter.mp he
      rcases mem_image.mp him with ⟨j, _, hj⟩; exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj.symm ▸ hcut⟩, hj⟩
  have hc3 : E3.card = (Finset.univ.filter fun i : Fin m => i.val ≠ r.val ∧ ea i ∈ C).card := by
    refine (Finset.card_bij (fun i _ => ea i) ?_ (fun _ _ _ _ h => hea_inj h) ?_).symm
    · intro i hi; obtain ⟨hne, hcut⟩ := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hne (congrArg Fin.val (hea_inj (h.trans hrf.symm))),
        mem_image_of_mem _ (mem_univ i)⟩, hcut⟩
    · intro e he; obtain ⟨her, hcut⟩ := mem_filter.mp he
      obtain ⟨hne, him⟩ := mem_erase.mp her
      rcases mem_image.mp him with ⟨i, _, hi⟩
      refine ⟨i, mem_filter.mpr ⟨mem_univ i, fun heq => hne ?_, hi.symm ▸ hcut⟩, hi⟩
      rw [← hi, ← hrf]; congr 1; exact Fin.ext heq
  rw [hEq, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    card_union_of_disjoint hd12, hc1, hc2, hc3]

/-- Generic cardinality split of `(image a ∪ image b) ∩ S` for disjoint injective families `a`, `b`. -/
private lemma card_union_image_inter_eq {α : Type*} [DecidableEq α]
    {m n : ℕ} (S : Finset α) (a : Fin m → α) (b : Fin n → α)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hdisj : ∀ i j, a i ≠ b j) :
    ((Finset.univ.image a ∪ Finset.univ.image b) ∩ S).card =
      (Finset.univ.filter fun i : Fin m => a i ∈ S).card +
      (Finset.univ.filter fun j : Fin n => b j ∈ S).card := by
  have hd : Disjoint (Finset.univ.image a) (Finset.univ.image b) := Finset.disjoint_left.mpr fun w h1 h2 => by
    rcases mem_image.mp h1 with ⟨i, _, hi⟩; rcases mem_image.mp h2 with ⟨j, _, hj⟩
    exact hdisj i j (hi.trans hj.symm)
  rw [Finset.union_inter_distrib_right, card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
  congr 1
  · refine (Finset.card_bij (fun i _ => a i) (fun i hi => mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ i), (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => ha_inj h) (fun w hw => by rcases mem_image.mp (mem_inter.mp hw).1 with ⟨i, _, hi⟩; exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi.symm ▸ (mem_inter.mp hw).2⟩, hi⟩)).symm
  · refine (Finset.card_bij (fun j _ => b j) (fun j hj => mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ j), (mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => hb_inj h) (fun w hw => by rcases mem_image.mp (mem_inter.mp hw).1 with ⟨j, _, hj⟩; exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj.symm ▸ (mem_inter.mp hw).2⟩, hj⟩)).symm

/-- Parity and zero-cut invariance along the `b`-run chain `x₁ — bS 0 — ... — bS (t₂ - 1) — x₂`. -/
private lemma petal_b_chain_props {V₀ E₀ : Type*} [Fintype V₀] [Fintype E₀]
    [DecidableEq V₀] [DecidableEq E₀]
    (H : Coset.Multigraph V₀ E₀) (S : Finset V₀)
    {t₂ : ℕ} (ht2_pos : 0 < t₂)
    (x₁ x₂ : V₀) (bS : Fin t₂ → V₀) (ebS : Fin (t₂ + 1) → E₀)
    (hebS_0 : ({H.u (ebS ⟨0, Nat.succ_pos _⟩), H.v (ebS ⟨0, Nat.succ_pos _⟩)} : Finset V₀) = {x₁, bS ⟨0, ht2_pos⟩})
    (hebS_mid : ∀ (i : Fin t₂) (hi : i.val + 1 < t₂),
      ({H.u (ebS ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩), H.v (ebS ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩)} : Finset V₀) = {bS i, bS ⟨i.val + 1, hi⟩})
    (hebS_last : ({H.u (ebS ⟨t₂, Nat.lt_succ_self _⟩), H.v (ebS ⟨t₂, Nat.lt_succ_self _⟩)} : Finset V₀) = {bS ⟨t₂ - 1, Nat.sub_lt ht2_pos Nat.one_pos⟩, x₂}) :
    let cB : ℕ := (Finset.univ.filter fun j : Fin (t₂ + 1) => ebS j ∈ H.edgesCut S).card
    (cB % 2 = 0 ↔ (x₁ ∈ S ↔ x₂ ∈ S)) ∧
    (cB = 0 → ∀ j : Fin t₂, bS j ∈ S ↔ x₁ ∈ S) := by
  intro cB
  let wB (j : Fin (t₂ + 2)) : V₀ :=
    if h0 : j.val = 0 then x₁
    else if ht : j.val ≤ t₂ then bS ⟨j.val - 1, by omega⟩
    else x₂
  have hwB_ends : ∀ j : Fin (t₂ + 1), ({H.u (ebS j), H.v (ebS j)} : Finset V₀) =
      {wB j.castSucc, wB j.succ} := fun j => by
    by_cases hj0 : j.val = 0
    · have heq : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj0; rw [heq]
      have h1 : wB (⟨0, Nat.succ_pos _⟩ : Fin (t₂ + 1)).castSucc = x₁ := by dsimp only [wB]; simp
      have h2 : wB (⟨0, Nat.succ_pos _⟩ : Fin (t₂ + 1)).succ = bS ⟨0, ht2_pos⟩ := by
        dsimp only [wB]; simp only [Fin.val_succ, zero_add, one_ne_zero, ↓reduceDIte, show 1 ≤ t₂ by omega]
      rw [h1, h2]; exact hebS_0
    · by_cases hjt : j.val = t₂
      · have heq : j = ⟨t₂, Nat.lt_succ_self _⟩ := Fin.ext hjt; rw [heq]
        have h1 : wB (⟨t₂, Nat.lt_succ_self _⟩ : Fin (t₂ + 1)).castSucc = bS ⟨t₂ - 1, Nat.sub_lt ht2_pos Nat.one_pos⟩ := by
          dsimp only [wB]; simp only [Fin.val_castSucc, show t₂ ≠ 0 by omega, ↓reduceDIte, le_rfl]
        have h2 : wB (⟨t₂, Nat.lt_succ_self _⟩ : Fin (t₂ + 1)).succ = x₂ := by
          dsimp only [wB]; simp only [Fin.val_succ, show t₂ + 1 ≠ 0 by omega, ↓reduceDIte, show ¬ t₂ + 1 ≤ t₂ by omega]
        rw [h1, h2]; exact hebS_last
      · have h1 : wB j.castSucc = bS ⟨j.val - 1, by omega⟩ := by dsimp only [wB]; simp [hj0, show j.val ≤ t₂ by omega]
        have h2 : wB j.succ = bS ⟨j.val, by omega⟩ := by
          dsimp only [wB]; simp only [Fin.val_succ, show j.val + 1 ≠ 0 by omega, ↓reduceDIte, show j.val + 1 ≤ t₂ by omega]; rfl
        rw [h1, h2]
        have hmid := hebS_mid ⟨j.val - 1, by omega⟩ (by dsimp; omega)
        have heq1 : (⟨j.val - 1 + 1, by omega⟩ : Fin (t₂ + 1)) = j := Fin.ext (by dsimp; omega)
        have heq2 : (⟨j.val - 1 + 1, by omega⟩ : Fin t₂) = ⟨j.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq1, heq2] at hmid; exact hmid
  constructor
  · have h := cut_chain_parity H S (t₂ + 1) wB ebS hwB_ends
    have h0 : wB 0 = x₁ := by dsimp only [wB]; simp
    have hl : wB (Fin.last (t₂ + 1)) = x₂ := by dsimp only [wB, Fin.last]; simp [show ¬ t₂ + 1 ≤ t₂ by omega]
    rw [h0, hl] at h; exact h
  · intro h0
    have hno_eb : ∀ i : Fin (t₂ + 1), wB i.castSucc ∈ S ↔ wB i.succ ∈ S := fun i => by
      by_contra hnot
      have hmem : i ∈ Finset.univ.filter (fun j : Fin (t₂ + 1) => ebS j ∈ H.edgesCut S) :=
        mem_filter.mpr ⟨mem_univ i, (mem_edgesCut_iff_of_pair H S _ _ _ (hwB_ends i)).mpr hnot⟩
      have hpos : 0 < cB := card_pos.mpr ⟨i, hmem⟩
      omega
    suffices ∀ (n : ℕ) (hn : n < t₂ + 2), wB ⟨n, hn⟩ ∈ S ↔ x₁ ∈ S by
      intro j
      have h1 := this (j.val + 1) (by omega)
      have hw : wB ⟨j.val + 1, by omega⟩ = bS j := by
        dsimp only [wB]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, show j.val + 1 ≤ t₂ by omega]; rfl
      rwa [hw] at h1
    intro n; induction n with
    | zero => intro _; have hwx : wB ⟨0, by omega⟩ = x₁ := by dsimp only [wB]; simp
              rw [hwx]
    | succ n ih =>
      intro hn
      have hstep := hno_eb ⟨n, by omega⟩
      exact hstep.symm.trans (ih (by omega))

set_option maxHeartbeats 400000 in
/-- Normalized local cut properties `(L1)–(L3)` for any petal group, dispatching to
`petal_cut_pairA`–`petal_cut_pairD` with opaque cut counts and zero dependent `rfl` substitutions. -/
private lemma petal_cut_props
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o) (π : V → P)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    {X : P} {z : ℕ} (hpet : IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z)
    (hsubFJ : (B.quotient π).edgesIn ((B.quotient π).compVerts (B.proj π BF.edges) g) ⊆ B.proj π BF.edges)
    (hcut_z : ((B.quotient π).edgesCut ((B.quotient π).compVerts (B.proj π BF.edges) g)).card = z)
    {t₁ t₂ : ℕ} (ht₁₂ : (t₁ = 2 ∧ t₂ = 3) ∨ (t₁ = 2 ∧ t₂ = 4) ∨ (t₁ = 3 ∧ t₂ = 3))
    (a : Fin t₁ → P) (b : Fin t₂ → P)
    (ea : Fin (t₁ + 1) → B.Crossing π) (eb : Fin (t₂ + 1) → B.Crossing π)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hdisj_ab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (hun_ab : Finset.univ.image a ∪ Finset.univ.image b = ((B.quotient π).compVerts (B.proj π BF.edges) g).erase X)
    (hdisj_eab : Disjoint (Finset.univ.image ea) (Finset.univ.image eb))
    (hun_eab : Finset.univ.image ea ∪ Finset.univ.image eb = (B.quotient π).edgesIn ((B.quotient π).compVerts (B.proj π BF.edges) g))
    (hea_mid : ∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
      ({(B.quotient π).u (ea ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩), (B.quotient π).v (ea ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩)} : Finset P) = {a i, a ⟨i.val + 1, hi⟩})
    (heb_mid : ∀ (i : Fin t₂) (hi : i.val + 1 < t₂),
      ({(B.quotient π).u (eb ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩), (B.quotient π).v (eb ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩)} : Finset P) = {b i, b ⟨i.val + 1, hi⟩})
    (x₁ x₂ : E_exp.Vstar) (e_link : E_exp.Estar)
    (aS : Fin t₁ → E_exp.Vstar) (bS : Fin t₂ → E_exp.Vstar)
    (eaS : Fin (t₁ + 1) → E_exp.Estar) (ebS : Fin (t₂ + 1) → E_exp.Estar)
    (heaS_def : ∀ i, eaS i = (E_exp.embedEdge (ea i)).1)
    (hebS_def : ∀ j, ebS j = (E_exp.embedEdge (eb j)).1)
    (haS_proj : ∀ i : Fin t₁, E_exp.proj (aS i) = a i)
    (hbS_proj : ∀ j : Fin t₂, E_exp.proj (bS j) = b j)
    (haS_inj : Function.Injective aS) (hbS_inj : Function.Injective bS)
    (haS_ne_bS : ∀ i j, aS i ≠ bS j)
    (heaS_inj : Function.Injective eaS) (hebS_inj : Function.Injective ebS)
    (hlink_ne_emb : ∀ eJ : B.Crossing π, e_link ≠ (E_exp.embedEdge eJ).1)
    (hlink_ends : ({E_exp.Bstar.u e_link, E_exp.Bstar.v e_link} : Finset E_exp.Vstar) = {x₁, x₂})
    (heaS_0 : ({E_exp.Bstar.u (eaS ⟨0, Nat.succ_pos _⟩), E_exp.Bstar.v (eaS ⟨0, Nat.succ_pos _⟩)} : Finset E_exp.Vstar) =
      {x₁, aS ⟨0, by rcases ht₁₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)⟩})
    (heaS_mid : ∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
      ({E_exp.Bstar.u (eaS ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩), E_exp.Bstar.v (eaS ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩)} : Finset E_exp.Vstar) = {aS i, aS ⟨i.val + 1, hi⟩})
    (heaS_last : ({E_exp.Bstar.u (eaS ⟨t₁, Nat.lt_succ_self _⟩), E_exp.Bstar.v (eaS ⟨t₁, Nat.lt_succ_self _⟩)} : Finset E_exp.Vstar) =
      {aS ⟨t₁ - 1, by rcases ht₁₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)⟩, x₂})
    (hebS_0 : ({E_exp.Bstar.u (ebS ⟨0, Nat.succ_pos _⟩), E_exp.Bstar.v (ebS ⟨0, Nat.succ_pos _⟩)} : Finset E_exp.Vstar) =
      {x₁, bS ⟨0, by rcases ht₁₂ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; decide)⟩})
    (hebS_mid : ∀ (i : Fin t₂) (hi : i.val + 1 < t₂),
      ({E_exp.Bstar.u (ebS ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩), E_exp.Bstar.v (ebS ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩)} : Finset E_exp.Vstar) = {bS i, bS ⟨i.val + 1, hi⟩})
    (hebS_last : ({E_exp.Bstar.u (ebS ⟨t₂, Nat.lt_succ_self _⟩), E_exp.Bstar.v (ebS ⟨t₂, Nat.lt_succ_self _⟩)} : Finset E_exp.Vstar) =
      {bS ⟨t₂ - 1, by rcases ht₁₂ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; decide)⟩, x₂})
    (hVgstar_eq : groupVertsStar E_exp g = {x₁, x₂} ∪ (Finset.univ.image aS ∪ Finset.univ.image bS))
    (hL_sub : Finset.univ.image aS ∪ Finset.univ.image bS ⊆ groupVertsStar E_exp g)
    (hL1 : ∀ w ∈ Finset.univ.image aS ∪ Finset.univ.image bS,
      ((E_exp.Bstar.edgesCut (groupVertsStar E_exp g)).filter fun e => E_exp.Bstar.u e = w ∨ E_exp.Bstar.v e = w).card = 1)
    (hL0 : ∀ w ∈ groupVertsStar E_exp g, w ∉ Finset.univ.image aS ∪ Finset.univ.image bS →
      ∀ e ∈ E_exp.Bstar.edgesCut (groupVertsStar E_exp g), E_exp.Bstar.u e ≠ w ∧ E_exp.Bstar.v e ≠ w)
    (hedges_Vg_eq : E_exp.Bstar.edgesIn (groupVertsStar E_exp g) = insert e_link (Finset.univ.image eaS ∪ Finset.univ.image ebS))
    (r : Fin (t₁ + 2)) (f : E_exp.Estar) (S : Finset E_exp.Vstar)
    (hr_case : (t₁ = 2 ∧ r.val = 0) ∨ (t₁ = 2 ∧ r.val = 1) ∨ (t₁ = 3 ∧ r.val = 1) ∨ (t₁ = 3 ∧ r.val = 2))
    (hrf_ea : eaS ⟨r.val, by rcases hr_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h2, h1]; decide)⟩ = f)
    (hne1 : (groupVertsStar E_exp g ∩ S).Nonempty)
    (hne2 : (groupVertsStar E_exp g \ S).Nonempty)
    (hnorm_prev :
      let vc : Fin (t₁ + 2) → E_exp.Vstar := fun i =>
        if h0 : i.val = 0 then x₁ else if ht : i.val ≤ t₁ then aS ⟨i.val - 1, by omega⟩ else x₂
      vc r ∈ S ↔ vc (prevMod (Nat.succ_pos _) r) ∈ S)
    (hnorm_next :
      let vc : Fin (t₁ + 2) → E_exp.Vstar := fun i =>
        if h0 : i.val = 0 then x₁ else if ht : i.val ≤ t₁ then aS ⟨i.val - 1, by omega⟩ else x₂
      vc (nextMod (Nat.succ_pos _) r) ∈ S ↔ vc (nextMod (Nat.succ_pos _) (nextMod (Nat.succ_pos _) r)) ∈ S) :
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    let Vgstar := groupVertsStar E_exp g
    let I_cut := ((E_exp.Bstar.edgesIn Vgstar).erase f ∩ E_exp.Bstar.edgesCut S).card
    let exS := (E_exp.Bstar.edgesCut Vgstar).filter fun e =>
      (E_exp.Bstar.u e ∈ Vgstar ∧ E_exp.Bstar.u e ∈ S) ∨
      (E_exp.Bstar.v e ∈ Vgstar ∧ E_exp.Bstar.v e ∈ S)
    let exT := E_exp.Bstar.edgesCut Vgstar \ exS
    (I_cut = 1 → 2 ≤ exS.card ∧ 2 ≤ exT.card) ∧
    (I_cut = 2 → 1 ≤ exS.card ∧ 1 ≤ exT.card) ∧
    (I_cut = 1 → exS.card = 2 →
      ∃ (p₁ p₂ : P) (eF : B.Crossing π),
        p₁ ≠ p₂ ∧ p₁ ∈ J.compVerts FJ g ∧ p₂ ∈ J.compVerts FJ g ∧
        J.deg Finset.univ p₁ = 3 ∧ J.deg Finset.univ p₂ = 3 ∧
        eF ∈ FJ ∧ ({J.u eF, J.v eF} : Finset P) = {p₁, p₂} ∧
        ∀ e ∈ exS, E_exp.proj (E_exp.Bstar.u e) ∈ ({p₁, p₂} : Finset P) ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ ({p₁, p₂} : Finset P)) ∧
    (I_cut = 1 → exS.card = 3 →
      (∃ (p : Fin 3 → P) (e01 e12 : B.Crossing π),
        Function.Injective p ∧
        (∀ i : Fin 3, p i ∈ J.compVerts FJ g ∧ J.deg Finset.univ (p i) = 3) ∧
        e01 ∈ FJ ∧ e12 ∈ FJ ∧
        ({J.u e01, J.v e01} : Finset P) = {p 0, p 1} ∧
        ({J.u e12, J.v e12} : Finset P) = {p 1, p 2} ∧
        ∀ e ∈ exS, E_exp.proj (E_exp.Bstar.u e) ∈ Finset.univ.image p ∨
                   E_exp.proj (E_exp.Bstar.v e) ∈ Finset.univ.image p) ∧
      ((J.edgesCut (J.compVerts FJ g)).card = 6 →
        ¬ IsHexSeparatorTriple
          (J.quotient (J.toSimpleGraph FJ).connectedComponentMk)
          g
          (Finset.univ.filter fun eQ => (E_exp.embedEdge eQ.1).1 ∈ exS))) := by
  intro J FJ Vgstar I_cut exS exT
  let L : Finset E_exp.Vstar := Finset.univ.image aS ∪ Finset.univ.image bS
  let vc : Fin (t₁ + 2) → E_exp.Vstar := fun i =>
    if h0 : i.val = 0 then x₁ else if ht : i.val ≤ t₁ then aS ⟨i.val - 1, by omega⟩ else x₂
  have ht2_34 : t₂ = 3 ∨ t₂ = 4 := by
    rcases ht₁₂ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  have hcnt := card_exS_eq_light_count E_exp g L hL_sub hL1 hL0 S
  have hcut_pair : ∀ (e : E_exp.Estar) (p q : E_exp.Vstar),
      ({E_exp.Bstar.u e, E_exp.Bstar.v e} : Finset E_exp.Vstar) = {p, q} →
      (e ∈ E_exp.Bstar.edgesCut S ↔ ¬ (p ∈ S ↔ q ∈ S)) := fun e p q hp =>
    mem_edgesCut_iff_of_pair E_exp.Bstar S e p q hp
  have ht2_pos : 0 < t₂ := by rcases ht2_34 with h | h <;> (rw [h]; decide)
  have hBchain := petal_b_chain_props E_exp.Bstar S ht2_pos x₁ x₂ bS ebS hebS_0 hebS_mid hebS_last
  let cB : ℕ := (Finset.univ.filter fun j : Fin (t₂ + 1) => ebS j ∈ E_exp.Bstar.edgesCut S).card
  have hcB_par : cB % 2 = 0 ↔ (x₁ ∈ S ↔ x₂ ∈ S) := hBchain.1
  have hlink_cut : e_link ∈ E_exp.Bstar.edgesCut S ↔ ¬ (x₁ ∈ S ↔ x₂ ∈ S) := hcut_pair e_link x₁ x₂ hlink_ends
  let cLink : ℕ := if e_link ∈ E_exp.Bstar.edgesCut S then 1 else 0
  have hcCyc_even : (cLink + cB) % 2 = 0 := by
    dsimp only [cLink]; split_ifs with hlc
    · have hnot := hlink_cut.mp hlc; have hodd := mt hcB_par.mp hnot; omega
    · have hsame : x₁ ∈ S ↔ x₂ ∈ S := by by_contra hnot; exact hlc (hlink_cut.mpr hnot)
      have hev := hcB_par.mpr hsame; omega
  have hcB_zero_all : cB = 0 → ∀ j : Fin t₂, bS j ∈ S ↔ x₁ ∈ S := hBchain.2
  have hr_le : r.val ≤ t₁ := by
    rcases hr_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h2, h1]; decide)
  have hIcut_decomp : I_cut =
      cLink + cB + (Finset.univ.filter fun i : Fin (t₁ + 1) => i.val ≠ r.val ∧ eaS i ∈ E_exp.Bstar.edgesCut S).card := by
    change ((E_exp.Bstar.edgesIn Vgstar).erase f ∩ E_exp.Bstar.edgesCut S).card = _
    rw [hedges_Vg_eq]
    exact card_insert_union_erase_inter_eq (E_exp.Bstar.edgesCut S) e_link f eaS ebS
      heaS_inj hebS_inj
      (fun i => (heaS_def i).symm ▸ hlink_ne_emb (ea i))
      (fun j => (hebS_def j).symm ▸ hlink_ne_emb (eb j))
      (fun i j h => Finset.disjoint_left.mp hdisj_eab (mem_image_of_mem _ (mem_univ i))
        (by
          have h2 : ea i = eb j := E_exp.embedEdge.injective (Subtype.ext ((heaS_def i).symm.trans (h.trans (hebS_def j))))
          rw [h2]; exact mem_image_of_mem _ (mem_univ j)))
      ⟨r.val, Nat.lt_succ_of_le hr_le⟩ hrf_ea
  have hboth_light : (∃ w₁ ∈ L, w₁ ∈ S ↔ x₁ ∈ S) → (∃ w₂ ∈ L, w₂ ∈ S ↔ x₂ ∈ S) →
      1 ≤ (L ∩ S).card ∧ 1 ≤ (L \ S).card := by
    rintro ⟨w₁, hw1L, hw1⟩ ⟨w₂, hw2L, hw2⟩
    constructor
    · obtain ⟨u, hu⟩ := hne1; obtain ⟨huV, huS⟩ := mem_inter.mp hu
      rw [hVgstar_eq] at huV; rcases mem_union.mp huV with hx' | huL
      · rcases mem_insert.mp hx' with h1 | h2
        · exact card_pos.mpr ⟨w₁, mem_inter.mpr ⟨hw1L, hw1.mpr (h1 ▸ huS)⟩⟩
        · exact card_pos.mpr ⟨w₂, mem_inter.mpr ⟨hw2L, hw2.mpr (mem_singleton.mp h2 ▸ huS)⟩⟩
      · exact card_pos.mpr ⟨u, mem_inter.mpr ⟨huL, huS⟩⟩
    · obtain ⟨u, hu⟩ := hne2; obtain ⟨huV, huS⟩ := mem_sdiff.mp hu
      rw [hVgstar_eq] at huV; rcases mem_union.mp huV with hx' | huL
      · rcases mem_insert.mp hx' with h1 | h2
        · exact card_pos.mpr ⟨w₁, mem_sdiff.mpr ⟨hw1L, mt hw1.mp (h1 ▸ huS)⟩⟩
        · exact card_pos.mpr ⟨w₂, mem_sdiff.mpr ⟨hw2L, mt hw2.mp (mem_singleton.mp h2 ▸ huS)⟩⟩
      · exact card_pos.mpr ⟨u, mem_sdiff.mpr ⟨huL, huS⟩⟩
  have hL_split : (L ∩ S).card = (Finset.univ.filter fun i : Fin t₁ => aS i ∈ S).card +
      (Finset.univ.filter fun j : Fin t₂ => bS j ∈ S).card :=
    card_union_image_inter_eq S aS bS haS_inj hbS_inj haS_ne_bS
  -- Dispatch to the 4 pair lemmas (with zero `omega` scans over the large context)!
  have ht1_pos : 0 < t₁ + 2 := Nat.succ_pos _
  have h0t1 : 0 < t₁ := by rcases ht₁₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)
  have h1t1 : 1 < t₁ := by rcases ht₁₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)
  rcases hr_case with ⟨ht1, hr0⟩ | ⟨ht1, hr1⟩ | ⟨ht1, hr1⟩ | ⟨ht1, hr2⟩
  · have ha01 : aS ⟨0, h0t1⟩ ∈ S ↔ aS ⟨1, h1t1⟩ ∈ S := by
      have h1 : vc (nextMod ht1_pos r) = aS ⟨0, h0t1⟩ := by
        dsimp only [vc, nextMod]; simp only [hr0, ht1, zero_add, show 1 % (2 + 2) = 1 by decide, one_ne_zero, ↓reduceDIte, show 1 ≤ 2 by decide]
      have h2 : vc (nextMod ht1_pos (nextMod ht1_pos r)) = aS ⟨1, h1t1⟩ := by
        dsimp only [vc, nextMod]; simp only [hr0, ht1, zero_add, show 1 % (2 + 2) = 1 by decide, show (1 + 1) % (2 + 2) = 2 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceDIte, le_rfl]
      change vc (nextMod ht1_pos r) ∈ S ↔ vc (nextMod ht1_pos (nextMod ht1_pos r)) ∈ S at hnorm_next
      rwa [h1, h2] at hnorm_next
    have hx12S : x₁ ∈ S ↔ x₂ ∈ S := by
      have h1 : vc r = x₁ := by dsimp only [vc]; simp [hr0]
      have h2 : vc (prevMod ht1_pos r) = x₂ := by
        dsimp only [vc, prevMod]; simp only [hr0, ht1, show (0 + (2 + 2) - 1) % (2 + 2) = 3 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceDIte, show ¬ 3 ≤ 2 by decide]
      change vc r ∈ S ↔ vc (prevMod ht1_pos r) ∈ S at hnorm_prev
      rwa [h1, h2] at hnorm_prev
    exact petal_cut_pairA B o BF π E_exp g hpet hsubFJ hcut_z ht1 ht2_34 a b ea eb ha_inj hb_inj
      hdisj_ab hun_ab hun_eab hea_mid heb_mid x₁ x₂ e_link aS bS eaS haS_proj hbS_proj haS_inj hbS_inj haS_ne_bS
      heaS_mid heaS_last S r.val I_cut cLink cB exS exT hr0 hcnt.2.2 hcnt.1 hcnt.2.1 hcut_pair hcB_par hlink_cut rfl
      hcB_zero_all hIcut_decomp hboth_light hL_split ha01 hx12S
  · have ha0x1 : aS ⟨0, h0t1⟩ ∈ S ↔ x₁ ∈ S := by
      have h1 : vc r = aS ⟨0, h0t1⟩ := by dsimp only [vc]; simp [hr1, ht1]
      have h2 : vc (prevMod ht1_pos r) = x₁ := by dsimp only [vc, prevMod]; simp [hr1, ht1]
      change vc r ∈ S ↔ vc (prevMod ht1_pos r) ∈ S at hnorm_prev
      rwa [h1, h2] at hnorm_prev
    have ha1x2 : aS ⟨1, h1t1⟩ ∈ S ↔ x₂ ∈ S := by
      have h1 : vc (nextMod ht1_pos r) = aS ⟨1, h1t1⟩ := by
        dsimp only [vc, nextMod]; simp only [hr1, ht1, show (1 + 1) % (2 + 2) = 2 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceDIte, le_rfl]
      have h2 : vc (nextMod ht1_pos (nextMod ht1_pos r)) = x₂ := by
        dsimp only [vc, nextMod]; simp only [hr1, ht1, show (1 + 1) % (2 + 2) = 2 by decide, show (2 + 1) % (2 + 2) = 3 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceDIte, show ¬ 3 ≤ 2 by decide]
      change vc (nextMod ht1_pos r) ∈ S ↔ vc (nextMod ht1_pos (nextMod ht1_pos r)) ∈ S at hnorm_next
      rwa [h1, h2] at hnorm_next
    exact petal_cut_pairB B o BF π E_exp g ht1 x₁ x₂ aS bS eaS heaS_0 heaS_last S r.val I_cut cLink cB exS exT hr1
      hcnt.1 hcnt.2.1 hcut_pair hcCyc_even hIcut_decomp hboth_light ha0x1 ha1x2
  · have ht2_3 : t₂ = 3 := by
      rcases ht₁₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd (ht1.symm.trans h) (by decide)
      · exact absurd (ht1.symm.trans h) (by decide)
      · exact h
    have h2t1 : 2 < t₁ := ht1.symm ▸ (by decide : 2 < 3)
    have ha0x1 : aS ⟨0, h0t1⟩ ∈ S ↔ x₁ ∈ S := by
      have h1 : vc r = aS ⟨0, h0t1⟩ := by dsimp only [vc]; simp [hr1, ht1]
      have h2 : vc (prevMod ht1_pos r) = x₁ := by dsimp only [vc, prevMod]; simp [hr1, ht1]
      change vc r ∈ S ↔ vc (prevMod ht1_pos r) ∈ S at hnorm_prev
      rwa [h1, h2] at hnorm_prev
    have ha12 : aS ⟨1, h1t1⟩ ∈ S ↔ aS ⟨2, h2t1⟩ ∈ S := by
      have h1 : vc (nextMod ht1_pos r) = aS ⟨1, h1t1⟩ := by
        dsimp only [vc, nextMod]; simp only [hr1, ht1, show (1 + 1) % (3 + 2) = 2 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceDIte, show 2 ≤ 3 by decide]
      have h2 : vc (nextMod ht1_pos (nextMod ht1_pos r)) = aS ⟨2, h2t1⟩ := by
        dsimp only [vc, nextMod]; simp only [hr1, ht1, show (1 + 1) % (3 + 2) = 2 by decide, show (2 + 1) % (3 + 2) = 3 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceDIte, le_rfl]
      change vc (nextMod ht1_pos r) ∈ S ↔ vc (nextMod ht1_pos (nextMod ht1_pos r)) ∈ S at hnorm_next
      rwa [h1, h2] at hnorm_next
    exact petal_cut_pairC B o BF π E_exp g hpet hsubFJ ht1 ht2_3 a b ea eb ha_inj hun_ab hun_eab hea_mid
      x₁ x₂ aS bS eaS haS_proj haS_inj hbS_inj haS_ne_bS heaS_0 heaS_mid heaS_last
      S r.val I_cut cLink cB exS exT hr1 hcnt.2.2 hcnt.1 hcnt.2.1 hcut_pair hcB_par hcCyc_even hcB_zero_all
      hIcut_decomp hboth_light hL_split ha0x1 ha12
  · have ht2_3 : t₂ = 3 := by
      rcases ht₁₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd (ht1.symm.trans h) (by decide)
      · exact absurd (ht1.symm.trans h) (by decide)
      · exact h
    have h2t1 : 2 < t₁ := ht1.symm ▸ (by decide : 2 < 3)
    have ha01 : aS ⟨1, h1t1⟩ ∈ S ↔ aS ⟨0, h0t1⟩ ∈ S := by
      have h1 : vc r = aS ⟨1, h1t1⟩ := by dsimp only [vc]; simp [hr2, ht1]
      have h2 : vc (prevMod ht1_pos r) = aS ⟨0, h0t1⟩ := by
        dsimp only [vc, prevMod]; simp only [hr2, ht1, show (2 + (3 + 2) - 1) % (3 + 2) = 1 by decide, one_ne_zero, ↓reduceDIte, show 1 ≤ 3 by decide]
      change vc r ∈ S ↔ vc (prevMod ht1_pos r) ∈ S at hnorm_prev
      rwa [h1, h2] at hnorm_prev
    have ha2x2 : aS ⟨2, h2t1⟩ ∈ S ↔ x₂ ∈ S := by
      have h1 : vc (nextMod ht1_pos r) = aS ⟨2, h2t1⟩ := by
        dsimp only [vc, nextMod]; simp only [hr2, ht1, show (2 + 1) % (3 + 2) = 3 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceDIte, le_rfl]
      have h2 : vc (nextMod ht1_pos (nextMod ht1_pos r)) = x₂ := by
        dsimp only [vc, nextMod]; simp only [hr2, ht1, show (2 + 1) % (3 + 2) = 3 by decide, show (3 + 1) % (3 + 2) = 4 by decide, show (4 : ℕ) ≠ 0 by decide, ↓reduceDIte, show ¬ 4 ≤ 3 by decide]
      change vc (nextMod ht1_pos r) ∈ S ↔ vc (nextMod ht1_pos (nextMod ht1_pos r)) ∈ S at hnorm_next
      rwa [h1, h2] at hnorm_next
    exact petal_cut_pairD B o BF π E_exp g hpet hsubFJ ht1 ht2_3 a b ea eb ha_inj hun_ab hun_eab hea_mid
      x₁ x₂ aS bS eaS haS_proj haS_inj hbS_inj haS_ne_bS heaS_0 heaS_mid heaS_last
      S r.val I_cut cLink cB exS exT hr2 hcnt.2.2 hcnt.1 hcnt.2.1 hcut_pair hcB_par hcCyc_even hcB_zero_all
      hIcut_decomp hboth_light hL_split ha01 ha2x2

/-- Connectedness of a petal group's expanded vertices after deleting an eligible `a`-run edge. -/
private lemma petal_conn_minus
    (B : Coset.Multigraph V E) {o : V} (BF : BlockFactor B o) (π : V → P)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    {t₁ t₂ : ℕ} (ht1_23 : t₁ = 2 ∨ t₁ = 3) (ht2_34 : t₂ = 3 ∨ t₂ = 4)
    (ea : Fin (t₁ + 1) → B.Crossing π) (eb : Fin (t₂ + 1) → B.Crossing π)
    (hdisj_eab : Disjoint (Finset.univ.image ea) (Finset.univ.image eb))
    (x₁ x₂ : E_exp.Vstar) (e_link : E_exp.Estar)
    (aS : Fin t₁ → E_exp.Vstar) (bS : Fin t₂ → E_exp.Vstar)
    (eaS : Fin (t₁ + 1) → E_exp.Estar) (ebS : Fin (t₂ + 1) → E_exp.Estar)
    (heaS_def : ∀ i, eaS i = (E_exp.embedEdge (ea i)).1)
    (hebS_def : ∀ j, ebS j = (E_exp.embedEdge (eb j)).1)
    (heaS_inj : Function.Injective eaS)
    (hlink_ne_emb : ∀ eJ : B.Crossing π, e_link ≠ (E_exp.embedEdge eJ).1)
    (hlink_ends : ({E_exp.Bstar.u e_link, E_exp.Bstar.v e_link} : Finset E_exp.Vstar) = {x₁, x₂})
    (heaS_0 : ({E_exp.Bstar.u (eaS ⟨0, by omega⟩), E_exp.Bstar.v (eaS ⟨0, by omega⟩)} : Finset E_exp.Vstar) = {x₁, aS ⟨0, by omega⟩})
    (heaS_mid : ∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
      ({E_exp.Bstar.u (eaS ⟨i.val + 1, by omega⟩), E_exp.Bstar.v (eaS ⟨i.val + 1, by omega⟩)} : Finset E_exp.Vstar) = {aS i, aS ⟨i.val + 1, hi⟩})
    (heaS_last : ({E_exp.Bstar.u (eaS ⟨t₁, by omega⟩), E_exp.Bstar.v (eaS ⟨t₁, by omega⟩)} : Finset E_exp.Vstar) = {aS ⟨t₁ - 1, by omega⟩, x₂})
    (hebS_0 : ({E_exp.Bstar.u (ebS ⟨0, by omega⟩), E_exp.Bstar.v (ebS ⟨0, by omega⟩)} : Finset E_exp.Vstar) = {x₁, bS ⟨0, by omega⟩})
    (hebS_mid : ∀ (i : Fin t₂) (hi : i.val + 1 < t₂),
      ({E_exp.Bstar.u (ebS ⟨i.val + 1, by omega⟩), E_exp.Bstar.v (ebS ⟨i.val + 1, by omega⟩)} : Finset E_exp.Vstar) = {bS i, bS ⟨i.val + 1, hi⟩})
    (hVgstar_eq : groupVertsStar E_exp g = {x₁, x₂} ∪ (Finset.univ.image aS ∪ Finset.univ.image bS))
    (hedges_Vg_eq : E_exp.Bstar.edgesIn (groupVertsStar E_exp g) = insert e_link (Finset.univ.image eaS ∪ Finset.univ.image ebS))
    (r : Fin (t₁ + 2)) (f : E_exp.Estar) (hr_lt : r.val ≤ t₁) (hrf_ea : eaS ⟨r.val, by omega⟩ = f)
    {x y : E_exp.Vstar} (hx : x ∈ groupVertsStar E_exp g) (hy : y ∈ groupVertsStar E_exp g) :
    (E_exp.Bstar.toSimpleGraph ((E_exp.Bstar.edgesIn (groupVertsStar E_exp g)).erase f)).Reachable x y := by
  classical
  let Erem := (E_exp.Bstar.edgesIn (groupVertsStar E_exp g)).erase f
  have hadj_of : ∀ (e : E_exp.Estar) (p q : E_exp.Vstar), e ∈ Erem →
      ({E_exp.Bstar.u e, E_exp.Bstar.v e} : Finset E_exp.Vstar) = {p, q} →
      (E_exp.Bstar.toSimpleGraph Erem).Adj p q := fun e p q he hp => by
    have hu : E_exp.Bstar.u e ∈ ({p, q} : Finset _) := hp ▸ by simp
    have hv : E_exp.Bstar.v e ∈ ({p, q} : Finset _) := hp ▸ by simp
    refine ⟨e, he, ?_⟩
    rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
    · exact absurd (h1.trans h2.symm) (E_exp.Bstar.loopless _)
    · exact Or.inl ⟨h1, mem_singleton.mp h2⟩
    · exact Or.inr ⟨mem_singleton.mp h1, h2⟩
    · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) (E_exp.Bstar.loopless _)
  have hlink_mem : e_link ∈ Erem := mem_erase.mpr ⟨fun h =>
    hlink_ne_emb (ea ⟨r.val, by omega⟩) (h.trans (hrf_ea.symm.trans (heaS_def _))),
    hedges_Vg_eq.symm ▸ mem_insert_self _ _⟩
  have hreach_x12 : (E_exp.Bstar.toSimpleGraph Erem).Reachable x₁ x₂ :=
    (hadj_of e_link x₁ x₂ hlink_mem hlink_ends).reachable
  have heb_mem : ∀ j : Fin (t₂ + 1), ebS j ∈ Erem := fun j => mem_erase.mpr ⟨fun h => by
    have h2 : eb j = ea ⟨r.val, by omega⟩ :=
      E_exp.embedEdge.injective (Subtype.ext ((hebS_def j).symm.trans (h.trans (hrf_ea.symm.trans (heaS_def _)))))
    exact Finset.disjoint_left.mp hdisj_eab (mem_image_of_mem _ (mem_univ _)) (by rw [← h2]; exact mem_image_of_mem _ (mem_univ j)),
    hedges_Vg_eq.symm ▸ mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))⟩
  have hea_mem : ∀ j : Fin (t₁ + 1), j.val ≠ r.val → eaS j ∈ Erem := fun j hjne => mem_erase.mpr ⟨fun h => by
    have h2 := congrArg Fin.val (heaS_inj (h.trans hrf_ea.symm))
    dsimp at h2; exact hjne h2,
    hedges_Vg_eq.symm ▸ mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))⟩
  have hreach_b : ∀ (n : ℕ) (hn : n < t₂), (E_exp.Bstar.toSimpleGraph Erem).Reachable x₁ (bS ⟨n, hn⟩) := by
    intro n; induction n with
    | zero => intro hn; exact (hadj_of _ x₁ _ (heb_mem ⟨0, by omega⟩) hebS_0).reachable
    | succ n ih =>
      intro hn
      have hmid := hebS_mid ⟨n, by omega⟩ hn
      exact (ih (by omega)).trans (hadj_of _ _ _ (heb_mem ⟨n + 1, by omega⟩) hmid).reachable
  have hreach_a_lo : ∀ (n : ℕ) (hn : n < t₁), n < r.val → (E_exp.Bstar.toSimpleGraph Erem).Reachable x₁ (aS ⟨n, hn⟩) := by
    intro n; induction n with
    | zero => intro hn hlt; exact (hadj_of _ x₁ _ (hea_mem ⟨0, by omega⟩ (by dsimp; omega)) heaS_0).reachable
    | succ n ih =>
      intro hn hlt
      exact (ih (by omega) (by omega)).trans (hadj_of _ _ _ (hea_mem ⟨n + 1, by omega⟩ (by dsimp; omega)) (heaS_mid ⟨n, by omega⟩ hn)).reachable
  have hreach_a_hi : ∀ (d : ℕ) (hd : d < t₁), r.val ≤ t₁ - 1 - d →
      (E_exp.Bstar.toSimpleGraph Erem).Reachable x₂ (aS ⟨t₁ - 1 - d, by omega⟩) := by
    intro d; induction d with
    | zero =>
      intro _ hge
      have h1 : (⟨t₁ - 1 - 0, by omega⟩ : Fin t₁) = ⟨t₁ - 1, by omega⟩ := Fin.ext rfl
      rw [h1]; exact (hadj_of _ _ _ (hea_mem ⟨t₁, by omega⟩ (by dsimp; omega)) (heaS_last.trans (Finset.pair_comm _ _))).reachable
    | succ d ih =>
      intro hd hge
      have hmid := heaS_mid ⟨t₁ - 1 - (d + 1), by omega⟩ (by dsimp; omega)
      have heq1 : (⟨t₁ - 1 - (d + 1) + 1, by omega⟩ : Fin t₁) = ⟨t₁ - 1 - d, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1] at hmid
      exact (ih (by omega) (by omega)).trans
        (hadj_of _ _ _ (hea_mem ⟨t₁ - 1 - (d + 1) + 1, by omega⟩ (by dsimp; omega)) (hmid.trans (Finset.pair_comm _ _))).reachable
  have hto_x1 : ∀ z ∈ groupVertsStar E_exp g, (E_exp.Bstar.toSimpleGraph Erem).Reachable x₁ z := fun z hz => by
    rw [hVgstar_eq] at hz
    rcases mem_union.mp hz with hx' | hL
    · rcases mem_insert.mp hx' with rfl | h2
      · exact SimpleGraph.Reachable.refl _
      · rw [mem_singleton.mp h2]; exact hreach_x12
    · rcases mem_union.mp hL with ha | hb
      · rcases mem_image.mp ha with ⟨i, _, rfl⟩
        by_cases hlt : i.val < r.val
        · exact hreach_a_lo i.val i.isLt hlt
        · have heq : (⟨t₁ - 1 - (t₁ - 1 - i.val), by omega⟩ : Fin t₁) = i := Fin.ext (by dsimp; omega)
          rw [← heq]; exact hreach_x12.trans (hreach_a_hi (t₁ - 1 - i.val) (by omega) (by omega))
      · rcases mem_image.mp hb with ⟨j, _, rfl⟩; exact hreach_b j.val j.isLt
  exact (hto_x1 x hx).symm.trans (hto_x1 y hy)

/-- Normalization-partner specification for any circuit of length `k ≥ 4` inside `groupVertsStar`. -/
private lemma circuit_assign_spec
    {V₀ E₀ : Type*} [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E₀]
    (H : Coset.Multigraph V₀ E₀) (Vgstar : Finset V₀)
    {k : ℕ} (hk4 : 4 ≤ k)
    (vc : Fin k → V₀) (ec : Fin k → E₀)
    (hvc_inj : Function.Injective vc) (hec_inj : Function.Injective ec)
    (hec_ends : ∀ i : Fin k, ({H.u (ec i), H.v (ec i)} : Finset V₀) = {vc i, vc (nextMod (by omega) i)})
    (hvc_Vg : ∀ i : Fin k, vc i ∈ Vgstar) (hec_Vg : ∀ i : Fin k, ec i ∈ H.edgesIn Vgstar)
    (r : Fin k) (f : E₀) (hrf : ec r = f) :
    let assignEnd (endV : V₀) : V₀ :=
      if endV = vc r then vc (prevMod (by omega) r) else vc (nextMod (by omega) (nextMod (by omega) r))
    assignEnd (H.u f) ∈ Vgstar ∧ assignEnd (H.v f) ∈ Vgstar ∧
    assignEnd (H.u f) ≠ H.u f ∧ assignEnd (H.u f) ≠ H.v f ∧
    assignEnd (H.v f) ≠ H.u f ∧ assignEnd (H.v f) ≠ H.v f ∧
    (∃ e' ∈ (H.edgesIn Vgstar).erase f, ({H.u e', H.v e'} : Finset V₀) = {H.u f, assignEnd (H.u f)}) ∧
    (∃ e' ∈ (H.edgesIn Vgstar).erase f, ({H.u e', H.v e'} : Finset V₀) = {H.v f, assignEnd (H.v f)}) := by
  intro assignEnd
  classical
  have hpf : ({H.u f, H.v f} : Finset V₀) = {vc r, vc (nextMod (by omega) r)} :=
    (congrArg (fun x => ({H.u x, H.v x} : Finset V₀)) hrf.symm).trans (hec_ends r)
  have hnx1 := nextMod_val_eq (by omega) r
  have hnx2 := nextMod_val_eq (by omega) (nextMod (by omega) r)
  have hpr1 := prevMod_val_eq (by omega) r
  have hne_pr_r : prevMod (by omega) r ≠ r := fun h => by have := congrArg Fin.val h; split_ifs at hpr1 <;> omega
  have hne_pr_nx : prevMod (by omega) r ≠ nextMod (by omega) r := fun h => by have := congrArg Fin.val h; split_ifs at hpr1 hnx1 <;> omega
  have hne_nx2_r : nextMod (by omega) (nextMod (by omega) r) ≠ r := fun h => by have := congrArg Fin.val h; split_ifs at hnx1 hnx2 <;> omega
  have hne_nx2_nx : nextMod (by omega) (nextMod (by omega) r) ≠ nextMod (by omega) r := fun h => by have := congrArg Fin.val h; split_ifs at hnx1 hnx2 <;> omega
  have hne_nx_r : nextMod (by omega) r ≠ r := fun h => by have := congrArg Fin.val h; split_ifs at hnx1 <;> omega
  have hnx_pr : nextMod (by omega) (prevMod (by omega) r) = r := by
    ext; have h2 := nextMod_val_eq (by omega) (prevMod (by omega) r); split_ifs at hpr1 h2 <;> omega
  have hend_cases : (H.u f = vc r ∧ H.v f = vc (nextMod (by omega) r)) ∨
      (H.u f = vc (nextMod (by omega) r) ∧ H.v f = vc r) := by
    have hu : H.u f ∈ ({vc r, vc (nextMod (by omega) r)} : Finset _) := hpf ▸ by simp
    have hv : H.v f ∈ ({vc r, vc (nextMod (by omega) r)} : Finset _) := hpf ▸ by simp
    rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
    · exact absurd (h1.trans h2.symm) (H.loopless _)
    · exact Or.inl ⟨h1, mem_singleton.mp h2⟩
    · exact Or.inr ⟨mem_singleton.mp h1, h2⟩
    · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) (H.loopless _)
  have hAE1 : assignEnd (vc r) = vc (prevMod (by omega) r) := by dsimp only [assignEnd]; simp
  have hne_vc : vc (nextMod (by omega) r) ≠ vc r := fun h => hne_nx_r (hvc_inj h)
  have hAE2 : assignEnd (vc (nextMod (by omega) r)) = vc (nextMod (by omega) (nextMod (by omega) r)) := by
    dsimp only [assignEnd]; simp [hne_vc]
  have haux : ∀ w ∈ ({vc r, vc (nextMod (by omega) r)} : Finset V₀),
      assignEnd w ∈ Vgstar ∧ assignEnd w ≠ vc r ∧ assignEnd w ≠ vc (nextMod (by omega) r) ∧
      ∃ e' ∈ (H.edgesIn Vgstar).erase f, ({H.u e', H.v e'} : Finset V₀) = {w, assignEnd w} := by
    intro w hw; rcases mem_insert.mp hw with rfl | hw
    · rw [hAE1]
      refine ⟨hvc_Vg _, fun h => hne_pr_r (hvc_inj h), fun h => hne_pr_nx (hvc_inj h),
        ec (prevMod (by omega) r), mem_erase.mpr ⟨fun h => hne_pr_r (hec_inj (h.trans hrf.symm)), hec_Vg _⟩, ?_⟩
      rw [hec_ends, hnx_pr, Finset.pair_comm]
    · rw [mem_singleton.mp hw, hAE2]
      refine ⟨hvc_Vg _, fun h => hne_nx2_r (hvc_inj h), fun h => hne_nx2_nx (hvc_inj h),
        ec (nextMod (by omega) r), mem_erase.mpr ⟨fun h => hne_nx_r (hec_inj (h.trans hrf.symm)), hec_Vg _⟩, ?_⟩
      rw [hec_ends]
  rcases hend_cases with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have h1 := haux (H.u f) (hu ▸ by simp)
    have h2 := haux (H.v f) (hv ▸ by simp)
    exact ⟨h1.1, h2.1, hu.symm ▸ h1.2.1, hv.symm ▸ h1.2.2.1, hu.symm ▸ h2.2.1, hv.symm ▸ h2.2.2.1, h1.2.2.2, h2.2.2.2⟩
  · have h1 := haux (H.u f) (hu ▸ by simp)
    have h2 := haux (H.v f) (hv ▸ by simp)
    exact ⟨h1.1, h2.1, hu.symm ▸ h1.2.2.1, hv.symm ▸ h1.2.1, hu.symm ▸ h2.2.2.1, hv.symm ▸ h2.2.1, h1.2.2.2, h2.2.2.2⟩

set_option maxHeartbeats 600000 in
/-- **Constructor 2a (`exists_petalGroupPlanOfData`)**: Builds `Nonempty (MarkedGroupPlan ...)`
for any petal group given its decomposed runs `(a, b₀, ea, eb₀)` and split heavy pair
`(x₁, x₂, e_link)` as opaque parameters (avoiding both `Classical.choose` unfolding and
`abstractNestedProofs`). -/
private theorem exists_petalGroupPlanOfData
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    {X : P} {z : ℕ} (hpet : IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z)
    (hsubFJ : (B.quotient π).edgesIn ((B.quotient π).compVerts (B.proj π BF.edges) g) ⊆ B.proj π BF.edges)
    (hcut_z : ((B.quotient π).edgesCut ((B.quotient π).compVerts (B.proj π BF.edges) g)).card = z)
    (t₁ t₂ : ℕ) (ht₁₂ : (t₁ = 2 ∧ t₂ = 3) ∨ (t₁ = 2 ∧ t₂ = 4) ∨ (t₁ = 3 ∧ t₂ = 3))
    (a : Fin t₁ → P) (b₀ : Fin t₂ → P)
    (ea : Fin (t₁ + 1) → B.Crossing π) (eb₀ : Fin (t₂ + 1) → B.Crossing π)
    (ha_inj : Function.Injective a) (hb0_inj : Function.Injective b₀)
    (hdisj_ab0 : Disjoint (Finset.univ.image a) (Finset.univ.image b₀))
    (hun_ab0 : Finset.univ.image a ∪ Finset.univ.image b₀ = ((B.quotient π).compVerts (B.proj π BF.edges) g).erase X)
    (hea_inj : Function.Injective ea) (heb0_inj : Function.Injective eb₀)
    (hdisj_eab0 : Disjoint (Finset.univ.image ea) (Finset.univ.image eb₀))
    (hun_eab0 : Finset.univ.image ea ∪ Finset.univ.image eb₀ = (B.quotient π).edgesIn ((B.quotient π).compVerts (B.proj π BF.edges) g))
    (hea_0 : ({(B.quotient π).u (ea ⟨0, Nat.succ_pos _⟩), (B.quotient π).v (ea ⟨0, Nat.succ_pos _⟩)} : Finset P) =
      {X, a ⟨0, by rcases ht₁₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)⟩})
    (hea_mid : ∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
      ({(B.quotient π).u (ea ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩), (B.quotient π).v (ea ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩)} : Finset P) = {a i, a ⟨i.val + 1, hi⟩})
    (hea_last : ({(B.quotient π).u (ea ⟨t₁, Nat.lt_succ_self _⟩), (B.quotient π).v (ea ⟨t₁, Nat.lt_succ_self _⟩)} : Finset P) =
      {a ⟨t₁ - 1, by rcases ht₁₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)⟩, X})
    (heb0_0 : ({(B.quotient π).u (eb₀ ⟨0, Nat.succ_pos _⟩), (B.quotient π).v (eb₀ ⟨0, Nat.succ_pos _⟩)} : Finset P) =
      {X, b₀ ⟨0, by rcases ht₁₂ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; decide)⟩})
    (heb0_mid : ∀ (i : Fin t₂) (hi : i.val + 1 < t₂),
      ({(B.quotient π).u (eb₀ ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩), (B.quotient π).v (eb₀ ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩)} : Finset P) = {b₀ i, b₀ ⟨i.val + 1, hi⟩})
    (heb0_last : ({(B.quotient π).u (eb₀ ⟨t₂, Nat.lt_succ_self _⟩), (B.quotient π).v (eb₀ ⟨t₂, Nat.lt_succ_self _⟩)} : Finset P) =
      {b₀ ⟨t₂ - 1, by rcases ht₁₂ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; decide)⟩, X})
    (x₁ x₂ : E_exp.Vstar) (e_link : E_exp.Estar)
    (hx12 : x₁ ≠ x₂)
    (hfibX : E_exp.Bstar.fiber E_exp.proj X = {x₁, x₂})
    (hlink_in : E_exp.Bstar.edgesIn {x₁, x₂} = {e_link})
    (hlink_ends : ({E_exp.Bstar.u e_link, E_exp.Bstar.v e_link} : Finset E_exp.Vstar) = {x₁, x₂})
    (hea0_x1 : E_exp.Bstar.u (E_exp.embedEdge (ea ⟨0, Nat.succ_pos _⟩)).1 = x₁ ∨
      E_exp.Bstar.v (E_exp.embedEdge (ea ⟨0, Nat.succ_pos _⟩)).1 = x₁)
    (heat1_x2 : E_exp.Bstar.u (E_exp.embedEdge (ea ⟨t₁, Nat.lt_succ_self _⟩)).1 = x₂ ∨
      E_exp.Bstar.v (E_exp.embedEdge (ea ⟨t₁, Nat.lt_succ_self _⟩)).1 = x₂)
    (heb0_attach :
      ((E_exp.Bstar.u (E_exp.embedEdge (eb₀ ⟨0, Nat.succ_pos _⟩)).1 = x₁ ∨
        E_exp.Bstar.v (E_exp.embedEdge (eb₀ ⟨0, Nat.succ_pos _⟩)).1 = x₁) ∧
       (E_exp.Bstar.u (E_exp.embedEdge (eb₀ ⟨t₂, Nat.lt_succ_self _⟩)).1 = x₂ ∨
        E_exp.Bstar.v (E_exp.embedEdge (eb₀ ⟨t₂, Nat.lt_succ_self _⟩)).1 = x₂)) ∨
      ((E_exp.Bstar.u (E_exp.embedEdge (eb₀ ⟨0, Nat.succ_pos _⟩)).1 = x₂ ∨
        E_exp.Bstar.v (E_exp.embedEdge (eb₀ ⟨0, Nat.succ_pos _⟩)).1 = x₂) ∧
       (E_exp.Bstar.u (E_exp.embedEdge (eb₀ ⟨t₂, Nat.lt_succ_self _⟩)).1 = x₁ ∨
        E_exp.Bstar.v (E_exp.embedEdge (eb₀ ⟨t₂, Nat.lt_succ_self _⟩)).1 = x₁))) :
    Nonempty (MarkedGroupPlan B o BF π E_exp g) := by
  classical
  let J := B.quotient π
  let FJ := B.proj π BF.edges
  let mkG := (J.toSimpleGraph FJ).connectedComponentMk
  let Vg := J.compVerts FJ g
  let Vgstar := groupVertsStar E_exp g
  have hXVg : X ∈ Vg := hpet.1
  have hdX4 : J.deg Finset.univ X = 4 := hpet.2.1
  have hfX4 : J.deg FJ X = 4 := hpet.2.2.1
  have hz56 : z = 5 ∨ z = 6 := hpet.2.2.2.1
  have hlights : ∀ v ∈ Vg.erase X, J.deg Finset.univ v = 3 := hpet.2.2.2.2.2
  have hP : 2 ≤ Fintype.card P := by
    have h1 : (Vg.erase X).card = z := hpet.2.2.2.2.1
    have h2 : (Vg.erase X).card ≤ Fintype.card P := card_le_univ _
    omega
  have ht1_23 : t₁ = 2 ∨ t₁ = 3 := by rcases ht₁₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have ht2_34 : t₂ = 3 ∨ t₂ = 4 := by
    rcases ht₁₂ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  -- Orient `b` and `eb` so `eb 0` attaches to `x₁` and `eb t₂` attaches to `x₂`!
  let revB : Prop := ¬ (E_exp.Bstar.u (E_exp.embedEdge (eb₀ ⟨0, by omega⟩)).1 = x₁ ∨
      E_exp.Bstar.v (E_exp.embedEdge (eb₀ ⟨0, by omega⟩)).1 = x₁)
  let b : Fin t₂ → P := fun j => if revB then b₀ ⟨t₂ - 1 - j.val, by omega⟩ else b₀ j
  let eb : Fin (t₂ + 1) → B.Crossing π := fun j => if revB then eb₀ ⟨t₂ - j.val, by omega⟩ else eb₀ j
  have hb_inj : Function.Injective b := fun i j h => by
    dsimp only [b] at h; split_ifs at h
    · have := congrArg Fin.val (hb0_inj h); dsimp at this; ext; omega
    · exact hb0_inj h
  have heb_inj : Function.Injective eb := fun i j h => by
    dsimp only [eb] at h; split_ifs at h
    · have := congrArg Fin.val (heb0_inj h); dsimp at this; ext; omega
    · exact heb0_inj h
  have hb_im : Finset.univ.image b = Finset.univ.image b₀ := by
    ext p; simp only [mem_image, mem_univ, true_and, b]; split_ifs
    · constructor
      · rintro ⟨j, rfl⟩; exact ⟨⟨t₂ - 1 - j.val, by omega⟩, rfl⟩
      · rintro ⟨j, rfl⟩; refine ⟨⟨t₂ - 1 - j.val, by omega⟩, ?_⟩; congr 1; ext; dsimp; omega
    · rfl
  have heb_im : Finset.univ.image eb = Finset.univ.image eb₀ := by
    ext f; simp only [mem_image, mem_univ, true_and, eb]; split_ifs
    · constructor
      · rintro ⟨j, rfl⟩; exact ⟨⟨t₂ - j.val, by omega⟩, rfl⟩
      · rintro ⟨j, rfl⟩; refine ⟨⟨t₂ - j.val, by omega⟩, ?_⟩; congr 1; ext; dsimp; omega
    · rfl
  have hdisj_ab : Disjoint (Finset.univ.image a) (Finset.univ.image b) := hb_im.symm ▸ hdisj_ab0
  have hun_ab : Finset.univ.image a ∪ Finset.univ.image b = Vg.erase X := hb_im.symm ▸ hun_ab0
  have hdisj_eab : Disjoint (Finset.univ.image ea) (Finset.univ.image eb) := heb_im.symm ▸ hdisj_eab0
  have hun_eab : Finset.univ.image ea ∪ Finset.univ.image eb = J.edgesIn Vg := heb_im.symm ▸ hun_eab0
  have heb_0 : ({J.u (eb ⟨0, by omega⟩), J.v (eb ⟨0, by omega⟩)} : Finset P) = {X, b ⟨0, by omega⟩} := by
    dsimp only [eb, b]; split_ifs
    · have h1 : (⟨t₂ - 0, by omega⟩ : Fin (t₂ + 1)) = ⟨t₂, by omega⟩ := Fin.ext rfl
      have h2 : (⟨t₂ - 1 - 0, by omega⟩ : Fin t₂) = ⟨t₂ - 1, by omega⟩ := Fin.ext rfl
      rw [h1, h2, heb0_last, Finset.pair_comm]
    · exact heb0_0
  have heb_mid : ∀ (i : Fin t₂) (hi : i.val + 1 < t₂),
      ({J.u (eb ⟨i.val + 1, by omega⟩), J.v (eb ⟨i.val + 1, by omega⟩)} : Finset P) = {b i, b ⟨i.val + 1, hi⟩} := by
    intro i hi; dsimp only [eb, b]; split_ifs
    · have h1 := heb0_mid ⟨t₂ - 1 - (i.val + 1), by omega⟩ (by dsimp; omega)
      have heq1 : (⟨t₂ - (i.val + 1), by omega⟩ : Fin (t₂ + 1)) = ⟨t₂ - 1 - (i.val + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have heq2 : (⟨t₂ - 1 - (i.val + 1) + 1, by omega⟩ : Fin t₂) = ⟨t₂ - 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1, h1, heq2, Finset.pair_comm]
    · exact heb0_mid i hi
  have heb_last : ({J.u (eb ⟨t₂, by omega⟩), J.v (eb ⟨t₂, by omega⟩)} : Finset P) = {b ⟨t₂ - 1, by omega⟩, X} := by
    dsimp only [eb, b]; split_ifs
    · have h1 : (⟨t₂ - t₂, by omega⟩ : Fin (t₂ + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨t₂ - 1 - (t₂ - 1), by omega⟩ : Fin t₂) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2, heb0_0, Finset.pair_comm]
    · exact heb0_last
  have heb0_x1 : E_exp.Bstar.u (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 = x₁ ∨
      E_exp.Bstar.v (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 = x₁ := by
    dsimp only [eb]; split_ifs with hrev
    · have h1 : (⟨t₂ - 0, by omega⟩ : Fin (t₂ + 1)) = ⟨t₂, by omega⟩ := Fin.ext rfl
      rw [h1]; exact (heb0_attach.resolve_left (fun h => hrev h.1)).2
    · dsimp only [revB] at hrev; push Not at hrev; exact hrev
  have hebt2_x2 : E_exp.Bstar.u (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 = x₂ ∨
      E_exp.Bstar.v (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 = x₂ := by
    dsimp only [eb]; split_ifs with hrev
    · have h1 : (⟨t₂ - t₂, by omega⟩ : Fin (t₂ + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1]; exact (heb0_attach.resolve_left (fun h => hrev h.1)).1
    · dsimp only [revB] at hrev; push Not at hrev
      rcases heb0_attach with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exfalso
        have hcr := (E_exp.embedEdge (eb₀ ⟨0, by omega⟩)).2
        have hx1_f : x₁ ∈ E_exp.Bstar.fiber E_exp.proj X := hfibX.symm ▸ by simp
        have hx2_f : x₂ ∈ E_exp.Bstar.fiber E_exp.proj X := hfibX.symm ▸ by simp
        rcases hrev with hu1 | hv1 <;> rcases h1 with hu2 | hv2
        · exact hx12 (hu1.symm.trans hu2)
        · exact hcr ((congrArg E_exp.proj hu1).trans ((mem_filter.mp hx1_f).2.trans ((mem_filter.mp hx2_f).2.symm.trans (congrArg E_exp.proj hv2).symm)))
        · exact hcr ((congrArg E_exp.proj hu2).trans ((mem_filter.mp hx2_f).2.trans ((mem_filter.mp hx1_f).2.symm.trans (congrArg E_exp.proj hv1).symm)))
        · exact hx12 (hv1.symm.trans hv2)
  -- Lift light vertices `a i` and `b j` uniquely to `aS i` and `bS j` in `E_exp.Vstar`!
  have ha_er : ∀ i : Fin t₁, a i ∈ Vg.erase X := fun i => hun_ab ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hb_er : ∀ j : Fin t₂, b j ∈ Vg.erase X := fun j => hun_ab ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  have ha_d3 : ∀ i : Fin t₁, J.deg Finset.univ (a i) = 3 := fun i => hlights _ (ha_er i)
  have hb_d3 : ∀ j : Fin t₂, J.deg Finset.univ (b j) = 3 := fun j => hlights _ (hb_er j)
  have ha_f2 : ∀ i : Fin t₁, J.deg FJ (a i) = 2 := fun i => light_factor_deg_two B o BF π hcp hP (a i) (ha_d3 i)
  have hb_f2 : ∀ j : Fin t₂, J.deg FJ (b j) = 2 := fun j => light_factor_deg_two B o BF π hcp hP (b j) (hb_d3 j)
  have ha_fib_ex : ∀ i : Fin t₁, ∃ w, E_exp.Bstar.fiber E_exp.proj (a i) = {w} := fun i => fiber_eq_singleton_of_light E_exp (a i) (ha_d3 i) (ha_f2 i)
  have hb_fib_ex : ∀ j : Fin t₂, ∃ w, E_exp.Bstar.fiber E_exp.proj (b j) = {w} := fun j => fiber_eq_singleton_of_light E_exp (b j) (hb_d3 j) (hb_f2 j)
  let aS : Fin t₁ → E_exp.Vstar := fun i => Classical.choose (ha_fib_ex i)
  let bS : Fin t₂ → E_exp.Vstar := fun j => Classical.choose (hb_fib_ex j)
  have haS_fib : ∀ i : Fin t₁, E_exp.Bstar.fiber E_exp.proj (a i) = {aS i} := fun i => Classical.choose_spec (ha_fib_ex i)
  have hbS_fib : ∀ j : Fin t₂, E_exp.Bstar.fiber E_exp.proj (b j) = {bS j} := fun j => Classical.choose_spec (hb_fib_ex j)
  have hx1_proj : E_exp.proj x₁ = X := (mem_filter.mp (show x₁ ∈ E_exp.Bstar.fiber E_exp.proj X from hfibX.symm ▸ by simp)).2
  have hx2_proj : E_exp.proj x₂ = X := (mem_filter.mp (show x₂ ∈ E_exp.Bstar.fiber E_exp.proj X from hfibX.symm ▸ by simp)).2
  have haS_proj : ∀ i : Fin t₁, E_exp.proj (aS i) = a i := fun i => (mem_filter.mp (show aS i ∈ E_exp.Bstar.fiber E_exp.proj (a i) from (haS_fib i).symm ▸ mem_singleton_self _)).2
  have hbS_proj : ∀ j : Fin t₂, E_exp.proj (bS j) = b j := fun j => (mem_filter.mp (show bS j ∈ E_exp.Bstar.fiber E_exp.proj (b j) from (hbS_fib j).symm ▸ mem_singleton_self _)).2
  have haS_inj : Function.Injective aS := fun i j h => ha_inj ((haS_proj i).symm.trans ((congrArg E_exp.proj h).trans (haS_proj j)))
  have hbS_inj : Function.Injective bS := fun i j h => hb_inj ((hbS_proj i).symm.trans ((congrArg E_exp.proj h).trans (hbS_proj j)))
  have haS_ne_x1 : ∀ i, aS i ≠ x₁ := fun i h => (mem_erase.mp (ha_er i)).1 ((haS_proj i).symm.trans ((congrArg E_exp.proj h).trans hx1_proj))
  have haS_ne_x2 : ∀ i, aS i ≠ x₂ := fun i h => (mem_erase.mp (ha_er i)).1 ((haS_proj i).symm.trans ((congrArg E_exp.proj h).trans hx2_proj))
  have hbS_ne_x1 : ∀ j, bS j ≠ x₁ := fun j h => (mem_erase.mp (hb_er j)).1 ((hbS_proj j).symm.trans ((congrArg E_exp.proj h).trans hx1_proj))
  have hbS_ne_x2 : ∀ j, bS j ≠ x₂ := fun j h => (mem_erase.mp (hb_er j)).1 ((hbS_proj j).symm.trans ((congrArg E_exp.proj h).trans hx2_proj))
  have haS_ne_bS : ∀ i j, aS i ≠ bS j := fun i j h =>
    Finset.disjoint_left.mp hdisj_ab (mem_image_of_mem _ (mem_univ i))
      (((haS_proj i).symm.trans ((congrArg E_exp.proj h).trans (hbS_proj j))) ▸ mem_image_of_mem _ (mem_univ j))
  -- Lift edges `ea*`, `eb*` and establish exact endpoints!
  let eaS : Fin (t₁ + 1) → E_exp.Estar := fun i => (E_exp.embedEdge (ea i)).1
  let ebS : Fin (t₂ + 1) → E_exp.Estar := fun j => (E_exp.embedEdge (eb j)).1
  have heaS_inj : Function.Injective eaS := fun i j h => hea_inj (E_exp.embedEdge.injective (Subtype.ext h))
  have hebS_inj : Function.Injective ebS := fun i j h => heb_inj (E_exp.embedEdge.injective (Subtype.ext h))
  have hlink_ne_emb : ∀ eJ : B.Crossing π, e_link ≠ (E_exp.embedEdge eJ).1 := fun eJ h => by
    have hcr := (E_exp.embedEdge eJ).2; rw [← h] at hcr
    have hm : e_link ∈ E_exp.Bstar.edgesIn {x₁, x₂} := hlink_in ▸ mem_singleton_self _
    obtain ⟨hu, hv⟩ := (mem_filter.mp hm).2
    have hpu : E_exp.proj (E_exp.Bstar.u e_link) = X := by rcases mem_insert.mp hu with h1 | h2; exact h1 ▸ hx1_proj; exact (mem_singleton.mp h2) ▸ hx2_proj
    have hpv : E_exp.proj (E_exp.Bstar.v e_link) = X := by rcases mem_insert.mp hv with h1 | h2; exact h1 ▸ hx1_proj; exact (mem_singleton.mp h2) ▸ hx2_proj
    exact hcr (hpu.trans hpv.symm)
  have heaS_0 : ({E_exp.Bstar.u (eaS ⟨0, by omega⟩), E_exp.Bstar.v (eaS ⟨0, by omega⟩)} : Finset E_exp.Vstar) =
      {x₁, aS ⟨0, by omega⟩} :=
    embed_pair_of_light_and_pair E_exp hfibX (haS_fib _) (by simp) _ hea_0 hea0_x1
  have heaS_mid : ∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
      ({E_exp.Bstar.u (eaS ⟨i.val + 1, by omega⟩), E_exp.Bstar.v (eaS ⟨i.val + 1, by omega⟩)} : Finset E_exp.Vstar) =
        {aS i, aS ⟨i.val + 1, hi⟩} := fun i hi =>
    embed_pair_of_singletons E_exp (haS_fib i) (haS_fib ⟨i.val + 1, hi⟩) _ (hea_mid i hi)
  have heaS_last : ({E_exp.Bstar.u (eaS ⟨t₁, by omega⟩), E_exp.Bstar.v (eaS ⟨t₁, by omega⟩)} : Finset E_exp.Vstar) =
      {aS ⟨t₁ - 1, by omega⟩, x₂} :=
    (embed_pair_of_light_and_pair E_exp hfibX (haS_fib _) (by simp) _ (hea_last.trans (Finset.pair_comm _ _)) heat1_x2).trans (Finset.pair_comm _ _)
  have hebS_0 : ({E_exp.Bstar.u (ebS ⟨0, by omega⟩), E_exp.Bstar.v (ebS ⟨0, by omega⟩)} : Finset E_exp.Vstar) =
      {x₁, bS ⟨0, by omega⟩} :=
    embed_pair_of_light_and_pair E_exp hfibX (hbS_fib _) (by simp) _ heb_0 heb0_x1
  have hebS_mid : ∀ (i : Fin t₂) (hi : i.val + 1 < t₂),
      ({E_exp.Bstar.u (ebS ⟨i.val + 1, by omega⟩), E_exp.Bstar.v (ebS ⟨i.val + 1, by omega⟩)} : Finset E_exp.Vstar) =
        {bS i, bS ⟨i.val + 1, hi⟩} := fun i hi =>
    embed_pair_of_singletons E_exp (hbS_fib i) (hbS_fib ⟨i.val + 1, hi⟩) _ (heb_mid i hi)
  have hebS_last : ({E_exp.Bstar.u (ebS ⟨t₂, by omega⟩), E_exp.Bstar.v (ebS ⟨t₂, by omega⟩)} : Finset E_exp.Vstar) =
      {bS ⟨t₂ - 1, by omega⟩, x₂} :=
    (embed_pair_of_light_and_pair E_exp hfibX (hbS_fib _) (by simp) _ (heb_last.trans (Finset.pair_comm _ _)) hebt2_x2).trans (Finset.pair_comm _ _)
  -- Partition `Vgstar = {x₁, x₂} ∪ L` where `L = image aS ∪ image bS`, and `edgesIn Vgstar = {e_link} ∪ image eaS ∪ image ebS`!
  let L : Finset E_exp.Vstar := Finset.univ.image aS ∪ Finset.univ.image bS
  have hx1_Vg : x₁ ∈ Vgstar := mem_filter.mpr ⟨mem_univ _, (congrArg mkG hx1_proj).trans (mem_filter.mp hXVg).2⟩
  have hx2_Vg : x₂ ∈ Vgstar := mem_filter.mpr ⟨mem_univ _, (congrArg mkG hx2_proj).trans (mem_filter.mp hXVg).2⟩
  have haS_Vg : ∀ i, aS i ∈ Vgstar := fun i => mem_filter.mpr ⟨mem_univ _, (congrArg mkG (haS_proj i)).trans (mem_filter.mp (mem_erase.mp (ha_er i)).2).2⟩
  have hbS_Vg : ∀ j, bS j ∈ Vgstar := fun j => mem_filter.mpr ⟨mem_univ _, (congrArg mkG (hbS_proj j)).trans (mem_filter.mp (mem_erase.mp (hb_er j)).2).2⟩
  have hVgstar_eq : Vgstar = {x₁, x₂} ∪ L := by
    ext w; simp only [L, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and]
    constructor
    · intro hw
      have hp : E_exp.proj w ∈ Vg := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
      by_cases hpX : E_exp.proj w = X
      · left; exact (mem_insert.mp (hfibX ▸ mem_filter.mpr ⟨mem_univ w, hpX⟩)).imp id mem_singleton.mp
      · right
        have hm : E_exp.proj w ∈ Vg.erase X := mem_erase.mpr ⟨hpX, hp⟩
        rw [← hun_ab] at hm
        rcases mem_union.mp hm with h1 | h2
        · left; rcases mem_image.mp h1 with ⟨i, _, hi⟩
          exact ⟨i, (mem_singleton.mp (haS_fib i ▸ mem_filter.mpr ⟨mem_univ w, hi.symm⟩)).symm⟩
        · right; rcases mem_image.mp h2 with ⟨j, _, hj⟩
          exact ⟨j, (mem_singleton.mp (hbS_fib j ▸ mem_filter.mpr ⟨mem_univ w, hj.symm⟩)).symm⟩
    · rintro ((rfl | rfl) | (⟨i, rfl⟩ | ⟨j, rfl⟩))
      · exact hx1_Vg
      · exact hx2_Vg
      · exact haS_Vg i
      · exact hbS_Vg j
  have hL_sub : L ⊆ Vgstar := fun w hw => hVgstar_eq.symm ▸ mem_union_right _ hw
  have hL1 : ∀ w ∈ L, ((E_exp.Bstar.edgesCut Vgstar).filter fun f =>
      E_exp.Bstar.u f = w ∨ E_exp.Bstar.v f = w).card = 1 := fun w hw => by
    rcases mem_union.mp hw with h1 | h2
    · rcases mem_image.mp h1 with ⟨i, _, rfl⟩
      exact light_unique_exit E_exp g hsubFJ (mem_erase.mp (ha_er i)).2 (ha_d3 i) (ha_f2 i) (haS_fib i)
    · rcases mem_image.mp h2 with ⟨j, _, rfl⟩
      exact light_unique_exit E_exp g hsubFJ (mem_erase.mp (hb_er j)).2 (hb_d3 j) (hb_f2 j) (hbS_fib j)
  have hL0 : ∀ w ∈ Vgstar, w ∉ L → ∀ f ∈ E_exp.Bstar.edgesCut Vgstar, E_exp.Bstar.u f ≠ w ∧ E_exp.Bstar.v f ≠ w := by
    intro w hw hnotL f hf
    have hwX : E_exp.proj w = X := by
      rw [hVgstar_eq] at hw
      rcases (mem_union.mp hw).resolve_right hnotL |> mem_insert.mp with rfl | h
      · exact hx1_proj
      · rw [mem_singleton.mp h]; exact hx2_proj
    have hcr : E_exp.proj (E_exp.Bstar.u f) ≠ E_exp.proj (E_exp.Bstar.v f) := by
      intro h; rcases (mem_filter.mp hf).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (mem_filter.mpr ⟨mem_univ _, by rw [← h]; exact (mem_filter.mp hu).2⟩)
      · exact hu (mem_filter.mpr ⟨mem_univ _, by rw [h]; exact (mem_filter.mp hv).2⟩)
    let eJ := E_exp.embedEdge.symm ⟨f, hcr⟩
    have heJ : (E_exp.embedEdge eJ).1 = f := congrArg Subtype.val (E_exp.embedEdge.apply_symm_apply _)
    have hX_allF : ∀ e' : B.Crossing π, (J.u e' = X ∨ J.v e' = X) → e' ∈ FJ := fun e' hinc => by
      have hsub : FJ.filter (fun x => J.u x = X ∨ J.v x = X) ⊆ J.starAt X := fun x hx =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [J.card_starAt X, hdX4]; exact le_of_eq hfX4.symm)
      have hm : e' ∈ J.starAt X := mem_filter.mpr ⟨mem_univ _, hinc⟩
      rw [← heq] at hm; exact (mem_filter.mp hm).1
    have hkill : (E_exp.Bstar.u f = w ∨ E_exp.Bstar.v f = w) → False := fun hinc => by
      have hXinc : J.u eJ = X ∨ J.v eJ = X := by
        rcases hinc with hu | hv
        · left; rw [← E_exp.embed_u eJ, heJ, hu, hwX]
        · right; rw [← E_exp.embed_v eJ, heJ, hv, hwX]
      have heJF : eJ ∈ FJ := hX_allF eJ hXinc
      have hmk : mkG (J.u eJ) = mkG (J.v eJ) := SimpleGraph.ConnectedComponent.eq.mpr
        (SimpleGraph.Adj.reachable ⟨eJ, heJF, Or.inl ⟨rfl, rfl⟩⟩)
      rw [← E_exp.embed_u eJ, ← E_exp.embed_v eJ, heJ] at hmk
      rcases (mem_filter.mp hf).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (mem_filter.mpr ⟨mem_univ _, hmk.symm.trans (mem_filter.mp hu).2⟩)
      · exact hu (mem_filter.mpr ⟨mem_univ _, hmk.trans (mem_filter.mp hv).2⟩)
    exact ⟨fun hu => hkill (Or.inl hu), fun hv => hkill (Or.inr hv)⟩
  have hedges_Vg_eq : E_exp.Bstar.edgesIn Vgstar = insert e_link (Finset.univ.image eaS ∪ Finset.univ.image ebS) := by
    ext f; simp only [mem_insert, mem_union, mem_image, mem_univ, true_and]
    constructor
    · intro hf
      obtain ⟨hu, hv⟩ := (mem_filter.mp hf).2
      by_cases hcr : E_exp.proj (E_exp.Bstar.u f) ≠ E_exp.proj (E_exp.Bstar.v f)
      · right
        let eJ := E_exp.embedEdge.symm ⟨f, hcr⟩
        have heJ : (E_exp.embedEdge eJ).1 = f := congrArg Subtype.val (E_exp.embedEdge.apply_symm_apply _)
        have heJ_in : eJ ∈ J.edgesIn Vg := mem_filter.mpr ⟨mem_univ _,
          mem_filter.mpr ⟨mem_univ _, by rw [← E_exp.embed_u eJ, heJ]; exact (mem_filter.mp hu).2⟩,
          mem_filter.mpr ⟨mem_univ _, by rw [← E_exp.embed_v eJ, heJ]; exact (mem_filter.mp hv).2⟩⟩
        rw [← hun_eab] at heJ_in
        rcases mem_union.mp heJ_in with h1 | h2
        · left; rcases mem_image.mp h1 with ⟨i, _, hi⟩; exact ⟨i, by dsimp only [eaS]; rw [hi, heJ]⟩
        · right; rcases mem_image.mp h2 with ⟨j, _, hj⟩; exact ⟨j, by dsimp only [ebS]; rw [hj, heJ]⟩
      · left; push Not at hcr
        have hpX : E_exp.proj (E_exp.Bstar.u f) = X := by
          by_contra hneX
          have hm : E_exp.proj (E_exp.Bstar.u f) ∈ Vg.erase X := mem_erase.mpr ⟨hneX, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩⟩
          obtain ⟨w₀, hw₀⟩ := fiber_eq_singleton_of_light E_exp _ (hlights _ hm)
            (light_factor_deg_two B o BF π hcp hP _ (hlights _ hm))
          have h1 : E_exp.Bstar.u f = w₀ := mem_singleton.mp (hw₀ ▸ mem_filter.mpr ⟨mem_univ _, rfl⟩)
          have h2 : E_exp.Bstar.v f = w₀ := mem_singleton.mp (hw₀ ▸ mem_filter.mpr ⟨mem_univ _, hcr.symm⟩)
          exact E_exp.Bstar.loopless f (h1.trans h2.symm)
        have hfin : f ∈ E_exp.Bstar.edgesIn {x₁, x₂} := by
          rw [← hfibX]; exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hpX⟩, mem_filter.mpr ⟨mem_univ _, hcr.symm.trans hpX⟩⟩
        rw [hlink_in] at hfin; exact mem_singleton.mp hfin
    · rintro (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
      · have hm : f ∈ E_exp.Bstar.edgesIn {x₁, x₂} := hlink_in ▸ mem_singleton_self _
        obtain ⟨hu, hv⟩ := (mem_filter.mp hm).2
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · rcases mem_insert.mp hu with h | h; exact h ▸ hx1_Vg; exact (mem_singleton.mp h) ▸ hx2_Vg
        · rcases mem_insert.mp hv with h | h; exact h ▸ hx1_Vg; exact (mem_singleton.mp h) ▸ hx2_Vg
      · have hm : ea i ∈ J.edgesIn Vg := hun_eab ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ i))
        obtain ⟨hu, hv⟩ := (mem_filter.mp hm).2
        exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_u]; exact (mem_filter.mp hu).2⟩,
          mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_v]; exact (mem_filter.mp hv).2⟩⟩
      · have hm : eb j ∈ J.edgesIn Vg := hun_eab ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ j))
        obtain ⟨hu, hv⟩ := (mem_filter.mp hm).2
        exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_u]; exact (mem_filter.mp hu).2⟩,
          mem_filter.mpr ⟨mem_univ _, by rw [E_exp.embed_v]; exact (mem_filter.mp hv).2⟩⟩
  -- Build the `k = t₁ + 2`-circuit `vc, ec`:
  let k := t₁ + 2
  have hk45 : k = 4 ∨ k = 5 := by rcases ht₁₂ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; left; right] <;> omega
  let vc (i : Fin k) : E_exp.Vstar :=
    if h0 : i.val = 0 then x₁
    else if ht : i.val ≤ t₁ then aS ⟨i.val - 1, by omega⟩
    else x₂
  let ec (i : Fin k) : E_exp.Estar :=
    if ht : i.val ≤ t₁ then eaS ⟨i.val, by omega⟩ else e_link
  have hvc_inj : Function.Injective vc := fun i j h => by
    dsimp only [vc] at h; split_ifs at h with h1 h2 h3 h4 h5 h6
    · ext; omega
    · exact absurd h.symm (haS_ne_x1 _)
    · exact absurd h hx12
    · exact absurd h (haS_ne_x1 _)
    · have := congrArg Fin.val (haS_inj h); dsimp at this; ext; omega
    · exact absurd h (haS_ne_x2 _)
    · exact absurd h.symm hx12
    · exact absurd h.symm (haS_ne_x2 _)
    · ext; omega
  have hec_inj : Function.Injective ec := fun i j h => by
    dsimp only [ec] at h; split_ifs at h with h1 h2 h3
    · have := congrArg Fin.val (heaS_inj h); dsimp at this; ext; omega
    · exact absurd h.symm (hlink_ne_emb _)
    · exact absurd h (hlink_ne_emb _)
    · ext; omega
  have hec_ends : ∀ i : Fin k,
      ({E_exp.Bstar.u (ec i), E_exp.Bstar.v (ec i)} : Finset E_exp.Vstar) =
        {vc i, vc (nextMod (by omega) i)} := fun i => by
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · have he1 : ec i = eaS ⟨0, by omega⟩ := by dsimp only [ec]; simp only [show i.val ≤ t₁ by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega
      have hv1 : vc i = x₁ := by dsimp only [vc]; simp [h0]
      have hv2 : vc (nextMod (by omega) i) = aS ⟨0, by omega⟩ := by
        dsimp only [vc, nextMod]
        have hval : (i.val + 1) % k = 1 := by rcases ht₁₂ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [k, h1, h0]
        simp only [hval, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte, show 1 ≤ t₁ by omega]
      rw [he1, hv1, hv2]; exact heaS_0
    · by_cases hlt : i.val < t₁
      · have he1 : ec i = eaS ⟨i.val, by omega⟩ := by dsimp only [ec]; simp [show i.val ≤ t₁ by omega]
        have hv1 : vc i = aS ⟨i.val - 1, by omega⟩ := by dsimp only [vc]; simp [h0, show i.val ≤ t₁ by omega]
        have hval : (nextMod (by omega) i).val = i.val + 1 := by
          dsimp only [nextMod]; rcases ht₁₂ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> (simp only [k, h1] at hi hlt ⊢; omega)
        have hv2 : vc (nextMod (by omega) i) = aS ⟨i.val, by omega⟩ := by
          dsimp only [vc]; simp only [hval, show i.val + 1 ≠ 0 by omega, ↓reduceDIte, show i.val + 1 ≤ t₁ by omega]; rfl
        rw [he1, hv1, hv2]
        have hmid := heaS_mid ⟨i.val - 1, by omega⟩ (by dsimp; omega)
        have heq1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (t₁ + 1)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have heq2 : (⟨i.val - 1 + 1, by omega⟩ : Fin t₁) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq1, heq2] at hmid; exact hmid
      · by_cases heqt : i.val = t₁
        · have he1 : ec i = eaS ⟨t₁, by omega⟩ := by dsimp only [ec]; simp only [show i.val ≤ t₁ by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega
          have hv1 : vc i = aS ⟨t₁ - 1, by omega⟩ := by
            dsimp only [vc]; simp only [h0, ↓reduceDIte, show i.val ≤ t₁ by omega]; congr 1; ext; dsimp; omega
          have hval : (nextMod (by omega) i).val = t₁ + 1 := by
            dsimp only [nextMod]; rcases ht₁₂ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> (simp only [k, h1] at heqt ⊢; omega)
          have hv2 : vc (nextMod (by omega) i) = x₂ := by
            dsimp only [vc]; simp only [hval, show t₁ + 1 ≠ 0 by omega, ↓reduceDIte, show ¬ t₁ + 1 ≤ t₁ by omega]
          rw [he1, hv1, hv2]; exact heaS_last
        · have hi_last : i.val = t₁ + 1 := by omega
          have he1 : ec i = e_link := by dsimp only [ec]; simp [show ¬ i.val ≤ t₁ by omega]
          have hv1 : vc i = x₂ := by dsimp only [vc]; simp [h0, show ¬ i.val ≤ t₁ by omega]
          have hval : (nextMod (by omega) i).val = 0 := by
            dsimp only [nextMod]; rcases ht₁₂ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> (simp only [k, h1] at hi_last ⊢; omega)
          have hv2 : vc (nextMod (by omega) i) = x₁ := by dsimp only [vc]; simp [hval]
          rw [he1, hv1, hv2, hlink_ends, Finset.pair_comm]
  have hvc_Vg : ∀ i : Fin k, vc i ∈ Vgstar := fun i => by
    dsimp only [vc]; split_ifs
    · exact hx1_Vg
    · exact haS_Vg _
    · exact hx2_Vg
  have hec_Vg : ∀ i : Fin k, ec i ∈ E_exp.Bstar.edgesIn Vgstar := fun i => by
    rw [hedges_Vg_eq]; dsimp only [ec]; split_ifs
    · exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
    · exact mem_insert_self _ _
  have hVC_eq : Finset.univ.image vc = {x₁, x₂} ∪ Finset.univ.image aS := by
    ext w; simp only [mem_image, mem_univ, true_and, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; dsimp only [vc]; split_ifs
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl (Or.inr rfl)
    · rintro ((rfl | rfl) | ⟨i, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [vc]⟩
      · exact ⟨⟨t₁ + 1, by omega⟩, by dsimp only [vc]; simp [show ¬ t₁ + 1 ≤ t₁ by omega]⟩
      · exact ⟨⟨i.val + 1, by omega⟩, by dsimp only [vc]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, show i.val + 1 ≤ t₁ by omega]; rfl⟩
  have hEC_eq : Finset.univ.image ec = insert e_link (Finset.univ.image eaS) := by
    ext f; simp only [mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩; dsimp only [ec]; split_ifs
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨t₁ + 1, by omega⟩, by dsimp only [ec]; simp [show ¬ t₁ + 1 ≤ t₁ by omega]⟩
      · exact ⟨⟨i.val, by omega⟩, by dsimp only [ec]; simp [show i.val ≤ t₁ by omega]⟩
  have hchord : E_exp.Bstar.edgesIn (Finset.univ.image vc) = Finset.univ.image ec := by
    rw [hEC_eq]; ext f
    constructor
    · intro hf
      have hfVg : f ∈ E_exp.Bstar.edgesIn Vgstar :=
        mem_filter.mpr ⟨mem_univ _, hVC_eq ▸ (mem_filter.mp hf).2.1 |> fun h => hVgstar_eq.symm ▸ (mem_union.mp h).elim (fun h' => mem_union_left _ h') (fun h' => mem_union_right _ (mem_union_left _ h')),
          hVC_eq ▸ (mem_filter.mp hf).2.2 |> fun h => hVgstar_eq.symm ▸ (mem_union.mp h).elim (fun h' => mem_union_left _ h') (fun h' => mem_union_right _ (mem_union_left _ h'))⟩
      rw [hedges_Vg_eq] at hfVg
      rcases mem_insert.mp hfVg with rfl | hmem
      · exact mem_insert_self _ _
      · rcases mem_union.mp hmem with h1 | h2
        · exact mem_insert_of_mem h1
        · exfalso
          rcases mem_image.mp h2 with ⟨j, _, rfl⟩
          -- Every `ebS j` has an endpoint in `image bS`, which is disjoint from `image vc`!
          have hb_touch : ∃ m : Fin t₂, E_exp.Bstar.u (ebS j) = bS m ∨ E_exp.Bstar.v (ebS j) = bS m := by
            by_cases hj0 : j.val = 0
            · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [heq]
              have hm : bS ⟨0, by omega⟩ ∈ ({E_exp.Bstar.u (ebS ⟨0, by omega⟩), E_exp.Bstar.v (ebS ⟨0, by omega⟩)} : Finset _) := by rw [hebS_0]; simp
              exact ⟨_, (mem_insert.mp hm).imp Eq.symm (fun h => (mem_singleton.mp h).symm)⟩
            · by_cases hjt : j.val = t₂
              · have heq : j = ⟨t₂, by omega⟩ := Fin.ext hjt; rw [heq]
                have hm : bS ⟨t₂ - 1, by omega⟩ ∈ ({E_exp.Bstar.u (ebS ⟨t₂, by omega⟩), E_exp.Bstar.v (ebS ⟨t₂, by omega⟩)} : Finset _) := by rw [hebS_last]; simp
                exact ⟨_, (mem_insert.mp hm).imp Eq.symm (fun h => (mem_singleton.mp h).symm)⟩
              · have hmid := hebS_mid ⟨j.val - 1, by omega⟩ (by dsimp; omega)
                have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin (t₂ + 1)) = j := Fin.ext (by dsimp; omega)
                rw [heq] at hmid
                have hm : bS ⟨j.val - 1, by omega⟩ ∈ ({E_exp.Bstar.u (ebS j), E_exp.Bstar.v (ebS j)} : Finset _) := hmid.symm ▸ by simp
                exact ⟨_, (mem_insert.mp hm).imp Eq.symm (fun h => (mem_singleton.mp h).symm)⟩
          obtain ⟨m, hm⟩ := hb_touch
          have hmVC : bS m ∈ Finset.univ.image vc := by
            rcases hm with hu | hv
            · exact hu ▸ (mem_filter.mp hf).2.1
            · exact hv ▸ (mem_filter.mp hf).2.2
          rw [hVC_eq] at hmVC
          rcases mem_union.mp hmVC with hx | ha
          · rcases mem_insert.mp hx with h1 | h2
            · exact hbS_ne_x1 m h1
            · exact hbS_ne_x2 m (mem_singleton.mp h2)
          · rcases mem_image.mp ha with ⟨i, _, hi⟩; exact haS_ne_bS i m hi
    · intro hf; rw [← hEC_eq] at hf; rcases mem_image.mp hf with ⟨i, _, rfl⟩
      have hp := hec_ends i
      have hu : E_exp.Bstar.u (ec i) ∈ ({vc i, vc (nextMod (by omega) i)} : Finset _) := hp ▸ by simp
      have hv : E_exp.Bstar.v (ec i) ∈ ({vc i, vc (nextMod (by omega) i)} : Finset _) := hp ▸ by simp
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · rcases mem_insert.mp hu with h | h; exact h ▸ mem_image_of_mem _ (mem_univ _); exact (mem_singleton.mp h) ▸ mem_image_of_mem _ (mem_univ _)
      · rcases mem_insert.mp hv with h | h; exact h ▸ mem_image_of_mem _ (mem_univ _); exact (mem_singleton.mp h) ▸ mem_image_of_mem _ (mem_univ _)
  -- Eligible indices: `[0, 1]` for `t₁ = 2` (`k = 4`), `[1, 2]` for `t₁ = 3` (`k = 5`)!
  let elig : List ℕ := if t₁ = 2 then [0, 1] else [1, 2]
  have hrec : ∀ f ∈ (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image ec,
      ∃ r : Fin k, r.val ∈ elig ∧ ec r = f := fun f hf => by
    rcases mem_image.mp hf with ⟨r, hr, hrf⟩; exact ⟨r, (mem_filter.mp hr).2, hrf⟩
  let idxOf (f : E_exp.Estar) (hf : f ∈ (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image ec) : Fin k :=
    Classical.choose (hrec f hf)
  have hidx_elig : ∀ f hf, (idxOf f hf).val ∈ elig := fun f hf => (Classical.choose_spec (hrec f hf)).1
  have hidx_ec : ∀ f hf, ec (idxOf f hf) = f := fun f hf => (Classical.choose_spec (hrec f hf)).2
  let assignEnd (f : E_exp.Estar) (hf : f ∈ (Finset.univ.filter fun i : Fin k => i.val ∈ elig).image ec)
      (endV : E_exp.Vstar) : E_exp.Vstar :=
    let r := idxOf f hf
    if endV = vc r then vc (prevMod (by omega) r) else vc (nextMod (by omega) (nextMod (by omega) r))
  refine ⟨{
    k := k
    hk := by rcases hk45 with h4 | h5; exact Or.inl h4; exact Or.inr (Or.inl h5)
    vc := vc
    ec := ec
    vc_inj := hvc_inj
    ec_inj := hec_inj
    ec_ends := hec_ends
    vc_in_Vg := hvc_Vg
    ec_in_Vg := hec_Vg
    chordless_Bstar := hchord
    rem_has_exit := fun w hw hnotVC => by
      have hwL : w ∈ L := by
        change w ∈ Vgstar at hw
        rw [hVgstar_eq] at hw; rcases mem_union.mp hw with hx | hL
        · exfalso; exact hnotVC (hVC_eq.symm ▸ mem_union_left _ hx)
        · exact hL
      obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (hL1 w hwL)
      have hm : f ∈ (E_exp.Bstar.edgesCut Vgstar).filter _ := hf ▸ mem_singleton_self f
      exact ⟨f, (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
    elig := elig
    elig_nodup := by dsimp only [elig]; split_ifs <;> decide
    elig_ne := by dsimp only [elig]; split_ifs <;> decide
    elig_lt := fun i hi => by
      dsimp only [elig] at hi
      rcases ht₁₂ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · simp only [h1, ↓reduceIte] at hi; simp only [k, h1]; revert i hi; decide
      · simp only [h1, ↓reduceIte] at hi; simp only [k, h1]; revert i hi; decide
      · simp only [h1, show ¬ (3 = 2) by decide, ↓reduceIte] at hi; simp only [k, h1]; revert i hi; decide
    elig_bal6 := fun hk6 => by rcases hk45 with h | h <;> omega
    loss_bound := by
      have hnot6 : ¬ IsPureGroup (B.quotient π) (B.proj π BF.edges) g 6 := fun h6 => by
        have h3 := h6.2 X hXVg
        change J.deg Finset.univ X = 3 at h3; omega
      simp only [hnot6, ↓reduceIte]
      dsimp only [elig]
      rcases ht1_23 with h1 | h1
      · have hk4 : k = 4 := by omega
        simp only [hk4, h1, ↓reduceIte]; rw [loss_table_petal4]; norm_num
      · have hk5 : k = 5 := by omega
        simp only [hk5, h1, show ¬ (3 = 2) by decide, ↓reduceIte]; rw [loss_table_petal5]; norm_num
    exits_card := by rcases hz56 with rfl | rfl <;> [exact Or.inl hcut_z; exact Or.inr hcut_z]
    conn_minus := fun f hf x hx y hy => by
      let r := idxOf f hf
      have hrf : ec r = f := hidx_ec f hf
      have hrelig : r.val ∈ elig := hidx_elig f hf
      have hr_lt : r.val ≤ t₁ := by
        dsimp only [elig] at hrelig
        rcases ht1_23 with h1 | h1
        · simp only [h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrelig; omega
        · simp only [h1, show ¬ (3 = 2) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrelig; omega
      have hrf_ea : eaS ⟨r.val, by omega⟩ = f := by
        have h1 : ec r = eaS ⟨r.val, by omega⟩ := by dsimp only [ec]; simp [hr_lt]
        exact h1.symm.trans hrf
      exact petal_conn_minus B BF π E_exp g ht1_23 ht2_34 ea eb hdisj_eab x₁ x₂ e_link aS bS eaS ebS
        (fun _ => rfl) (fun _ => rfl) heaS_inj hlink_ne_emb hlink_ends heaS_0 heaS_mid heaS_last
        hebS_0 hebS_mid hVgstar_eq hedges_Vg_eq r f hr_lt hrf_ea hx hy
    assign_u := fun f hf => assignEnd f hf (E_exp.Bstar.u f)
    assign_v := fun f hf => assignEnd f hf (E_exp.Bstar.v f)
    assign_spec := fun f hf =>
      circuit_assign_spec E_exp.Bstar Vgstar (by omega) vc ec hvc_inj hec_inj hec_ends hvc_Vg hec_Vg
        (idxOf f hf) f (hidx_ec f hf)
    cut_props := fun f hf S hne1 hne2 hnu hnv => by
      let r := idxOf f hf
      have hrf : ec r = f := hidx_ec f hf
      have hrelig : r.val ∈ elig := hidx_elig f hf
      have h4cases : (t₁ = 2 ∧ r.val = 0) ∨ (t₁ = 2 ∧ r.val = 1) ∨ (t₁ = 3 ∧ r.val = 1) ∨ (t₁ = 3 ∧ r.val = 2) := by
        dsimp only [elig] at hrelig
        rcases ht1_23 with h1 | h1
        · simp only [h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrelig
          rcases hrelig with h0 | h1'; exact Or.inl ⟨h1, h0⟩; exact Or.inr (Or.inl ⟨h1, h1'⟩)
        · simp only [h1, show ¬ (3 = 2) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrelig
          rcases hrelig with h1' | h2'; exact Or.inr (Or.inr (Or.inl ⟨h1, h1'⟩)); exact Or.inr (Or.inr (Or.inr ⟨h1, h2'⟩))
      have hr_le : r.val ≤ t₁ := by rcases h4cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hrf_ea : eaS ⟨r.val, by omega⟩ = f := by
        have h1 : ec r = eaS ⟨r.val, by omega⟩ := by dsimp only [ec]; simp [hr_le]
        exact h1.symm.trans hrf
      have hpf : ({E_exp.Bstar.u f, E_exp.Bstar.v f} : Finset E_exp.Vstar) =
          {vc r, vc (nextMod (by omega) r)} :=
        (congrArg (fun x => ({E_exp.Bstar.u x, E_exp.Bstar.v x} : Finset E_exp.Vstar)) hrf.symm).trans (hec_ends r)
      have hne_vc : vc (nextMod (by omega) r) ≠ vc r := fun h => by
        have h1 := congrArg Fin.val (hvc_inj h); have hnx := nextMod_val_eq (by omega) r; split_ifs at hnx <;> omega
      have hAE1 : assignEnd f hf (vc r) = vc (prevMod (by omega) r) := by
        change (if vc r = vc r then _ else _) = _; simp [r]
      have hAE2 : assignEnd f hf (vc (nextMod (by omega) r)) = vc (nextMod (by omega) (nextMod (by omega) r)) := by
        change (if vc (nextMod (by omega) r) = vc r then _ else _) = _; simp [hne_vc, r]
      have hnorm_prev : vc r ∈ S ↔ vc (prevMod (by omega) r) ∈ S := by
        have hm : vc r ∈ ({E_exp.Bstar.u f, E_exp.Bstar.v f} : Finset _) := hpf.symm ▸ by simp
        rcases mem_insert.mp hm with hu | hv
        · rw [← hu] at hnu; rw [hAE1] at hnu; exact hnu
        · have hv' := mem_singleton.mp hv; rw [← hv'] at hnv; rw [hAE1] at hnv; exact hnv
      have hnorm_next : vc (nextMod (by omega) r) ∈ S ↔ vc (nextMod (by omega) (nextMod (by omega) r)) ∈ S := by
        have hm : vc (nextMod (by omega) r) ∈ ({E_exp.Bstar.u f, E_exp.Bstar.v f} : Finset _) := hpf.symm ▸ by simp
        rcases mem_insert.mp hm with hu | hv
        · rw [← hu] at hnu; rw [hAE2] at hnu; exact hnu
        · have hv' := mem_singleton.mp hv; rw [← hv'] at hnv; rw [hAE2] at hnv; exact hnv
      exact petal_cut_props B o BF π E_exp g hpet hsubFJ hcut_z ht₁₂ a b ea eb
        ha_inj hb_inj hdisj_ab hun_ab hdisj_eab hun_eab hea_mid heb_mid
        x₁ x₂ e_link aS bS eaS ebS (fun _ => rfl) (fun _ => rfl)
        haS_proj hbS_proj haS_inj hbS_inj haS_ne_bS heaS_inj hebS_inj
        hlink_ne_emb hlink_ends heaS_0 heaS_mid heaS_last hebS_0 hebS_mid hebS_last
        hVgstar_eq hL_sub hL1 hL0 hedges_Vg_eq r f S h4cases hrf_ea hne1 hne2 hnorm_prev hnorm_next
  }⟩

/-- **Constructor 2 (`exists_petalGroupPlan`)**: Unpacks `petal_group_structure` as opaque
witnesses and delegates to `exists_petalGroupPlanOfData`. -/
private theorem exists_petalGroupPlan
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π)
    (hq : 2 ≤ Fintype.card ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    {X : P} {z : ℕ} (hpet : IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z) :
    Nonempty (MarkedGroupPlan B o BF π E_exp g) := by
  have hstr := petal_group_structure B hmin o BF π hcp hq g hpet
  obtain ⟨t₁, t₂, ht₁₂, a, b₀, ea, eb₀, heb0_spec⟩ := hstr.2.2.2
  obtain ⟨x₁, x₂, e_link, hlink_spec⟩ := heb0_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2 E_exp
  exact exists_petalGroupPlanOfData B o BF π hcp E_exp g hpet hstr.2.1 hstr.2.2.1
    t₁ t₂ ht₁₂ a b₀ ea eb₀ heb0_spec.1 heb0_spec.2.1 heb0_spec.2.2.1 heb0_spec.2.2.2.1
    heb0_spec.2.2.2.2.1 heb0_spec.2.2.2.2.2.1 heb0_spec.2.2.2.2.2.2.1 heb0_spec.2.2.2.2.2.2.2.1
    heb0_spec.2.2.2.2.2.2.2.2.1 heb0_spec.2.2.2.2.2.2.2.2.2.1 heb0_spec.2.2.2.2.2.2.2.2.2.2.1
    heb0_spec.2.2.2.2.2.2.2.2.2.2.2.1 heb0_spec.2.2.2.2.2.2.2.2.2.2.2.2.1 heb0_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    x₁ x₂ e_link hlink_spec.1 hlink_spec.2.1 hlink_spec.2.2.1 hlink_spec.2.2.2.1
    hlink_spec.2.2.2.2.1 hlink_spec.2.2.2.2.2.1 hlink_spec.2.2.2.2.2.2

/-- Every marked group `g` (when `q ≥ 2`) admits a `MarkedGroupPlan`! -/
theorem exists_markedGroupPlan
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π)
    (hq : 2 ≤ Fintype.card ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    (E_exp : GroupCubicExpansion (B.quotient π) (B.proj π BF.edges))
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    (hg : IsMarkedGroup B o BF π g) :
    Nonempty (MarkedGroupPlan B o BF π E_exp g) := by
  classical
  by_cases h5 : IsPureGroup (B.quotient π) (B.proj π BF.edges) g 5
  · exact ⟨pureGroupPlan B o BF π hcp hq E_exp g (Or.inl rfl) h5⟩
  · by_cases h6 : IsPureGroup (B.quotient π) (B.proj π BF.edges) g 6
    · exact ⟨pureGroupPlan B o BF π hcp hq E_exp g (Or.inr rfl) h6⟩
    · obtain ⟨X, z, hpet⟩ := (hg.2.resolve_left h5).resolve_left h6
      exact exists_petalGroupPlan B hmin o BF π hcp hq E_exp g hpet

/-- **Lemma 9.1 (`simultaneous_deletions_bound`, `eq:deletion-count`)**:
For any minimal cubic block `B`, designated vertex `o`, valid `BlockFactor B o`, and connected
partition `π : V → P` with `p = |P| ≥ 2` parts:
marking (when `q ≥ 2`) every pure pentagon (`n₅`), pure hexagon (`n₆`), and petal group (`n_P`)
not containing `π o` (and marking nothing when `q = 1`),
`C(J) ≤ 3/4 + (2m - 2p + 2h - 2)/16 - n₅/16 - n₆/32 - n_P/16`. -/
theorem simultaneous_deletions_bound
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π) (hP : 2 ≤ Fintype.card P) :
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    let h := (Finset.univ.filter fun v : P => J.deg FJ v = 0).card
    let q := Fintype.card (J.toSimpleGraph FJ).ConnectedComponent
    let n5 := if 2 ≤ q then (Finset.univ.filter fun g =>
      (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ IsPureGroup J FJ g 5).card else 0
    let n6 := if 2 ≤ q then (Finset.univ.filter fun g =>
      (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ IsPureGroup J FJ g 6).card else 0
    let nP := if 2 ≤ q then (Finset.univ.filter fun g =>
      (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ ∃ X z, IsPetalGroup J FJ g X z).card else 0
    C_rat J ≤ 3 / 4 +
      ((2 * (Fintype.card (B.Crossing π) : ℚ) - 2 * (Fintype.card P : ℚ) + 2 * (h : ℚ) - 2) / 16) -
      (n5 : ℚ) / 16 - (n6 : ℚ) / 32 - (nP : ℚ) / 16 := by
  intro J FJ h q n5 n6 nP
  have hJ3 : IsKEdgeConnected J 3 := quotient_threeEC B π hcp hmin.2.2.1
  obtain ⟨E_exp⟩ := exists_group_cubic_expansion J hP hJ3 (proj_factor_mem_coset_empty B o BF π)
  by_cases hq : 2 ≤ q
  · simp only [n5, n6, nP, hq, ↓reduceIte]
    exact simultaneous_deletions_bound_of_plans B hmin o BF π hcp hP hq E_exp
      (fun g hg => Classical.choice (exists_markedGroupPlan B hmin o BF π hcp hq E_exp g hg))
  · simp only [n5, n6, nP, hq, ↓reduceIte, Nat.cast_zero, zero_div, sub_zero]
    have hVstar2 : 2 ≤ Fintype.card E_exp.Vstar :=
      hP.trans (Fintype.card_le_of_surjective E_exp.proj E_exp.isConnPart.surj)
    have hCJ := E_exp.C_J_le_C_Bstar
    have hCB := C_rat_le_of_cubic_3ec E_exp.Bstar hVstar2 E_exp.cubic E_exp.threeEC
    have hVstar : Fintype.card E_exp.Vstar =
        2 * Fintype.card (B.Crossing π) - 2 * Fintype.card P + 2 * h :=
      E_exp.card_Vstar_eq hP hJ3
    have hdeg2 : ∀ v : P, 2 ≤ J.deg Finset.univ v := fun v =>
      le_trans (by omega) (deg_ge_three_of_threeEC J hJ3 hP v)
    have h2m_ge : 2 * Fintype.card P ≤ 2 * Fintype.card (B.Crossing π) := by
      rw [← sum_deg_univ J]
      calc 2 * Fintype.card P = ∑ _v : P, 2 := by simp [mul_comm]
        _ ≤ ∑ v : P, J.deg Finset.univ v := sum_le_sum fun v _ => hdeg2 v
    have h1 : Fintype.card E_exp.Vstar + 2 * Fintype.card P = 2 * Fintype.card (B.Crossing π) + 2 * h := by
      omega
    have hVstarQ : (Fintype.card E_exp.Vstar : ℚ) =
        2 * (Fintype.card (B.Crossing π) : ℚ) - 2 * (Fintype.card P : ℚ) + 2 * (h : ℚ) := by
      have hQ := congrArg (Nat.cast (R := ℚ)) h1
      push_cast at hQ; linarith
    rw [hVstarQ] at hCB
    linarith

end PlanConstruction

end CubicTSP.SimultaneousDeletions
