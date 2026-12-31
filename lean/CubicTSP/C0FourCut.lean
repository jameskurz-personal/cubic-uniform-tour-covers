module
public import CubicTSP.CubicC0

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

open Finset
open scoped BigOperators Classical

namespace CubicTSP.Multigraph

/-! # Lemma C0 — Proper 4-Edge-Cut Reduction (`C0FourCut`)

For a loopless 3-edge-connected cubic multigraph `H` with no proper 3-edge-cut and a proper
4-edge-cut `S` (`3 ≤ |S|`, `3 ≤ |Sᶜ|`, `|δ(S)| = 4`), we prove:
1. Both shores `S` and `Sᶜ` have size `≥ 4`, distinct attachment vertices for the 4 cut edges,
   and connected, bridgeless induced subgraphs.
2. Capping a shore `T` by two adjacent degree-3 vertices `y, z` (attaching 2 cut edges to `y`
   and 2 to `z` according to any of the 3 pairings `p : Fin 3`) produces a loopless
   3-edge-connected cubic multigraph `capFour H T ι p` of order `|T| + 2`.
3. Every `A ∈ H.cycleSpace` decomposes cleanly by its trace `W = A ∩ δ(S)` (`|W| ∈ {0, 2, 4}`)
   into independent shore completions, and choosing the maximizing pairings `p, q : Fin 3` for
   `S` and `Sᶜ` gives
     `E_{H₁}[c_+] + E_{H₂}[c_+] - E_H[c_+] ≥ 7 / 8`.
4. Hence if both capped blocks satisfy `C0`, then `H` satisfies `C0` (`satisfiesC0_of_proper_four_cut`).
-/

section CutPredicates

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `H` has no proper 3-edge-cut: every cut with at least 2 vertices on each side has size `≥ 4`. -/
def NoProperThreeCut (H : Multigraph V E) : Prop :=
  ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → 4 ≤ (H.cut S).card

/-- `H` has no proper 4-edge-cut: every cut with at least 3 vertices on each side has size `≥ 5`. -/
def NoProperFourCut (H : Multigraph V E) : Prop :=
  ∀ S : Finset V, 3 ≤ S.card → 3 ≤ Sᶜ.card → 5 ≤ (H.cut S).card

end CutPredicates

section FourCutStructure

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : Multigraph V E)

/-- Every cut shore with `|cut T| = 4` in a cubic graph has even size, so `3 ≤ |T|` implies `4 ≤ |T|`. -/
lemma four_le_card_of_cut_four (hC : H.Cubic) {T : Finset V}
    (hT3 : 3 ≤ T.card) (hcut4 : (H.cut T).card = 4) : 4 ≤ T.card := by
  have h := H.cubic_cut_count hC T
  omega

/-- The unique endpoint of a cut edge `e ∈ H.cut T` lying inside `T`. -/
def endIn (T : Finset V) (e : E) : V :=
  if H.a e ∈ T then H.a e else H.b e

lemma endIn_mem (T : Finset V) {e : E} (he : e ∈ H.cut T) : H.endIn T e ∈ T := by
  have hc := (mem_filter.mp he).2
  unfold endIn
  split_ifs with ha
  · exact ha
  · by_contra hb; exact hc (iff_of_false ha hb)

lemma endIn_inc (T : Finset V) {e : E} (_he : e ∈ H.cut T) :
    e ∈ H.starAt (H.endIn T e) := by
  unfold endIn
  split_ifs with ha
  · exact (H.mem_starAt _ _).mpr (Or.inl rfl)
  · exact (H.mem_starAt _ _).mpr (Or.inr rfl)

lemma other_not_mem_of_cut (T : Finset V) {e : E} (he : e ∈ H.cut T) :
    (H.a e ∈ T ∧ H.b e ∉ T ∧ H.endIn T e = H.a e) ∨
    (H.b e ∈ T ∧ H.a e ∉ T ∧ H.endIn T e = H.b e) := by
  have hc := (mem_filter.mp he).2
  by_cases ha : H.a e ∈ T
  · have hb : H.b e ∉ T := fun hb => hc (iff_of_true ha hb)
    exact Or.inl ⟨ha, hb, by simp [endIn, ha]⟩
  · have hb : H.b e ∈ T := by tauto
    exact Or.inr ⟨hb, ha, by simp [endIn, ha]⟩

/-- Removing one vertex `v ∈ T` changes cut size by `deg v - 2 * |starAt v ∩ cut T|`. -/
lemma cut_erase_card (hC : H.Cubic) {T : Finset V} {v : V} (hv : v ∈ T) :
    (H.cut (T.erase v)).card + 2 * (H.starAt v ∩ H.cut T).card = (H.cut T).card + 3 := by
  -- Every edge `e` contributes to LHS and RHS: check case by case!
  have hcard (S : Finset E) : S.card = ∑ e : E, if e ∈ S then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext e; simp
  have hdeg : (H.starAt v).card = 3 := hC v
  rw [← hdeg, hcard (H.cut (T.erase v)), hcard (H.starAt v ∩ H.cut T),
      hcard (H.cut T), hcard (H.starAt v), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have hl := H.loopless e
  simp only [cut, starAt, mem_inter, mem_filter, mem_univ, true_and, mem_erase, mem_singleton]
  by_cases haT : H.a e ∈ T <;> by_cases hbT : H.b e ∈ T <;>
    by_cases hav : H.a e = v <;> by_cases hbv : H.b e = v <;>
    simp_all

/-- In a cubic 3-edge-connected multigraph with no proper 3-cut, the 4 edges of a proper 4-cut
have 4 distinct endpoints in each shore. -/
lemma endIn_injOn_of_four_cut (hC : H.Cubic) (_h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {T : Finset V}
    (hT3 : 3 ≤ T.card) (hTc3 : 3 ≤ Tᶜ.card) (hcut4 : (H.cut T).card = 4) :
    Set.InjOn (H.endIn T) (H.cut T : Set E) := by
  intro e₁ he₁ e₂ he₂ heq
  by_contra hne
  have hT4 : 4 ≤ T.card := H.four_le_card_of_cut_four hC hT3 hcut4
  let v := H.endIn T e₁
  have hvT : v ∈ T := H.endIn_mem T he₁
  have he1_in : e₁ ∈ H.starAt v ∩ H.cut T := mem_inter.mpr ⟨H.endIn_inc T he₁, he₁⟩
  have he2_in : e₂ ∈ H.starAt v ∩ H.cut T := by
    refine mem_inter.mpr ⟨?_, he₂⟩
    rw [show v = H.endIn T e₂ from heq]
    exact H.endIn_inc T he₂
  have hge2 : 2 ≤ (H.starAt v ∩ H.cut T).card := by
    calc 2 = ({e₁, e₂} : Finset E).card := (card_pair hne).symm
      _ ≤ (H.starAt v ∩ H.cut T).card := card_le_card (by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact he1_in
          · exact mem_singleton.mp hx ▸ he2_in)
  have hcut_er := H.cut_erase_card hC hvT
  have hTer_card : 2 ≤ (T.erase v).card := by rw [card_erase_of_mem hvT]; omega
  have hTerc_card : 2 ≤ (T.erase v)ᶜ.card := by
    have hsub : Tᶜ ⊆ (T.erase v)ᶜ := by
      intro x hx; simp only [mem_compl, mem_erase] at hx ⊢; intro h; exact hx h.2
    exact le_trans (by omega) (card_le_card hsub)
  have h4 := hno3 (T.erase v) hTer_card hTerc_card
  omega

/-- Every shore of a 4-cut in a 3-edge-connected multigraph is connected. -/
lemma shore_connected_of_four_cut (h3 : H.KEdgeConnected 3) {T : Finset V}
    (hcut4 : (H.cut T).card = 4) :
    ∀ u ∈ T, ∀ v ∈ T, H.reach (H.inside T) u v := by
  intro u hu v hv
  by_contra hnr
  let X : Finset V := T.filter fun w => H.reach (H.inside T) u w
  let Y : Finset V := T \ X
  have hXne : X.Nonempty := ⟨u, mem_filter.mpr ⟨hu, H.reach_refl _ u⟩⟩
  have hYne : Y.Nonempty := ⟨v, mem_sdiff.mpr ⟨hv, fun h => hnr (mem_filter.mp h).2⟩⟩
  have hXprop : Proper X := ⟨hXne, fun hall => (mem_sdiff.mp hYne.choose_spec).2 (hall ▸ mem_univ _)⟩
  have hYprop : Proper Y := ⟨hYne, fun hall =>
    (mem_sdiff.mp (hall ▸ mem_univ u)).2 (mem_filter.mpr ⟨hu, H.reach_refl _ u⟩)⟩
  have hcutX_sub : H.cut X ⊆ H.cut T := by
    intro e he
    have hc := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hsame
    have hbothT : H.a e ∈ T ∧ H.b e ∈ T := by
      have ha_or_hb : H.a e ∈ X ∨ H.b e ∈ X := by tauto
      rcases ha_or_hb with haX | hbX
      · have haT : H.a e ∈ T := (mem_filter.mp haX).1; exact ⟨haT, hsame.mp haT⟩
      · have hbT : H.b e ∈ T := (mem_filter.mp hbX).1; exact ⟨hsame.mpr hbT, hbT⟩
    have hins : e ∈ H.inside T := mem_filter.mpr ⟨mem_univ _, hbothT⟩
    apply hc
    constructor
    · intro haX
      exact mem_filter.mpr ⟨hbothT.2,
        H.reach_trans (mem_filter.mp haX).2 (Relation.ReflTransGen.single ⟨e, hins, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · intro hbX
      exact mem_filter.mpr ⟨hbothT.1,
        H.reach_trans (mem_filter.mp hbX).2 (Relation.ReflTransGen.single ⟨e, hins, Or.inr ⟨rfl, rfl⟩⟩)⟩
  have hcutY_sub : H.cut Y ⊆ H.cut T := by
    intro e he
    have hc := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hsame
    have hbothT : H.a e ∈ T ∧ H.b e ∈ T := by
      have ha_or_hb : H.a e ∈ Y ∨ H.b e ∈ Y := by tauto
      rcases ha_or_hb with haY | hbY
      · have haT : H.a e ∈ T := (mem_sdiff.mp haY).1; exact ⟨haT, hsame.mp haT⟩
      · have hbT : H.b e ∈ T := (mem_sdiff.mp hbY).1; exact ⟨hsame.mpr hbT, hbT⟩
    have hins : e ∈ H.inside T := mem_filter.mpr ⟨mem_univ _, hbothT⟩
    apply hc
    constructor
    · intro haY
      refine mem_sdiff.mpr ⟨hbothT.2, fun hbX => (mem_sdiff.mp haY).2 ?_⟩
      exact mem_filter.mpr ⟨hbothT.1,
        H.reach_trans (mem_filter.mp hbX).2 (Relation.ReflTransGen.single ⟨e, hins, Or.inr ⟨rfl, rfl⟩⟩)⟩
    · intro hbY
      refine mem_sdiff.mpr ⟨hbothT.1, fun haX => (mem_sdiff.mp hbY).2 ?_⟩
      exact mem_filter.mpr ⟨hbothT.2,
        H.reach_trans (mem_filter.mp haX).2 (Relation.ReflTransGen.single ⟨e, hins, Or.inl ⟨rfl, rfl⟩⟩)⟩
  have hdisj : Disjoint (H.cut X) (H.cut Y) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hcutT := (mem_filter.mp (hcutX_sub h1)).2
    have hc1 := (mem_filter.mp h1).2
    have hc2 := (mem_filter.mp h2).2
    by_cases haT : H.a e ∈ T
    · have hbT : H.b e ∉ T := fun hb => hcutT (iff_of_true haT hb)
      have hbX : H.b e ∉ X := fun h => hbT (mem_filter.mp h).1
      have hbY : H.b e ∉ Y := fun h => hbT (mem_sdiff.mp h).1
      exact (mem_sdiff.mp (by tauto : H.a e ∈ Y)).2 (by tauto : H.a e ∈ X)
    · have hbT : H.b e ∈ T := by tauto
      have haX : H.a e ∉ X := fun h => haT (mem_filter.mp h).1
      have haY : H.a e ∉ Y := fun h => haT (mem_sdiff.mp h).1
      exact (mem_sdiff.mp (by tauto : H.b e ∈ Y)).2 (by tauto : H.b e ∈ X)
  have hle : (H.cut X).card + (H.cut Y).card ≤ (H.cut T).card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hcutX_sub hcutY_sub)
  have hX3 := h3 X hXprop
  have hY3 := h3 Y hYprop
  omega

/-- Every shore of a proper 4-cut (with no proper 3-cut) is bridgeless: every nonempty proper
subset `Y ⊂ T` has at least 2 edges of `H.inside T` leaving `Y`. -/
lemma shore_bridgeless_of_four_cut (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {T : Finset V}
    (hT3 : 3 ≤ T.card) (hTc3 : 3 ≤ Tᶜ.card) (hcut4 : (H.cut T).card = 4)
    {Y : Finset V} (hYne : Y.Nonempty) (hYss : Y ⊂ T) :
    2 ≤ (H.cut Y ∩ H.inside T).card := by
  let Z : Finset V := T \ Y
  have hYsub : Y ⊆ T := hYss.subset
  have hZne : Z.Nonempty := sdiff_nonempty.mpr (fun h => (Finset.ssubset_iff_subset_ne.mp hYss).2 (Subset.antisymm hYsub h))
  have hYprop : Proper Y := ⟨hYne, fun hall => by
    have hle : Fintype.card V ≤ T.card := by
      calc Fintype.card V = (Finset.univ : Finset V).card := rfl
        _ = Y.card := by rw [hall]
        _ ≤ T.card := card_le_card hYsub
    have := card_add_card_compl T; omega⟩
  have hZprop : Proper Z := ⟨hZne, fun hall => by
    have : hYne.choose ∈ Z := hall ▸ mem_univ _
    exact (mem_sdiff.mp this).2 hYne.choose_spec⟩
  -- Identity: `|cut Y| + |cut Z| = 2 * |cut Y ∩ inside T| + |cut T|`
  have hsum : (H.cut Y).card + (H.cut Z).card = 2 * (H.cut Y ∩ H.inside T).card + (H.cut T).card := by
    have hcard (S : Finset E) : S.card = ∑ e : E, if e ∈ S then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext e; simp
    rw [hcard (H.cut Y), hcard (H.cut Z), hcard (H.cut Y ∩ H.inside T), hcard (H.cut T),
        mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [cut, inside, Z, mem_inter, mem_filter, mem_univ, true_and, mem_sdiff]
    by_cases haY : H.a e ∈ Y <;> by_cases hbY : H.b e ∈ Y <;>
      by_cases haT : H.a e ∈ T <;> by_cases hbT : H.b e ∈ T
    all_goals
      try (exfalso; exact haT (hYsub haY))
      try (exfalso; exact hbT (hYsub hbY))
      try simp [haY, hbY, haT, hbT]
  have hY3 := h3 Y hYprop
  have hZ3 := h3 Z hZprop
  by_contra hlt
  have hle1 : (H.cut Y ∩ H.inside T).card ≤ 1 := by omega
  -- Then `|cut Y| = 3`, `|cut Z| = 3`, and `|cut Y ∩ inside T| = 1`, so `|cut Y ∩ cut T| = 2`!
  have hcutY3 : (H.cut Y).card = 3 := by omega
  have hins1 : (H.cut Y ∩ H.inside T).card = 1 := by omega
  have hcutY_split : (H.cut Y).card = (H.cut Y ∩ H.inside T).card + (H.cut Y ∩ H.cut T).card := by
    have hdisj : Disjoint (H.cut Y ∩ H.inside T) (H.cut Y ∩ H.cut T) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hins := (mem_filter.mp (mem_inter.mp h1).2).2
      exact (mem_filter.mp (mem_inter.mp h2).2).2 (iff_of_true hins.1 hins.2)
    have hun : (H.cut Y ∩ H.inside T) ∪ (H.cut Y ∩ H.cut T) = H.cut Y := by
      ext e
      simp only [mem_union, mem_inter, cut, inside, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases haT : H.a e ∈ T <;> by_cases hbT : H.b e ∈ T
        · exact Or.inl ⟨h, haT, hbT⟩
        · exact Or.inr ⟨h, by tauto⟩
        · exact Or.inr ⟨h, by tauto⟩
        · exfalso; exact h (iff_of_false (fun ha => haT (hYsub ha)) (fun hb => hbT (hYsub hb)))
    rw [← card_union_of_disjoint hdisj, hun]
  have hcutYT2 : (H.cut Y ∩ H.cut T).card = 2 := by omega
  -- The 2 edges of `cut Y ∩ cut T` have distinct endpoints in `T`, both lying in `Y`, so `|Y| ≥ 2`!
  have hinj := H.endIn_injOn_of_four_cut hC h3 hno3 hT3 hTc3 hcut4
  have hsubY : (H.cut Y ∩ H.cut T).image (H.endIn T) ⊆ Y := by
    intro v hv
    rcases mem_image.mp hv with ⟨e, he, rfl⟩
    obtain ⟨heY, heT⟩ := mem_inter.mp he
    have hcY := (mem_filter.mp heY).2
    rcases H.other_not_mem_of_cut T heT with ⟨haT, hbT, hEq⟩ | ⟨hbT, haT, hEq⟩
    · rw [hEq]
      have hbY : H.b e ∉ Y := fun hb => hbT (hYsub hb)
      tauto
    · rw [hEq]
      have haY : H.a e ∉ Y := fun ha => haT (hYsub ha)
      tauto
  have hYge2 : 2 ≤ Y.card := by
    have hinj' : Set.InjOn (H.endIn T) ((H.cut Y ∩ H.cut T : Finset E) : Set E) :=
      hinj.mono (Finset.coe_subset.mpr inter_subset_right)
    calc 2 = (H.cut Y ∩ H.cut T).card := hcutYT2.symm
      _ = ((H.cut Y ∩ H.cut T).image (H.endIn T)).card := (card_image_of_injOn hinj').symm
      _ ≤ Y.card := card_le_card hsubY
  have hYcge2 : 2 ≤ Yᶜ.card := by
    have hsub : Tᶜ ⊆ Yᶜ := fun x hx => by
      simp only [mem_compl] at hx ⊢; exact fun h => hx (hYsub h)
    exact le_trans (by omega) (card_le_card hsub)
  have h4 := hno3 Y hYge2 hYcge2
  omega

end FourCutStructure

/-! ## Pairing Lemma for Degree-`≤ 2` Subgraphs (`d₁ = 2` per Component) -/

section DegreeLeTwo

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E)

/-- Adding edges one by one drops `κ` by at most `|F|`: `|V| ≤ κ(F) + |F|`. -/
lemma card_le_κ_add_card (F : Finset E) : Fintype.card V ≤ G.κ F + F.card := by
  induction F using Finset.induction_on with
  | empty => rw [G.κ_empty, card_empty, add_zero]
  | @insert e F heF ih =>
    rw [card_insert_of_notMem heF]
    by_cases hr : G.reach F (G.a e) (G.b e)
    · rw [G.κ_insert_eq_of_reach hr]; omega
    · have h := G.κ_insert_add_one_of_not_reach hr; omega

/-- In any connected component `C = reachSet B u` of an edge set `B`, `C.card ≤ (G.inside C ∩ B).card + 1`. -/
lemma card_reachSet_le_inside_add_one (B : Finset E) (u : V) :
    (G.reachSet B u).card ≤ (G.inside (G.reachSet B u) ∩ B).card + 1 := by
  let C := G.reachSet B u
  -- Apply `card_le_κ_add_card` to the induced multigraph on `C` with edge set `B_C`!
  let GC : Multigraph {v : V // v ∈ C} {e : E // e ∈ G.inside C ∩ B} := {
    a e := ⟨G.a e.1, (mem_filter.mp (mem_inter.mp e.2).1).2.1⟩
    b e := ⟨G.b e.1, (mem_filter.mp (mem_inter.mp e.2).1).2.2⟩
    loopless e := fun h => G.loopless e.1 (congrArg Subtype.val h)
  }
  have hconnC : GC.ConnectedSubgraph Finset.univ := by
    -- Every vertex in `C` reaches `⟨u, _⟩` inside `GC`!
    have huC : u ∈ C := mem_filter.mpr ⟨mem_univ _, G.reach_refl B u⟩
    have hto : ∀ v : {x : V // x ∈ C}, GC.reach Finset.univ ⟨u, huC⟩ v := by
      intro ⟨v, hv⟩
      have hrv : G.reach B u v := (mem_filter.mp hv).2
      suffices ∀ z : V, G.reach B u z → ∀ hz : z ∈ C, GC.reach Finset.univ ⟨u, huC⟩ ⟨z, hz⟩ from
        this v hrv hv
      intro z hrz
      induction hrz with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail y z hry hyz ih =>
        intro hzC
        have hyC : y ∈ C := mem_filter.mpr ⟨mem_univ _, hry⟩
        rcases hyz with ⟨e, heB, hpair⟩
        have hins : e ∈ G.inside C := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hyC, hzC⟩
          · exact ⟨hzC, hyC⟩
        have hemem : e ∈ G.inside C ∩ B := mem_inter.mpr ⟨hins, heB⟩
        refine Relation.ReflTransGen.trans (ih hyC) (Relation.ReflTransGen.single ⟨⟨e, hemem⟩, mem_univ _, ?_⟩)
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    intro x y
    exact GC.reach_trans (GC.reach_symm (hto x)) (hto y)
  haveI : Nonempty {v : V // v ∈ C} := ⟨⟨u, mem_filter.mpr ⟨mem_univ _, G.reach_refl B u⟩⟩⟩
  have hκ1 : GC.κ Finset.univ = 1 := (GC.κ_eq_one_iff Finset.univ).mpr hconnC
  have hle := GC.card_le_κ_add_card Finset.univ
  rw [hκ1, card_univ, Fintype.card_coe, Fintype.card_coe] at hle
  exact by dsimp only [C] at hle; omega

/-- **Key Pairing Lemma**: If every vertex has degree `≤ 2` in `B`, and `u` has degree `1` in `B`,
then the component `reachSet B u` contains **EXACTLY TWO** vertices of degree `1` in `B`! -/
lemma card_deg_one_in_reachSet_eq_two {B : Finset E}
    (hdeg2 : ∀ v : V, (G.starAt v ∩ B).card ≤ 2) {u : V} (hu1 : (G.starAt u ∩ B).card = 1) :
    ((G.reachSet B u).filter fun v => (G.starAt v ∩ B).card = 1).card = 2 := by
  let C := G.reachSet B u
  let D1 := C.filter fun v => (G.starAt v ∩ B).card = 1
  -- No vertex in `C` has degree `0` in `B`:
  have hpos : ∀ v ∈ C, 1 ≤ (G.starAt v ∩ B).card := by
    intro v hv
    by_contra h0
    have hiso : v ∈ G.isoSet B := mem_filter.mpr ⟨mem_univ _, card_eq_zero.mp (by omega)⟩
    have hvu : v = u := G.reach_eq_of_mem_isoSet hiso (G.reach_symm (mem_filter.mp hv).2)
    subst hvu; omega
  -- Sum of degrees in `C` equals `2 * C.card - D1.card` and also equals `2 * |inside C ∩ B|`.
  have hhh := G.handshake_subset C B
  rw [G.cut_reachSet_inter_empty B u, card_empty, add_zero] at hhh
  have hsum_deg : ∑ v ∈ C, (G.starAt v ∩ B).card + D1.card = 2 * C.card := by
    have h1 : ∑ v ∈ C, ((G.starAt v ∩ B).card + (if (G.starAt v ∩ B).card = 1 then 1 else 0)) =
        2 * C.card := by
      calc ∑ v ∈ C, ((G.starAt v ∩ B).card + (if (G.starAt v ∩ B).card = 1 then 1 else 0))
          = ∑ _v ∈ C, 2 := sum_congr rfl fun v hv => by
              have hle := hdeg2 v; have hge := hpos v hv; split_ifs <;> omega
        _ = 2 * C.card := by simp [mul_comm]
    rw [sum_add_distrib] at h1
    have h2 : ∑ v ∈ C, (if (G.starAt v ∩ B).card = 1 then 1 else 0) = D1.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    omega
  have hconn_ineq := G.card_reachSet_le_inside_add_one B u
  have hu_mem : u ∈ D1 := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, G.reach_refl B u⟩, hu1⟩
  have hD1_pos : 1 ≤ D1.card := card_pos.mpr ⟨u, hu_mem⟩
  -- `2 * |inside C ∩ B| + D1.card = 2 * C.card` gives `D1.card` is even and `≤ 2`!
  change D1.card = 2
  dsimp only [C] at hhh hsum_deg
  omega

end DegreeLeTwo

/-! ## Two-Vertex Cap Graph `capFour` and Exact Trace-Pairing Recurrence -/

section FourCutCap

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The 3 balanced 2+2 partitions of `Fin 4` (determined by which element is paired with `0`).
`capGroup p i = false` for `{0, partner p}`, `true` for the other pair. -/
def capGroup (p : Fin 3) (i : Fin 4) : Bool :=
  match p, i with
  | ⟨0, _⟩, ⟨0, _⟩ => false | ⟨0, _⟩, ⟨1, _⟩ => false
  | ⟨0, _⟩, ⟨2, _⟩ => true  | ⟨0, _⟩, ⟨3, _⟩ => true
  | ⟨1, _⟩, ⟨0, _⟩ => false | ⟨1, _⟩, ⟨2, _⟩ => false
  | ⟨1, _⟩, ⟨1, _⟩ => true  | ⟨1, _⟩, ⟨3, _⟩ => true
  | ⟨2, _⟩, ⟨0, _⟩ => false | ⟨2, _⟩, ⟨3, _⟩ => false
  | ⟨2, _⟩, ⟨1, _⟩ => true  | ⟨2, _⟩, ⟨2, _⟩ => true

lemma capGroup_zero (p : Fin 3) : capGroup p 0 = false := by
  fin_cases p <;> rfl

lemma card_capGroup_false (p : Fin 3) :
    (Finset.univ.filter fun i : Fin 4 => capGroup p i = false).card = 2 := by
  fin_cases p <;> decide

lemma card_capGroup_true (p : Fin 3) :
    (Finset.univ.filter fun i : Fin 4 => capGroup p i = true).card = 2 := by
  fin_cases p <;> decide

/-- The partner of `0 : Fin 4` in pairing `p : Fin 3`. -/
def capPartner (p : Fin 3) : Fin 4 :=
  match p with
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3

lemma capGroup_capPartner (p : Fin 3) : capGroup p (capPartner p) = false := by
  fin_cases p <;> rfl

lemma capGroup_capPartner_ne {p₁ p₂ : Fin 3} (h : p₁ ≠ p₂) :
    capGroup p₁ (capPartner p₂) = true := by
  fin_cases p₁ <;> fin_cases p₂ <;> simp_all [capGroup, capPartner]

lemma fin4_fourth_eq {j₀ a b k : Fin 4}
    (hj0 : j₀ ≠ 0) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (haj : a ≠ j₀) (hbj : b ≠ j₀)
    (hk0 : k ≠ 0) (hkj : k ≠ j₀) (hka : k ≠ a) : k = b := by
  have hj0' : j₀.val ≠ 0 := fun h => hj0 (Fin.ext h)
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have ha0' : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
  have hb0' : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
  have haj' : a.val ≠ j₀.val := fun h => haj (Fin.ext h)
  have hbj' : b.val ≠ j₀.val := fun h => hbj (Fin.ext h)
  have hk0' : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
  have hkj' : k.val ≠ j₀.val := fun h => hkj (Fin.ext h)
  have hka' : k.val ≠ a.val := fun h => hka (Fin.ext h)
  have := j₀.isLt; have := a.isLt; have := b.isLt; have := k.isLt
  exact Fin.ext (by omega)

lemma capGroup_eq_iff (p : Fin 3) (i j : Fin 4) :
    capGroup p i = capGroup p j ↔
      (i = j) ∨ (i = 0 ∧ j = capPartner p) ∨ (j = 0 ∧ i = capPartner p) ∨
      (i ≠ 0 ∧ j ≠ 0 ∧ i ≠ capPartner p ∧ j ≠ capPartner p) := by
  fin_cases p <;> fin_cases i <;> fin_cases j <;> decide

/-- Edges of `capFour`: edges of `H` with at least one endpoint in `T`, plus one cap-link edge `Sum.inr ()`. -/
abbrev Cap4V (T : Finset V) := {v : V // v ∈ T} ⊕ Bool
abbrev Cap4E (H : Multigraph V E) (T : Finset V) := {e : E // e ∈ H.inside T ∪ H.cut T} ⊕ Unit

/-- Endpoint map for `capFour`: vertices in `T` map to `Sum.inl`, vertices outside `T` on cut edge `e`
map to `Sum.inr (capGroup p (ι.symm ⟨e, _⟩))`. -/
def capFour (H : Multigraph V E) (T : Finset V)
    (ι : Fin 4 ≃ {e : E // e ∈ H.cut T}) (p : Fin 3) :
    Multigraph (Cap4V T) (Cap4E H T) where
  a e := match e with
    | Sum.inr () => Sum.inr false
    | Sum.inl ⟨e, he⟩ =>
      if h : H.a e ∈ T then Sum.inl ⟨H.a e, h⟩
      else Sum.inr (capGroup p (ι.symm ⟨e, by
        rcases mem_union.mp he with hins | hcut
        · exact absurd (mem_filter.mp hins).2.1 h
        · exact hcut⟩))
  b e := match e with
    | Sum.inr () => Sum.inr true
    | Sum.inl ⟨e, he⟩ =>
      if h : H.b e ∈ T then Sum.inl ⟨H.b e, h⟩
      else Sum.inr (capGroup p (ι.symm ⟨e, by
        rcases mem_union.mp he with hins | hcut
        · exact absurd (mem_filter.mp hins).2.2 h
        · exact hcut⟩))
  loopless e := by
    cases e with
    | inr u => simp
    | inl e' =>
      rcases e' with ⟨e, he⟩
      dsimp only
      by_cases ha : H.a e ∈ T <;> by_cases hb : H.b e ∈ T
      · simp only [ha, hb, ↓reduceDIte]
        intro h; exact H.loopless e (congrArg Subtype.val (Sum.inl.inj h))
      · simp [ha, hb]
      · simp [ha, hb]
      · exfalso
        rcases mem_union.mp he with hins | hcut
        · exact ha (mem_filter.mp hins).2.1
        · exact (mem_filter.mp hcut).2 (iff_of_false ha hb)

lemma capFour_cubic (H : Multigraph V E) (hC : H.Cubic) (T : Finset V)
    (ι : Fin 4 ≃ {e : E // e ∈ H.cut T}) (p : Fin 3) :
    (capFour H T ι p).Cubic := by
  intro v
  cases v with
  | inl x =>
    -- Star at `Sum.inl x` bijects with `H.starAt x.1`!
    unfold deg
    have hbij : ((capFour H T ι p).starAt (Sum.inl x)).card = (H.starAt x.1).card := by
      refine Finset.card_bij (fun e he => match e with
        | Sum.inr () => absurd (by
            have h := ((capFour H T ι p).mem_starAt (Sum.inl x) (Sum.inr ())).mp he
            simp [capFour] at h) id
        | Sum.inl e' => e'.1) ?_ ?_ ?_
      · intro e he
        cases e with
        | inr u =>
          have h := ((capFour H T ι p).mem_starAt (Sum.inl x) (Sum.inr u)).mp he
          simp [capFour] at h
        | inl e' =>
          have h := ((capFour H T ι p).mem_starAt (Sum.inl x) (Sum.inl e')).mp he
          rw [H.mem_starAt]
          dsimp only [capFour] at h
          rcases h with ha | hb
          · by_cases haT : H.a e'.1 ∈ T
            · simp only [haT, ↓reduceDIte] at ha
              left; exact congrArg Subtype.val (Sum.inl.inj ha)
            · simp only [haT, ↓reduceDIte] at ha; cases ha
          · by_cases hbT : H.b e'.1 ∈ T
            · simp only [hbT, ↓reduceDIte] at hb
              right; exact congrArg Subtype.val (Sum.inl.inj hb)
            · simp only [hbT, ↓reduceDIte] at hb; cases hb
      · intro e₁ he₁ e₂ he₂ heq
        cases e₁ with
        | inr u =>
          have h := ((capFour H T ι p).mem_starAt (Sum.inl x) (Sum.inr u)).mp he₁
          simp [capFour] at h
        | inl e₁' =>
          cases e₂ with
          | inr u =>
            have h := ((capFour H T ι p).mem_starAt (Sum.inl x) (Sum.inr u)).mp he₂
            simp [capFour] at h
          | inl e₂' => exact congrArg Sum.inl (Subtype.ext heq)
      · intro e he
        have hemem : e ∈ H.inside T ∪ H.cut T := by
          rcases (H.mem_starAt x.1 e).mp he with ha | hb
          · by_cases hbT : H.b e ∈ T
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ha ▸ x.2, hbT⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun h => hbT (h.mp (ha ▸ x.2))⟩)
          · by_cases haT : H.a e ∈ T
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, haT, hb ▸ x.2⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun h => haT (h.mpr (hb ▸ x.2))⟩)
        refine ⟨Sum.inl ⟨e, hemem⟩, ?_, rfl⟩
        rw [(capFour H T ι p).mem_starAt]
        dsimp only [capFour]
        rcases (H.mem_starAt x.1 e).mp he with ha | hb
        · left; simp [ha, x.2]
        · right; simp [hb, x.2]
    rw [hbij]; exact hC x.1
  | inr b =>
    -- Star at `Sum.inr b` consists of `Sum.inr ()` plus the 2 cut edges with `capGroup p i = b`!
    unfold deg
    let S := (capFour H T ι p).starAt (Sum.inr b)
    have hlink : Sum.inr () ∈ S := by
      rw [(capFour H T ι p).mem_starAt]; cases b <;> simp [capFour]
    have her : (S.erase (Sum.inr ())).card =
        (Finset.univ.filter fun i : Fin 4 => capGroup p i = b).card := by
      refine (Finset.card_bij (fun i _ => Sum.inl ⟨(ι i).1, mem_union_right _ (ι i).2⟩) ?_ ?_ ?_).symm
      · intro i hi
        have hgb : capGroup p i = b := (mem_filter.mp hi).2
        refine mem_erase.mpr ⟨by simp, ?_⟩
        rw [(capFour H T ι p).mem_starAt]
        dsimp only [capFour]
        rcases H.other_not_mem_of_cut T (ι i).2 with ⟨haT, hbT, _⟩ | ⟨hbT, haT, _⟩
        · right; simp [hbT, hgb]
        · left; simp [haT, hgb]
      · intro i₁ _ i₂ _ h
        have h' : (⟨(ι i₁).1, mem_union_right _ (ι i₁).2⟩ : {e : E // e ∈ H.inside T ∪ H.cut T}) =
            ⟨(ι i₂).1, mem_union_right _ (ι i₂).2⟩ := Sum.inl.inj h
        exact ι.injective (Subtype.ext (congrArg (fun x : {e : E // e ∈ H.inside T ∪ H.cut T} => x.1) h'))
      · intro e he
        obtain ⟨hne, hstar⟩ := mem_erase.mp he
        cases e with
        | inr u => cases u; exact absurd rfl hne
        | inl e' =>
          rcases e' with ⟨e, hemem⟩
          rw [(capFour H T ι p).mem_starAt] at hstar
          dsimp only [capFour] at hstar
          have hecut : e ∈ H.cut T := by
            rcases mem_union.mp hemem with hins | hcut
            · exfalso
              have hboth := (mem_filter.mp hins).2
              simp [hboth.1, hboth.2] at hstar
            · exact hcut
          refine ⟨ι.symm ⟨e, hecut⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · rcases hstar with ha | hb
            · by_cases haT : H.a e ∈ T
              · simp only [haT, ↓reduceDIte] at ha; cases ha
              · simp only [haT, ↓reduceDIte] at ha; exact Sum.inr.inj ha
            · by_cases hbT : H.b e ∈ T
              · simp only [hbT, ↓reduceDIte] at hb; cases hb
              · simp only [hbT, ↓reduceDIte] at hb; exact Sum.inr.inj hb
          · simp
    have hcard2 : (Finset.univ.filter fun i : Fin 4 => capGroup p i = b).card = 2 := by
      cases b
      · exact card_capGroup_false p
      · exact card_capGroup_true p
    have hpos : 0 < S.card := card_pos.mpr ⟨Sum.inr (), hlink⟩
    have := card_erase_of_mem hlink
    change S.card = 3
    omega

lemma capFour_threeEdgeConnected (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {T : Finset V}
    (hT3 : 3 ≤ T.card) (hTc3 : 3 ≤ Tᶜ.card) (hcut4 : (H.cut T).card = 4)
    (ι : Fin 4 ≃ {e : E // e ∈ H.cut T}) (p : Fin 3) :
    (capFour H T ι p).KEdgeConnected 3 := by
  let H₁ := capFour H T ι p
  have hC₁ := capFour_cubic H hC T ι p
  intro U hU
  -- Helper: handle case where `Sum.inr false ∉ U ∧ Sum.inr true ∉ U`.
  have hsame_out : ∀ W : Finset (Cap4V T), Proper W →
      Sum.inr false ∉ W → Sum.inr true ∉ W → 3 ≤ (H₁.cut W).card := by
    intro W hW hf ht
    let X : Finset V := T.filter fun v => ∃ hv : v ∈ T, Sum.inl ⟨v, hv⟩ ∈ W
    have hXsub : X ⊆ T := filter_subset _ T
    have hXne : X.Nonempty := by
      obtain ⟨w, hw⟩ := hW.1
      cases w with
      | inl x => exact ⟨x.1, mem_filter.mpr ⟨x.2, x.2, hw⟩⟩
      | inr b => cases b <;> [exact absurd hw hf; exact absurd hw ht]
    have hXprop : Proper X := ⟨hXne, fun hall => by
      have hle : Fintype.card V ≤ T.card := by
        calc Fintype.card V = (Finset.univ : Finset V).card := rfl
          _ = X.card := by rw [hall]
          _ ≤ T.card := card_le_card hXsub
      have := card_add_card_compl T; omega⟩
    have hle : (H.cut X).card ≤ (H₁.cut W).card := by
      -- Map `e ∈ H.cut X` injectively into `H₁.cut W`!
      have hmem_in : ∀ e ∈ H.cut X, e ∈ H.inside T ∪ H.cut T := by
        intro e he
        have hc := (mem_filter.mp he).2
        have ha_or_hb : H.a e ∈ X ∨ H.b e ∈ X := by tauto
        rcases ha_or_hb with haX | hbX
        · have haT := hXsub haX
          by_cases hbT : H.b e ∈ T
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, haT, hbT⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun h => hbT (h.mp haT)⟩)
        · have hbT := hXsub hbX
          by_cases haT : H.a e ∈ T
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, haT, hbT⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun h => haT (h.mpr hbT)⟩)
      have hcard_eq : (H.cut X).card ≤ (H₁.cut W).card := by
        refine Finset.card_le_card_of_injOn
          (fun e => if h : e ∈ H.inside T ∪ H.cut T then Sum.inl ⟨e, h⟩ else Sum.inr ()) ?_ ?_
        · intro e he
          have hemem := hmem_in e he
          simp only [hemem, ↓reduceDIte]
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hc := (mem_filter.mp he).2
          have hW_mem : ∀ v : V, ∀ hv : v ∈ T, Sum.inl ⟨v, hv⟩ ∈ W ↔ v ∈ X := by
            intro v hv; simp [X, hv]
          dsimp only [H₁, capFour]
          by_cases haT : H.a e ∈ T <;> by_cases hbT : H.b e ∈ T
          · simp only [haT, hbT, ↓reduceDIte]; rw [hW_mem _ haT, hW_mem _ hbT]; exact hc
          · simp only [haT, hbT, ↓reduceDIte]
            have hbX : H.b e ∉ X := fun h => hbT (hXsub h)
            have haX : H.a e ∈ X := by tauto
            rw [hW_mem _ haT]
            intro hiff
            have hrb : Sum.inr (capGroup p (ι.symm ⟨e, _⟩)) ∈ W := hiff.mp haX
            cases hgb : capGroup p (ι.symm ⟨e, _⟩) <;> rw [hgb] at hrb <;> [exact hf hrb; exact ht hrb]
          · simp only [haT, hbT, ↓reduceDIte]
            have haX : H.a e ∉ X := fun h => haT (hXsub h)
            have hbX : H.b e ∈ X := by tauto
            rw [hW_mem _ hbT]
            intro hiff
            have hra : Sum.inr (capGroup p (ι.symm ⟨e, _⟩)) ∈ W := hiff.mpr hbX
            cases hga : capGroup p (ι.symm ⟨e, _⟩) <;> rw [hga] at hra <;> [exact hf hra; exact ht hra]
          · exfalso; exact hc (iff_of_false (fun h => haT (hXsub h)) (fun h => hbT (hXsub h)))
        · intro e₁ he₁ e₂ he₂ heq
          have hm1 := hmem_in e₁ he₁; have hm2 := hmem_in e₂ he₂
          simp only [hm1, hm2, ↓reduceDIte] at heq
          exact congrArg Subtype.val (Sum.inl.inj heq)
      exact hcard_eq
    exact le_trans (h3 X hXprop) hle
  -- Now split on membership of `Sum.inr false` and `Sum.inr true` in `U`.
  by_cases hf : Sum.inr false ∈ U <;> by_cases ht : Sum.inr true ∈ U
  · -- Both in `U`: apply `hsame_out` to `Uᶜ`!
    rw [← H₁.cut_compl U]
    have hUc_prop : Proper Uᶜ := ⟨by
      by_contra h; exact hU.2 (by simpa using congrArg Compl.compl (not_nonempty_iff_eq_empty.mp h)),
      fun hall => hU.1.ne_empty (by simpa using congrArg Compl.compl hall)⟩
    exact hsame_out Uᶜ hUc_prop (by simp [hf]) (by simp [ht])
  · -- `false ∈ U`, `true ∉ U`:
    let Y : Finset V := T.filter fun v => ∃ hv : v ∈ T, Sum.inl ⟨v, hv⟩ ∈ U
    by_cases hY0 : Y = ∅
    · -- Then `U = {Sum.inr false}`!
      have hUeq : U = {Sum.inr false} := by
        ext w; simp only [mem_singleton]
        cases w with
        | inl x =>
          constructor
          · intro hw; exfalso
            have : x.1 ∈ Y := mem_filter.mpr ⟨x.2, x.2, hw⟩
            rw [hY0] at this; exact notMem_empty _ this
          · intro h; cases h
        | inr b => cases b <;> simp [hf, ht]
      rw [hUeq]; exact le_of_eq (hC₁ (Sum.inr false)).symm
    · by_cases hYT : Y = T
      · -- Then `Uᶜ = {Sum.inr true}`!
        have hUceq : Uᶜ = {Sum.inr true} := by
          ext w; simp only [mem_compl, mem_singleton]
          cases w with
          | inl x =>
            have hxY : x.1 ∈ Y := by rw [hYT]; exact x.2
            rcases (mem_filter.mp hxY).2 with ⟨_, hmem⟩
            simp [hmem]
          | inr b => cases b <;> simp [hf, ht]
        rw [← H₁.cut_compl U, hUceq]; exact le_of_eq (hC₁ (Sum.inr true)).symm
      · -- `Y` is nonempty and strictly contained in `T`: `H₁.cut U` contains `Sum.inr ()` + `H.cut Y ∩ H.inside T`!
        have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY0
        have hYss : Y ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ T, hYT⟩
        have hbridge := H.shore_bridgeless_of_four_cut hC h3 hno3 hT3 hTc3 hcut4 hYne hYss
        have hlink : Sum.inr () ∈ H₁.cut U := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          simp [H₁, capFour, hf, ht]
        have hsub : (H.cut Y ∩ H.inside T).card ≤ ((H₁.cut U).erase (Sum.inr ())).card := by
          refine Finset.card_le_card_of_injOn
            (fun e => if h : e ∈ H.inside T ∪ H.cut T then Sum.inl ⟨e, h⟩ else Sum.inr ()) ?_ ?_
          · intro e he
            obtain ⟨heY, heT⟩ := mem_inter.mp he
            have hm : e ∈ H.inside T ∪ H.cut T := mem_union_left _ heT
            simp only [hm, ↓reduceDIte]
            refine mem_erase.mpr ⟨by simp, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
            obtain ⟨haT, hbT⟩ := (mem_filter.mp heT).2
            dsimp only [H₁, capFour]
            simp only [haT, hbT, ↓reduceDIte]
            have h1 : Sum.inl ⟨H.a e, haT⟩ ∈ U ↔ H.a e ∈ Y := by simp [Y, haT]
            have h2 : Sum.inl ⟨H.b e, hbT⟩ ∈ U ↔ H.b e ∈ Y := by simp [Y, hbT]
            rw [h1, h2]; exact (mem_filter.mp heY).2
          · intro e₁ he₁ e₂ he₂ heq
            have hm1 : e₁ ∈ H.inside T ∪ H.cut T := mem_union_left _ (mem_inter.mp he₁).2
            have hm2 : e₂ ∈ H.inside T ∪ H.cut T := mem_union_left _ (mem_inter.mp he₂).2
            simp only [hm1, hm2, ↓reduceDIte] at heq
            exact congrArg Subtype.val (Sum.inl.inj heq)
        have hpos : 0 < (H₁.cut U).card := card_pos.mpr ⟨Sum.inr (), hlink⟩
        have her := card_erase_of_mem hlink
        change 3 ≤ (H₁.cut U).card
        omega
  · -- `false ∉ U`, `true ∈ U`: symmetric via complement `Uᶜ`!
    rw [← H₁.cut_compl U]
    let Y : Finset V := T.filter fun v => ∃ hv : v ∈ T, Sum.inl ⟨v, hv⟩ ∈ Uᶜ
    have hf' : Sum.inr false ∈ Uᶜ := by simp [hf]
    have ht' : Sum.inr true ∉ Uᶜ := by simp [ht]
    by_cases hY0 : Y = ∅
    · have hUceq : Uᶜ = {Sum.inr false} := by
        ext w; simp only [mem_singleton]
        cases w with
        | inl x =>
          constructor
          · intro hw; exfalso
            have : x.1 ∈ Y := mem_filter.mpr ⟨x.2, x.2, hw⟩
            rw [hY0] at this; exact notMem_empty _ this
          · intro h; cases h
        | inr b => cases b <;> simp [hf', ht']
      rw [hUceq]; exact le_of_eq (hC₁ (Sum.inr false)).symm
    · by_cases hYT : Y = T
      · have hUeq : U = {Sum.inr true} := by
          ext w; simp only [mem_singleton]
          cases w with
          | inl x =>
            have hxY : x.1 ∈ Y := by rw [hYT]; exact x.2
            rcases (mem_filter.mp hxY).2 with ⟨_, hmem⟩
            simp only [mem_compl] at hmem
            simp [hmem]
          | inr b => cases b <;> simp [hf, ht]
        rw [H₁.cut_compl U, hUeq]; exact le_of_eq (hC₁ (Sum.inr true)).symm
      · have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY0
        have hYss : Y ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ T, hYT⟩
        have hbridge := H.shore_bridgeless_of_four_cut hC h3 hno3 hT3 hTc3 hcut4 hYne hYss
        have hlink : Sum.inr () ∈ H₁.cut Uᶜ := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          simp [H₁, capFour, hf', ht']
        have hsub : (H.cut Y ∩ H.inside T).card ≤ ((H₁.cut Uᶜ).erase (Sum.inr ())).card := by
          refine Finset.card_le_card_of_injOn
            (fun e => if h : e ∈ H.inside T ∪ H.cut T then Sum.inl ⟨e, h⟩ else Sum.inr ()) ?_ ?_
          · intro e he
            obtain ⟨heY, heT⟩ := mem_inter.mp he
            have hm : e ∈ H.inside T ∪ H.cut T := mem_union_left _ heT
            simp only [hm, ↓reduceDIte]
            refine mem_erase.mpr ⟨by simp, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
            obtain ⟨haT, hbT⟩ := (mem_filter.mp heT).2
            dsimp only [H₁, capFour]
            simp only [haT, hbT, ↓reduceDIte]
            have h1 : Sum.inl ⟨H.a e, haT⟩ ∈ Uᶜ ↔ H.a e ∈ Y := by simp [Y, haT]
            have h2 : Sum.inl ⟨H.b e, hbT⟩ ∈ Uᶜ ↔ H.b e ∈ Y := by simp [Y, hbT]
            rw [h1, h2]; exact (mem_filter.mp heY).2
          · intro e₁ he₁ e₂ he₂ heq
            have hm1 : e₁ ∈ H.inside T ∪ H.cut T := mem_union_left _ (mem_inter.mp he₁).2
            have hm2 : e₂ ∈ H.inside T ∪ H.cut T := mem_union_left _ (mem_inter.mp he₂).2
            simp only [hm1, hm2, ↓reduceDIte] at heq
            exact congrArg Subtype.val (Sum.inl.inj heq)
        have hpos : 0 < (H₁.cut Uᶜ).card := card_pos.mpr ⟨Sum.inr (), hlink⟩
        have her := card_erase_of_mem hlink
        omega
  · -- Neither in `U`:
    exact hsame_out U hU hf ht

/-! ### Trace-Fiber Decomposition of `cycleSpace` on `H` and `capFour` -/

/-- Even subsets of `Fin 4` (there are 8 of them). -/
def evenFin4 : Finset (Finset (Fin 4)) :=
  Finset.univ.filter fun W => Even W.card

lemma card_evenFin4 : evenFin4.card = 8 := by decide

/-- Convert a subset `W ⊆ Fin 4` into cut edges of `H.cut T` via `ι`. -/
def traceEdges (H : Multigraph V E) (T : Finset V) (ι : Fin 4 ≃ {e : E // e ∈ H.cut T})
    (W : Finset (Fin 4)) : Finset E :=
  W.image fun i => (ι i).1

/-- The endpoints inside `T` of a trace `W ⊆ Fin 4`. -/
def traceEnds (H : Multigraph V E) (T : Finset V) (ι : Fin 4 ≃ {e : E // e ∈ H.cut T})
    (W : Finset (Fin 4)) : Finset V :=
  W.image fun i => H.endIn T (ι i).1

/-- Valid shore-`T` completions `B ⊆ H.inside T` matching trace `W ⊆ Fin 4`. -/
def shoreFiber (H : Multigraph V E) (T : Finset V) (ι : Fin 4 ≃ {e : E // e ∈ H.cut T})
    (W : Finset (Fin 4)) : Finset (Finset E) :=
  Finset.univ.filter fun B => B ⊆ H.inside T ∧ H.TJoin (traceEnds H T ι W) B

lemma shoreFiber_empty (H : Multigraph V E) (T : Finset V) (ι : Fin 4 ≃ {e : E // e ∈ H.cut T}) :
    shoreFiber H T ι ∅ = H.cycleSpaceIn (H.inside T) := by
  ext B
  simp only [shoreFiber, cycleSpaceIn, cycleSpace, traceEnds, image_empty, H.TJoin_empty_iff,
    mem_filter, mem_univ, true_and]
  tauto

/-- Every even trace `W` has the exact same shore fiber cardinality `|cycleSpaceIn (inside T)|`! -/
lemma card_shoreFiber_eq (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {T : Finset V}
    (hT3 : 3 ≤ T.card) (hTc3 : 3 ≤ Tᶜ.card) (hcut4 : (H.cut T).card = 4)
    (ι : Fin 4 ≃ {e : E // e ∈ H.cut T}) {W : Finset (Fin 4)} (hW : Even W.card) :
    (shoreFiber H T ι W).card = (H.cycleSpaceIn (H.inside T)).card := by
  have hinj := H.endIn_injOn_of_four_cut hC h3 hno3 hT3 hTc3 hcut4
  have hcard_ends : (traceEnds H T ι W).card = W.card := by
    apply card_image_of_injOn
    intro i _ j _ heq
    exact ι.injective (Subtype.ext (hinj (ι i).2 (ι j).2 heq))
  have hconn := H.shore_connected_of_four_cut h3 hcut4
  have hsubT : traceEnds H T ι W ⊆ T := by
    intro v hv
    rcases mem_image.mp hv with ⟨i, _, rfl⟩
    exact H.endIn_mem T (ι i).2
  obtain ⟨B₀, hB₀sub, hB₀T⟩ := H.exists_TJoin_subset_of_even (traceEnds H T ι W)
    (hcard_ends ▸ hW) (fun u hu v hv => hconn u (hsubT hu) v (hsubT hv))
  rw [← shoreFiber_empty H T ι]
  refine (Finset.card_bij (fun B _ => symmDiff B₀ B) ?_ ?_ ?_).symm
  · intro B hB
    obtain ⟨hBsub, hBev⟩ := (mem_filter.mp hB).2
    rw [traceEnds, image_empty, H.TJoin_empty_iff] at hBev
    refine mem_filter.mpr ⟨mem_univ _, ?_, H.symmDiff_TJoin_even hB₀T hBev⟩
    intro e he
    rcases mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hB₀sub h1
    · exact hBsub h2
  · intro B₁ _ B₂ _ h
    have h' := congrArg (symmDiff B₀) h
    simpa [symmDiff_assoc] using h'
  · intro B hB
    obtain ⟨hBsub, hBT⟩ := (mem_filter.mp hB).2
    refine ⟨symmDiff B₀ B, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by simp⟩
    · intro e he
      rcases mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hB₀sub h1
      · exact hBsub h2
    · have h := H.symmDiff_TJoin hB₀T hBT
      rw [symmDiff_self, bot_eq_empty] at h
      simpa [traceEnds] using h

/-- Parity of `starAt v ∩ traceEdges W`: `1` iff `v ∈ traceEnds W`, else `0` (when cut endpoints are distinct). -/
lemma card_starAt_inter_traceEdges (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {T : Finset V}
    (hT3 : 3 ≤ T.card) (hTc3 : 3 ≤ Tᶜ.card) (hcut4 : (H.cut T).card = 4)
    (ι : Fin 4 ≃ {e : E // e ∈ H.cut T}) (W : Finset (Fin 4)) {v : V} (hv : v ∈ T) :
    (H.starAt v ∩ traceEdges H T ι W).card = if v ∈ traceEnds H T ι W then 1 else 0 := by
  have hinj := H.endIn_injOn_of_four_cut hC h3 hno3 hT3 hTc3 hcut4
  by_cases hvW : v ∈ traceEnds H T ι W
  · simp only [hvW, ↓reduceIte]
    rcases mem_image.mp hvW with ⟨i, hiW, rfl⟩
    have heq : H.starAt (H.endIn T (ι i).1) ∩ traceEdges H T ι W = {(ι i).1} := by
      ext e
      simp only [mem_inter, traceEdges, mem_image, mem_singleton]
      constructor
      · rintro ⟨hstar, j, hjW, rfl⟩
        have hEnd : H.endIn T (ι j).1 = H.endIn T (ι i).1 := by
          rcases H.other_not_mem_of_cut T (ι j).2 with ⟨haT, hbT, hEq⟩ | ⟨hbT, haT, hEq⟩
          · rw [hEq]
            rcases (H.mem_starAt _ _).mp hstar with ha | hb
            · exact ha
            · exact absurd (hb ▸ H.endIn_mem T (ι i).2) hbT
          · rw [hEq]
            rcases (H.mem_starAt _ _).mp hstar with ha | hb
            · exact absurd (ha ▸ H.endIn_mem T (ι i).2) haT
            · exact hb
        exact hinj (ι j).2 (ι i).2 hEnd
      · rintro rfl
        exact ⟨H.endIn_inc T (ι i).2, i, hiW, rfl⟩
    rw [heq, card_singleton]
  · simp only [hvW, ↓reduceIte]
    rw [card_eq_zero]
    ext e
    simp only [mem_inter, traceEdges, mem_image, notMem_empty, iff_false, not_and]
    rintro hstar ⟨j, hjW, rfl⟩
    apply hvW
    refine mem_image.mpr ⟨j, hjW, ?_⟩
    rcases H.other_not_mem_of_cut T (ι j).2 with ⟨haT, hbT, hEq⟩ | ⟨hbT, haT, hEq⟩
    · rw [hEq]
      rcases (H.mem_starAt _ _).mp hstar with ha | hb
      · exact ha
      · exact absurd (hb ▸ hv) hbT
    · rw [hEq]
      rcases (H.mem_starAt _ _).mp hstar with ha | hb
      · exact absurd (ha ▸ hv) haT
      · exact hb

/-- Lift `(W, B)` into an even subgraph of `capFour H T ι p`. -/
def liftCap4 (H : Multigraph V E) (T : Finset V) (ι : Fin 4 ≃ {e : E // e ∈ H.cut T})
    (p : Fin 3) (W : Finset (Fin 4)) (B : Finset E) : Finset (Cap4E H T) :=
  Finset.univ.filter fun e => match e with
    | Sum.inl e' => e'.1 ∈ B ∪ traceEdges H T ι W
    | Sum.inr () => (W.filter fun i => capGroup p i = false).card % 2 = 1

lemma liftCap4_mem_cycleSpace (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {T : Finset V}
    (hT3 : 3 ≤ T.card) (hTc3 : 3 ≤ Tᶜ.card) (hcut4 : (H.cut T).card = 4)
    (ι : Fin 4 ≃ {e : E // e ∈ H.cut T}) (p : Fin 3)
    {W : Finset (Fin 4)} (hW : Even W.card)
    {B : Finset E} (hB : B ∈ shoreFiber H T ι W) :
    liftCap4 H T ι p W B ∈ (capFour H T ι p).cycleSpace := by
  obtain ⟨hBsub, hBT⟩ := (mem_filter.mp hB).2
  refine mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩
  cases v with
  | inl x =>
    -- Star at `Sum.inl x` intersected with `liftCap4` bijects with `H.starAt x.1 ∩ (B ∪ traceEdges W)`!
    have hcard : ((capFour H T ι p).starAt (Sum.inl x) ∩ liftCap4 H T ι p W B).card =
        (H.starAt x.1 ∩ (B ∪ traceEdges H T ι W)).card := by
      refine Finset.card_bij (fun e he => match e with
        | Sum.inr () => absurd (by
            have h := ((capFour H T ι p).mem_starAt (Sum.inl x) (Sum.inr ())).mp (mem_inter.mp he).1
            simp [capFour] at h) id
        | Sum.inl e' => e'.1) ?_ ?_ ?_
      · intro e he
        obtain ⟨hstar, hlift⟩ := mem_inter.mp he
        cases e with
        | inr u =>
          have h := ((capFour H T ι p).mem_starAt (Sum.inl x) (Sum.inr u)).mp hstar
          simp [capFour] at h
        | inl e' =>
          refine mem_inter.mpr ⟨?_, (mem_filter.mp hlift).2⟩
          rw [(capFour H T ι p).mem_starAt] at hstar
          rw [H.mem_starAt]
          dsimp only [capFour] at hstar
          rcases hstar with ha | hb
          · by_cases haT : H.a e'.1 ∈ T
            · simp only [haT, ↓reduceDIte] at ha; exact Or.inl (congrArg Subtype.val (Sum.inl.inj ha))
            · simp only [haT, ↓reduceDIte] at ha; cases ha
          · by_cases hbT : H.b e'.1 ∈ T
            · simp only [hbT, ↓reduceDIte] at hb; exact Or.inr (congrArg Subtype.val (Sum.inl.inj hb))
            · simp only [hbT, ↓reduceDIte] at hb; cases hb
      · intro e₁ he₁ e₂ he₂ heq
        cases e₁ with
        | inr u =>
          have h := ((capFour H T ι p).mem_starAt (Sum.inl x) (Sum.inr u)).mp (mem_inter.mp he₁).1
          simp [capFour] at h
        | inl e₁' =>
          cases e₂ with
          | inr u =>
            have h := ((capFour H T ι p).mem_starAt (Sum.inl x) (Sum.inr u)).mp (mem_inter.mp he₂).1
            simp [capFour] at h
          | inl e₂' => exact congrArg Sum.inl (Subtype.ext heq)
      · intro e he
        obtain ⟨hstar, hBW⟩ := mem_inter.mp he
        have hemem : e ∈ H.inside T ∪ H.cut T := by
          rcases mem_union.mp hBW with heB | heW
          · exact mem_union_left _ (hBsub heB)
          · rcases mem_image.mp heW with ⟨i, _, rfl⟩
            exact mem_union_right _ (ι i).2
        refine ⟨Sum.inl ⟨e, hemem⟩, mem_inter.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, hBW⟩⟩, rfl⟩
        rw [(capFour H T ι p).mem_starAt]
        dsimp only [capFour]
        rcases (H.mem_starAt x.1 e).mp hstar with ha | hb
        · left; simp [ha, x.2]
        · right; simp [hb, x.2]
    rw [hcard]
    have hdisj : Disjoint (H.starAt x.1 ∩ B) (H.starAt x.1 ∩ traceEdges H T ι W) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have h1' := (mem_filter.mp (hBsub (mem_inter.mp h1).2)).2
      rcases mem_image.mp (mem_inter.mp h2).2 with ⟨i, _, rfl⟩
      exact (mem_filter.mp (ι i).2).2 (iff_of_true h1'.1 h1'.2)
    rw [inter_union_distrib_left, card_union_of_disjoint hdisj,
        card_starAt_inter_traceEdges H hC h3 hno3 hT3 hTc3 hcut4 ι W x.2]
    have hT' := hBT x.1
    rw [Nat.even_iff]
    split_ifs at hT' ⊢ <;> omega
  | inr b =>
    -- Star at `Sum.inr b` intersected with `liftCap4`:
    -- count cut edges in `W` with `capGroup p i = b`, plus 1 if link is active!
    let S := (capFour H T ι p).starAt (Sum.inr b) ∩ liftCap4 H T ι p W B
    have hcut_part : (S.erase (Sum.inr ())).card = (W.filter fun i => capGroup p i = b).card := by
      refine (Finset.card_bij (fun i _ => Sum.inl ⟨(ι i).1, mem_union_right _ (ι i).2⟩) ?_ ?_ ?_).symm
      · intro i hi
        obtain ⟨hiW, hgb⟩ := mem_filter.mp hi
        refine mem_erase.mpr ⟨by simp, mem_inter.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, mem_union_right _ (mem_image.mpr ⟨i, hiW, rfl⟩)⟩⟩⟩
        rw [(capFour H T ι p).mem_starAt]
        dsimp only [capFour]
        rcases H.other_not_mem_of_cut T (ι i).2 with ⟨_, hbT, _⟩ | ⟨_, haT, _⟩
        · right; simp [hbT, hgb]
        · left; simp [haT, hgb]
      · intro i₁ _ i₂ _ h
        have h' : (⟨(ι i₁).1, mem_union_right _ (ι i₁).2⟩ : {e : E // e ∈ H.inside T ∪ H.cut T}) =
            ⟨(ι i₂).1, mem_union_right _ (ι i₂).2⟩ := Sum.inl.inj h
        exact ι.injective (Subtype.ext (congrArg (fun x : {e : E // e ∈ H.inside T ∪ H.cut T} => x.1) h'))
      · intro e he
        obtain ⟨hne, hmem⟩ := mem_erase.mp he
        obtain ⟨hstar, hlift⟩ := mem_inter.mp hmem
        cases e with
        | inr u => cases u; exact absurd rfl hne
        | inl e' =>
          rcases e' with ⟨e, hemem⟩
          rw [(capFour H T ι p).mem_starAt] at hstar
          dsimp only [capFour] at hstar
          have hecut : e ∈ H.cut T := by
            rcases mem_union.mp hemem with hins | hcut
            · exfalso; have hb' := (mem_filter.mp hins).2; simp [hb'.1, hb'.2] at hstar
            · exact hcut
          have heW : e ∈ traceEdges H T ι W := by
            rcases mem_union.mp (mem_filter.mp hlift).2 with heB | heW
            · exfalso
              have hins := (mem_filter.mp (hBsub heB)).2
              exact (mem_filter.mp hecut).2 (iff_of_true hins.1 hins.2)
            · exact heW
          rcases mem_image.mp heW with ⟨j, hjW, hje⟩
          have hj_eq : ι.symm ⟨e, hecut⟩ = j := by
            apply ι.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hje.symm
          refine ⟨j, mem_filter.mpr ⟨hjW, ?_⟩, by simp [hje]⟩
          rcases hstar with ha | hb
          · by_cases haT : H.a e ∈ T
            · simp only [haT, ↓reduceDIte] at ha; cases ha
            · simp only [haT, ↓reduceDIte] at ha; rw [← hj_eq]; exact Sum.inr.inj ha
          · by_cases hbT : H.b e ∈ T
            · simp only [hbT, ↓reduceDIte] at hb; cases hb
            · simp only [hbT, ↓reduceDIte] at hb; rw [← hj_eq]; exact Sum.inr.inj hb
    have hlink_mem : Sum.inr () ∈ S ↔ (W.filter fun i => capGroup p i = false).card % 2 = 1 := by
      simp only [S, mem_inter, liftCap4, mem_filter, mem_univ, true_and]
      have hst : Sum.inr () ∈ (capFour H T ι p).starAt (Sum.inr b) := by
        rw [(capFour H T ι p).mem_starAt]; cases b <;> simp [capFour]
      simp [hst]
    have hsumW : (W.filter fun i => capGroup p i = false).card +
        (W.filter fun i => capGroup p i = true).card = W.card := by
      have hd : Disjoint (W.filter fun i => capGroup p i = false) (W.filter fun i => capGroup p i = true) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; simp_all
      have hu : (W.filter fun i => capGroup p i = false) ∪ (W.filter fun i => capGroup p i = true) = W := by
        ext i; simp only [mem_union, mem_filter]; cases capGroup p i <;> simp
      rw [← card_union_of_disjoint hd, hu]
    have hScard : S.card = (W.filter fun i => capGroup p i = b).card +
        (if (W.filter fun i => capGroup p i = false).card % 2 = 1 then 1 else 0) := by
      by_cases hl : (W.filter fun i => capGroup p i = false).card % 2 = 1
      · have hmem : Sum.inr () ∈ S := hlink_mem.mpr hl
        have hpos : 0 < S.card := card_pos.mpr ⟨Sum.inr (), hmem⟩
        have := card_erase_of_mem hmem
        simp only [hl, ↓reduceIte]; omega
      · have hnmem : Sum.inr () ∉ S := mt hlink_mem.mp hl
        rw [erase_eq_of_notMem hnmem] at hcut_part
        simp only [hl, ↓reduceIte, add_zero]; exact hcut_part
    rw [Nat.even_iff, hScard]
    rcases hW with ⟨k, hk⟩
    cases b <;> split_ifs <;> omega

/-- Bijection between `evenFin4 × shoreFiber` and `(capFour H T ι p).cycleSpace`! -/
lemma sum_capFour_cycleSpace (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {T : Finset V}
    (hT3 : 3 ≤ T.card) (hTc3 : 3 ≤ Tᶜ.card) (hcut4 : (H.cut T).card = 4)
    (ι : Fin 4 ≃ {e : E // e ∈ H.cut T}) (p : Fin 3)
    (f : Finset (Cap4E H T) → ℝ) :
    ∑ A ∈ (capFour H T ι p).cycleSpace, f A =
      ∑ W ∈ evenFin4, ∑ B ∈ shoreFiber H T ι W, f (liftCap4 H T ι p W B) := by
  have hsig : ∑ x ∈ evenFin4.sigma (fun W => shoreFiber H T ι W), f (liftCap4 H T ι p x.1 x.2) =
      ∑ W ∈ evenFin4, ∑ B ∈ shoreFiber H T ι W, f (liftCap4 H T ι p W B) :=
    Finset.sum_sigma evenFin4 (fun W => shoreFiber H T ι W) (fun x => f (liftCap4 H T ι p x.1 x.2))
  rw [← hsig]
  refine (Finset.sum_bij (fun x _ => liftCap4 H T ι p x.1 x.2) ?_ ?_ ?_ ?_).symm
  · intro ⟨W, B⟩ hx
    obtain ⟨hW, hB⟩ := mem_sigma.mp hx
    exact liftCap4_mem_cycleSpace H hC h3 hno3 hT3 hTc3 hcut4 ι p (mem_filter.mp hW).2 hB
  · intro ⟨W₁, B₁⟩ hx₁ ⟨W₂, B₂⟩ hx₂ heq
    obtain ⟨_, hB₁⟩ := mem_sigma.mp hx₁
    obtain ⟨_, hB₂⟩ := mem_sigma.mp hx₂
    have hB₁sub := (mem_filter.mp hB₁).2.1
    have hB₂sub := (mem_filter.mp hB₂).2.1
    have hW_eq : W₁ = W₂ := by
      ext i
      have hmem := congrArg (fun S => Sum.inl ⟨(ι i).1, mem_union_right _ (ι i).2⟩ ∈ S) heq
      simp only [liftCap4, mem_filter, mem_univ, true_and, mem_union, traceEdges, mem_image] at hmem
      have hnotB : ∀ B, B ⊆ H.inside T → (ι i).1 ∉ B := fun B hB he =>
        (mem_filter.mp (ι i).2).2 (iff_of_true (mem_filter.mp (hB he)).2.1 (mem_filter.mp (hB he)).2.2)
      simp only [hnotB B₁ hB₁sub, hnotB B₂ hB₂sub, false_or] at hmem
      constructor
      · intro hi; rcases hmem.mp ⟨i, hi, rfl⟩ with ⟨j, hj, hje⟩
        have : j = i := ι.injective (Subtype.ext hje); exact this ▸ hj
      · intro hi; rcases hmem.mpr ⟨i, hi, rfl⟩ with ⟨j, hj, hje⟩
        have : j = i := ι.injective (Subtype.ext hje); exact this ▸ hj
    have hB_eq : B₁ = B₂ := by
      ext e
      by_cases hins : e ∈ H.inside T
      · have hmem := congrArg (fun S => Sum.inl ⟨e, mem_union_left _ hins⟩ ∈ S) heq
        simp only [liftCap4, mem_filter, mem_univ, true_and, mem_union, traceEdges, mem_image] at hmem
        have hnotW : ∀ W : Finset (Fin 4), ¬ ∃ i ∈ W, (ι i).1 = e := by
          rintro W ⟨i, _, rfl⟩
          exact (mem_filter.mp (ι i).2).2 (iff_of_true (mem_filter.mp hins).2.1 (mem_filter.mp hins).2.2)
        simp only [hnotW W₁, hnotW W₂, or_false] at hmem
        exact iff_of_eq hmem
      · exact iff_of_false (fun h => hins (hB₁sub h)) (fun h => hins (hB₂sub h))
    cases hW_eq; cases hB_eq; rfl
  · intro A hA
    have hAev := (mem_filter.mp hA).2
    let W : Finset (Fin 4) := Finset.univ.filter fun i =>
      Sum.inl ⟨(ι i).1, mem_union_right _ (ι i).2⟩ ∈ A
    let B : Finset E := (H.inside T).filter fun e =>
      ∃ h : e ∈ H.inside T ∪ H.cut T, Sum.inl ⟨e, h⟩ ∈ A
    have hBsub : B ⊆ H.inside T := filter_subset _ _
    -- Prove `Even W.card` by applying `even_cut_of_evenSubgraph` to `{Sum.inr false, Sum.inr true}`!
    have hWev : Even W.card := by
      let capSet : Finset (Cap4V T) := {Sum.inr false, Sum.inr true}
      have hcut_eq : ((capFour H T ι p).cut capSet ∩ A).card = W.card := by
        refine (Finset.card_bij (fun i _ => Sum.inl ⟨(ι i).1, mem_union_right _ (ι i).2⟩) ?_ ?_ ?_).symm
        · intro i hi
          have hiA : Sum.inl ⟨(ι i).1, mem_union_right _ (ι i).2⟩ ∈ A := (mem_filter.mp hi).2
          refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hiA⟩
          dsimp only [capFour, capSet]
          rcases H.other_not_mem_of_cut T (ι i).2 with ⟨haT, hbT, _⟩ | ⟨hbT, haT, _⟩
          · simp only [haT, hbT, ↓reduceDIte, mem_insert, mem_singleton, reduceCtorEq, or_self,
              Sum.inr.injEq, false_iff, not_or]
            cases capGroup p i <;> simp
          · simp only [haT, hbT, ↓reduceDIte, mem_insert, mem_singleton, reduceCtorEq, or_self,
              Sum.inr.injEq, iff_false, not_not]
            cases capGroup p i <;> simp
        · intro i₁ _ i₂ _ h
          have h' : (⟨(ι i₁).1, mem_union_right _ (ι i₁).2⟩ : {e : E // e ∈ H.inside T ∪ H.cut T}) =
              ⟨(ι i₂).1, mem_union_right _ (ι i₂).2⟩ := Sum.inl.inj h
          exact ι.injective (Subtype.ext (congrArg (fun x : {e : E // e ∈ H.inside T ∪ H.cut T} => x.1) h'))
        · intro e he
          obtain ⟨hcut, heA⟩ := mem_inter.mp he
          cases e with
          | inr u =>
            exfalso; have := (mem_filter.mp hcut).2; simp [capFour, capSet] at this
          | inl e' =>
            rcases e' with ⟨e, hemem⟩
            have hecut : e ∈ H.cut T := by
              rcases mem_union.mp hemem with hins | hcut'
              · exfalso
                have hb' := (mem_filter.mp hins).2
                have := (mem_filter.mp hcut).2
                simp [capFour, capSet, hb'.1, hb'.2] at this
              · exact hcut'
            refine ⟨ι.symm ⟨e, hecut⟩, mem_filter.mpr ⟨mem_univ _, by simpa using heA⟩, by simp⟩
      rw [← hcut_eq]
      exact (capFour H T ι p).even_cut_of_evenSubgraph hAev capSet
    -- Prove `H.TJoin (traceEnds H T ι W) B`:
    have hBT : H.TJoin (traceEnds H T ι W) B := by
      intro v
      by_cases hvT : v ∈ T
      · -- Compare with `(capFour.starAt (Sum.inl ⟨v, hvT⟩) ∩ A).card`!
        have hcardA : ((capFour H T ι p).starAt (Sum.inl ⟨v, hvT⟩) ∩ A).card =
            (H.starAt v ∩ B).card + (H.starAt v ∩ traceEdges H T ι W).card := by
          have hdisj : Disjoint (H.starAt v ∩ B) (H.starAt v ∩ traceEdges H T ι W) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            have hins := (mem_filter.mp (hBsub (mem_inter.mp h1).2)).2
            rcases mem_image.mp (mem_inter.mp h2).2 with ⟨i, _, rfl⟩
            exact (mem_filter.mp (ι i).2).2 (iff_of_true hins.1 hins.2)
          rw [← card_union_of_disjoint hdisj, ← inter_union_distrib_left]
          refine Finset.card_bij (fun e he => match e with
            | Sum.inr () => absurd (by
                have h := ((capFour H T ι p).mem_starAt (Sum.inl ⟨v, hvT⟩) (Sum.inr ())).mp (mem_inter.mp he).1
                simp [capFour] at h) id
            | Sum.inl e' => e'.1) ?_ ?_ ?_
          · intro e he
            obtain ⟨hstar, heA⟩ := mem_inter.mp he
            cases e with
            | inr u =>
              have h := ((capFour H T ι p).mem_starAt (Sum.inl ⟨v, hvT⟩) (Sum.inr u)).mp hstar
              simp [capFour] at h
            | inl e' =>
              refine mem_inter.mpr ⟨?_, ?_⟩
              · rw [(capFour H T ι p).mem_starAt] at hstar
                rw [H.mem_starAt]
                dsimp only [capFour] at hstar
                rcases hstar with ha | hb
                · by_cases haT : H.a e'.1 ∈ T
                  · simp only [haT, ↓reduceDIte] at ha; exact Or.inl (congrArg Subtype.val (Sum.inl.inj ha))
                  · simp only [haT, ↓reduceDIte] at ha; cases ha
                · by_cases hbT : H.b e'.1 ∈ T
                  · simp only [hbT, ↓reduceDIte] at hb; exact Or.inr (congrArg Subtype.val (Sum.inl.inj hb))
                  · simp only [hbT, ↓reduceDIte] at hb; cases hb
              · rcases mem_union.mp e'.2 with hins | hcut'
                · exact mem_union_left _ (mem_filter.mpr ⟨hins, e'.2, heA⟩)
                · exact mem_union_right _ (mem_image.mpr ⟨ι.symm ⟨e'.1, hcut'⟩,
                    mem_filter.mpr ⟨mem_univ _, by simpa using heA⟩, by simp⟩)
          · intro e₁ he₁ e₂ he₂ heq
            cases e₁ with
            | inr u =>
              have h := ((capFour H T ι p).mem_starAt (Sum.inl ⟨v, hvT⟩) (Sum.inr u)).mp (mem_inter.mp he₁).1
              simp [capFour] at h
            | inl e₁' =>
              cases e₂ with
              | inr u =>
                have h := ((capFour H T ι p).mem_starAt (Sum.inl ⟨v, hvT⟩) (Sum.inr u)).mp (mem_inter.mp he₂).1
                simp [capFour] at h
              | inl e₂' => exact congrArg Sum.inl (Subtype.ext heq)
          · intro e he
            obtain ⟨hstar, hBW⟩ := mem_inter.mp he
            have hmem : e ∈ H.inside T ∪ H.cut T := by
              rcases mem_union.mp hBW with heB | heW
              · exact mem_union_left _ (hBsub heB)
              · rcases mem_image.mp heW with ⟨i, _, rfl⟩; exact mem_union_right _ (ι i).2
            have heA : Sum.inl ⟨e, hmem⟩ ∈ A := by
              rcases mem_union.mp hBW with heB | heW
              · exact (mem_filter.mp heB).2.2
              · rcases mem_image.mp heW with ⟨i, hiW, rfl⟩
                exact (mem_filter.mp hiW).2
            refine ⟨Sum.inl ⟨e, hmem⟩, mem_inter.mpr ⟨?_, heA⟩, rfl⟩
            rw [(capFour H T ι p).mem_starAt]
            dsimp only [capFour]
            rcases (H.mem_starAt v e).mp hstar with ha | hb
            · left; simp [ha, hvT]
            · right; simp [hb, hvT]
        have hev := Nat.even_iff.mp (hAev (Sum.inl ⟨v, hvT⟩))
        rw [hcardA, card_starAt_inter_traceEdges H hC h3 hno3 hT3 hTc3 hcut4 ι W hvT] at hev
        split_ifs at hev ⊢ <;> omega
      · -- `v ∉ T`: `starAt v ∩ B = ∅` and `v ∉ traceEnds W`!
        have hnotend : v ∉ traceEnds H T ι W := fun hvW => by
          rcases mem_image.mp hvW with ⟨i, _, rfl⟩
          exact hvT (H.endIn_mem T (ι i).2)
        have hempty : H.starAt v ∩ B = ∅ := by
          ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro hstar heB
          have hins := (mem_filter.mp (hBsub heB)).2
          rcases (H.mem_starAt v e).mp hstar with rfl | rfl
          · exact hvT hins.1
          · exact hvT hins.2
        simp [hempty, hnotend]
    -- Finally show `liftCap4 W B = A`!
    refine ⟨⟨W, B⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hWev⟩,
      mem_filter.mpr ⟨mem_univ _, hBsub, hBT⟩⟩, ?_⟩
    ext e
    cases e with
    | inl e' =>
      simp only [liftCap4, mem_filter, mem_univ, true_and, mem_union, B, traceEdges, mem_image, W]
      rcases mem_union.mp e'.2 with hins | hcut'
      · constructor
        · rintro (⟨_, _, hA'⟩ | ⟨i, _, hEq⟩)
          · exact hA'
          · exfalso; exact (mem_filter.mp (ι i).2).2 (iff_of_true (hEq ▸ (mem_filter.mp hins).2.1) (hEq ▸ (mem_filter.mp hins).2.2))
        · intro hA'; exact Or.inl ⟨hins, mem_union.mp e'.2, hA'⟩
      · constructor
        · rintro (⟨hins, _, _⟩ | ⟨i, hiA, hEq⟩)
          · exfalso; exact (mem_filter.mp hcut').2 (iff_of_true (mem_filter.mp hins).2.1 (mem_filter.mp hins).2.2)
          · convert hiA using 2; exact Subtype.ext hEq.symm
        · intro hA'
          exact Or.inr ⟨ι.symm ⟨e'.1, hcut'⟩, by simpa using hA', by simp⟩
    | inr u =>
      cases u
      simp only [liftCap4, mem_filter, mem_univ, true_and]
      -- Check parity at `Sum.inr false`!
      have hdeg := Nat.even_iff.mp (hAev (Sum.inr false))
      let Sf := (capFour H T ι p).starAt (Sum.inr false) ∩ A
      have hcut_f : (Sf.erase (Sum.inr ())).card = (W.filter fun i => capGroup p i = false).card := by
        refine (Finset.card_bij (fun i _ => Sum.inl ⟨(ι i).1, mem_union_right _ (ι i).2⟩) ?_ ?_ ?_).symm
        · intro i hi
          obtain ⟨hiW, hgf⟩ := mem_filter.mp hi
          refine mem_erase.mpr ⟨by simp, mem_inter.mpr ⟨?_, (mem_filter.mp hiW).2⟩⟩
          rw [(capFour H T ι p).mem_starAt]
          dsimp only [capFour]
          rcases H.other_not_mem_of_cut T (ι i).2 with ⟨_, hbT, _⟩ | ⟨_, haT, _⟩
          · right; simp [hbT, hgf]
          · left; simp [haT, hgf]
        · intro i₁ _ i₂ _ h
          have h' : (⟨(ι i₁).1, mem_union_right _ (ι i₁).2⟩ : {e : E // e ∈ H.inside T ∪ H.cut T}) =
              ⟨(ι i₂).1, mem_union_right _ (ι i₂).2⟩ := Sum.inl.inj h
          exact ι.injective (Subtype.ext (congrArg (fun x : {e : E // e ∈ H.inside T ∪ H.cut T} => x.1) h'))
        · intro e he
          obtain ⟨hne, hmem⟩ := mem_erase.mp he
          obtain ⟨hstar, heA⟩ := mem_inter.mp hmem
          cases e with
          | inr u => cases u; exact absurd rfl hne
          | inl e' =>
            rcases e' with ⟨e, hemem⟩
            rw [(capFour H T ι p).mem_starAt] at hstar
            dsimp only [capFour] at hstar
            have hecut : e ∈ H.cut T := by
              rcases mem_union.mp hemem with hins | hcut'
              · exfalso; have hb' := (mem_filter.mp hins).2; simp [hb'.1, hb'.2] at hstar
              · exact hcut'
            refine ⟨ι.symm ⟨e, hecut⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simpa using heA⟩, ?_⟩, by simp⟩
            rcases hstar with ha | hb
            · by_cases haT : H.a e ∈ T
              · simp only [haT, ↓reduceDIte] at ha; cases ha
              · simp only [haT, ↓reduceDIte] at ha; exact Sum.inr.inj ha
            · by_cases hbT : H.b e ∈ T
              · simp only [hbT, ↓reduceDIte] at hb; cases hb
              · simp only [hbT, ↓reduceDIte] at hb; exact Sum.inr.inj hb
      have hlink_star : Sum.inr () ∈ (capFour H T ι p).starAt (Sum.inr false) := by
        rw [(capFour H T ι p).mem_starAt]; left; rfl
      by_cases hl : Sum.inr () ∈ A
      · have hmem : Sum.inr () ∈ Sf := mem_inter.mpr ⟨hlink_star, hl⟩
        have hpos : 0 < Sf.card := card_pos.mpr ⟨Sum.inr (), hmem⟩
        have her := card_erase_of_mem hmem
        simp only [hl, iff_true]; change Sf.card % 2 = 0 at hdeg; omega
      · have hnmem : Sum.inr () ∉ Sf := fun h => hl (mem_inter.mp h).2
        rw [erase_eq_of_notMem hnmem] at hcut_f
        simp only [hl, iff_false]; change Sf.card % 2 = 0 at hdeg; omega
  · intro _ _; rfl

/-- Bijection between `evenFin4 × shoreFiber S × shoreFiber Sᶜ` and `H.cycleSpace`! -/
lemma sum_H_cycleSpace_four_cut (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {S : Finset V}
    (hS3 : 3 ≤ S.card) (hSc3 : 3 ≤ Sᶜ.card) (hcut4 : (H.cut S).card = 4)
    (ι : Fin 4 ≃ {e : E // e ∈ H.cut S})
    (ιc : Fin 4 ≃ {e : E // e ∈ H.cut Sᶜ})
    (hι : ∀ i, (ιc i).1 = (ι i).1)
    (f : Finset E → ℝ) :
    ∑ A ∈ H.cycleSpace, f A =
      ∑ W ∈ evenFin4, ∑ B₁ ∈ shoreFiber H S ι W, ∑ B₂ ∈ shoreFiber H Sᶜ ιc W,
        f (B₁ ∪ B₂ ∪ traceEdges H S ι W) := by
  -- Use `sigma` twice: `(W, (B₁, B₂))`
  let dom := evenFin4.sigma fun W => (shoreFiber H S ι W) ×ˢ (shoreFiber H Sᶜ ιc W)
  have hdom : ∑ x ∈ dom, f (x.2.1 ∪ x.2.2 ∪ traceEdges H S ι x.1) =
      ∑ W ∈ evenFin4, ∑ B₁ ∈ shoreFiber H S ι W, ∑ B₂ ∈ shoreFiber H Sᶜ ιc W,
        f (B₁ ∪ B₂ ∪ traceEdges H S ι W) := by
    rw [Finset.sum_sigma]
    refine sum_congr rfl fun W _ => ?_
    dsimp only
    rw [Finset.sum_product]
  rw [← hdom]
  have htrace_eq : ∀ W, traceEdges H Sᶜ ιc W = traceEdges H S ι W := fun W => by
    ext e; simp [traceEdges, hι]
  have hSc_cut4 : (H.cut Sᶜ).card = 4 := by rwa [H.cut_compl]
  have hScc3 : 3 ≤ (Sᶜ)ᶜ.card := by simpa using hS3
  refine (Finset.sum_bij (fun x _ => x.2.1 ∪ x.2.2 ∪ traceEdges H S ι x.1) ?_ ?_ ?_ ?_).symm
  · intro ⟨W, B₁, B₂⟩ hx
    obtain ⟨hW, hB12⟩ := mem_sigma.mp hx
    obtain ⟨hB₁, hB₂⟩ := mem_product.mp hB12
    obtain ⟨hB₁sub, hB₁T⟩ := (mem_filter.mp hB₁).2
    obtain ⟨hB₂sub, hB₂T⟩ := (mem_filter.mp hB₂).2
    refine mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩
    -- Split `v ∈ S` vs `v ∈ Sᶜ`!
    by_cases hv : v ∈ S
    · have hstarB2 : H.starAt v ∩ B₂ = ∅ := by
        ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
        intro hstar he2
        have hins := (mem_filter.mp (hB₂sub he2)).2
        rcases (H.mem_starAt v e).mp hstar with rfl | rfl
        · exact (mem_compl.mp hins.1) hv
        · exact (mem_compl.mp hins.2) hv
      have hdisj : Disjoint (H.starAt v ∩ B₁) (H.starAt v ∩ traceEdges H S ι W) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have hins := (mem_filter.mp (hB₁sub (mem_inter.mp h1).2)).2
        rcases mem_image.mp (mem_inter.mp h2).2 with ⟨i, _, rfl⟩
        exact (mem_filter.mp (ι i).2).2 (iff_of_true hins.1 hins.2)
      rw [inter_union_distrib_left, inter_union_distrib_left, hstarB2, union_empty,
          card_union_of_disjoint hdisj,
          card_starAt_inter_traceEdges H hC h3 hno3 hS3 hSc3 hcut4 ι W hv, Nat.even_iff]
      have hT' := hB₁T v
      have hv_eq : ((H.starAt v ∩ B₁).card + (if v ∈ traceEnds H S ι W then 1 else 0)) % 2 = 0 := by
        by_cases h : v ∈ traceEnds H S ι W <;> simp only [h, ↓reduceIte] at hT' ⊢ <;> omega
      exact hv_eq
    · have hv' : v ∈ Sᶜ := mem_compl.mpr hv
      have hstarB1 : H.starAt v ∩ B₁ = ∅ := by
        ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
        intro hstar he1
        have hins := (mem_filter.mp (hB₁sub he1)).2
        rcases (H.mem_starAt v e).mp hstar with rfl | rfl
        · exact hv hins.1
        · exact hv hins.2
      rw [← htrace_eq W]
      have hdisj : Disjoint (H.starAt v ∩ B₂) (H.starAt v ∩ traceEdges H Sᶜ ιc W) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have hins := (mem_filter.mp (hB₂sub (mem_inter.mp h1).2)).2
        rcases mem_image.mp (mem_inter.mp h2).2 with ⟨i, _, rfl⟩
        exact (mem_filter.mp (ιc i).2).2 (iff_of_true hins.1 hins.2)
      rw [inter_union_distrib_left, inter_union_distrib_left, hstarB1, empty_union,
          card_union_of_disjoint hdisj,
          card_starAt_inter_traceEdges H hC h3 hno3 hSc3 hScc3 hSc_cut4 ιc W hv', Nat.even_iff]
      have hT' := hB₂T v
      have hv_eq : ((H.starAt v ∩ B₂).card + (if v ∈ traceEnds H Sᶜ ιc W then 1 else 0)) % 2 = 0 := by
        by_cases h : v ∈ traceEnds H Sᶜ ιc W <;> simp only [h, ↓reduceIte] at hT' ⊢ <;> omega
      exact hv_eq
  · intro ⟨W₁, B₁, B₂⟩ hx₁ ⟨W₂, B₁', B₂'⟩ hx₂ heq
    obtain ⟨_, h12⟩ := mem_sigma.mp hx₁
    obtain ⟨hB₁, hB₂⟩ := mem_product.mp h12
    obtain ⟨_, h12'⟩ := mem_sigma.mp hx₂
    obtain ⟨hB₁', hB₂'⟩ := mem_product.mp h12'
    have h1s := (mem_filter.mp hB₁).2.1; have h2s := (mem_filter.mp hB₂).2.1
    have h1s' := (mem_filter.mp hB₁').2.1; have h2s' := (mem_filter.mp hB₂').2.1
    -- `inside S`, `inside Sᶜ`, `cut S` are pairwise disjoint!
    have hW_eq : W₁ = W₂ := by
      ext i
      have hmem := congrArg (fun X => (ι i).1 ∈ X) heq
      have hno1 : ∀ B, B ⊆ H.inside S → (ι i).1 ∉ B := fun B hB h =>
        (mem_filter.mp (ι i).2).2 (iff_of_true (mem_filter.mp (hB h)).2.1 (mem_filter.mp (hB h)).2.2)
      have hno2 : ∀ B, B ⊆ H.inside Sᶜ → (ι i).1 ∉ B := fun B hB h =>
        (mem_filter.mp (ι i).2).2 (iff_of_false (mem_compl.mp (mem_filter.mp (hB h)).2.1)
          (mem_compl.mp (mem_filter.mp (hB h)).2.2))
      simp only [mem_union, hno1 B₁ h1s, hno2 B₂ h2s, hno1 B₁' h1s', hno2 B₂' h2s', false_or,
        traceEdges, mem_image] at hmem
      constructor
      · intro hi; rcases hmem.mp ⟨i, hi, rfl⟩ with ⟨j, hj, hje⟩
        exact (ι.injective (Subtype.ext hje)) ▸ hj
      · intro hi; rcases hmem.mpr ⟨i, hi, rfl⟩ with ⟨j, hj, hje⟩
        exact (ι.injective (Subtype.ext hje)) ▸ hj
    have hB1_eq : B₁ = B₁' := by
      ext e
      by_cases hins : e ∈ H.inside S
      · have hmem := congrArg (fun X => e ∈ X) heq
        have hno2 : ∀ B, B ⊆ H.inside Sᶜ → e ∉ B := fun B hB h =>
          (mem_compl.mp (mem_filter.mp (hB h)).2.1) (mem_filter.mp hins).2.1
        have hnoW : ∀ W : Finset (Fin 4), e ∉ traceEdges H S ι W := fun W h => by
          rcases mem_image.mp h with ⟨i, _, rfl⟩
          exact (mem_filter.mp (ι i).2).2 (iff_of_true (mem_filter.mp hins).2.1 (mem_filter.mp hins).2.2)
        simp only [mem_union, hno2 B₂ h2s, hno2 B₂' h2s', hnoW W₁, hnoW W₂, or_false] at hmem
        exact iff_of_eq hmem
      · exact iff_of_false (fun h => hins (h1s h)) (fun h => hins (h1s' h))
    have hB2_eq : B₂ = B₂' := by
      ext e
      by_cases hins : e ∈ H.inside Sᶜ
      · have hmem := congrArg (fun X => e ∈ X) heq
        have hno1 : ∀ B, B ⊆ H.inside S → e ∉ B := fun B hB h =>
          (mem_compl.mp (mem_filter.mp hins).2.1) (mem_filter.mp (hB h)).2.1
        have hnoW : ∀ W : Finset (Fin 4), e ∉ traceEdges H S ι W := fun W h => by
          rcases mem_image.mp h with ⟨i, _, rfl⟩
          exact (mem_filter.mp (ι i).2).2 (iff_of_false (mem_compl.mp (mem_filter.mp hins).2.1)
            (mem_compl.mp (mem_filter.mp hins).2.2))
        simp only [mem_union, hno1 B₁ h1s, hno1 B₁' h1s', hnoW W₁, hnoW W₂, false_or, or_false] at hmem
        exact iff_of_eq hmem
      · exact iff_of_false (fun h => hins (h2s h)) (fun h => hins (h2s' h))
    cases hW_eq; cases hB1_eq; cases hB2_eq; rfl
  · intro A hA
    have hAev := (mem_filter.mp hA).2
    let W : Finset (Fin 4) := Finset.univ.filter fun i => (ι i).1 ∈ A
    let B₁ : Finset E := A ∩ H.inside S
    let B₂ : Finset E := A ∩ H.inside Sᶜ
    have hWev : Even W.card := by
      have hcard : W.card = (H.cut S ∩ A).card := by
        refine Finset.card_bij (fun i _ => (ι i).1) ?_ ?_ ?_
        · intro i hi; exact mem_inter.mpr ⟨(ι i).2, (mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ h; exact ι.injective (Subtype.ext h)
        · intro e he
          obtain ⟨hcut, heA⟩ := mem_inter.mp he
          exact ⟨ι.symm ⟨e, hcut⟩, mem_filter.mpr ⟨mem_univ _, by simpa using heA⟩, by simp⟩
      rw [hcard]; exact H.even_cut_of_evenSubgraph hAev S
    have hT_side : ∀ (T : Finset V) (hT3' : 3 ≤ T.card) (hTc3' : 3 ≤ Tᶜ.card)
        (hcut4' : (H.cut T).card = 4) (ιT : Fin 4 ≃ {e : E // e ∈ H.cut T})
        (hιT : ∀ i, (ιT i).1 = (ι i).1),
        H.TJoin (traceEnds H T ιT W) (A ∩ H.inside T) := by
      intro T hT3' hTc3' hcut4' ιT hιT v
      by_cases hvT : v ∈ T
      · have hsplit : H.starAt v ∩ A = (H.starAt v ∩ (A ∩ H.inside T)) ∪
            (H.starAt v ∩ traceEdges H T ιT W) := by
          ext e
          simp only [mem_inter, mem_union, traceEdges, mem_image, W, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hstar, heA⟩
            by_cases hcut : e ∈ H.cut T
            · refine Or.inr ⟨hstar, ιT.symm ⟨e, hcut⟩, ?_, by simp⟩
              have heq : (ι (ιT.symm ⟨e, hcut⟩)).1 = e := by rw [← hιT]; simp
              rwa [heq]
            · refine Or.inl ⟨hstar, heA, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
              have hsame : H.a e ∈ T ↔ H.b e ∈ T := by
                by_contra h; exact hcut (mem_filter.mpr ⟨mem_univ _, h⟩)
              rcases (H.mem_starAt v e).mp hstar with ha | hb
              · exact ⟨ha ▸ hvT, hsame.mp (ha ▸ hvT)⟩
              · exact ⟨hsame.mpr (hb ▸ hvT), hb ▸ hvT⟩
          · rintro (⟨hstar, heA, _⟩ | ⟨hstar, i, hiA, rfl⟩)
            · exact ⟨hstar, heA⟩
            · exact ⟨hstar, hιT i ▸ hiA⟩
        have hdisj : Disjoint (H.starAt v ∩ (A ∩ H.inside T)) (H.starAt v ∩ traceEdges H T ιT W) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          have hins := (mem_filter.mp (mem_inter.mp (mem_inter.mp h1).2).2).2
          rcases mem_image.mp (mem_inter.mp h2).2 with ⟨i, _, rfl⟩
          exact (mem_filter.mp (ιT i).2).2 (iff_of_true hins.1 hins.2)
        have hev := Nat.even_iff.mp (hAev v)
        rw [hsplit, card_union_of_disjoint hdisj,
            card_starAt_inter_traceEdges H hC h3 hno3 hT3' hTc3' hcut4' ιT W hvT] at hev
        split_ifs at hev ⊢ <;> omega
      · have hnotend : v ∉ traceEnds H T ιT W := fun hvW => by
          rcases mem_image.mp hvW with ⟨i, _, rfl⟩; exact hvT (H.endIn_mem T (ιT i).2)
        have hempty : H.starAt v ∩ (A ∩ H.inside T) = ∅ := by
          ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro hstar _ hins
          have hb := (mem_filter.mp hins).2
          rcases (H.mem_starAt v e).mp hstar with rfl | rfl <;> [exact hvT hb.1; exact hvT hb.2]
        simp [hempty, hnotend]
    have hB1_mem : B₁ ∈ shoreFiber H S ι W :=
      mem_filter.mpr ⟨mem_univ _, inter_subset_right, hT_side S hS3 hSc3 hcut4 ι (fun _ => rfl)⟩
    have hB2_mem : B₂ ∈ shoreFiber H Sᶜ ιc W :=
      mem_filter.mpr ⟨mem_univ _, inter_subset_right, hT_side Sᶜ hSc3 hScc3 hSc_cut4 ιc hι⟩
    refine ⟨⟨W, B₁, B₂⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hWev⟩,
      mem_product.mpr ⟨hB1_mem, hB2_mem⟩⟩, ?_⟩
    ext e
    simp only [mem_union, B₁, B₂, mem_inter, traceEdges, mem_image, W, mem_filter, mem_univ, true_and]
    constructor
    · rintro ((⟨heA, _⟩ | ⟨heA, _⟩) | ⟨i, hiA, rfl⟩)
      · exact heA
      · exact heA
      · exact hiA
    · intro heA
      by_cases ha : H.a e ∈ S <;> by_cases hb : H.b e ∈ S
      · exact Or.inl (Or.inl ⟨heA, mem_filter.mpr ⟨mem_univ _, ha, hb⟩⟩)
      · have hcut : e ∈ H.cut S := mem_filter.mpr ⟨mem_univ _, by tauto⟩
        exact Or.inr ⟨ι.symm ⟨e, hcut⟩, by simpa using heA, by simp⟩
      · have hcut : e ∈ H.cut S := mem_filter.mpr ⟨mem_univ _, by tauto⟩
        exact Or.inr ⟨ι.symm ⟨e, hcut⟩, by simpa using heA, by simp⟩
      · exact Or.inl (Or.inr ⟨heA, mem_filter.mpr ⟨mem_univ _, mem_compl.mpr ha, mem_compl.mpr hb⟩⟩)
  · intro _ _; rfl

/-! ### Component Counting (`cPlus`) for `|W| = 0, 2, 4` -/

/-- Closed circuits of `B` completely contained inside `T` and disjoint from `traceEnds W`:
equivalently, nonempty components of `(H, B)` whose vertices lie in `T \ traceEnds W`. -/
def closedInShore (H : Multigraph V E) (T : Finset V) (ι : Fin 4 ≃ {e : E // e ∈ H.cut T})
    (W : Finset (Fin 4)) (B : Finset E) : ℕ :=
  ((H.nonemptyComps B).filter fun c =>
    ∀ v ∈ traceEnds H T ι W, Quotient.mk (H.compSetoid B) v ≠ c).card

/-- Pairing induced by `B ∈ shoreFiber H T ι univ` on the 4 cut endpoints:
`0` if `end 0` reaches `end 1`, `1` if `end 0` reaches `end 2`, `2` if `end 0` reaches `end 3`. -/
def shorePairing (H : Multigraph V E) (T : Finset V) (ι : Fin 4 ≃ {e : E // e ∈ H.cut T})
    (B : Finset E) : Fin 3 :=
  if H.reach B (H.endIn T (ι 0).1) (H.endIn T (ι 1).1) then 0
  else if H.reach B (H.endIn T (ι 0).1) (H.endIn T (ι 2).1) then 1
  else 2

/-- For `B ∈ shoreFiber H T ι univ`, `end 0` reaches `end (capPartner (shorePairing B))`, and
the remaining two endpoints reach each other, while the two pairs are disconnected in `B`! -/
lemma shorePairing_spec (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {T : Finset V}
    (hT3 : 3 ≤ T.card) (hTc3 : 3 ≤ Tᶜ.card) (hcut4 : (H.cut T).card = 4)
    (ι : Fin 4 ≃ {e : E // e ∈ H.cut T}) {B : Finset E} (hB : B ∈ shoreFiber H T ι Finset.univ) :
    ∀ i j : Fin 4,
      H.reach B (H.endIn T (ι i).1) (H.endIn T (ι j).1) ↔
        capGroup (shorePairing H T ι B) i = capGroup (shorePairing H T ι B) j := by
  obtain ⟨hBsub, hBT⟩ := (mem_filter.mp hB).2
  have hinj := H.endIn_injOn_of_four_cut hC h3 hno3 hT3 hTc3 hcut4
  let x (i : Fin 4) : V := H.endIn T (ι i).1
  have hx_inj : Function.Injective x := fun i j heq =>
    ι.injective (Subtype.ext (hinj (ι i).2 (ι j).2 heq))
  -- Every vertex `v : V` has degree `≤ 2` in `B`, and `deg_B(v) = 1 ↔ v ∈ {x 0, x 1, x 2, x 3}`!
  have hdeg_le2 : ∀ v : V, (H.starAt v ∩ B).card ≤ 2 := by
    intro v
    have hle3 : (H.starAt v ∩ B).card ≤ 3 :=
      (card_le_card inter_subset_left).trans (le_of_eq (hC v))
    have hT' := hBT v
    by_cases hv : v ∈ traceEnds H T ι Finset.univ
    · simp only [hv, ↓reduceIte] at hT'
      -- `v = x i` is incident to `(ι i).1 ∈ H.cut T`, which is NOT in `B`!
      rcases mem_image.mp hv with ⟨i, _, rfl⟩
      have hcut_notB : (ι i).1 ∉ B := fun h =>
        (mem_filter.mp (ι i).2).2 (iff_of_true (mem_filter.mp (hBsub h)).2.1 (mem_filter.mp (hBsub h)).2.2)
      have hsub : H.starAt (x i) ∩ B ⊆ (H.starAt (x i)).erase (ι i).1 := by
        intro e he; refine mem_erase.mpr ⟨fun h => hcut_notB (h ▸ (mem_inter.mp he).2), (mem_inter.mp he).1⟩
      have hle2 : (H.starAt (x i) ∩ B).card ≤ 2 := by
        have hinc : (ι i).1 ∈ H.starAt (x i) := H.endIn_inc T (ι i).2
        have her := card_erase_of_mem hinc
        have hc3 := hC (x i)
        unfold deg at hc3
        calc (H.starAt (x i) ∩ B).card ≤ ((H.starAt (x i)).erase (ι i).1).card := card_le_card hsub
          _ = 2 := by omega
      omega
    · simp only [hv, ↓reduceIte] at hT'; omega
  have hdeg_eq1_iff : ∀ v : V, (H.starAt v ∩ B).card = 1 ↔ ∃ i : Fin 4, v = x i := by
    intro v
    have hle := hdeg_le2 v
    have hT' := hBT v
    constructor
    · intro h1
      have hv : v ∈ traceEnds H T ι Finset.univ := by
        by_contra hnv; simp only [hnv, ↓reduceIte] at hT'; omega
      rcases mem_image.mp hv with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      have hv : x i ∈ traceEnds H T ι Finset.univ := mem_image.mpr ⟨i, mem_univ i, rfl⟩
      simp only [hv, ↓reduceIte] at hT'; omega
  -- Apply `card_deg_one_in_reachSet_eq_two` to each `x i`:
  have hpair_each : ∀ i : Fin 4, ∃! j : Fin 4, j ≠ i ∧ H.reach B (x i) (x j) := by
    intro i
    have hi1 : (H.starAt (x i) ∩ B).card = 1 := (hdeg_eq1_iff (x i)).mpr ⟨i, rfl⟩
    have hcard2 := H.card_deg_one_in_reachSet_eq_two hdeg_le2 hi1
    let F : Finset (Fin 4) := Finset.univ.filter fun j => H.reach B (x i) (x j)
    have hFcard : F.card = 2 := by
      rw [← hcard2]
      refine Finset.card_bij (fun j _ => x j) ?_ ?_ ?_
      · intro j hj
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, (hdeg_eq1_iff (x j)).mpr ⟨j, rfl⟩⟩
      · intro j₁ _ j₂ _ h; exact hx_inj h
      · intro v hv
        obtain ⟨hvr, hv1⟩ := mem_filter.mp hv
        obtain ⟨j, rfl⟩ := (hdeg_eq1_iff v).mp hv1
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hvr).2⟩, rfl⟩
    have hiF : i ∈ F := mem_filter.mpr ⟨mem_univ _, H.reach_refl B _⟩
    have her1 : (F.erase i).card = 1 := by rw [card_erase_of_mem hiF, hFcard]
    obtain ⟨j, hj_eq⟩ := card_eq_one.mp her1
    have hj_mem : j ∈ F.erase i := hj_eq ▸ mem_singleton_self j
    refine ⟨j, ⟨(mem_erase.mp hj_mem).1, (mem_filter.mp (mem_erase.mp hj_mem).2).2⟩, ?_⟩
    rintro k ⟨hki, hrik⟩
    have hk : k ∈ F.erase i := mem_erase.mpr ⟨hki, mem_filter.mpr ⟨mem_univ _, hrik⟩⟩
    rw [hj_eq] at hk; exact mem_singleton.mp hk
  -- Extract the unique partner `j₀` of `0`!
  obtain ⟨j₀, ⟨hj₀_ne, hj₀_r⟩, hj₀_uniq⟩ := hpair_each 0
  -- Check that the remaining two elements of `Fin 4` must also reach each other!
  have hrel_iff : ∀ a b : Fin 4, H.reach B (x a) (x b) ↔
      (a = b) ∨ (a = 0 ∧ b = j₀) ∨ (b = 0 ∧ a = j₀) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ j₀ ∧ b ≠ j₀) := by
    intro a b
    constructor
    · intro hr
      by_cases hab : a = b
      · exact Or.inl hab
      · by_cases ha0 : a = 0
        · subst ha0; exact Or.inr (Or.inl ⟨rfl, hj₀_uniq b ⟨Ne.symm hab, hr⟩⟩)
        · by_cases hb0 : b = 0
          · subst hb0; exact Or.inr (Or.inr (Or.inl ⟨rfl, hj₀_uniq a ⟨hab, H.reach_symm hr⟩⟩))
          · by_cases haj : a = j₀
            · subst haj
              have hr0b : H.reach B (x 0) (x b) := H.reach_trans hj₀_r hr
              exact absurd (hj₀_uniq b ⟨hb0, hr0b⟩) (Ne.symm hab)
            · by_cases hbj : b = j₀
              · subst hbj
                have hr0a : H.reach B (x 0) (x a) := H.reach_trans hj₀_r (H.reach_symm hr)
                exact absurd (hj₀_uniq a ⟨ha0, hr0a⟩) hab
              · exact Or.inr (Or.inr (Or.inr ⟨ha0, hb0, haj, hbj⟩))
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha0, hb0, haj, hbj⟩)
      · exact H.reach_refl B _
      · exact hj₀_r
      · exact H.reach_symm hj₀_r
      · by_cases hab : a = b
        · subst hab; exact H.reach_refl B _
        · obtain ⟨k, ⟨hka, hrak⟩, _⟩ := hpair_each a
          have hk0 : k ≠ 0 := fun h => by
            subst h; exact haj (hj₀_uniq a ⟨ha0, H.reach_symm hrak⟩)
          have hkj : k ≠ j₀ := fun h => by
            subst h; exact haj (hj₀_uniq a ⟨ha0, H.reach_trans hj₀_r (H.reach_symm hrak)⟩)
          -- Among `Fin 4`, `k` and `b` are both outside `{0, j₀, a}`, so `k = b`!
          have hkb : k = b := fin4_fourth_eq hj₀_ne hab ha0 hb0 haj hbj hk0 hkj hka
          exact hkb ▸ hrak
  -- Identify `shorePairing H T ι B` with `j₀`!
  have hpartner_eq : capPartner (shorePairing H T ι B) = j₀ := by
    unfold shorePairing
    have h01 : H.reach B (x 0) (x 1) ↔ j₀ = 1 := by
      rw [hrel_iff 0 1]; fin_cases j₀ <;> decide
    have h02 : H.reach B (x 0) (x 2) ↔ j₀ = 2 := by
      rw [hrel_iff 0 2]; fin_cases j₀ <;> decide
    change capPartner (if H.reach B (x 0) (x 1) then 0 else if H.reach B (x 0) (x 2) then 1 else 2) = j₀
    by_cases h1 : H.reach B (x 0) (x 1)
    · simp only [h1, ↓reduceIte, capPartner]; exact (h01.mp h1).symm
    · simp only [h1, ↓reduceIte]
      by_cases h2 : H.reach B (x 0) (x 2)
      · simp only [h2, ↓reduceIte, capPartner]; exact (h02.mp h2).symm
      · simp only [h2, ↓reduceIte, capPartner]
        have hne1 : j₀ ≠ 1 := mt h01.mpr h1
        have hne2 : j₀ ≠ 2 := mt h02.mpr h2
        have h0' : j₀.val ≠ 0 := fun h => hj₀_ne (Fin.ext h)
        have h1' : j₀.val ≠ 1 := fun h => hne1 (Fin.ext h)
        have h2' : j₀.val ≠ 2 := fun h => hne2 (Fin.ext h)
        exact Fin.ext (by change 3 = j₀.val; omega)
  intro i j
  rw [capGroup_eq_iff, hpartner_eq]
  exact hrel_iff i j

/-- For `|W| = 2`, the two endpoints of `W` in `T` MUST be in the same component of `B`! -/
lemma reach_of_card_trace_two (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {T : Finset V}
    (hT3 : 3 ≤ T.card) (hTc3 : 3 ≤ Tᶜ.card) (hcut4 : (H.cut T).card = 4)
    (ι : Fin 4 ≃ {e : E // e ∈ H.cut T}) {W : Finset (Fin 4)} (hW2 : W.card = 2)
    {B : Finset E} (hB : B ∈ shoreFiber H T ι W)
    {i j : Fin 4} (hi : i ∈ W) (hj : j ∈ W) :
    H.reach B (H.endIn T (ι i).1) (H.endIn T (ι j).1) := by
  by_cases hij : i = j
  · subst hij; exact H.reach_refl B _
  · obtain ⟨hBsub, hBT⟩ := (mem_filter.mp hB).2
    have hinj := H.endIn_injOn_of_four_cut hC h3 hno3 hT3 hTc3 hcut4
    have hWpair : W = {i, j} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact hi
        · exact mem_singleton.mp hk ▸ hj
      · rw [card_pair hij, hW2]
    by_contra hnr
    let C := H.reachSet B (H.endIn T (ι i).1)
    -- Count sum of degrees in `C` mod 2: it is even (since `cut C ∩ B = ∅`),
    -- yet the ONLY odd-degree vertex in `C` is `endIn T (ι i).1`!
    have hhh := H.handshake_subset C B
    rw [H.cut_reachSet_inter_empty B _, card_empty, add_zero] at hhh
    have hsum_mod : (∑ v ∈ C, (H.starAt v ∩ B).card) % 2 = 0 := by rw [hhh]; omega
    have hsum_odd : (∑ v ∈ C, (H.starAt v ∩ B).card) % 2 = 1 := by
      rw [Finset.sum_nat_mod]
      have h1 : ∑ v ∈ C, (H.starAt v ∩ B).card % 2 =
          ∑ v ∈ C, if v = H.endIn T (ι i).1 then 1 else 0 := by
        refine sum_congr rfl fun v hv => ?_
        rw [hBT v]
        by_cases hveq : v = H.endIn T (ι i).1
        · have hvW : v ∈ traceEnds H T ι W := hveq ▸ mem_image.mpr ⟨i, hi, rfl⟩
          rw [if_pos hvW, if_pos hveq]
        · have hnvW : v ∉ traceEnds H T ι W := by
            intro hvW
            rcases mem_image.mp hvW with ⟨k, hkW, hkeq⟩
            rw [hWpair] at hkW
            rcases mem_insert.mp hkW with rfl | hk'
            · exact hveq hkeq.symm
            · rw [mem_singleton.mp hk'] at hkeq
              exact hnr (hkeq ▸ (mem_filter.mp hv).2)
          simp [hveq, hnvW]
      rw [h1]
      have hiC : H.endIn T (ι i).1 ∈ C := mem_filter.mpr ⟨mem_univ _, H.reach_refl B _⟩
      simp [hiC]
    omega

/-- Pointwise `cPlus` of `capFour H T ι p` for any even trace `W` and `B ∈ shoreFiber H T ι W`! -/
lemma cPlus_capFour_eq (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {T : Finset V}
    (hT3 : 3 ≤ T.card) (hTc3 : 3 ≤ Tᶜ.card) (hcut4 : (H.cut T).card = 4)
    (ι : Fin 4 ≃ {e : E // e ∈ H.cut T}) (p : Fin 3)
    {W : Finset (Fin 4)} (hW : W ∈ evenFin4)
    {B : Finset E} (hB : B ∈ shoreFiber H T ι W) :
    (capFour H T ι p).cPlus (liftCap4 H T ι p W B) =
      closedInShore H T ι W B +
      if W.card = 0 then 0
      else if W.card = 2 then 1
      else 1 + if shorePairing H T ι B = p then 1 else 0 := by
  let H₁ := capFour H T ι p
  let A₁ := liftCap4 H T ι p W B
  obtain ⟨hBsub, hBT⟩ := (mem_filter.mp hB).2
  -- First: characterize reachability in `(H₁, A₁)` on `T`-vertices vs cap vertices!
  -- Every edge of `B` lifts to an edge of `A₁` between `Sum.inl` vertices:
  have hreach_B_to_A1 : ∀ {u v : V} (hu : u ∈ T) (hv : v ∈ T),
      H.reach B u v → H₁.reach A₁ (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩) := by
    intro u v hu hv h
    suffices ∀ z : V, H.reach B u z → ∀ hz : z ∈ T, H₁.reach A₁ (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨z, hz⟩) from
      this v h hv
    intro z hrz
    induction hrz with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail y z hry hyz ih =>
      intro hzT
      rcases hyz with ⟨e, heB, hpair⟩
      have hins := (mem_filter.mp (hBsub heB)).2
      have hyT : y ∈ T := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hins.1; exact hins.2]
      refine H₁.reach_trans (ih hyT) (Relation.ReflTransGen.single ?_)
      refine ⟨Sum.inl ⟨e, mem_union_left _ (hBsub heB)⟩,
        mem_filter.mpr ⟨mem_univ _, mem_union_left _ heB⟩, ?_⟩
      dsimp only [H₁, capFour]
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; simp [ha, hb, hyT, hzT]
      · right; simp [ha, hb, hyT, hzT]
  -- Conversely, any walk in `(H₁, A₁)` starting at `u ∈ T` that NEVER hits `Sum.inr _` stays in `B`!
  -- Even better: if `u ∈ T` cannot reach any `traceEnds W` in `B`, then in `(H₁, A₁)` its
  -- component is EXACTLY the image of `H.reachSet B u` under `Sum.inl`!
  have hno_escape : ∀ {u : V} (hu : u ∈ T),
      (∀ w ∈ traceEnds H T ι W, ¬ H.reach B u w) →
      ∀ z : Cap4V T, H₁.reach A₁ (Sum.inl ⟨u, hu⟩) z ↔
        ∃ (v : V) (hv : v ∈ T), z = Sum.inl ⟨v, hv⟩ ∧ H.reach B u v := by
    intro u hu hno z
    constructor
    · intro hr
      induction hr with
      | refl => exact ⟨u, hu, rfl, H.reach_refl B u⟩
      | @tail y z' _ hyz ih =>
        obtain ⟨v, hvT, rfl, hruv⟩ := ih
        rcases hyz with ⟨e, heA1, hpair⟩
        cases e with
        | inr u' => simp [H₁, capFour] at hpair
        | inl e' =>
          rcases mem_union.mp (mem_filter.mp heA1).2 with heB | heW
          · have hins := (mem_filter.mp (hBsub heB)).2
            dsimp only [H₁, capFour] at hpair
            simp only [hins.1, hins.2, ↓reduceDIte] at hpair
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hv_a : H.a e'.1 = v := congrArg Subtype.val (Sum.inl.inj h1)
              exact ⟨H.b e'.1, hins.2, h2.symm, H.reach_trans hruv
                (Relation.ReflTransGen.single ⟨e'.1, heB, Or.inl ⟨hv_a, rfl⟩⟩)⟩
            · have hv_b : H.b e'.1 = v := congrArg Subtype.val (Sum.inl.inj h2)
              exact ⟨H.a e'.1, hins.1, h1.symm, H.reach_trans hruv
                (Relation.ReflTransGen.single ⟨e'.1, heB, Or.inr ⟨rfl, hv_b⟩⟩)⟩
          · -- Contradiction: `v` would be in `traceEnds W`!
            exfalso
            rcases mem_image.mp heW with ⟨i, hiW, hie⟩
            have hveq : v = H.endIn T (ι i).1 := by
              dsimp only [H₁, capFour] at hpair
              rcases H.other_not_mem_of_cut T (ι i).2 with ⟨haT, hbT, hEq⟩ | ⟨hbT, haT, hEq⟩
              · rw [hie] at haT hbT hEq
                simp only [haT, hbT, ↓reduceDIte] at hpair
                rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact (congrArg Subtype.val (Sum.inl.inj h1)).symm.trans (hEq.symm.trans (congrArg (H.endIn T) hie.symm))
                · cases h2
              · rw [hie] at haT hbT hEq
                simp only [haT, hbT, ↓reduceDIte] at hpair
                rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
                · cases h1
                · exact (congrArg Subtype.val (Sum.inl.inj h2)).symm.trans (hEq.symm.trans (congrArg (H.endIn T) hie.symm))
            exact hno (H.endIn T (ι i).1) (mem_image.mpr ⟨i, hiW, rfl⟩) (hveq ▸ hruv)
    · rintro ⟨v, hvT, rfl, hruv⟩
      exact hreach_B_to_A1 hu hvT hruv
  -- Partition `H₁.nonemptyComps A₁` into `closedComps` (disjoint from cap vertices) and `capComps` (containing a cap vertex)!
  let closedA1 := (H₁.nonemptyComps A₁).filter fun c =>
    Quotient.mk (H₁.compSetoid A₁) (Sum.inr false) ≠ c ∧
    Quotient.mk (H₁.compSetoid A₁) (Sum.inr true) ≠ c
  let capA1 := (H₁.nonemptyComps A₁).filter fun c =>
    Quotient.mk (H₁.compSetoid A₁) (Sum.inr false) = c ∨
    Quotient.mk (H₁.compSetoid A₁) (Sum.inr true) = c
  have hsplit_card : H₁.cPlus A₁ = closedA1.card + capA1.card := by
    have hd : Disjoint closedA1 capA1 := by
      rw [Finset.disjoint_left]; intro c h1 h2
      have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2; tauto
    have hu : closedA1 ∪ capA1 = H₁.nonemptyComps A₁ := by
      ext c; simp only [closedA1, capA1, mem_union, mem_filter]; tauto
    rw [← card_union_of_disjoint hd, hu]; rfl
  -- Step A: `closedA1.card = closedInShore H T ι W B`!
  -- Helper: every `i ∈ W` connects `Sum.inl ⟨endIn T (ι i), _⟩` to `Sum.inr (capGroup p i)` in `(H₁, A₁)`.
  have hedge_W_reach : ∀ i ∈ W,
      H₁.reach A₁ (Sum.inl ⟨H.endIn T (ι i).1, H.endIn_mem T (ι i).2⟩) (Sum.inr (capGroup p i)) := by
    intro i hiW
    refine Relation.ReflTransGen.single ⟨Sum.inl ⟨(ι i).1, mem_union_right _ (ι i).2⟩,
      mem_filter.mpr ⟨mem_univ _, mem_union_right _ (mem_image.mpr ⟨i, hiW, rfl⟩)⟩, ?_⟩
    dsimp only [H₁, capFour]
    rcases H.other_not_mem_of_cut T (ι i).2 with ⟨haT, hbT, hEq⟩ | ⟨hbT, haT, hEq⟩
    · left; simp [haT, hbT, hEq]
    · right; simp [haT, hbT, hEq]
  have hclosed_eq : closedA1.card = closedInShore H T ι W B := by
    unfold closedInShore
    refine (Finset.card_bij
      (fun c hc =>
        -- Pick a representative `v` from the edge witnessing `c ∈ H.nonemptyComps B`, and map to `H₁`!
        let e := (mem_filter.mp (mem_filter.mp hc).1).2.choose
        let heB : e ∈ B := (mem_filter.mp (mem_filter.mp hc).1).2.choose_spec.1
        Quotient.mk (H₁.compSetoid A₁) (Sum.inl ⟨H.a e, (mem_filter.mp (hBsub heB)).2.1⟩))
      ?_ ?_ ?_).symm
    · intro c hc
      obtain ⟨hcne, hnoW⟩ := mem_filter.mp hc
      set e := (mem_filter.mp hcne).2.choose
      have heB : e ∈ B := (mem_filter.mp hcne).2.choose_spec.1
      have hce : Quotient.mk (H.compSetoid B) (H.a e) = c := (mem_filter.mp hcne).2.choose_spec.2
      have haT : H.a e ∈ T := (mem_filter.mp (hBsub heB)).2.1
      have hno_a : ∀ w ∈ traceEnds H T ι W, ¬ H.reach B (H.a e) w := fun w hw hreach =>
        hnoW w hw ((Quotient.sound (H.reach_symm hreach)).trans hce)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        Sum.inl ⟨e, mem_union_left _ (hBsub heB)⟩,
        mem_filter.mpr ⟨mem_univ _, mem_union_left _ heB⟩, ?_⟩, ?_, ?_⟩
      · change Quotient.mk (H₁.compSetoid A₁) (H₁.a (Sum.inl ⟨e, mem_union_left _ (hBsub heB)⟩)) =
            Quotient.mk (H₁.compSetoid A₁) (Sum.inl ⟨H.a e, haT⟩)
        dsimp only [H₁, capFour]; simp [haT]
      · intro h
        have hr := (hno_escape haT hno_a (Sum.inr false)).mp (H₁.reach_symm (Quotient.exact h))
        rcases hr with ⟨_, _, hEq, _⟩; cases hEq
      · intro h
        have hr := (hno_escape haT hno_a (Sum.inr true)).mp (H₁.reach_symm (Quotient.exact h))
        rcases hr with ⟨_, _, hEq, _⟩; cases hEq
    · intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨hc₁ne, hnoW₁⟩ := mem_filter.mp hc₁
      obtain ⟨hc₂ne, _⟩ := mem_filter.mp hc₂
      set e₁ := (mem_filter.mp hc₁ne).2.choose
      have he₁B : e₁ ∈ B := (mem_filter.mp hc₁ne).2.choose_spec.1
      have hc₁e : Quotient.mk (H.compSetoid B) (H.a e₁) = c₁ := (mem_filter.mp hc₁ne).2.choose_spec.2
      set e₂ := (mem_filter.mp hc₂ne).2.choose
      have he₂B : e₂ ∈ B := (mem_filter.mp hc₂ne).2.choose_spec.1
      have hc₂e : Quotient.mk (H.compSetoid B) (H.a e₂) = c₂ := (mem_filter.mp hc₂ne).2.choose_spec.2
      have ha₁T : H.a e₁ ∈ T := (mem_filter.mp (hBsub he₁B)).2.1
      have hno_a1 : ∀ w ∈ traceEnds H T ι W, ¬ H.reach B (H.a e₁) w := fun w hw hreach =>
        hnoW₁ w hw ((Quotient.sound (H.reach_symm hreach)).trans hc₁e)
      have hr := (hno_escape ha₁T hno_a1 _).mp (Quotient.exact heq)
      rcases hr with ⟨v, _, hv, hreach⟩
      have hva : H.a e₂ = v := congrArg Subtype.val (Sum.inl.inj hv)
      rw [← hc₁e, ← hc₂e, hva]
      exact Quotient.sound hreach
    · intro d hd
      obtain ⟨hdne, hnf, hnt⟩ := mem_filter.mp hd
      rcases (mem_filter.mp hdne).2 with ⟨e₁, he₁A1, rfl⟩
      cases e₁ with
      | inr u =>
        exfalso; exact hnf rfl
      | inl e' =>
        rcases mem_union.mp (mem_filter.mp he₁A1).2 with heB | heW
        · have haT : H.a e'.1 ∈ T := (mem_filter.mp (hBsub heB)).2.1
          let c := Quotient.mk (H.compSetoid B) (H.a e'.1)
          have hc_ne : c ∈ H.nonemptyComps B := mem_filter.mpr ⟨mem_univ _, e'.1, heB, rfl⟩
          have hc_noW : ∀ w ∈ traceEnds H T ι W, Quotient.mk (H.compSetoid B) w ≠ c := by
            intro w hw hwc
            rcases mem_image.mp hw with ⟨i, hiW, rfl⟩
            have hrB : H.reach B (H.a e'.1) (H.endIn T (ι i).1) := H.reach_symm (Quotient.exact hwc)
            have hr1 : H₁.reach A₁ (Sum.inl ⟨H.a e'.1, haT⟩) (Sum.inr (capGroup p i)) :=
              H₁.reach_trans (hreach_B_to_A1 haT (H.endIn_mem T (ι i).2) hrB) (hedge_W_reach i hiW)
            have hda : H₁.a (Sum.inl e') = Sum.inl ⟨H.a e'.1, haT⟩ := by dsimp only [H₁, capFour]; simp [haT]
            rw [hda] at hnf hnt
            cases hgb : capGroup p i <;> rw [hgb] at hr1
            · exact hnf (Quotient.sound (H₁.reach_symm hr1))
            · exact hnt (Quotient.sound (H₁.reach_symm hr1))
          refine ⟨c, mem_filter.mpr ⟨hc_ne, hc_noW⟩, ?_⟩
          set e₀ := (mem_filter.mp hc_ne).2.choose
          have he₀B : e₀ ∈ B := (mem_filter.mp hc_ne).2.choose_spec.1
          have hc₀ : Quotient.mk (H.compSetoid B) (H.a e₀) = c := (mem_filter.mp hc_ne).2.choose_spec.2
          have hda : H₁.a (Sum.inl e') = Sum.inl ⟨H.a e'.1, haT⟩ := by dsimp only [H₁, capFour]; simp [haT]
          rw [hda]
          exact Quotient.sound (hreach_B_to_A1 (mem_filter.mp (hBsub he₀B)).2.1 haT (Quotient.exact hc₀))
        · exfalso
          rcases mem_image.mp heW with ⟨i, hiW, hie⟩
          have hr_a : H₁.reach A₁ (H₁.a (Sum.inl e')) (Sum.inr (capGroup p i)) := by
            dsimp only [H₁, capFour]
            rcases H.other_not_mem_of_cut T (ι i).2 with ⟨haT, hbT, hEq⟩ | ⟨hbT, haT, hEq⟩
            · rw [hie] at haT hbT hEq
              simp only [haT, ↓reduceDIte]
              have hsub : (Sum.inl ⟨H.a e'.1, haT⟩ : Cap4V T) =
                  Sum.inl ⟨H.endIn T (ι i).1, H.endIn_mem T (ι i).2⟩ := by
                congr 1; exact Subtype.ext (hEq.symm.trans (congrArg (H.endIn T) hie.symm))
              rw [hsub]; exact hedge_W_reach i hiW
            · rw [hie] at haT hbT hEq
              simp only [haT, ↓reduceDIte]
              have hecut : e'.1 ∈ H.cut T := hie ▸ (ι i).2
              have hidx : ι.symm ⟨e'.1, hecut⟩ = i := by apply ι.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hie.symm
              rw [hidx]; exact Relation.ReflTransGen.refl
          cases hgb : capGroup p i <;> rw [hgb] at hr_a
          · exact hnf (Quotient.sound (H₁.reach_symm hr_a))
          · exact hnt (Quotient.sound (H₁.reach_symm hr_a))
  -- Step B: compute `capA1.card` according to `W.card ∈ {0, 2, 4}`!
  have hW_cases : W.card = 0 ∨ W.card = 2 ∨ W.card = 4 := by
    have hle : W.card ≤ 4 := by simpa using card_le_univ W
    rcases (mem_filter.mp hW).2 with ⟨k, hk⟩; omega
  rw [hsplit_card, hclosed_eq]
  rcases hW_cases with hW0 | hW2 | hW4
  · -- `|W| = 0`: `W = ∅`, both `Sum.inr false` and `Sum.inr true` are isolated in `A₁`, so `capA1 = ∅`!
    simp only [hW0, ↓reduceIte, add_zero]
    have hWemp : W = ∅ := card_eq_zero.mp hW0
    have hiso_cap : ∀ b : Bool, Sum.inr b ∈ H₁.isoSet A₁ := by
      intro b
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hstar heA1
      cases e with
      | inr u =>
        have h1 := (mem_filter.mp heA1).2; simp [A₁, liftCap4, hWemp] at h1
      | inl e' =>
        have h1 := (mem_filter.mp heA1).2
        simp only [A₁, liftCap4, hWemp, traceEdges, image_empty, union_empty] at h1
        have hins := (mem_filter.mp (hBsub h1)).2
        rw [H₁.mem_starAt] at hstar
        simp [H₁, capFour, hins.1, hins.2] at hstar
    have hcap0 : capA1 = ∅ := by
      ext c; simp only [capA1, mem_filter, notMem_empty, iff_false, not_and]
      intro hcne hcap
      rcases (mem_filter.mp hcne).2 with ⟨e, heA1, rfl⟩
      rcases hcap with hf | ht
      · have hEq := H₁.reach_eq_of_mem_isoSet (hiso_cap false) (Quotient.exact hf)
        have hmem : e ∈ H₁.starAt (Sum.inr false) ∩ A₁ :=
          mem_inter.mpr ⟨(H₁.mem_starAt _ _).mpr (Or.inl hEq.symm), heA1⟩
        rw [(mem_filter.mp (hiso_cap false)).2] at hmem; exact notMem_empty e hmem
      · have hEq := H₁.reach_eq_of_mem_isoSet (hiso_cap true) (Quotient.exact ht)
        have hmem : e ∈ H₁.starAt (Sum.inr true) ∩ A₁ :=
          mem_inter.mpr ⟨(H₁.mem_starAt _ _).mpr (Or.inl hEq.symm), heA1⟩
        rw [(mem_filter.mp (hiso_cap true)).2] at hmem; exact notMem_empty e hmem
    rw [hcap0, card_empty, add_zero]
  · -- `|W| = 2`: `capA1` has card 1!
    simp only [hW2, OfNat.ofNat_ne_zero, ↓reduceIte]
    obtain ⟨i, j, hij, hWij⟩ := card_eq_two.mp hW2
    have hiW : i ∈ W := hWij ▸ mem_insert_self i {j}
    have hjW : j ∈ W := hWij ▸ mem_insert_of_mem (mem_singleton_self j)
    have hrij : H₁.reach A₁ (Sum.inr (capGroup p i)) (Sum.inr (capGroup p j)) := by
      have hrB := reach_of_card_trace_two H hC h3 hno3 hT3 hTc3 hcut4 ι hW2 hB hiW hjW
      exact H₁.reach_trans (H₁.reach_symm (hedge_W_reach i hiW))
        (H₁.reach_trans (hreach_B_to_A1 (H.endIn_mem T (ι i).2) (H.endIn_mem T (ι j).2) hrB)
          (hedge_W_reach j hjW))
    have hgi_ne : Quotient.mk (H₁.compSetoid A₁) (Sum.inr (capGroup p i)) ∈ capA1 := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        Sum.inl ⟨(ι i).1, mem_union_right _ (ι i).2⟩,
        mem_filter.mpr ⟨mem_univ _, mem_union_right _ (mem_image.mpr ⟨i, hiW, rfl⟩)⟩, ?_⟩, ?_⟩
      · apply Quotient.sound
        change H₁.reach A₁ (H₁.a (Sum.inl ⟨(ι i).1, mem_union_right _ (ι i).2⟩)) (Sum.inr (capGroup p i))
        dsimp only [H₁, capFour]
        rcases H.other_not_mem_of_cut T (ι i).2 with ⟨haT, hbT, hEq⟩ | ⟨hbT, haT, hEq⟩
        · simp only [haT, ↓reduceDIte]
          have hsub : (Sum.inl ⟨H.a (ι i).1, haT⟩ : Cap4V T) =
              Sum.inl ⟨H.endIn T (ι i).1, H.endIn_mem T (ι i).2⟩ := by
            congr 1; exact Subtype.ext hEq.symm
          rw [hsub]; exact hedge_W_reach i hiW
        · simp only [haT, ↓reduceDIte]
          have hidx : ι.symm ⟨(ι i).1, (ι i).2⟩ = i := ι.symm_apply_apply i
          rw [hidx]; exact Relation.ReflTransGen.refl
      · cases capGroup p i <;> simp
    by_cases hsame : capGroup p i = capGroup p j
    · -- Both in the same cap vertex `b = capGroup p i`; the other cap vertex `!b` is isolated!
      have hcard_f : (W.filter fun k => capGroup p k = false).card % 2 = 0 := by
        rw [hWij]
        by_cases h : capGroup p i = false
        · have heq : ({i, j} : Finset (Fin 4)).filter (fun k => capGroup p k = false) = {i, j} := by
            ext k; simp only [mem_filter, mem_insert, mem_singleton]
            exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx.elim (fun r => r ▸ h) (fun r => r ▸ (hsame.symm.trans h))⟩⟩
          rw [heq, card_pair hij]
        · have heq : ({i, j} : Finset (Fin 4)).filter (fun k => capGroup p k = false) = ∅ := by
            ext k; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) hk <;> [exact h hk; exact h (hsame.trans hk)]
          rw [heq, card_empty]
      have hiso_other : Sum.inr (!capGroup p i) ∈ H₁.isoSet A₁ := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
        intro hstar heA1
        cases e with
        | inr u => have h1 := (mem_filter.mp heA1).2; omega
        | inl e' =>
          rcases mem_union.mp (mem_filter.mp heA1).2 with heB | heW
          · have hins := (mem_filter.mp (hBsub heB)).2
            rw [H₁.mem_starAt] at hstar; simp [H₁, capFour, hins.1, hins.2] at hstar
          · rcases mem_image.mp heW with ⟨k, hkW, hke⟩
            have hgk : capGroup p k = capGroup p i := by
              rw [hWij] at hkW; rcases mem_insert.mp hkW with rfl | hk'
              · rfl
              · rw [mem_singleton.mp hk']; exact hsame.symm
            rw [H₁.mem_starAt] at hstar
            dsimp only [H₁, capFour] at hstar
            rcases H.other_not_mem_of_cut T (ι k).2 with ⟨haT, hbT, _⟩ | ⟨hbT, haT, _⟩
            · rw [hke] at haT hbT
              simp only [haT, hbT, ↓reduceDIte, reduceCtorEq, Sum.inr.injEq, false_or] at hstar
              have hecut : e'.1 ∈ H.cut T := hke ▸ (ι k).2
              have hidx : ι.symm ⟨e'.1, hecut⟩ = k := by apply ι.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hke.symm
              rw [hidx, hgk] at hstar; cases capGroup p i <;> simp at hstar
            · rw [hke] at haT hbT
              simp only [haT, hbT, ↓reduceDIte, reduceCtorEq, Sum.inr.injEq, or_false] at hstar
              have hecut : e'.1 ∈ H.cut T := hke ▸ (ι k).2
              have hidx : ι.symm ⟨e'.1, hecut⟩ = k := by apply ι.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hke.symm
              rw [hidx, hgk] at hstar; cases capGroup p i <;> simp at hstar
      have hcap_eq : capA1 = {Quotient.mk (H₁.compSetoid A₁) (Sum.inr (capGroup p i))} := by
        ext c
        simp only [mem_singleton]
        constructor
        · intro hc
          obtain ⟨hcne, hcap⟩ := mem_filter.mp hc
          rcases (mem_filter.mp hcne).2 with ⟨e, heA1, rfl⟩
          have hnot_other : Quotient.mk (H₁.compSetoid A₁) (Sum.inr (!capGroup p i)) ≠
              Quotient.mk (H₁.compSetoid A₁) (H₁.a e) := by
            intro h
            have hEq := H₁.reach_eq_of_mem_isoSet hiso_other (Quotient.exact h)
            have hmem : e ∈ H₁.starAt (Sum.inr (!capGroup p i)) ∩ A₁ :=
              mem_inter.mpr ⟨(H₁.mem_starAt _ _).mpr (Or.inl hEq.symm), heA1⟩
            rw [(mem_filter.mp hiso_other).2] at hmem; exact notMem_empty e hmem
          cases hb : capGroup p i <;> rw [hb] at hnot_other <;> simp at hnot_other <;>
            rcases hcap with hf | ht
          · exact hf.symm
          · exact absurd ht hnot_other
          · exact absurd hf hnot_other
          · exact ht.symm
        · rintro rfl; exact hgi_ne
      rw [hcap_eq, card_singleton]
    · -- `capGroup p i ≠ capGroup p j`, so `Sum.inr false` and `Sum.inr true` are in the SAME component!
      have hft : Quotient.mk (H₁.compSetoid A₁) (Sum.inr false) =
          Quotient.mk (H₁.compSetoid A₁) (Sum.inr true) := by
        cases hgi : capGroup p i <;> cases hgj : capGroup p j <;> simp_all
        · exact Quotient.sound hrij
        · exact Quotient.sound (H₁.reach_symm hrij)
      have hcap_eq : capA1 = {Quotient.mk (H₁.compSetoid A₁) (Sum.inr false)} := by
        ext c; simp only [mem_singleton]
        constructor
        · intro hc
          rcases (mem_filter.mp hc).2 with hf | ht
          · exact hf.symm
          · exact ht.symm.trans hft.symm
        · rintro rfl
          cases hgi : capGroup p i
          · exact hgi ▸ hgi_ne
          · rw [hft]; exact hgi ▸ hgi_ne
      rw [hcap_eq, card_singleton]
  · -- `|W| = 4`, so `W = Finset.univ`!
    simp only [hW4, OfNat.ofNat_ne_zero, (by decide : 4 ≠ 2), ↓reduceIte]
    have hWuniv : W = Finset.univ := eq_univ_of_card W (by simpa using hW4)
    subst hWuniv
    -- The link edge `Sum.inr ()` is NOT in `A₁` (since `card_capGroup_false p = 2`, even!).
    have hlink_not : Sum.inr () ∉ A₁ := by
      simp [A₁, liftCap4, card_capGroup_false p]
    -- Both `Sum.inr false` and `Sum.inr true` are in `capA1`!
    have hmem_cap : ∀ b : Bool, Quotient.mk (H₁.compSetoid A₁) (Sum.inr b) ∈ capA1 := by
      intro b
      have hex : ∃ i : Fin 4, capGroup p i = b := by
        have hpos : 0 < (Finset.univ.filter fun i : Fin 4 => capGroup p i = b).card := by
          cases b <;> [rw [card_capGroup_false]; rw [card_capGroup_true]] <;> omega
        obtain ⟨i, hi⟩ := card_pos.mp hpos
        exact ⟨i, (mem_filter.mp hi).2⟩
      obtain ⟨i, hgi⟩ := hex
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        Sum.inl ⟨(ι i).1, mem_union_right _ (ι i).2⟩,
        mem_filter.mpr ⟨mem_univ _, mem_union_right _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩)⟩, ?_⟩, ?_⟩
      · apply Quotient.sound
        change H₁.reach A₁ (H₁.a (Sum.inl ⟨(ι i).1, mem_union_right _ (ι i).2⟩)) (Sum.inr b)
        dsimp only [H₁, capFour]
        rcases H.other_not_mem_of_cut T (ι i).2 with ⟨haT, hbT, hEq⟩ | ⟨hbT, haT, hEq⟩
        · simp only [haT, ↓reduceDIte]
          have hsub : (Sum.inl ⟨H.a (ι i).1, haT⟩ : Cap4V T) =
              Sum.inl ⟨H.endIn T (ι i).1, H.endIn_mem T (ι i).2⟩ := by
            congr 1; exact Subtype.ext hEq.symm
          rw [hsub, ← hgi]; exact hedge_W_reach i (mem_univ i)
        · simp only [haT, ↓reduceDIte]
          have hidx : ι.symm ⟨(ι i).1, (ι i).2⟩ = i := ι.symm_apply_apply i
          rw [hidx, hgi]; exact Relation.ReflTransGen.refl
      · cases b <;> simp
    have hcap_eq : capA1 = {Quotient.mk (H₁.compSetoid A₁) (Sum.inr false),
        Quotient.mk (H₁.compSetoid A₁) (Sum.inr true)} := by
      ext c; simp only [mem_insert, mem_singleton]
      constructor
      · intro hc; rcases (mem_filter.mp hc).2 with hf | ht <;> [exact Or.inl hf.symm; exact Or.inr ht.symm]
      · rintro (rfl | rfl) <;> [exact hmem_cap false; exact hmem_cap true]
    -- `capA1.card = 2` iff `Sum.inr false` and `Sum.inr true` are NOT reachable in `A₁`,
    -- which happens iff `shorePairing H T ι B = p`!
    have hspec := shorePairing_spec H hC h3 hno3 hT3 hTc3 hcut4 ι hB
    have hreach_ft_iff : H₁.reach A₁ (Sum.inr false) (Sum.inr true) ↔ shorePairing H T ι B ≠ p := by
      constructor
      · -- If `shorePairing = p`, define a coloring `color : Cap4V T → Bool` constant on edges of `A₁`
        -- separating `Sum.inr false` from `Sum.inr true`!
        intro hrf hp_eq
        let color (z : Cap4V T) : Bool := match z with
          | Sum.inr b => b
          | Sum.inl x =>
            if H.reach B x.1 (H.endIn T (ι 0).1) ∨ H.reach B x.1 (H.endIn T (ι (capPartner p)).1)
            then false else true
        have hconst : ∀ {z₁ z₂ : Cap4V T}, H₁.adjIn A₁ z₁ z₂ → color z₁ = color z₂ := by
          intro z₁ z₂ hadj
          rcases hadj with ⟨e, heA1, hpair⟩
          cases e with
          | inr u => cases u; exact absurd heA1 hlink_not
          | inl e' =>
            rcases mem_union.mp (mem_filter.mp heA1).2 with heB | heW
            · have hins := (mem_filter.mp (hBsub heB)).2
              dsimp only [H₁, capFour] at hpair
              simp only [hins.1, hins.2, ↓reduceDIte] at hpair
              have hrab : H.reach B (H.a e'.1) (H.b e'.1) :=
                Relation.ReflTransGen.single ⟨e'.1, heB, Or.inl ⟨rfl, rfl⟩⟩
              have hcol_ab : color (Sum.inl ⟨H.a e'.1, hins.1⟩) = color (Sum.inl ⟨H.b e'.1, hins.2⟩) := by
                dsimp only [color]
                have hiff : (H.reach B (H.a e'.1) (H.endIn T (ι 0).1) ∨
                             H.reach B (H.a e'.1) (H.endIn T (ι (capPartner p)).1)) ↔
                            (H.reach B (H.b e'.1) (H.endIn T (ι 0).1) ∨
                             H.reach B (H.b e'.1) (H.endIn T (ι (capPartner p)).1)) := by
                  constructor
                  · rintro (h | h) <;> [exact Or.inl (H.reach_trans (H.reach_symm hrab) h);
                                        exact Or.inr (H.reach_trans (H.reach_symm hrab) h)]
                  · rintro (h | h) <;> [exact Or.inl (H.reach_trans hrab h);
                                        exact Or.inr (H.reach_trans hrab h)]
                simp [hiff]
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hcol_ab
              · exact hcol_ab.symm
            · rcases mem_image.mp heW with ⟨i, _, hie⟩
              have hcol_i : color (Sum.inl ⟨H.endIn T (ι i).1, H.endIn_mem T (ι i).2⟩) = capGroup p i := by
                dsimp only [color]
                have h0 : H.reach B (H.endIn T (ι i).1) (H.endIn T (ι 0).1) ↔ capGroup p i = false := by
                  rw [hspec i 0, hp_eq, capGroup_zero]
                have hp' : H.reach B (H.endIn T (ι i).1) (H.endIn T (ι (capPartner p)).1) ↔ capGroup p i = false := by
                  rw [hspec i (capPartner p), hp_eq, capGroup_capPartner]
                by_cases hgi : capGroup p i = false
                · rw [ite_eq_left_iff.mpr (fun h => absurd (Or.inl (h0.mpr hgi)) h), hgi]
                · rw [ite_eq_right_iff.mpr (fun h => by rw [h0, hp'] at h; rcases h with h | h <;> exact absurd h hgi)]
                  cases h : capGroup p i <;> simp_all
              dsimp only [H₁, capFour] at hpair
              rcases H.other_not_mem_of_cut T (ι i).2 with ⟨haT, hbT, hEq⟩ | ⟨hbT, haT, hEq⟩
              · rw [hie] at haT hbT hEq
                simp only [haT, hbT, ↓reduceDIte] at hpair
                have hecut : e'.1 ∈ H.cut T := hie ▸ (ι i).2
                have hidx : ι.symm ⟨e'.1, hecut⟩ = i := by apply ι.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hie.symm
                rw [hidx] at hpair
                have hsub : Sum.inl ⟨H.a e'.1, haT⟩ = (Sum.inl ⟨H.endIn T (ι i).1, H.endIn_mem T (ι i).2⟩ : Cap4V T) := by
                  congr 1; exact Subtype.ext (hEq.symm.trans (congrArg (H.endIn T) hie.symm))
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [hsub]; exact hcol_i
                · rw [hsub]; exact hcol_i.symm
              · rw [hie] at haT hbT hEq
                simp only [haT, hbT, ↓reduceDIte] at hpair
                have hecut : e'.1 ∈ H.cut T := hie ▸ (ι i).2
                have hidx : ι.symm ⟨e'.1, hecut⟩ = i := by apply ι.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hie.symm
                rw [hidx] at hpair
                have hsub : Sum.inl ⟨H.b e'.1, hbT⟩ = (Sum.inl ⟨H.endIn T (ι i).1, H.endIn_mem T (ι i).2⟩ : Cap4V T) := by
                  congr 1; exact Subtype.ext (hEq.symm.trans (congrArg (H.endIn T) hie.symm))
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [hsub]; exact hcol_i.symm
                · rw [hsub]; exact hcol_i
        have hpres : ∀ {z₁ z₂ : Cap4V T}, H₁.reach A₁ z₁ z₂ → color z₁ = color z₂ := by
          intro z₁ z₂ hr
          induction hr with
          | refl => rfl
          | @tail y z _ hyz ih => exact ih.trans (hconst hyz)
        have := hpres hrf
        simp [color] at this
      · -- If `shorePairing ≠ p`, then `j = capPartner (shorePairing)` has `capGroup p j = true`,
        -- while `capGroup p 0 = false`, and `end 0` reaches `end j` in `B`!
        intro hne
        let j := capPartner (shorePairing H T ι B)
        have hgj : capGroup p j = true := by
          dsimp only [j]
          generalize shorePairing H T ι B = q at hne ⊢
          fin_cases p <;> fin_cases q <;> simp_all [capGroup, capPartner]
        have hr0j : H.reach B (H.endIn T (ι 0).1) (H.endIn T (ι j).1) := by
          rw [hspec 0 j, capGroup_zero]
          dsimp only [j]; generalize shorePairing H T ι B = q; fin_cases q <;> rfl
        have h0f := hedge_W_reach 0 (mem_univ 0)
        rw [capGroup_zero] at h0f
        have hjt := hedge_W_reach j (mem_univ j)
        rw [hgj] at hjt
        exact H₁.reach_trans (H₁.reach_symm h0f)
          (H₁.reach_trans (hreach_B_to_A1 (H.endIn_mem T (ι 0).2) (H.endIn_mem T (ι j).2) hr0j) hjt)
    rw [hcap_eq]
    by_cases hpeq : shorePairing H T ι B = p
    · simp only [hpeq, ↓reduceIte]
      have hne_q : Quotient.mk (H₁.compSetoid A₁) (Sum.inr false) ≠
          Quotient.mk (H₁.compSetoid A₁) (Sum.inr true) := fun h =>
        (hreach_ft_iff.mp (Quotient.exact h)) hpeq
      rw [card_pair hne_q]
    · simp only [hpeq, ↓reduceIte, add_zero]
      have heq_q : Quotient.mk (H₁.compSetoid A₁) (Sum.inr false) =
          Quotient.mk (H₁.compSetoid A₁) (Sum.inr true) :=
        Quotient.sound (hreach_ft_iff.mpr hpeq)
      rw [heq_q, pair_eq_singleton, card_singleton]

/-- Pointwise `cPlus` of `H` for any even trace `W`, `B₁ ∈ shoreFiber S W`, `B₂ ∈ shoreFiber Sᶜ W`! -/
lemma cPlus_H_four_cut_eq (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {S : Finset V}
    (hS3 : 3 ≤ S.card) (hSc3 : 3 ≤ Sᶜ.card) (hcut4 : (H.cut S).card = 4)
    (ι : Fin 4 ≃ {e : E // e ∈ H.cut S})
    (ιc : Fin 4 ≃ {e : E // e ∈ H.cut Sᶜ})
    (hι : ∀ i, (ιc i).1 = (ι i).1)
    {W : Finset (Fin 4)} (hW : W ∈ evenFin4)
    {B₁ : Finset E} (hB₁ : B₁ ∈ shoreFiber H S ι W)
    {B₂ : Finset E} (hB₂ : B₂ ∈ shoreFiber H Sᶜ ιc W) :
    H.cPlus (B₁ ∪ B₂ ∪ traceEdges H S ι W) =
      closedInShore H S ι W B₁ + closedInShore H Sᶜ ιc W B₂ +
      if W.card = 0 then 0
      else if W.card = 2 then 1
      else 1 + if shorePairing H S ι B₁ = shorePairing H Sᶜ ιc B₂ then 1 else 0 := by
  let A := B₁ ∪ B₂ ∪ traceEdges H S ι W
  obtain ⟨hB₁sub, hB₁T⟩ := (mem_filter.mp hB₁).2
  obtain ⟨hB₂sub, hB₂T⟩ := (mem_filter.mp hB₂).2
  have hSc_cut4 : (H.cut Sᶜ).card = 4 := by rwa [H.cut_compl]
  have hScc3 : 3 ≤ (Sᶜ)ᶜ.card := by simpa using hS3
  have htrace_eq : traceEdges H Sᶜ ιc W = traceEdges H S ι W := by ext e; simp [traceEdges, hι]
  -- Every vertex `u ∈ T` (for `T = S` or `T = Sᶜ`) with no `B_T`-path to `traceEnds T W` has
  -- `H.reach A u z ↔ H.reach B_T u z`!
  have hno_escape_side : ∀ (T : Finset V) (ιT : Fin 4 ≃ {e : E // e ∈ H.cut T})
      (BT BO : Finset E) (hBTsub : BT ⊆ H.inside T) (hBOsub : BO ⊆ H.inside Tᶜ)
      (hA_eq : A = BT ∪ BO ∪ traceEdges H T ιT W)
      {u : V} (hu : u ∈ T),
      (∀ w ∈ traceEnds H T ιT W, ¬ H.reach BT u w) →
      ∀ z : V, H.reach A u z ↔ H.reach BT u z := by
    intro T ιT BT BO hBTsub hBOsub hA_eq u hu hno z
    constructor
    · intro hr
      induction hr with
      | refl => exact H.reach_refl BT u
      | @tail y z' _ hyz ih =>
        have hyT : y ∈ T := by
          -- Every edge of `BT` stays in `T`, so `u ∈ T` and `H.reach BT u y` implies `y ∈ T`!
          have hstay : ∀ {p q}, H.reach BT p q → p ∈ T → q ∈ T := by
            intro p q h
            induction h with
            | refl => exact id
            | @tail a b _ hab ih' =>
              intro hp
              rcases hab with ⟨e, heBT, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact (mem_filter.mp (hBTsub heBT)).2.2
              · exact (mem_filter.mp (hBTsub heBT)).2.1
          exact hstay ih hu
        rcases hyz with ⟨e, heA, hpair⟩
        rw [hA_eq] at heA
        rcases mem_union.mp heA with h12 | heW
        · rcases mem_union.mp h12 with heBT | heBO
          · exact H.reach_trans ih (Relation.ReflTransGen.single ⟨e, heBT, hpair⟩)
          · exfalso
            have hins := (mem_filter.mp (hBOsub heBO)).2
            rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact (mem_compl.mp hins.1) hyT
            · exact (mem_compl.mp hins.2) hyT
        · exfalso
          rcases mem_image.mp heW with ⟨i, hiW, rfl⟩
          have hyeq : y = H.endIn T (ιT i).1 := by
            rcases H.other_not_mem_of_cut T (ιT i).2 with ⟨haT, hbT, hEq⟩ | ⟨hbT, haT, hEq⟩
            · rw [hEq]; rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · rfl
              · exact absurd hyT hbT
            · rw [hEq]; rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact absurd hyT haT
              · rfl
          exact hno (H.endIn T (ιT i).1) (mem_image.mpr ⟨i, hiW, rfl⟩) (hyeq ▸ ih)
    · intro hr
      exact H.reach_mono (by rw [hA_eq]; exact subset_union_left.trans subset_union_left) hr
  -- Also every cut edge `(ι i).1` for `i ∈ W` connects `endIn S (ι i)` to `endIn Sᶜ (ιc i)` in `A`!
  have hedge_W_cross : ∀ i ∈ W,
      H.reach A (H.endIn S (ι i).1) (H.endIn Sᶜ (ιc i).1) := by
    intro i hiW
    have heA : (ι i).1 ∈ A := mem_union_right _ (mem_image.mpr ⟨i, hiW, rfl⟩)
    rw [hι i]
    rcases H.other_not_mem_of_cut S (ι i).2 with ⟨haS, hbS, hEq⟩ | ⟨hbS, haS, hEq⟩
    · have hEq' : H.endIn Sᶜ (ι i).1 = H.b (ι i).1 := by simp [endIn, mem_compl.mpr hbS, haS]
      rw [hEq, hEq']
      exact Relation.ReflTransGen.single ⟨(ι i).1, heA, Or.inl ⟨rfl, rfl⟩⟩
    · have hEq' : H.endIn Sᶜ (ι i).1 = H.a (ι i).1 := by simp [endIn, mem_compl.mpr haS, hbS]
      rw [hEq, hEq']
      exact Relation.ReflTransGen.single ⟨(ι i).1, heA, Or.inr ⟨rfl, rfl⟩⟩
  -- Partition `H.nonemptyComps A` into:
  -- 1. `crossA`: components meeting `traceEnds H S ι W`,
  -- 2. `closedS`: components not meeting `traceEnds H S ι W` that have an edge in `B₁`,
  -- 3. `closedSc`: components not meeting `traceEnds H S ι W` that have an edge in `B₂`.
  let crossA := (H.nonemptyComps A).filter fun c =>
    ∃ i ∈ W, Quotient.mk (H.compSetoid A) (H.endIn S (ι i).1) = c
  let closedS := (H.nonemptyComps A).filter fun c =>
    (∀ i ∈ W, Quotient.mk (H.compSetoid A) (H.endIn S (ι i).1) ≠ c) ∧
    ∃ e ∈ B₁, Quotient.mk (H.compSetoid A) (H.a e) = c
  let closedSc := (H.nonemptyComps A).filter fun c =>
    (∀ i ∈ W, Quotient.mk (H.compSetoid A) (H.endIn S (ι i).1) ≠ c) ∧
    ∃ e ∈ B₂, Quotient.mk (H.compSetoid A) (H.a e) = c
  have hB1_to_A : B₁ ⊆ A := subset_union_left.trans subset_union_left
  have hB2_to_A : B₂ ⊆ A := subset_union_right.trans subset_union_left
  -- Any component in `closedS` cannot reach `Sᶜ`, so `closedS` and `closedSc` are disjoint!
  have hdisj_SSc : Disjoint closedS closedSc := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    obtain ⟨_, hnoW, e₁, he₁B1, rfl⟩ := mem_filter.mp h1
    obtain ⟨_, _, e₂, he₂B2, heq⟩ := mem_filter.mp h2
    have ha1S : H.a e₁ ∈ S := (mem_filter.mp (hB₁sub he₁B1)).2.1
    have hno1 : ∀ w ∈ traceEnds H S ι W, ¬ H.reach B₁ (H.a e₁) w := fun w hw hr => by
      rcases mem_image.mp hw with ⟨i, hiW, rfl⟩
      exact hnoW i hiW (Quotient.sound (H.reach_mono hB1_to_A (H.reach_symm hr)))
    have hrB1 : H.reach B₁ (H.a e₁) (H.a e₂) :=
      (hno_escape_side S ι B₁ B₂ hB₁sub hB₂sub rfl ha1S hno1 _).mp (H.reach_symm (Quotient.exact heq))
    -- Every vertex reachable in `B₁` from `S` stays in `S`!
    have hstay : ∀ {p q}, H.reach B₁ p q → p ∈ S → q ∈ S := by
      intro p q h; induction h with
      | refl => exact id
      | @tail _ _ _ hab _ =>
        intro _; rcases hab with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (mem_filter.mp (hB₁sub he)).2.2
        · exact (mem_filter.mp (hB₁sub he)).2.1
    exact (mem_compl.mp (mem_filter.mp (hB₂sub he₂B2)).2.1) (hstay hrB1 ha1S)
  have hdisj_crS : Disjoint crossA closedS := by
    rw [Finset.disjoint_left]; intro c h1 h2
    rcases (mem_filter.mp h1).2 with ⟨i, hiW, rfl⟩
    exact (mem_filter.mp h2).2.1 i hiW rfl
  have hdisj_crSc : Disjoint crossA closedSc := by
    rw [Finset.disjoint_left]; intro c h1 h2
    rcases (mem_filter.mp h1).2 with ⟨i, hiW, rfl⟩
    exact (mem_filter.mp h2).2.1 i hiW rfl
  have hunion_all : closedS ∪ closedSc ∪ crossA = H.nonemptyComps A := by
    ext c
    simp only [mem_union, closedS, closedSc, crossA, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hc
      by_cases hcr : ∃ i ∈ W, Quotient.mk (H.compSetoid A) (H.endIn S (ι i).1) = c
      · exact Or.inr ⟨hc, hcr⟩
      · push Not at hcr
        rcases (mem_filter.mp hc).2 with ⟨e, heA, rfl⟩
        rcases mem_union.mp heA with h12 | heW
        · rcases mem_union.mp h12 with he1 | he2
          · exact Or.inl (Or.inl ⟨hc, hcr, e, he1, rfl⟩)
          · exact Or.inl (Or.inr ⟨hc, hcr, e, he2, rfl⟩)
        · exfalso
          rcases mem_image.mp heW with ⟨i, hiW, rfl⟩
          apply hcr i hiW
          apply Quotient.sound
          rcases H.other_not_mem_of_cut S (ι i).2 with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
          · rw [hEq]
          · rw [hEq]; exact Relation.ReflTransGen.single ⟨(ι i).1, heA, Or.inr ⟨rfl, rfl⟩⟩
  have hsplit : H.cPlus A = closedS.card + closedSc.card + crossA.card := by
    unfold cPlus
    rw [← hunion_all, card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_crS.symm, hdisj_crSc.symm⟩),
        card_union_of_disjoint hdisj_SSc]
  -- Bijection `closedS.card = closedInShore H S ι W B₁` and `closedSc.card = closedInShore H Sᶜ ιc W B₂`!
  have hclosedS_eq : closedS.card = closedInShore H S ι W B₁ := by
    unfold closedInShore
    refine (Finset.card_bij
      (fun c hc =>
        let e := (mem_filter.mp (mem_filter.mp hc).1).2.choose
        Quotient.mk (H.compSetoid A) (H.a e)) ?_ ?_ ?_).symm
    · intro c hc
      obtain ⟨hcne, hnoW⟩ := mem_filter.mp hc
      set e := (mem_filter.mp hcne).2.choose
      have heB1 : e ∈ B₁ := (mem_filter.mp hcne).2.choose_spec.1
      have hce : Quotient.mk (H.compSetoid B₁) (H.a e) = c := (mem_filter.mp hcne).2.choose_spec.2
      have haS : H.a e ∈ S := (mem_filter.mp (hB₁sub heB1)).2.1
      have hno_a : ∀ w ∈ traceEnds H S ι W, ¬ H.reach B₁ (H.a e) w := fun w hw hr =>
        hnoW w hw ((Quotient.sound (H.reach_symm hr)).trans hce)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, e, hB1_to_A heB1, rfl⟩,
        fun i hiW h => hno_a _ (mem_image.mpr ⟨i, hiW, rfl⟩)
          ((hno_escape_side S ι B₁ B₂ hB₁sub hB₂sub rfl haS hno_a _).mp (H.reach_symm (Quotient.exact h))),
        e, heB1, rfl⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨hc₁ne, hnoW₁⟩ := mem_filter.mp hc₁
      obtain ⟨hc₂ne, _⟩ := mem_filter.mp hc₂
      set e₁ := (mem_filter.mp hc₁ne).2.choose
      have he₁B1 : e₁ ∈ B₁ := (mem_filter.mp hc₁ne).2.choose_spec.1
      have hc₁e : Quotient.mk (H.compSetoid B₁) (H.a e₁) = c₁ := (mem_filter.mp hc₁ne).2.choose_spec.2
      set e₂ := (mem_filter.mp hc₂ne).2.choose
      have hc₂e : Quotient.mk (H.compSetoid B₁) (H.a e₂) = c₂ := (mem_filter.mp hc₂ne).2.choose_spec.2
      have ha₁S : H.a e₁ ∈ S := (mem_filter.mp (hB₁sub he₁B1)).2.1
      have hno_a1 : ∀ w ∈ traceEnds H S ι W, ¬ H.reach B₁ (H.a e₁) w := fun w hw hr =>
        hnoW₁ w hw ((Quotient.sound (H.reach_symm hr)).trans hc₁e)
      rw [← hc₁e, ← hc₂e]
      exact Quotient.sound ((hno_escape_side S ι B₁ B₂ hB₁sub hB₂sub rfl ha₁S hno_a1 _).mp (Quotient.exact heq))
    · intro d hd
      obtain ⟨_, hnoW, e, heB1, rfl⟩ := mem_filter.mp hd
      let c := Quotient.mk (H.compSetoid B₁) (H.a e)
      have hc_ne : c ∈ H.nonemptyComps B₁ := mem_filter.mpr ⟨mem_univ _, e, heB1, rfl⟩
      have hc_noW : ∀ w ∈ traceEnds H S ι W, Quotient.mk (H.compSetoid B₁) w ≠ c := by
        intro w hw hwc
        rcases mem_image.mp hw with ⟨i, hiW, rfl⟩
        exact hnoW i hiW (Quotient.sound (H.reach_mono hB1_to_A (Quotient.exact hwc)))
      refine ⟨c, mem_filter.mpr ⟨hc_ne, hc_noW⟩, ?_⟩
      set e₀ := (mem_filter.mp hc_ne).2.choose
      have hc₀ : Quotient.mk (H.compSetoid B₁) (H.a e₀) = c := (mem_filter.mp hc_ne).2.choose_spec.2
      exact Quotient.sound (H.reach_mono hB1_to_A (Quotient.exact hc₀))
  have hclosedSc_eq : closedSc.card = closedInShore H Sᶜ ιc W B₂ := by
    have hA_eq2 : A = B₂ ∪ B₁ ∪ traceEdges H Sᶜ ιc W := by
      dsimp only [A]; rw [htrace_eq, union_comm B₁ B₂]
    have hB1sub' : B₁ ⊆ H.inside (Sᶜ)ᶜ := by simpa using hB₁sub
    unfold closedInShore
    refine (Finset.card_bij
      (fun c hc =>
        let e := (mem_filter.mp (mem_filter.mp hc).1).2.choose
        Quotient.mk (H.compSetoid A) (H.a e)) ?_ ?_ ?_).symm
    · intro c hc
      obtain ⟨hcne, hnoW⟩ := mem_filter.mp hc
      set e := (mem_filter.mp hcne).2.choose
      have heB2 : e ∈ B₂ := (mem_filter.mp hcne).2.choose_spec.1
      have hce : Quotient.mk (H.compSetoid B₂) (H.a e) = c := (mem_filter.mp hcne).2.choose_spec.2
      have haSc : H.a e ∈ Sᶜ := (mem_filter.mp (hB₂sub heB2)).2.1
      have hno_a : ∀ w ∈ traceEnds H Sᶜ ιc W, ¬ H.reach B₂ (H.a e) w := fun w hw hr =>
        hnoW w hw ((Quotient.sound (H.reach_symm hr)).trans hce)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, e, hB2_to_A heB2, rfl⟩,
        fun i hiW h => hno_a _ (mem_image.mpr ⟨i, hiW, rfl⟩)
          ((hno_escape_side Sᶜ ιc B₂ B₁ hB₂sub hB1sub' hA_eq2 haSc hno_a _).mp
            (H.reach_trans (H.reach_symm (Quotient.exact h)) (hedge_W_cross i hiW))),
        e, heB2, rfl⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨hc₁ne, hnoW₁⟩ := mem_filter.mp hc₁
      obtain ⟨hc₂ne, _⟩ := mem_filter.mp hc₂
      set e₁ := (mem_filter.mp hc₁ne).2.choose
      have he₁B2 : e₁ ∈ B₂ := (mem_filter.mp hc₁ne).2.choose_spec.1
      have hc₁e : Quotient.mk (H.compSetoid B₂) (H.a e₁) = c₁ := (mem_filter.mp hc₁ne).2.choose_spec.2
      set e₂ := (mem_filter.mp hc₂ne).2.choose
      have hc₂e : Quotient.mk (H.compSetoid B₂) (H.a e₂) = c₂ := (mem_filter.mp hc₂ne).2.choose_spec.2
      have ha₁Sc : H.a e₁ ∈ Sᶜ := (mem_filter.mp (hB₂sub he₁B2)).2.1
      have hno_a1 : ∀ w ∈ traceEnds H Sᶜ ιc W, ¬ H.reach B₂ (H.a e₁) w := fun w hw hr =>
        hnoW₁ w hw ((Quotient.sound (H.reach_symm hr)).trans hc₁e)
      rw [← hc₁e, ← hc₂e]
      exact Quotient.sound ((hno_escape_side Sᶜ ιc B₂ B₁ hB₂sub hB1sub' hA_eq2 ha₁Sc hno_a1 _).mp (Quotient.exact heq))
    · intro d hd
      obtain ⟨_, hnoW, e, heB2, rfl⟩ := mem_filter.mp hd
      let c := Quotient.mk (H.compSetoid B₂) (H.a e)
      have hc_ne : c ∈ H.nonemptyComps B₂ := mem_filter.mpr ⟨mem_univ _, e, heB2, rfl⟩
      have hc_noW : ∀ w ∈ traceEnds H Sᶜ ιc W, Quotient.mk (H.compSetoid B₂) w ≠ c := by
        intro w hw hwc
        rcases mem_image.mp hw with ⟨i, hiW, rfl⟩
        exact hnoW i hiW (Quotient.sound (H.reach_trans (hedge_W_cross i hiW) (H.reach_mono hB2_to_A (Quotient.exact hwc))))
      refine ⟨c, mem_filter.mpr ⟨hc_ne, hc_noW⟩, ?_⟩
      set e₀ := (mem_filter.mp hc_ne).2.choose
      have hc₀ : Quotient.mk (H.compSetoid B₂) (H.a e₀) = c := (mem_filter.mp hc_ne).2.choose_spec.2
      exact Quotient.sound (H.reach_mono hB2_to_A (Quotient.exact hc₀))
  -- Now compute `crossA.card` for `|W| ∈ {0, 2, 4}`!
  have hW_cases : W.card = 0 ∨ W.card = 2 ∨ W.card = 4 := by
    have hle : W.card ≤ 4 := by simpa using card_le_univ W
    rcases (mem_filter.mp hW).2 with ⟨k, hk⟩; omega
  rw [hsplit, hclosedS_eq, hclosedSc_eq]
  rcases hW_cases with hW0 | hW2 | hW4
  · simp only [hW0, ↓reduceIte, add_zero]
    have hWemp : W = ∅ := card_eq_zero.mp hW0
    have hcr0 : crossA = ∅ := by ext c; simp [crossA, hWemp]
    rw [hcr0, card_empty, add_zero]
  · simp only [hW2, OfNat.ofNat_ne_zero, ↓reduceIte]
    obtain ⟨i, j, hij, hWij⟩ := card_eq_two.mp hW2
    have hiW : i ∈ W := hWij ▸ mem_insert_self i {j}
    have hjW : j ∈ W := hWij ▸ mem_insert_of_mem (mem_singleton_self j)
    have hrB1 := reach_of_card_trace_two H hC h3 hno3 hS3 hSc3 hcut4 ι hW2 hB₁ hiW hjW
    have hrij : Quotient.mk (H.compSetoid A) (H.endIn S (ι i).1) =
        Quotient.mk (H.compSetoid A) (H.endIn S (ι j).1) :=
      Quotient.sound (H.reach_mono hB1_to_A hrB1)
    have hmem_i : Quotient.mk (H.compSetoid A) (H.endIn S (ι i).1) ∈ crossA := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (ι i).1,
        mem_union_right _ (mem_image.mpr ⟨i, hiW, rfl⟩), ?_⟩, i, hiW, rfl⟩
      apply Quotient.sound
      rcases H.other_not_mem_of_cut S (ι i).2 with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
      · rw [hEq]
      · rw [hEq]; exact Relation.ReflTransGen.single ⟨(ι i).1, mem_union_right _ (mem_image.mpr ⟨i, hiW, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
    have hcr_eq : crossA = {Quotient.mk (H.compSetoid A) (H.endIn S (ι i).1)} := by
      ext c; simp only [mem_singleton]
      constructor
      · intro hc
        rcases (mem_filter.mp hc).2 with ⟨k, hkW, rfl⟩
        rw [hWij] at hkW
        rcases mem_insert.mp hkW with rfl | hk'
        · rfl
        · rw [mem_singleton.mp hk']; exact hrij.symm
      · rintro rfl; exact hmem_i
    rw [hcr_eq, card_singleton]
  · simp only [hW4, OfNat.ofNat_ne_zero, (by decide : 4 ≠ 2), ↓reduceIte]
    have hWuniv : W = Finset.univ := eq_univ_of_card W (by simpa using hW4)
    subst hWuniv
    have hspec1 := shorePairing_spec H hC h3 hno3 hS3 hSc3 hcut4 ι hB₁
    have hspec2 := shorePairing_spec H hC h3 hno3 hSc3 hScc3 hSc_cut4 ιc hB₂
    let p₁ := shorePairing H S ι B₁
    let p₂ := shorePairing H Sᶜ ιc B₂
    -- Pick an index `k` with `capGroup p₁ k = true` (outside `{0, capPartner p₁}`).
    have hex_k : ∃ k : Fin 4, capGroup p₁ k = true := by
      have hpos : 0 < (Finset.univ.filter fun i : Fin 4 => capGroup p₁ i = true).card := by
        rw [card_capGroup_true]; omega
      obtain ⟨k, hk⟩ := card_pos.mp hpos; exact ⟨k, (mem_filter.mp hk).2⟩
    obtain ⟨k, hgk⟩ := hex_k
    have hmem_all : ∀ i : Fin 4, Quotient.mk (H.compSetoid A) (H.endIn S (ι i).1) ∈ crossA := by
      intro i
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (ι i).1,
        mem_union_right _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩), ?_⟩, i, mem_univ i, rfl⟩
      apply Quotient.sound
      rcases H.other_not_mem_of_cut S (ι i).2 with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
      · rw [hEq]
      · rw [hEq]; exact Relation.ReflTransGen.single ⟨(ι i).1, mem_union_right _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
    have hcr_eq : crossA = {Quotient.mk (H.compSetoid A) (H.endIn S (ι 0).1),
        Quotient.mk (H.compSetoid A) (H.endIn S (ι k).1)} := by
      ext c; simp only [mem_insert, mem_singleton]
      constructor
      · intro hc
        rcases (mem_filter.mp hc).2 with ⟨i, _, rfl⟩
        cases hgi : capGroup p₁ i
        · left
          apply Quotient.sound
          exact H.reach_mono hB1_to_A ((hspec1 i 0).mpr (by rw [hgi, capGroup_zero]))
        · right
          apply Quotient.sound
          exact H.reach_mono hB1_to_A ((hspec1 i k).mpr (by rw [hgi, hgk]))
      · rintro (rfl | rfl) <;> [exact hmem_all 0; exact hmem_all k]
    -- `endIn S (ι 0)` reaches `endIn S (ι k)` in `A` iff `p₁ ≠ p₂`!
    have hreach_0k_iff : H.reach A (H.endIn S (ι 0).1) (H.endIn S (ι k).1) ↔ p₁ ≠ p₂ := by
      constructor
      · -- If `p₁ = p₂`, color vertices by whether they reach `{end 0, end (partner p₁)}` in their shore!
        intro hr hp_eq
        let color (v : V) : Bool :=
          if v ∈ S then
            if H.reach B₁ v (H.endIn S (ι 0).1) ∨ H.reach B₁ v (H.endIn S (ι (capPartner p₁)).1)
            then false else true
          else
            if H.reach B₂ v (H.endIn Sᶜ (ιc 0).1) ∨ H.reach B₂ v (H.endIn Sᶜ (ιc (capPartner p₁)).1)
            then false else true
        have hconst : ∀ {u v : V}, H.adjIn A u v → color u = color v := by
          intro u v hadj
          rcases hadj with ⟨e, heA, hpair⟩
          rcases mem_union.mp heA with h12 | heW
          · rcases mem_union.mp h12 with he1 | he2
            · have hins := (mem_filter.mp (hB₁sub he1)).2
              have hru : H.reach B₁ u v := Relation.ReflTransGen.single ⟨e, he1, hpair⟩
              have huS : u ∈ S := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hins.1; exact hins.2]
              have hvS : v ∈ S := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hins.2; exact hins.1]
              dsimp only [color]
              simp only [huS, hvS, ↓reduceIte]
              have hiff : (H.reach B₁ u (H.endIn S (ι 0).1) ∨ H.reach B₁ u (H.endIn S (ι (capPartner p₁)).1)) ↔
                          (H.reach B₁ v (H.endIn S (ι 0).1) ∨ H.reach B₁ v (H.endIn S (ι (capPartner p₁)).1)) := by
                constructor
                · rintro (h | h) <;> [exact Or.inl (H.reach_trans (H.reach_symm hru) h);
                                      exact Or.inr (H.reach_trans (H.reach_symm hru) h)]
                · rintro (h | h) <;> [exact Or.inl (H.reach_trans hru h);
                                      exact Or.inr (H.reach_trans hru h)]
              simp [hiff]
            · have hins := (mem_filter.mp (hB₂sub he2)).2
              have hru : H.reach B₂ u v := Relation.ReflTransGen.single ⟨e, he2, hpair⟩
              have huS : u ∉ S := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact mem_compl.mp hins.1; exact mem_compl.mp hins.2]
              have hvS : v ∉ S := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact mem_compl.mp hins.2; exact mem_compl.mp hins.1]
              dsimp only [color]
              simp only [huS, hvS, ↓reduceIte]
              have hiff : (H.reach B₂ u (H.endIn Sᶜ (ιc 0).1) ∨ H.reach B₂ u (H.endIn Sᶜ (ιc (capPartner p₁)).1)) ↔
                          (H.reach B₂ v (H.endIn Sᶜ (ιc 0).1) ∨ H.reach B₂ v (H.endIn Sᶜ (ιc (capPartner p₁)).1)) := by
                constructor
                · rintro (h | h) <;> [exact Or.inl (H.reach_trans (H.reach_symm hru) h);
                                      exact Or.inr (H.reach_trans (H.reach_symm hru) h)]
                · rintro (h | h) <;> [exact Or.inl (H.reach_trans hru h);
                                      exact Or.inr (H.reach_trans hru h)]
              simp [hiff]
          · rcases mem_image.mp heW with ⟨i, _, rfl⟩
            have hcol1 : color (H.endIn S (ι i).1) = capGroup p₁ i := by
              dsimp only [color]
              simp only [H.endIn_mem S (ι i).2, ↓reduceIte]
              have h0 : H.reach B₁ (H.endIn S (ι i).1) (H.endIn S (ι 0).1) ↔ capGroup p₁ i = false := by
                rw [hspec1 i 0, capGroup_zero]
              have hp' : H.reach B₁ (H.endIn S (ι i).1) (H.endIn S (ι (capPartner p₁)).1) ↔ capGroup p₁ i = false := by
                rw [hspec1 i (capPartner p₁), capGroup_capPartner]
              by_cases hgi : capGroup p₁ i = false
              · rw [if_pos (Or.inl (h0.mpr hgi)), hgi]
              · rw [if_neg (by rw [h0, hp']; simp [hgi])]
                cases h : capGroup p₁ i <;> simp_all
            have hcol2 : color (H.endIn Sᶜ (ιc i).1) = capGroup p₁ i := by
              dsimp only [color]
              have hnotS : H.endIn Sᶜ (ιc i).1 ∉ S := mem_compl.mp (H.endIn_mem Sᶜ (ιc i).2)
              simp only [hnotS, ↓reduceIte]
              have h0 : H.reach B₂ (H.endIn Sᶜ (ιc i).1) (H.endIn Sᶜ (ιc 0).1) ↔ capGroup p₁ i = false := by
                rw [hspec2 i 0]; change capGroup p₂ i = capGroup p₂ 0 ↔ _; rw [← hp_eq, capGroup_zero]
              have hp' : H.reach B₂ (H.endIn Sᶜ (ιc i).1) (H.endIn Sᶜ (ιc (capPartner p₁)).1) ↔ capGroup p₁ i = false := by
                rw [hspec2 i (capPartner p₁)]; change capGroup p₂ i = capGroup p₂ (capPartner p₁) ↔ _; rw [← hp_eq, capGroup_capPartner]
              by_cases hgi : capGroup p₁ i = false
              · rw [if_pos (Or.inl (h0.mpr hgi)), hgi]
              · rw [if_neg (by rw [h0, hp']; simp [hgi])]
                cases h : capGroup p₁ i <;> simp_all
            rcases H.other_not_mem_of_cut S (ι i).2 with ⟨haS, hbS, hEq⟩ | ⟨hbS, haS, hEq⟩
            · have hEq' : H.endIn Sᶜ (ιc i).1 = H.b (ι i).1 := by rw [hι i]; simp [endIn, mem_compl.mpr hbS, haS]
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [← hEq, ← hEq', hcol1, hcol2]
              · rw [← hEq, ← hEq', hcol1, hcol2]
            · have hEq' : H.endIn Sᶜ (ιc i).1 = H.a (ι i).1 := by rw [hι i]; simp [endIn, mem_compl.mpr haS, hbS]
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [← hEq, ← hEq', hcol1, hcol2]
              · rw [← hEq, ← hEq', hcol1, hcol2]
        have hpres : ∀ {u v : V}, H.reach A u v → color u = color v := by
          intro u v h; induction h with
          | refl => rfl
          | @tail _ _ _ hyz ih => exact ih.trans (hconst hyz)
        have h0_col : color (H.endIn S (ι 0).1) = false := by
          dsimp only [color]; simp [H.endIn_mem S (ι 0).2, H.reach_refl B₁]
        have hk_col : color (H.endIn S (ι k).1) = true := by
          dsimp only [color]; simp only [H.endIn_mem S (ι k).2, ↓reduceIte]
          have h0 : ¬ H.reach B₁ (H.endIn S (ι k).1) (H.endIn S (ι 0).1) := by
            rw [hspec1 k 0, hgk, capGroup_zero]; decide
          have hp' : ¬ H.reach B₁ (H.endIn S (ι k).1) (H.endIn S (ι (capPartner p₁)).1) := by
            rw [hspec1 k (capPartner p₁), hgk, capGroup_capPartner]; decide
          simp [h0, hp']
        have := hpres hr
        rw [h0_col, hk_col] at this; cases this
      · -- If `p₁ ≠ p₂`, then `j = capPartner p₂` has `capGroup p₁ j = true = capGroup p₁ k`!
        intro hne
        let j := capPartner p₂
        have hgj : capGroup p₁ j = true := capGroup_capPartner_ne hne
        have hr0j_Sc : H.reach B₂ (H.endIn Sᶜ (ιc 0).1) (H.endIn Sᶜ (ιc j).1) := by
          rw [hspec2 0 j, capGroup_zero]; exact (capGroup_capPartner p₂).symm
        have hrjk_S : H.reach B₁ (H.endIn S (ι j).1) (H.endIn S (ι k).1) := by
          rw [hspec1 j k, hgj, hgk]
        exact H.reach_trans (hedge_W_cross 0 (mem_univ 0))
          (H.reach_trans (H.reach_mono hB2_to_A hr0j_Sc)
            (H.reach_trans (H.reach_symm (hedge_W_cross j (mem_univ j)))
              (H.reach_mono hB1_to_A hrjk_S)))
    rw [hcr_eq]
    by_cases hpeq : p₁ = p₂
    · simp only [show shorePairing H S ι B₁ = shorePairing H Sᶜ ιc B₂ from hpeq, ↓reduceIte]
      have hne_q : Quotient.mk (H.compSetoid A) (H.endIn S (ι 0).1) ≠
          Quotient.mk (H.compSetoid A) (H.endIn S (ι k).1) := fun h =>
        (hreach_0k_iff.mp (Quotient.exact h)) hpeq
      rw [card_pair hne_q]
    · simp only [show shorePairing H S ι B₁ ≠ shorePairing H Sᶜ ιc B₂ from hpeq, ↓reduceIte, add_zero]
      have heq_q : Quotient.mk (H.compSetoid A) (H.endIn S (ι 0).1) =
          Quotient.mk (H.compSetoid A) (H.endIn S (ι k).1) :=
        Quotient.sound (hreach_0k_iff.mpr hpeq)
      rw [heq_q, pair_eq_singleton, card_singleton]

/-! ### Main 4-Cut Recurrence Theorem (`satisfiesC0_of_proper_four_cut`) -/

/-- Helper: double-count pairs `(a, b)` with `f a = g b` across a finite codomain `ι`. -/
private lemma sum_eq_indicator_mul {α β ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset α) (B : Finset β) (f : α → ι) (g : β → ι) :
    ∑ a ∈ A, ∑ b ∈ B, (if f a = g b then (1 : ℝ) else 0) =
      ∑ i : ι, ((A.filter fun a => f a = i).card : ℝ) * ((B.filter fun b => g b = i).card : ℝ) := by
  have hinner : ∀ a b, (if f a = g b then (1 : ℝ) else 0) =
      ∑ i : ι, (if f a = i then (1 : ℝ) else 0) * (if g b = i then (1 : ℝ) else 0) := by
    intro a b
    rw [Fintype.sum_eq_single (f a)]
    · simp [eq_comm]
    · intro i hi; simp [hi.symm]
  calc ∑ a ∈ A, ∑ b ∈ B, (if f a = g b then (1 : ℝ) else 0)
      = ∑ a ∈ A, ∑ b ∈ B, ∑ i : ι, (if f a = i then (1 : ℝ) else 0) * (if g b = i then (1 : ℝ) else 0) :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => hinner a b
    _ = ∑ a ∈ A, ∑ i : ι, ∑ b ∈ B, (if f a = i then (1 : ℝ) else 0) * (if g b = i then (1 : ℝ) else 0) :=
        sum_congr rfl fun a _ => sum_comm
    _ = ∑ i : ι, ∑ a ∈ A, ∑ b ∈ B, (if f a = i then (1 : ℝ) else 0) * (if g b = i then (1 : ℝ) else 0) :=
        sum_comm
    _ = ∑ i : ι, ((A.filter fun a => f a = i).card : ℝ) * ((B.filter fun b => g b = i).card : ℝ) := by
        refine sum_congr rfl fun i _ => ?_
        have hB : ∑ b ∈ B, (if g b = i then (1 : ℝ) else 0) = ((B.filter fun b => g b = i).card : ℝ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have hA : ∑ a ∈ A, (if f a = i then (1 : ℝ) else 0) = ((A.filter fun a => f a = i).card : ℝ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        calc ∑ a ∈ A, ∑ b ∈ B, (if f a = i then (1 : ℝ) else 0) * (if g b = i then (1 : ℝ) else 0)
            = ∑ a ∈ A, (if f a = i then (1 : ℝ) else 0) * ∑ b ∈ B, (if g b = i then (1 : ℝ) else 0) :=
              sum_congr rfl fun a _ => (mul_sum _ _ _).symm
          _ = (∑ a ∈ A, (if f a = i then (1 : ℝ) else 0)) * ((B.filter fun b => g b = i).card : ℝ) := by
              rw [hB, sum_mul]
          _ = _ := by rw [hA]

/-- **Proper 4-Cut Trace-Pairing Inequality**:
For any proper 4-cut `S` of a 3-edge-connected cubic multigraph `H` with no proper 3-cut,
there exist pairings `p, q : Fin 3` such that the capped cubic 3-edge-connected blocks
`H₁ = capFour H S ι p` (order `|S| + 2`) and `H₂ = capFour H Sᶜ ιc q` (order `|Sᶜ| + 2`) satisfy
  `E_{H₁}[c_+] + E_{H₂}[c_+] - E_H[c_+] ≥ 7 / 8`. -/
theorem exists_capFour_cPlus_ineq (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {S : Finset V}
    (hS3 : 3 ≤ S.card) (hSc3 : 3 ≤ Sᶜ.card) (hcut4 : (H.cut S).card = 4) :
    ∃ (ι : Fin 4 ≃ {e : E // e ∈ H.cut S}) (ιc : Fin 4 ≃ {e : E // e ∈ H.cut Sᶜ})
      (p q : Fin 3),
      (capFour H S ι p).Cubic ∧ (capFour H S ι p).KEdgeConnected 3 ∧
      (capFour H Sᶜ ιc q).Cubic ∧ (capFour H Sᶜ ιc q).KEdgeConnected 3 ∧
      (Law.uniform H.cycleSpace H.cycleSpace_nonempty).avg (fun A => (H.cPlus A : ℝ)) + 7 / 8 ≤
        (Law.uniform (capFour H S ι p).cycleSpace (capFour H S ι p).cycleSpace_nonempty).avg
          (fun A₁ => ((capFour H S ι p).cPlus A₁ : ℝ)) +
        (Law.uniform (capFour H Sᶜ ιc q).cycleSpace (capFour H Sᶜ ιc q).cycleSpace_nonempty).avg
          (fun A₂ => ((capFour H Sᶜ ιc q).cPlus A₂ : ℝ)) := by
  have hSc_cut4 : (H.cut Sᶜ).card = 4 := by rwa [H.cut_compl]
  have hScc3 : 3 ≤ (Sᶜ)ᶜ.card := by simpa using hS3
  -- Construct `ι : Fin 4 ≃ {e // e ∈ H.cut S}` and matching `ιc : Fin 4 ≃ {e // e ∈ H.cut Sᶜ}`!
  let ι : Fin 4 ≃ {e : E // e ∈ H.cut S} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcut4])).symm
  let ιc : Fin 4 ≃ {e : E // e ∈ H.cut Sᶜ} :=
    ι.trans {
      toFun := fun e => ⟨e.1, by simpa [H.cut_compl] using e.2⟩
      invFun := fun e => ⟨e.1, by simpa [H.cut_compl] using e.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
  have hι : ∀ i, (ιc i).1 = (ι i).1 := fun _ => rfl
  -- Counts of the 3 pairings on `S` and `Sᶜ` when `W = Finset.univ`:
  let c₁ : ℕ := (H.cycleSpaceIn (H.inside S)).card
  let c₂ : ℕ := (H.cycleSpaceIn (H.inside Sᶜ)).card
  have hc1_pos : 0 < c₁ := card_pos.mpr ⟨∅, mem_filter.mpr ⟨H.empty_mem_cycleSpace, empty_subset _⟩⟩
  have hc2_pos : 0 < c₂ := card_pos.mpr ⟨∅, mem_filter.mpr ⟨H.empty_mem_cycleSpace, empty_subset _⟩⟩
  have hc1_eq : ∀ W ∈ evenFin4, (shoreFiber H S ι W).card = c₁ := fun W hW =>
    card_shoreFiber_eq H hC h3 hno3 hS3 hSc3 hcut4 ι (mem_filter.mp hW).2
  have hc2_eq : ∀ W ∈ evenFin4, (shoreFiber H Sᶜ ιc W).card = c₂ := fun W hW =>
    card_shoreFiber_eq H hC h3 hno3 hSc3 hScc3 hSc_cut4 ιc (mem_filter.mp hW).2
  let uNat (i : Fin 3) : ℕ := ((shoreFiber H S ι Finset.univ).filter fun B₁ => shorePairing H S ι B₁ = i).card
  let vNat (i : Fin 3) : ℕ := ((shoreFiber H Sᶜ ιc Finset.univ).filter fun B₂ => shorePairing H Sᶜ ιc B₂ = i).card
  -- Pick `p` maximizing `uNat` and `q` maximizing `vNat`!
  obtain ⟨p, _, hp_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) uNat ⟨0, mem_univ 0⟩
  obtain ⟨q, _, hq_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) vNat ⟨0, mem_univ 0⟩
  refine ⟨ι, ιc, p, q,
    capFour_cubic H hC S ι p, capFour_threeEdgeConnected H hC h3 hno3 hS3 hSc3 hcut4 ι p,
    capFour_cubic H hC Sᶜ ιc q, capFour_threeEdgeConnected H hC h3 hno3 hSc3 hScc3 hSc_cut4 ιc q, ?_⟩
  let H₁ := capFour H S ι p
  let H₂ := capFour H Sᶜ ιc q
  -- Exact cardinalities of `cycleSpace` on `H₁`, `H₂`, `H`!
  have hcard1 : (H₁.cycleSpace.card : ℝ) = 8 * (c₁ : ℝ) := by
    have h := sum_capFour_cycleSpace H hC h3 hno3 hS3 hSc3 hcut4 ι p (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [h]
    calc ∑ W ∈ evenFin4, ((shoreFiber H S ι W).card : ℝ)
        = ∑ _W ∈ evenFin4, (c₁ : ℝ) := sum_congr rfl fun W hW => by rw [hc1_eq W hW]
      _ = 8 * (c₁ : ℝ) := by simp [card_evenFin4]
  have hcard2 : (H₂.cycleSpace.card : ℝ) = 8 * (c₂ : ℝ) := by
    have h := sum_capFour_cycleSpace H hC h3 hno3 hSc3 hScc3 hSc_cut4 ιc q (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [h]
    calc ∑ W ∈ evenFin4, ((shoreFiber H Sᶜ ιc W).card : ℝ)
        = ∑ _W ∈ evenFin4, (c₂ : ℝ) := sum_congr rfl fun W hW => by rw [hc2_eq W hW]
      _ = 8 * (c₂ : ℝ) := by simp [card_evenFin4]
  have hcardH : (H.cycleSpace.card : ℝ) = 8 * (c₁ : ℝ) * (c₂ : ℝ) := by
    have h := sum_H_cycleSpace_four_cut H hC h3 hno3 hS3 hSc3 hcut4 ι ιc hι (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [h]
    calc ∑ W ∈ evenFin4, ((shoreFiber H S ι W).card : ℝ) * ((shoreFiber H Sᶜ ιc W).card : ℝ)
        = ∑ _W ∈ evenFin4, (c₁ : ℝ) * (c₂ : ℝ) := sum_congr rfl fun W hW => by rw [hc1_eq W hW, hc2_eq W hW]
      _ = 8 * (c₁ : ℝ) * (c₂ : ℝ) := by simp [card_evenFin4, mul_assoc]
  -- Reduce the average inequality to clearing the common denominator `8 * c₁ * c₂ > 0`!
  rw [Law.uniform_avg, Law.uniform_avg, Law.uniform_avg, hcardH, hcard1, hcard2]
  have hc1R : (0 : ℝ) < (c₁ : ℝ) := Nat.cast_pos.mpr hc1_pos
  have hc2R : (0 : ℝ) < (c₂ : ℝ) := Nat.cast_pos.mpr hc2_pos
  -- Multiply through by `8 * c₁ * c₂`!
  suffices hmul :
      ∑ A ∈ H.cycleSpace, (H.cPlus A : ℝ) + 7 * (c₁ : ℝ) * (c₂ : ℝ) ≤
        (c₂ : ℝ) * ∑ A₁ ∈ H₁.cycleSpace, (H₁.cPlus A₁ : ℝ) +
        (c₁ : ℝ) * ∑ A₂ ∈ H₂.cycleSpace, (H₂.cPlus A₂ : ℝ) by
    have hden : (0 : ℝ) < 8 * (c₁ : ℝ) * (c₂ : ℝ) := by positivity
    rw [← sub_nonneg]
    have hrew :
        (∑ A₁ ∈ H₁.cycleSpace, (H₁.cPlus A₁ : ℝ)) / (8 * (c₁ : ℝ)) +
        (∑ A₂ ∈ H₂.cycleSpace, (H₂.cPlus A₂ : ℝ)) / (8 * (c₂ : ℝ)) -
        ((∑ A ∈ H.cycleSpace, (H.cPlus A : ℝ)) / (8 * (c₁ : ℝ) * (c₂ : ℝ)) + 7 / 8) =
        ((c₂ : ℝ) * ∑ A₁ ∈ H₁.cycleSpace, (H₁.cPlus A₁ : ℝ) +
         (c₁ : ℝ) * ∑ A₂ ∈ H₂.cycleSpace, (H₂.cPlus A₂ : ℝ) -
         (∑ A ∈ H.cycleSpace, (H.cPlus A : ℝ) + 7 * (c₁ : ℝ) * (c₂ : ℝ))) /
        (8 * (c₁ : ℝ) * (c₂ : ℝ)) := by
      field_simp [hc1R.ne', hc2R.ne']
    rw [hrew]
    exact div_nonneg (by linarith) hden.le
  -- Expand all three sums using `sum_H_cycleSpace_four_cut` and `sum_capFour_cycleSpace`!
  rw [sum_H_cycleSpace_four_cut H hC h3 hno3 hS3 hSc3 hcut4 ι ιc hι (fun A => (H.cPlus A : ℝ)),
      sum_capFour_cycleSpace H hC h3 hno3 hS3 hSc3 hcut4 ι p (fun A₁ => (H₁.cPlus A₁ : ℝ)),
      sum_capFour_cycleSpace H hC h3 hno3 hSc3 hScc3 hSc_cut4 ιc q (fun A₂ => (H₂.cPlus A₂ : ℝ))]
  -- Define the per-trace excess `Δ(W)`:
  -- `c₂ * ∑_{B₁} cPlus(H₁) + c₁ * ∑_{B₂} cPlus(H₂) - ∑_{B₁, B₂} cPlus(H)`!
  -- Notice the `closedInShore` terms CANCEL IDENTICALLY for EVERY `W ∈ evenFin4`!
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  -- Prove a per-trace inequality and sum over `W ∈ evenFin4`!
  have htrace_bound : ∀ W ∈ evenFin4,
      ∑ B₁ ∈ shoreFiber H S ι W, ∑ B₂ ∈ shoreFiber H Sᶜ ιc W,
        (H.cPlus (B₁ ∪ B₂ ∪ traceEdges H S ι W) : ℝ) +
        (if W.card = 0 then (0 : ℝ) else 1) * (c₁ : ℝ) * (c₂ : ℝ) ≤
      (c₂ : ℝ) * ∑ B₁ ∈ shoreFiber H S ι W, (H₁.cPlus (liftCap4 H S ι p W B₁) : ℝ) +
      (c₁ : ℝ) * ∑ B₂ ∈ shoreFiber H Sᶜ ιc W, (H₂.cPlus (liftCap4 H Sᶜ ιc q W B₂) : ℝ) := by
    intro W hW
    have h1c := hc1_eq W hW
    have h2c := hc2_eq W hW
    -- Substitute the pointwise `cPlus` formulas!
    have hLHS : ∑ B₁ ∈ shoreFiber H S ι W, ∑ B₂ ∈ shoreFiber H Sᶜ ιc W,
        (H.cPlus (B₁ ∪ B₂ ∪ traceEdges H S ι W) : ℝ) =
        (c₂ : ℝ) * ∑ B₁ ∈ shoreFiber H S ι W, (closedInShore H S ι W B₁ : ℝ) +
        (c₁ : ℝ) * ∑ B₂ ∈ shoreFiber H Sᶜ ιc W, (closedInShore H Sᶜ ιc W B₂ : ℝ) +
        ∑ B₁ ∈ shoreFiber H S ι W, ∑ B₂ ∈ shoreFiber H Sᶜ ιc W,
          ((if W.card = 0 then 0 else if W.card = 2 then 1
            else 1 + if shorePairing H S ι B₁ = shorePairing H Sᶜ ιc B₂ then 1 else 0 : ℕ) : ℝ) := by
      have hpt : ∀ B₁ ∈ shoreFiber H S ι W, ∀ B₂ ∈ shoreFiber H Sᶜ ιc W,
          (H.cPlus (B₁ ∪ B₂ ∪ traceEdges H S ι W) : ℝ) =
          (closedInShore H S ι W B₁ : ℝ) + (closedInShore H Sᶜ ιc W B₂ : ℝ) +
          ((if W.card = 0 then 0 else if W.card = 2 then 1
            else 1 + if shorePairing H S ι B₁ = shorePairing H Sᶜ ιc B₂ then 1 else 0 : ℕ) : ℝ) := by
        intro B₁ hB₁ B₂ hB₂
        have h := cPlus_H_four_cut_eq H hC h3 hno3 hS3 hSc3 hcut4 ι ιc hι hW hB₁ hB₂
        exact_mod_cast h
      calc ∑ B₁ ∈ shoreFiber H S ι W, ∑ B₂ ∈ shoreFiber H Sᶜ ιc W,
              (H.cPlus (B₁ ∪ B₂ ∪ traceEdges H S ι W) : ℝ)
          = ∑ B₁ ∈ shoreFiber H S ι W, ∑ B₂ ∈ shoreFiber H Sᶜ ιc W,
              ((closedInShore H S ι W B₁ : ℝ) + (closedInShore H Sᶜ ιc W B₂ : ℝ) +
              ((if W.card = 0 then 0 else if W.card = 2 then 1
                else 1 + if shorePairing H S ι B₁ = shorePairing H Sᶜ ιc B₂ then 1 else 0 : ℕ) : ℝ)) :=
            sum_congr rfl fun B₁ hB₁ => sum_congr rfl fun B₂ hB₂ => hpt B₁ hB₁ B₂ hB₂
        _ = (∑ B₁ ∈ shoreFiber H S ι W, ∑ _B₂ ∈ shoreFiber H Sᶜ ιc W, (closedInShore H S ι W B₁ : ℝ)) +
            (∑ _B₁ ∈ shoreFiber H S ι W, ∑ B₂ ∈ shoreFiber H Sᶜ ιc W, (closedInShore H Sᶜ ιc W B₂ : ℝ)) +
            ∑ B₁ ∈ shoreFiber H S ι W, ∑ B₂ ∈ shoreFiber H Sᶜ ιc W,
              ((if W.card = 0 then 0 else if W.card = 2 then 1
                else 1 + if shorePairing H S ι B₁ = shorePairing H Sᶜ ιc B₂ then 1 else 0 : ℕ) : ℝ) := by
            simp only [sum_add_distrib]
        _ = _ := by
            have hA : (∑ B₁ ∈ shoreFiber H S ι W, ∑ _B₂ ∈ shoreFiber H Sᶜ ιc W, (closedInShore H S ι W B₁ : ℝ)) =
                (c₂ : ℝ) * ∑ B₁ ∈ shoreFiber H S ι W, (closedInShore H S ι W B₁ : ℝ) := by
              simp only [sum_const, nsmul_eq_mul, h2c, ← mul_sum]
            have hB : (∑ _B₁ ∈ shoreFiber H S ι W, ∑ B₂ ∈ shoreFiber H Sᶜ ιc W, (closedInShore H Sᶜ ιc W B₂ : ℝ)) =
                (c₁ : ℝ) * ∑ B₂ ∈ shoreFiber H Sᶜ ιc W, (closedInShore H Sᶜ ιc W B₂ : ℝ) := by
              simp only [sum_const, nsmul_eq_mul, h1c]
            rw [hA, hB]
    have hRHS1 : ∑ B₁ ∈ shoreFiber H S ι W, (H₁.cPlus (liftCap4 H S ι p W B₁) : ℝ) =
        ∑ B₁ ∈ shoreFiber H S ι W, (closedInShore H S ι W B₁ : ℝ) +
        ∑ B₁ ∈ shoreFiber H S ι W,
          ((if W.card = 0 then 0 else if W.card = 2 then 1
            else 1 + if shorePairing H S ι B₁ = p then 1 else 0 : ℕ) : ℝ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun B₁ hB₁ => ?_
      have h := cPlus_capFour_eq H hC h3 hno3 hS3 hSc3 hcut4 ι p hW hB₁
      exact_mod_cast h
    have hRHS2 : ∑ B₂ ∈ shoreFiber H Sᶜ ιc W, (H₂.cPlus (liftCap4 H Sᶜ ιc q W B₂) : ℝ) =
        ∑ B₂ ∈ shoreFiber H Sᶜ ιc W, (closedInShore H Sᶜ ιc W B₂ : ℝ) +
        ∑ B₂ ∈ shoreFiber H Sᶜ ιc W,
          ((if W.card = 0 then 0 else if W.card = 2 then 1
            else 1 + if shorePairing H Sᶜ ιc B₂ = q then 1 else 0 : ℕ) : ℝ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun B₂ hB₂ => ?_
      have h := cPlus_capFour_eq H hC h3 hno3 hSc3 hScc3 hSc_cut4 ιc q hW hB₂
      exact_mod_cast h
    rw [hLHS, hRHS1, hRHS2, mul_add, mul_add]
    have hW_cases : W.card = 0 ∨ W.card = 2 ∨ W.card = 4 := by
      have hle : W.card ≤ 4 := by simpa using card_le_univ W
      rcases (mem_filter.mp hW).2 with ⟨k, hk⟩; omega
    rcases hW_cases with hW0 | hW2 | hW4
    · simp only [hW0, ↓reduceIte, Nat.cast_zero, sum_const_zero, zero_mul, add_zero, mul_zero]; linarith
    · simp only [hW2, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_one, sum_const, nsmul_eq_mul,
        mul_one, one_mul, h1c, h2c]
      linarith
    · -- `|W| = 4`, so `W = Finset.univ`! Prove `∑_{B₁, B₂} [pair B₁ = pair B₂] ≤ c₂ * uNat p + c₁ * vNat q`!
      have hWuniv : W = Finset.univ := eq_univ_of_card W (by simpa using hW4)
      subst hWuniv
      simp only [hW4, OfNat.ofNat_ne_zero, (by decide : 4 ≠ 2), ↓reduceIte, one_mul]
      -- Simplify the `+ 1` constants and reduce to `∑_{B₁, B₂} [pair B₁ = pair B₂] ≤ c₂ * uNat p`!
      have hsum_1 : ∑ B₁ ∈ shoreFiber H S ι Finset.univ,
          ((1 + if shorePairing H S ι B₁ = p then 1 else 0 : ℕ) : ℝ) =
          (c₁ : ℝ) + (uNat p : ℝ) := by
        have h1 : ∀ B₁ : Finset E, ((1 + if shorePairing H S ι B₁ = p then 1 else 0 : ℕ) : ℝ) =
            (1 : ℝ) + if shorePairing H S ι B₁ = p then 1 else 0 := fun B₁ => by split_ifs <;> norm_num
        simp_rw [h1]
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, h1c, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hsum_2 : ∑ B₂ ∈ shoreFiber H Sᶜ ιc Finset.univ,
          ((1 + if shorePairing H Sᶜ ιc B₂ = q then 1 else 0 : ℕ) : ℝ) =
          (c₂ : ℝ) + (vNat q : ℝ) := by
        have h1 : ∀ B₂ : Finset E, ((1 + if shorePairing H Sᶜ ιc B₂ = q then 1 else 0 : ℕ) : ℝ) =
            (1 : ℝ) + if shorePairing H Sᶜ ιc B₂ = q then 1 else 0 := fun B₂ => by split_ifs <;> norm_num
        simp_rw [h1]
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, h2c, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hsum_H : ∑ B₁ ∈ shoreFiber H S ι Finset.univ, ∑ B₂ ∈ shoreFiber H Sᶜ ιc Finset.univ,
          ((1 + if shorePairing H S ι B₁ = shorePairing H Sᶜ ιc B₂ then 1 else 0 : ℕ) : ℝ) =
          (c₁ : ℝ) * (c₂ : ℝ) + ∑ i : Fin 3, (uNat i : ℝ) * (vNat i : ℝ) := by
        have h1 : ∀ B₁ B₂ : Finset E,
            ((1 + if shorePairing H S ι B₁ = shorePairing H Sᶜ ιc B₂ then 1 else 0 : ℕ) : ℝ) =
            (1 : ℝ) + if shorePairing H S ι B₁ = shorePairing H Sᶜ ιc B₂ then 1 else 0 := fun _ _ => by
          split_ifs <;> norm_num
        calc ∑ B₁ ∈ shoreFiber H S ι Finset.univ, ∑ B₂ ∈ shoreFiber H Sᶜ ιc Finset.univ,
              ((1 + if shorePairing H S ι B₁ = shorePairing H Sᶜ ιc B₂ then 1 else 0 : ℕ) : ℝ)
            = ∑ B₁ ∈ shoreFiber H S ι Finset.univ, ∑ B₂ ∈ shoreFiber H Sᶜ ιc Finset.univ,
              ((1 : ℝ) + if shorePairing H S ι B₁ = shorePairing H Sᶜ ιc B₂ then 1 else 0) :=
              sum_congr rfl fun B₁ _ => sum_congr rfl fun B₂ _ => h1 B₁ B₂
          _ = (∑ _B₁ ∈ shoreFiber H S ι Finset.univ, ∑ _B₂ ∈ shoreFiber H Sᶜ ιc Finset.univ, (1 : ℝ)) +
              ∑ B₁ ∈ shoreFiber H S ι Finset.univ, ∑ B₂ ∈ shoreFiber H Sᶜ ιc Finset.univ,
                (if shorePairing H S ι B₁ = shorePairing H Sᶜ ιc B₂ then (1 : ℝ) else 0) := by
              simp only [sum_add_distrib]
          _ = (c₁ : ℝ) * (c₂ : ℝ) + ∑ i : Fin 3, (uNat i : ℝ) * (vNat i : ℝ) := by
              rw [sum_eq_indicator_mul (shoreFiber H S ι Finset.univ) (shoreFiber H Sᶜ ιc Finset.univ)
                    (shorePairing H S ι) (shorePairing H Sᶜ ιc)]
              simp [h1c, h2c, uNat, vNat]
      -- Now `∑ i, uNat i * vNat i ≤ uNat p * ∑ i, vNat i = uNat p * c₂`!
      have hv_sum : ∑ i : Fin 3, (vNat i : ℝ) = (c₂ : ℝ) := by
        have hnat : ∑ i : Fin 3, vNat i = (shoreFiber H Sᶜ ιc Finset.univ).card := by
          dsimp only [vNat]
          rw [← card_biUnion]
          · congr 1; ext B₂; simp
          · intro i _ j _ hij
            rw [Function.onFun, Finset.disjoint_left]
            intro B₂ h1 h2; exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        rw [h2c] at hnat
        exact_mod_cast hnat
      have hdot_le : ∑ i : Fin 3, (uNat i : ℝ) * (vNat i : ℝ) ≤ (uNat p : ℝ) * (c₂ : ℝ) := by
        calc ∑ i : Fin 3, (uNat i : ℝ) * (vNat i : ℝ)
            ≤ ∑ i : Fin 3, (uNat p : ℝ) * (vNat i : ℝ) :=
              sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                (by exact_mod_cast hp_max i (mem_univ i)) (Nat.cast_nonneg _)
          _ = (uNat p : ℝ) * ∑ i : Fin 3, (vNat i : ℝ) := (mul_sum _ _ _).symm
          _ = (uNat p : ℝ) * (c₂ : ℝ) := by rw [hv_sum]
      have hvq_nn : (0 : ℝ) ≤ (c₁ : ℝ) * (vNat q : ℝ) := by positivity
      rw [hsum_1, hsum_2, hsum_H]
      linarith
  -- Sum `htrace_bound` over `W ∈ evenFin4`!
  have hsum_all := sum_le_sum htrace_bound
  rw [sum_add_distrib] at hsum_all
  have hseven : ∑ W ∈ evenFin4, (if W.card = 0 then (0 : ℝ) else 1) * (c₁ : ℝ) * (c₂ : ℝ) =
      7 * (c₁ : ℝ) * (c₂ : ℝ) := by
    have hcnt : (evenFin4.filter fun W => W.card ≠ 0).card = 7 := by decide
    have h1 : ∑ W ∈ evenFin4, (if W.card = 0 then (0 : ℝ) else 1) = (7 : ℝ) := by
      have : ∑ W ∈ evenFin4, (if W.card = 0 then (0 : ℝ) else 1) =
          ∑ W ∈ evenFin4, (if W.card ≠ 0 then (1 : ℝ) else 0) :=
        sum_congr rfl fun W _ => by by_cases h : W.card = 0 <;> simp [h]
      rw [this, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, hcnt]; norm_num
    calc ∑ W ∈ evenFin4, (if W.card = 0 then (0 : ℝ) else 1) * (c₁ : ℝ) * (c₂ : ℝ)
        = (∑ W ∈ evenFin4, (if W.card = 0 then (0 : ℝ) else 1)) * ((c₁ : ℝ) * (c₂ : ℝ)) := by
          rw [sum_mul]; refine sum_congr rfl fun W _ => by ring
      _ = 7 * (c₁ : ℝ) * (c₂ : ℝ) := by rw [h1]; ring
  rw [hseven] at hsum_all
  exact hsum_all

/-- **4-Cut Induction Step for Lemma `C0`**:
If `H` is 3-edge-connected cubic with no proper 3-cut and has a proper 4-cut `S`
(`3 ≤ |S|`, `3 ≤ |Sᶜ|`, `|δ(S)| = 4`), and every smaller 3-edge-connected cubic multigraph
satisfies `C0`, then `H` satisfies `C0`! -/
theorem satisfiesC0_of_proper_four_cut {V : Type u₁} {E : Type u₂}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    (hno3 : H.NoProperThreeCut) {S : Finset V}
    (hS3 : 3 ≤ S.card) (hSc3 : 3 ≤ Sᶜ.card) (hcut4 : (H.cut S).card = 4)
    (ih : ∀ {V' : Type u₁} {E' : Type u₂} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H' : Multigraph V' E'), Fintype.card V' < Fintype.card V → 2 ≤ Fintype.card V' →
      H'.Cubic → H'.KEdgeConnected 3 → H'.SatisfiesC0) :
    H.SatisfiesC0 := by
  obtain ⟨ι, ιc, p, q, hC1, h31, hC2, h32, hineq⟩ :=
    exists_capFour_cPlus_ineq H hC h3 hno3 hS3 hSc3 hcut4
  have hS4 : 4 ≤ S.card := H.four_le_card_of_cut_four hC hS3 hcut4
  have hSc4 : 4 ≤ Sᶜ.card := H.four_le_card_of_cut_four hC hSc3 (by rwa [H.cut_compl])
  have hsumV : S.card + Sᶜ.card = Fintype.card V := card_add_card_compl S
  have hc1 : Fintype.card (Cap4V S) = S.card + 2 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool]
  have hc2 : Fintype.card (Cap4V Sᶜ) = Sᶜ.card + 2 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool]
  have hlt1 : Fintype.card (Cap4V S) < Fintype.card V := by omega
  have hge1 : 2 ≤ Fintype.card (Cap4V S) := by omega
  have hlt2 : Fintype.card (Cap4V Sᶜ) < Fintype.card V := by omega
  have hge2 : 2 ≤ Fintype.card (Cap4V Sᶜ) := by omega
  have hC0_1 := ih (capFour H S ι p) hlt1 hge1 hC1 h31
  have hC0_2 := ih (capFour H Sᶜ ιc q) hlt2 hge2 hC2 h32
  rw [satisfiesC0_iff_avg] at hC0_1 hC0_2 ⊢
  rw [hc1] at hC0_1
  rw [hc2] at hC0_2
  have hsumR : (S.card : ℝ) + (Sᶜ.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hsumV
  push_cast at hC0_1 hC0_2
  linarith

end FourCutCap

end CubicTSP.Multigraph
