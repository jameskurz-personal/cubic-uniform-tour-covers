module
public import CubicTSP.EightNinthsGluing
public import CubicTSP.BudgetAndRootedProof
public import CubicTSP.GroupCubicExpansion
public import CubicTSP.CosetBridge

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# End-to-End `8/9` & Strict-Slack `8/9 - 1/23040` Cubic Uniform Tour Cover Bridge

This module connects all seven verified modules of the 8/9 formalization:
- `EightNinthsDefs` (`BlockFactor`, `RootedBlockTree`, `TargetParam`),
- `PrescribedFactor` (`exists_square_merged_factor`, `quotient_no_forbidden_light_square`),
- `EightNinthsGluing` (`exists_rootedBlockTree`, `exists_spliced_global_factor_on_tree`,
  `global_block_gluing_exact_uniform_tour_cover`),
- `GroupCubicExpansion` (`quotient_threeEC`, `light_factor_deg_two`, `light_fiber_card_one`,
  `single_group_cut_ge_five`, `IsPureGroup`, `IsPetalGroup`),
- `SwitchesAndTrails` (`switchedLaw`, `mixtureLaw`, `mixtureLaw_isEvenProbDist`,
  `mixtureLaw_edgeMarginal_le`, `circuit_pattern_mass_connected`, `circuit_pattern_mass_disconnected10`,
  `incoming_trace_uniform`, `multi_trail_toggle_gain`, `local_heavy_trail_loss`,
  `degree_four_return_nonneg`, `sole_deg4_single_trail_nonneg`, `inherited_switch_bound`,
  `inherited_switch_expected_charge_le`),
- `BudgetAndRootedProof` (`master_ledger_ineq`, `prop_pure_group_credit`,
  `prop_non_deg4_heavy_credit`, `prop_all_deg4_heavy_credit`, `partition_of_four_gain_bound`,
  `root_p2_m3_bound`, `root_block_partition_bound`, `root_sole_group_credit_nonneg`,
  `cap_group_credit_gt_two_gamma`, `child_block_rooted_partition_bound`),
- `CosetBridge` (transport between `CubicTSP.Coset.Multigraph` and `CubicTSP.Multigraph`).

Conditional ONLY on `SimultaneousDeletionHypothesis` (Lemma 9.1, `eq:deletion-count`),
this module proves:
1. `cubic_uniform_tour_cover_of_deletion_hyp`: exact `= tp.val` multiplicity-`≤ 2` uniform tour
   cover on EVERY nonempty loopless 3-edge-connected cubic multigraph (including `|V| = 2` `Θ₃`
   and all `|V| ≥ 4`), for BOTH `tp = .base89` (`w = 8/9`) and `tp = .strictSlack`
   (`w_* = 8/9 - 1/23040`).
2. `target_eight_ninths_of_deletion_hyp`: the EXACT `CubicTSP.Multigraph` statement of
   `Challenge.Target_CubicUniformTourCoverEightNinths` (plus strict-slack and metric TSP `4/3` /
   `4/3 - 1/15360` cost-ratio corollaries).
-/

open Finset
open scoped BigOperators Classical
open CubicTSP.Coset
open CubicTSP.Reduction
open CubicTSP.BlockGluing
open CubicTSP.Ledger

namespace CubicTSP.EightNinths

/-! ## Section 1: Simultaneous-Deletions Hypothesis, Quotient Bridges & `Θ₃` Base Case -/

section DeletionHypothesisAndUtils

/-- Per-group deletion bonus in `J = B / π` (Sections 9.2 & 10.1):
`0` for the protected group containing `π o`, `1/8` for marked pure pentagons and petal groups,
`1/16` for marked pure hexagons, and `0` for all other groups. -/
def markedBonus {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
    [DecidableEq V] [DecidableEq E] [DecidableEq P]
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o) (π : V → P)
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent) : ℚ :=
  if ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (π o) = g then 0
  else if GroupExpansion.IsPureGroup (B.quotient π) (B.proj π BF.edges) g 5 then 1 / 8
  else if GroupExpansion.IsPureGroup (B.quotient π) (B.proj π BF.edges) g 6 then 1 / 16
  else if ∃ X z, GroupExpansion.IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z then 1 / 8
  else 0

lemma markedBonus_nonneg {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
    [DecidableEq V] [DecidableEq E] [DecidableEq P]
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o) (π : V → P)
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent) :
    0 ≤ markedBonus B o BF π g := by
  unfold markedBonus
  split_ifs <;> norm_num

/-- **Simultaneous-Deletions Hypothesis (Lemma 9.1, `eq:deletion-count`)**:
For every minimal cubic block `(B, o)` of order `≥ 4`, valid square-merged `BlockFactor B o`,
and connected partition `π : V → P` with `|P| ≥ 2`, letting `J = B / π`, `FJ = proj π BF.edges`,
`h = |{v : J.deg FJ v = 0}|`, and `n₅, n₆, n_P` be the numbers of marked pure pentagons,
marked pure hexagons, and marked petal groups avoiding the group of `π o`:
`C_rat J ≤ 3/4 + (2m - 2p + 2h - 2)/16 - n₅/16 - n₆/32 - n_P/16`. -/
def SimultaneousDeletionHypothesis.{u} : Prop :=
  ∀ {V E P : Type u} [Fintype V] [Fintype E] [Fintype P]
    [DecidableEq V] [DecidableEq E] [DecidableEq P]
    (B : Coset.Multigraph V E), IsMinimalCubicBlock B → 4 ≤ Fintype.card V →
    ∀ (o : V) (BF : BlockFactor B o)
    (π : V → P), B.ConnectedPartition π → 2 ≤ Fintype.card P →
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    let h : ℕ := (Finset.univ.filter fun v : P => J.deg FJ v = 0).card
    let n5 : ℕ := (Finset.univ.filter fun g : (J.toSimpleGraph FJ).ConnectedComponent =>
      (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ GroupExpansion.IsPureGroup J FJ g 5).card
    let n6 : ℕ := (Finset.univ.filter fun g : (J.toSimpleGraph FJ).ConnectedComponent =>
      (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ GroupExpansion.IsPureGroup J FJ g 6).card
    let nP : ℕ := (Finset.univ.filter fun g : (J.toSimpleGraph FJ).ConnectedComponent =>
      (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ ∃ X z, GroupExpansion.IsPetalGroup J FJ g X z).card
    C_rat J ≤ 3 / 4 +
      (2 * (Fintype.card (B.Crossing π) : ℚ) - 2 * (Fintype.card P : ℚ) + 2 * (h : ℚ) - 2) / 16 -
      (n5 : ℚ) / 16 - (n6 : ℚ) / 32 - (nP : ℚ) / 16

/-- Exact identity matching `(∑ g, markedBonus g) / 2` to `n5/16 + n6/32 + nP/16`. -/
lemma sum_markedBonus_div_two {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
    [DecidableEq V] [DecidableEq E] [DecidableEq P]
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o) (π : V → P) :
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    let n5 : ℕ := (Finset.univ.filter fun g : (J.toSimpleGraph FJ).ConnectedComponent =>
      (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ GroupExpansion.IsPureGroup J FJ g 5).card
    let n6 : ℕ := (Finset.univ.filter fun g : (J.toSimpleGraph FJ).ConnectedComponent =>
      (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ GroupExpansion.IsPureGroup J FJ g 6).card
    let nP : ℕ := (Finset.univ.filter fun g : (J.toSimpleGraph FJ).ConnectedComponent =>
      (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ ∃ X z, GroupExpansion.IsPetalGroup J FJ g X z).card
    (∑ g : (J.toSimpleGraph FJ).ConnectedComponent, markedBonus B o BF π g) / 2 =
      (n5 : ℚ) / 16 + (n6 : ℚ) / 32 + (nP : ℚ) / 16 := by
  intro J FJ n5 n6 nP
  have hpt : ∀ g : (J.toSimpleGraph FJ).ConnectedComponent,
      markedBonus B o BF π g =
        (if (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ GroupExpansion.IsPureGroup J FJ g 5
          then (1 / 8 : ℚ) else 0) +
        (if (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ GroupExpansion.IsPureGroup J FJ g 6
          then (1 / 16 : ℚ) else 0) +
        (if (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ ∃ X z, GroupExpansion.IsPetalGroup J FJ g X z
          then (1 / 8 : ℚ) else 0) := by
    intro g
    unfold markedBonus
    dsimp only [J, FJ]
    by_cases ho : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (π o) = g
    · simp [ho]
    · simp only [ho, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      by_cases h5 : GroupExpansion.IsPureGroup (B.quotient π) (B.proj π BF.edges) g 5
      · have hnot6 : ¬ GroupExpansion.IsPureGroup (B.quotient π) (B.proj π BF.edges) g 6 := fun h6 => by
          have := h5.1.symm.trans h6.1; omega
        have hnotP : ¬ ∃ X z, GroupExpansion.IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z := by
          rintro ⟨X, z, hX, hd4, _⟩
          have := h5.2 X hX; omega
        simp [h5, hnot6, hnotP]
      · by_cases h6 : GroupExpansion.IsPureGroup (B.quotient π) (B.proj π BF.edges) g 6
        · have hnotP : ¬ ∃ X z, GroupExpansion.IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z := by
            rintro ⟨X, z, hX, hd4, _⟩
            have := h6.2 X hX; omega
          simp [h5, h6, hnotP]
        · by_cases hP : ∃ X z, GroupExpansion.IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z
          · simp [h5, h6, hP]
          · simp [h5, h6, hP]
  rw [Finset.sum_congr rfl fun g _ => hpt g, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ g : (J.toSimpleGraph FJ).ConnectedComponent,
      (if (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ GroupExpansion.IsPureGroup J FJ g 5
        then (1 / 8 : ℚ) else 0) = (n5 : ℚ) / 8 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 : ∑ g : (J.toSimpleGraph FJ).ConnectedComponent,
      (if (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ GroupExpansion.IsPureGroup J FJ g 6
        then (1 / 16 : ℚ) else 0) = (n6 : ℚ) / 16 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : ∑ g : (J.toSimpleGraph FJ).ConnectedComponent,
      (if (J.toSimpleGraph FJ).connectedComponentMk (π o) ≠ g ∧ ∃ X z, GroupExpansion.IsPetalGroup J FJ g X z
        then (1 / 8 : ℚ) else 0) = (nP : ℚ) / 8 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h1, h2, h3]
  ring

/-- Equivalence between `BlockGluing.IsConnectedPartition` and `Coset.Multigraph.ConnectedPartition`. -/
lemma isConnectedPartition_iff_connectedPartition {V E P : Type*}
    [Fintype V] [Fintype E] [Fintype P] [DecidableEq V] [DecidableEq E] [DecidableEq P]
    (G : Coset.Multigraph V E) (π : V → P) :
    IsConnectedPartition G π ↔ G.ConnectedPartition π := by
  constructor
  · rintro ⟨hsurj, hconn⟩
    refine ⟨hsurj, fun q u hu v hv => ?_⟩
    have hqu : π u = q := (mem_filter.mp hu).2
    have hqv : π v = q := (mem_filter.mp hv).2
    obtain ⟨w⟩ := hconn u v (hqu.trans hqv.symm)
    suffices ∀ {a b : V}, (G.toSimpleGraph (G.internalEdges π)).Walk a b → π a = q →
        (G.toSimpleGraph (G.edgesIn (G.fiber π q))).Reachable a b from this w hqu
    intro a b w'
    induction w' with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj _ ih =>
      intro hxq
      rcases hadj with ⟨e, heInt, hpair⟩
      have hπe : π (G.u e) = π (G.v e) := (mem_filter.mp heInt).2
      have hxy : π x = π y := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hπe
        · exact hπe.symm
      have hyq : π y = q := hxy.symm.trans hxq
      have heIn : e ∈ G.edgesIn (G.fiber π q) := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_filter.mpr ⟨mem_univ _,
            mem_filter.mpr ⟨mem_univ _, h1.symm ▸ hxq⟩,
            mem_filter.mpr ⟨mem_univ _, h2.symm ▸ hyq⟩⟩
        · exact mem_filter.mpr ⟨mem_univ _,
            mem_filter.mpr ⟨mem_univ _, h1.symm ▸ hyq⟩,
            mem_filter.mpr ⟨mem_univ _, h2.symm ▸ hxq⟩⟩
      have hadjIn : (G.toSimpleGraph (G.edgesIn (G.fiber π q))).Adj x y := ⟨e, heIn, hpair⟩
      exact hadjIn.reachable.trans (ih hyq)
  · intro hcp
    refine ⟨hcp.surj, fun x y hxy => ?_⟩
    have hx : x ∈ G.fiber π (π x) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hy : y ∈ G.fiber π (π x) := mem_filter.mpr ⟨mem_univ _, hxy.symm⟩
    refine G.reachable_mono ?_ (hcp.conn (π x) x hx y hy)
    intro e he
    obtain ⟨hu, hv⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩

/-- Rational uniform expectation pushforward along a `ConnectedPartition`:
`(∑ A ∈ G.coset ∅, f (G.proj π A)) / |G.coset ∅| = (∑ B ∈ (G.quotient π).coset ∅, f B) / |(G.quotient π).coset ∅|`. -/
lemma avg_proj_eq {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
    [DecidableEq V] [DecidableEq E] [DecidableEq P]
    (G : Coset.Multigraph V E) {π : V → P} (hcp : G.ConnectedPartition π)
    (f : Finset (G.Crossing π) → ℚ) :
    (∑ A ∈ G.coset ∅, f (G.proj π A)) / ((G.coset ∅).card : ℚ) =
      (∑ B ∈ (G.quotient π).coset ∅, f B) / (((G.quotient π).coset ∅).card : ℚ) := by
  have hsum := G.sum_proj_eq (M := ℚ) hcp f
  have hcard := G.card_coset_eq_mul_quotient hcp
  have hKpos : (0 : ℚ) < (((G.coset ∅).filter fun A => G.proj π A = ∅).card : ℚ) := by
    refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, ?_⟩)
    simp [Coset.Multigraph.coset, Coset.Multigraph.boundary_empty, Coset.Multigraph.proj]
  have hQpos : (0 : ℚ) < (((G.quotient π).coset ∅).card : ℚ) :=
    Nat.cast_pos.mpr (coset_empty_card_pos (G.quotient π))
  have hcardQ : ((G.coset ∅).card : ℚ) =
      (((G.coset ∅).filter fun A => G.proj π A = ∅).card : ℚ) *
        (((G.quotient π).coset ∅).card : ℚ) := by exact_mod_cast hcard
  rw [hsum, hcardQ]
  field_simp [hKpos.ne', hQpos.ne']

/-- Direct exact `= tp.val` multiplicity-`≤ 2` uniform tour cover for the 2-vertex cubic
multigraph `Θ₃` (`Fintype.card V = 2`), for BOTH `base89` and `strictSlack`! -/
theorem theta3_exact_uniform_tour_cover.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (hcard2 : Fintype.card V = 2)
    (hreg : IsRegular G 3) (tp : TargetParam) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (tp.val : ℝ)) := by
  obtain ⟨v₀, v₁, hne, _⟩ := Finset.card_eq_two.mp (by rw [Finset.card_univ (α := V)]; exact hcard2)
  have hV_cases : ∀ v : V, v = v₀ ∨ v = v₁ := fun v => by
    have huniv : ({v₀, v₁} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hcard2])
    have : v ∈ ({v₀, v₁} : Finset V) := huniv.symm ▸ Finset.mem_univ v
    simpa using this
  have hedge : ∀ e : E, (G.u e = v₀ ∧ G.v e = v₁) ∨ (G.u e = v₁ ∧ G.v e = v₀) := fun e => by
    rcases hV_cases (G.u e) with hu | hu <;> rcases hV_cases (G.v e) with hv | hv
    · exact absurd (hu.trans hv.symm) (G.loopless e)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd (hu.trans hv.symm) (G.loopless e)
  have hcardE : Fintype.card E = 3 := by
    have h0 := hreg v₀
    unfold Coset.Multigraph.deg at h0
    have hfilt : (Finset.univ.filter fun e : E => G.u e = v₀ ∨ G.v e = v₀) = Finset.univ := by
      ext e; simp only [mem_filter, mem_univ, true_and, iff_true]
      rcases hedge e with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
    rw [hfilt, Finset.card_univ] at h0
    exact h0
  -- Take `Ω₀ = E`: for each `e₀ : E`, use the 2-edge tour `W₀ e₀ = 1_{e ≠ e₀}` with weight `1/3`!
  let p₀ : E → ℝ := fun _ => (1 / 3 : ℝ)
  let W₀ : E → E → ℕ := fun e₀ e => if e = e₀ then 0 else 1
  have hp₀_nn : ∀ e₀, 0 ≤ p₀ e₀ := fun _ => by norm_num [p₀]
  have hp₀_sum : ∑ e₀ : E, p₀ e₀ = 1 := by
    simp only [p₀, Finset.sum_const, Finset.card_univ, hcardE, nsmul_eq_mul]; norm_num
  have hW₀_tour : ∀ e₀ : E, IsTour G (W₀ e₀) := by
    intro e₀
    constructor
    · intro v
      unfold multDeg
      have hfilt : (Finset.univ.filter fun e : E => G.u e = v ∨ G.v e = v) = Finset.univ := by
        ext e; simp only [mem_filter, mem_univ, true_and, iff_true]
        rcases hV_cases v with rfl | rfl <;> rcases hedge e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      rw [hfilt]
      have hsum : ∑ e : E, W₀ e₀ e = 2 := by
        simp only [W₀, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
          smul_eq_mul, mul_one]
        have hcomp : (Finset.univ.filter fun e : E => ¬ e = e₀) = Finset.univ.erase e₀ := by
          ext e; simp [eq_comm]
        rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardE]
      rw [hsum]; exact ⟨1, rfl⟩
    · intro x y
      obtain ⟨e₁, he₁⟩ : (Finset.univ.erase e₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardE]
        omega
      have he₁_supp : e₁ ∈ supportEdges (W₀ e₀) := by
        simp [supportEdges, W₀, (Finset.mem_erase.mp he₁).1]
      have hadj : (G.toSimpleGraph (supportEdges (W₀ e₀))).Adj v₀ v₁ := ⟨e₁, he₁_supp, hedge e₁⟩
      rcases hV_cases x with rfl | rfl <;> rcases hV_cases y with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact hadj.reachable
      · exact hadj.symm.reachable
      · exact SimpleGraph.Reachable.refl _
  have hW₀_le2 : ∀ e₀ e, W₀ e₀ e ≤ 2 := fun e₀ e => by dsimp only [W₀]; split_ifs <;> omega
  have hW₀_load : ∀ e : E, ∑ e₀ : E, p₀ e₀ * (W₀ e₀ e : ℝ) ≤ (tp.val : ℝ) := by
    intro e
    have hsum : ∑ e₀ : E, p₀ e₀ * (W₀ e₀ e : ℝ) = (2 / 3 : ℝ) := by
      have hrew : ∑ e₀ : E, p₀ e₀ * (W₀ e₀ e : ℝ) =
          (1 / 3 : ℝ) * ∑ e₀ : E, (if e = e₀ then (0 : ℝ) else 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₀ _ => by dsimp only [p₀, W₀]; split_ifs <;> simp
      rw [hrew, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcomp : (Finset.univ.filter fun e₀ : E => ¬ e = e₀) = Finset.univ.erase e := by
        ext x; simp [eq_comm]
      rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardE]
      norm_num
    rw [hsum]
    have hge : ((2 : ℚ) / 3 : ℝ) ≤ (tp.val : ℝ) := by exact_mod_cast tp.val_ge_two_thirds
    simpa using hge
  have hw1 : (tp.val : ℝ) ≤ 1 := by
    have : tp.val ≤ 1 := le_trans tp.val_le_eight_ninths (by norm_num)
    exact_mod_cast this
  obtain ⟨p', W', hp'_nn, hp'_sum, hT', hle2', hexact⟩ :=
    exact_alpha_padding_mult_le_two_real G p₀ hp₀_nn hp₀_sum W₀ hW₀_tour hW₀_le2 (tp.val : ℝ) hw1 hW₀_load
  exact ⟨E × (E → Bool), inferInstance, p', W', hp'_nn, hp'_sum, hT', hle2', hexact⟩

end DeletionHypothesisAndUtils

/-! ## Section 2: Factor Circuits, Cycle Enumeration, & Table 2 Local Triggers -/

section LocalTriggers

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Edge set of a connected component `c` of `(G, F)`. -/
def compEdges (G : Coset.Multigraph V E) (F : Finset E)
    (c : (G.toSimpleGraph F).ConnectedComponent) : Finset E :=
  F.filter fun e => (G.toSimpleGraph F).connectedComponentMk (G.u e) = c

/-- Family of edge sets of all connected components of a 2-factor `F`. -/
def factorCircuits (G : Coset.Multigraph V E) (F : Finset E) : Finset (Finset E) :=
  Finset.univ.image (compEdges G F)

lemma mem_compEdges_iff (G : Coset.Multigraph V E) (F : Finset E)
    (c : (G.toSimpleGraph F).ConnectedComponent) (e : E) :
    e ∈ compEdges G F c ↔ e ∈ F ∧ (G.toSimpleGraph F).connectedComponentMk (G.u e) = c := by
  simp [compEdges]

lemma compEdges_v_eq (G : Coset.Multigraph V E) (F : Finset E)
    (c : (G.toSimpleGraph F).ConnectedComponent) {e : E} (he : e ∈ compEdges G F c) :
    (G.toSimpleGraph F).connectedComponentMk (G.v e) = c := by
  obtain ⟨heF, hu⟩ := (mem_compEdges_iff G F c e).mp he
  have hadj : (G.toSimpleGraph F).Adj (G.u e) (G.v e) := ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩
  exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hu

lemma compEdges_subset_edgesIn (G : Coset.Multigraph V E) (F : Finset E)
    (c : (G.toSimpleGraph F).ConnectedComponent) :
    compEdges G F c ⊆ G.edgesIn (G.compVerts F c) := by
  intro e he
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff G F c e).mp he).2⟩
  · exact mem_filter.mpr ⟨mem_univ _, compEdges_v_eq G F c he⟩

lemma deg_compEdges_eq (G : Coset.Multigraph V E) (F : Finset E)
    (c : (G.toSimpleGraph F).ConnectedComponent) (v : V) :
    G.deg (compEdges G F c) v =
      if (G.toSimpleGraph F).connectedComponentMk v = c then G.deg F v else 0 := by
  split_ifs with hv
  · unfold Coset.Multigraph.deg
    congr 1; ext e
    simp only [compEdges, mem_filter]
    constructor
    · rintro ⟨⟨heF, _⟩, hinc⟩; exact ⟨heF, hinc⟩
    · rintro ⟨heF, hinc⟩
      refine ⟨⟨heF, ?_⟩, hinc⟩
      rcases hinc with rfl | rfl
      · exact hv
      · have hadj : (G.toSimpleGraph F).Adj (G.u e) (G.v e) := ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hv
  · apply Finset.card_eq_zero.mpr
    ext e; simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro he hinc
    rcases hinc with rfl | rfl
    · exact hv ((mem_compEdges_iff G F c e).mp he).2
    · exact hv (compEdges_v_eq G F c he)

lemma compEdges_mem_coset_empty (G : Coset.Multigraph V E) {F : Finset E}
    (hF : F ∈ G.coset ∅) (c : (G.toSimpleGraph F).ConnectedComponent) :
    compEdges G F c ∈ G.coset ∅ := by
  simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and]
  ext v
  simp only [Coset.Multigraph.mem_boundary, notMem_empty, iff_false, deg_compEdges_eq]
  split_ifs
  · exact Nat.not_odd_iff_even.mpr (G.even_deg_of_mem_coset_empty hF v)
  · decide

lemma twoFactor_mem_coset_empty (G : Coset.Multigraph V E) {F : Finset E} (hF : IsTwoFactor G F) :
    F ∈ G.coset ∅ := by
  simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and]
  ext v; simp only [Coset.Multigraph.mem_boundary, notMem_empty, iff_false, hF v]; decide

lemma compEdges_nonempty (G : Coset.Multigraph V E) {F : Finset E} (hF : IsTwoFactor G F)
    (c : (G.toSimpleGraph F).ConnectedComponent) : (compEdges G F c).Nonempty := by
  have hc_out : (G.toSimpleGraph F).connectedComponentMk c.out = c := c.out_eq
  have hdeg : G.deg (compEdges G F c) c.out = 2 := by
    rw [deg_compEdges_eq, ite_eq_left hc_out, hF]
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < G.deg (compEdges G F c) c.out by omega)
  exact ⟨e, (mem_filter.mp he).1⟩

lemma compEdges_disjoint (G : Coset.Multigraph V E) (F : Finset E)
    {c₁ c₂ : (G.toSimpleGraph F).ConnectedComponent} (hne : c₁ ≠ c₂) :
    Disjoint (compEdges G F c₁) (compEdges G F c₂) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  exact hne (((mem_compEdges_iff G F c₁ e).mp h1).2.symm.trans ((mem_compEdges_iff G F c₂ e).mp h2).2)

lemma compEdges_injective (G : Coset.Multigraph V E) {F : Finset E} (hF : IsTwoFactor G F) :
    Function.Injective (compEdges G F) := by
  intro c₁ c₂ heq
  by_contra hne
  obtain ⟨e, he⟩ := compEdges_nonempty G hF c₁
  exact Finset.disjoint_left.mp (compEdges_disjoint G F hne) he (heq ▸ he)

lemma factorCircuits_pairwiseDisjoint (G : Coset.Multigraph V E) (F : Finset E) :
    ((factorCircuits G F : Finset (Finset E)) : Set (Finset E)).PairwiseDisjoint id := by
  intro D₁ hD₁ D₂ hD₂ hne
  rcases mem_image.mp hD₁ with ⟨c₁, _, rfl⟩
  rcases mem_image.mp hD₂ with ⟨c₂, _, rfl⟩
  exact compEdges_disjoint G F (fun h => hne (congrArg _ h))

lemma biUnion_factorCircuits_eq (G : Coset.Multigraph V E) (F : Finset E) :
    (factorCircuits G F).biUnion id = F := by
  ext e
  simp only [factorCircuits, mem_biUnion, mem_image, mem_univ, true_and, id_eq]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, he⟩; exact ((mem_compEdges_iff G F c e).mp he).1
  · intro heF
    exact ⟨compEdges G F ((G.toSimpleGraph F).connectedComponentMk (G.u e)), ⟨_, rfl⟩,
      (mem_compEdges_iff G F _ e).mpr ⟨heF, rfl⟩⟩

lemma compEdges_card_eq_compVerts_card (G : Coset.Multigraph V E) {F : Finset E}
    (hF : IsTwoFactor G F) (c : (G.toSimpleGraph F).ConnectedComponent) :
    (compEdges G F c).card = (G.compVerts F c).card := by
  have hh := G.handshake_subset (compEdges G F c) (G.compVerts F c)
  have hin : compEdges G F c ∩ G.edgesIn (G.compVerts F c) = compEdges G F c :=
    Finset.inter_eq_left.mpr (compEdges_subset_edgesIn G F c)
  have hcut : compEdges G F c ∩ G.edgesCut (G.compVerts F c) = ∅ := by
    ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
    intro he hc
    have hsub := compEdges_subset_edgesIn G F c he
    obtain ⟨hu, hv⟩ := (mem_filter.mp hsub).2
    rcases (mem_filter.mp hc).2 with ⟨_, hvn⟩ | ⟨hun, _⟩
    · exact hvn hv
    · exact hun hu
  have hsum : ∑ v ∈ G.compVerts F c, G.deg (compEdges G F c) v = 2 * (G.compVerts F c).card := by
    calc ∑ v ∈ G.compVerts F c, G.deg (compEdges G F c) v
        = ∑ _v ∈ G.compVerts F c, 2 := Finset.sum_congr rfl fun v hv => by
            rw [deg_compEdges_eq, ite_eq_left (mem_filter.mp hv).2, hF]
      _ = 2 * (G.compVerts F c).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hin, hcut, card_empty, add_zero, hsum] at hh
  omega

/-- Enumerate any circuit `c` of a 2-factor `F` in a simple graph (e.g. a minimal cubic block
of order `≥ 4`) as a simple `k`-cycle `v : Fin k → V`, `e : Fin k → E` with `e i` joining
`v i` and `v (i + 1)` (`NeZero k`). -/
theorem enumerate_factor_circuit (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (hV4 : 4 ≤ Fintype.card V) {F : Finset E} (hF : IsTwoFactor B F)
    (c : (B.toSimpleGraph F).ConnectedComponent) :
    let V_D := B.compVerts F c
    let D := compEdges B F c
    let k := V_D.card
    ∃ (hk3 : 3 ≤ k) (v : Fin k → V) (e : Fin k → E),
      Function.Injective v ∧ Function.Injective e ∧
      Finset.univ.image v = V_D ∧
      Finset.univ.image e = D ∧
      ∀ i : Fin k,
        ({B.u (e i), B.v (e i)} : Finset V) = {v i, v (GroupExpansion.nextMod (by omega) i)} := by
  intro V_D D k
  have hsimp : IsSimple B := fun _ _ h => minimal_block_simple B hmin hV4 h
  have hDcard : D.card = k := compEdges_card_eq_compVerts_card B hF c
  -- Pick starting vertex `s = c.out` and an incident edge `e₀ ∈ D ∩ B.starAt s`.
  let s : V := c.out
  have hmk_s : (B.toSimpleGraph F).connectedComponentMk s = c := c.out_eq
  have hs_in : s ∈ V_D := mem_filter.mpr ⟨mem_univ _, hmk_s⟩
  have hdegD_s : B.deg D s = 2 := by rw [deg_compEdges_eq, ite_eq_left hmk_s, hF]
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (show 0 < B.deg D s by omega)
  obtain ⟨he₀D, he₀inc⟩ := mem_filter.mp he₀
  have he₀F : e₀ ∈ F := ((mem_compEdges_iff B F c e₀).mp he₀D).1
  have he₀S : e₀ ∈ B.starAt s := mem_filter.mpr ⟨mem_univ _, he₀inc⟩
  obtain ⟨t, ht1, a, ea, ha_inj, hea_inj, ha_mem, hea_F, _, hea0, heam, heat⟩ :=
    GroupExpansion.trace_deg2_return B F s e₀ he₀F he₀S (fun w _ => hF w)
  -- `S_cyc = insert s (univ.image a)` equals `V_D`, so `k = t + 1`!
  have hs_not : s ∉ Finset.univ.image a := by
    intro h; rcases mem_image.mp h with ⟨i, _, hi⟩
    exact (mem_erase.mp (ha_mem i)).1 hi
  let S_cyc : Finset V := insert s (Finset.univ.image a)
  have hScyc_sub : S_cyc ⊆ V_D := by
    intro w hw; rcases mem_insert.mp hw with rfl | hw
    · exact hs_in
    · rcases mem_image.mp hw with ⟨i, _, rfl⟩
      have hm := (mem_erase.mp (ha_mem i)).2
      rwa [hmk_s] at hm
  have hE_sub : Finset.univ.image ea ⊆ D ∩ B.edgesIn S_cyc := by
    intro x hx
    rcases mem_image.mp hx with ⟨j, _, rfl⟩
    have hpair_sub : ({B.u (ea j), B.v (ea j)} : Finset V) ⊆ S_cyc := by
      by_cases h0 : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hea0]
        intro w hw; rcases mem_insert.mp hw with rfl | hw
        · exact mem_insert_self _ _
        · exact mem_singleton.mp hw ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
      · by_cases hlast : j.val = t
        · have : j = ⟨t, by omega⟩ := Fin.ext hlast; rw [this, heat]
          intro w hw; rcases mem_insert.mp hw with rfl | hw
          · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
          · exact mem_singleton.mp hw ▸ mem_insert_self _ _
        · have hm := heam ⟨j.val - 1, by omega⟩ (by dsimp; omega)
          have hj : (⟨j.val - 1 + 1, by omega⟩ : Fin (t + 1)) = j := Fin.ext (by dsimp; omega)
          rw [hj] at hm; rw [hm]
          intro w hw; rcases mem_insert.mp hw with rfl | hw
          · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
          · exact mem_singleton.mp hw ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
    have hu_in : B.u (ea j) ∈ S_cyc := hpair_sub (by simp)
    have hv_in : B.v (ea j) ∈ S_cyc := hpair_sub (by simp)
    have hmemD : ea j ∈ D := (mem_compEdges_iff B F c _).mpr
      ⟨hea_F j, (mem_filter.mp (hScyc_sub hu_in)).2⟩
    exact mem_inter.mpr ⟨hmemD, mem_filter.mpr ⟨mem_univ _, hu_in, hv_in⟩⟩
  have hScyc_nocut : F ∩ B.edgesCut S_cyc = ∅ := by
    have hh := B.handshake_subset F S_cyc
    have hsum : ∑ w ∈ S_cyc, B.deg F w = 2 * (t + 1) := by
      calc ∑ w ∈ S_cyc, B.deg F w = ∑ _w ∈ S_cyc, 2 := Finset.sum_congr rfl fun w _ => hF w
        _ = 2 * S_cyc.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (t + 1) := by
            rw [card_insert_of_notMem hs_not, card_image_of_injective _ ha_inj, card_univ,
              Fintype.card_fin]
    have hDsubF : D ⊆ F := fun x hx => ((mem_compEdges_iff B F c x).mp hx).1
    have hge : t + 1 ≤ (F ∩ B.edgesIn S_cyc).card := by
      have h1 : t + 1 = (Finset.univ.image ea).card := by
        rw [card_image_of_injective _ hea_inj, card_univ, Fintype.card_fin]
      have h2 : (Finset.univ.image ea).card ≤ (D ∩ B.edgesIn S_cyc).card := card_le_card hE_sub
      have h3 : (D ∩ B.edgesIn S_cyc).card ≤ (F ∩ B.edgesIn S_cyc).card :=
        card_le_card (Finset.inter_subset_inter_right hDsubF)
      omega
    rw [hsum] at hh
    exact card_eq_zero.mp (by omega)
  have hScyc_eq : S_cyc = V_D := by
    apply Finset.Subset.antisymm hScyc_sub
    intro w hw; by_contra hnot
    have hr : (B.toSimpleGraph F).Reachable s w :=
      SimpleGraph.ConnectedComponent.exact (hmk_s.trans (mem_filter.mp hw).2.symm)
    obtain ⟨x, hxF, hxCut⟩ := GroupExpansion.exists_edge_cut_of_reachable B (mem_insert_self s _) hnot hr
    have hm : x ∈ F ∩ B.edgesCut S_cyc := mem_inter.mpr ⟨hxF, hxCut⟩
    rw [hScyc_nocut] at hm; exact notMem_empty x hm
  have hk_eq : k = t + 1 := by
    dsimp only [k]; rw [← hScyc_eq, card_insert_of_notMem hs_not,
      card_image_of_injective _ ha_inj, card_univ, Fintype.card_fin]
  have hE_eq : Finset.univ.image ea = D := by
    apply Finset.eq_of_subset_of_card_le (hE_sub.trans Finset.inter_subset_left)
    rw [card_image_of_injective _ hea_inj, card_univ, Fintype.card_fin, hDcard, hk_eq]
  -- Since `B` is simple, `ea 0 ≠ ea t` cannot have the same endpoints `{s, a 0}`, so `2 ≤ t`, i.e., `3 ≤ k`!
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht_eq1 : t = 1 := by omega
    have h0ne : (⟨0, by omega⟩ : Fin (t + 1)) ≠ ⟨t, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have he_ne : ea ⟨0, by omega⟩ ≠ ea ⟨t, by omega⟩ := fun h => h0ne (hea_inj h)
    have hidx : (⟨t - 1, by omega⟩ : Fin t) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hpair_eq : ({B.u (ea ⟨0, by omega⟩), B.v (ea ⟨0, by omega⟩)} : Finset V) =
        {B.u (ea ⟨t, by omega⟩), B.v (ea ⟨t, by omega⟩)} := by
      rw [hea0, heat, hidx, Finset.pair_comm]
    have hpair_or : (B.u (ea ⟨0, by omega⟩) = B.u (ea ⟨t, by omega⟩) ∧
                     B.v (ea ⟨0, by omega⟩) = B.v (ea ⟨t, by omega⟩)) ∨
                    (B.u (ea ⟨0, by omega⟩) = B.v (ea ⟨t, by omega⟩) ∧
                     B.v (ea ⟨0, by omega⟩) = B.u (ea ⟨t, by omega⟩)) := by
      have hu : B.u (ea ⟨0, by omega⟩) ∈ ({B.u (ea ⟨t, by omega⟩), B.v (ea ⟨t, by omega⟩)} : Finset V) := by
        rw [← hpair_eq]; simp
      have hv : B.v (ea ⟨0, by omega⟩) ∈ ({B.u (ea ⟨t, by omega⟩), B.v (ea ⟨t, by omega⟩)} : Finset V) := by
        rw [← hpair_eq]; simp
      simp only [mem_insert, mem_singleton] at hu hv
      have hne1 := B.loopless (ea ⟨0, by omega⟩)
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact absurd (hu.trans hv.symm) hne1
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
      · exact absurd (hu.trans hv.symm) hne1
    exact he_ne (hsimp _ _ hpair_or)
  have hk3 : 3 ≤ k := by omega
  let v : Fin k → V := fun i =>
    if h0 : i.val = 0 then s else a ⟨i.val - 1, by omega⟩
  let e : Fin k → E := fun i => ea ⟨i.val, by omega⟩
  refine ⟨hk3, v, e, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [v] at hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      exact absurd (hij ▸ mem_image_of_mem a (mem_univ _)) hs_not
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      exact absurd (hij.symm ▸ mem_image_of_mem a (mem_univ _)) hs_not
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (ha_inj hij)
      dsimp at hval
      exact Fin.ext (by omega)
  · intro i j hij
    have hval := congrArg Fin.val (hea_inj hij)
    dsimp at hval
    exact Fin.ext hval
  · rw [← hScyc_eq]; ext w
    simp only [S_cyc, mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [v]; split_ifs with h0
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨i.val - 1, by omega⟩, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [v]⟩
      · exact ⟨⟨j.val + 1, by omega⟩, by simp [v]⟩
  · rw [← hE_eq]; ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨⟨j.val, by omega⟩, rfl⟩
  · intro i
    by_cases hi0 : i.val = 0
    · have h1 : (i.val + 1) % k = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
      have h1ne : (i.val + 1) % k ≠ 0 := by omega
      have he_eq : e i = ea ⟨0, by omega⟩ := congrArg ea (Fin.ext hi0)
      have hv1 : v i = s := by dsimp only [v]; exact dite_eq_left hi0
      have hv2 : v (GroupExpansion.nextMod (by omega) i) = a ⟨0, by omega⟩ := by
        dsimp only [v, GroupExpansion.nextMod]
        rw [dite_eq_right h1ne]
        exact congrArg a (Fin.ext (by dsimp; omega))
      rw [he_eq, hv1, hv2]; exact hea0
    · by_cases hlast : i.val + 1 = k
      · have hmod : (i.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        have he_eq : e i = ea ⟨t, by omega⟩ := congrArg ea (Fin.ext (by dsimp; omega))
        have hv1 : v i = a ⟨t - 1, by omega⟩ := by
          dsimp only [v]; rw [dite_eq_right hi0]; exact congrArg a (Fin.ext (by dsimp; omega))
        have hv2 : v (GroupExpansion.nextMod (by omega) i) = s := by
          dsimp only [v, GroupExpansion.nextMod]; exact dite_eq_left hmod
        rw [he_eq, hv1, hv2]; exact heat
      · have hlt : i.val + 1 < k := by omega
        have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlt
        have hmod_ne : (i.val + 1) % k ≠ 0 := by omega
        have hm := heam ⟨i.val - 1, by omega⟩ (by dsimp; omega)
        have he_eq : e i = ea ⟨i.val - 1 + 1, by omega⟩ := congrArg ea (Fin.ext (by dsimp; omega))
        have hv1 : v i = a ⟨i.val - 1, by omega⟩ := by dsimp only [v]; exact dite_eq_right hi0
        have hv2 : v (GroupExpansion.nextMod (by omega) i) = a ⟨i.val - 1 + 1, by omega⟩ := by
          dsimp only [v, GroupExpansion.nextMod]; rw [dite_eq_right hmod_ne]
          exact congrArg a (Fin.ext (by dsimp; omega))
        rw [he_eq, hv1, hv2]; exact hm

/-- Shared cycle-space feasibility lemma (§7.4): given a pattern `P ⊆ D` on a circuit `D ⊆ B.edgesIn V_D`
with boundary `{a, b}` (`a ≠ b`, `a, b ∈ V_D`) and two exit edges `ex_a, ex_b ∈ B.edgesCut V_D`
joining `a, b` to vertices `w_a, w_b ∉ V_D` reachable from each other in `B.edgesOut V_D`,
there exists `U₀ ∈ B.coset ∅` with `U₀ ∩ D = P`! -/
lemma exists_circuit_completion_of_same_ext_comp
    (B : Coset.Multigraph V E) (V_D : Finset V) (D P : Finset E)
    (hDsub : D ⊆ B.edgesIn V_D) (hPsub : P ⊆ D)
    (a b w_a w_b : V) (hab : a ≠ b) (haV : a ∈ V_D) (hbV : b ∈ V_D)
    (hwa : w_a ∉ V_D) (hwb : w_b ∉ V_D)
    (hPbd : B.boundary P = {a, b})
    (ex_a ex_b : E)
    (hex_a : ({B.u ex_a, B.v ex_a} : Finset V) = {a, w_a})
    (hex_b : ({B.u ex_b, B.v ex_b} : Finset V) = {b, w_b})
    (hreach : (B.toSimpleGraph (B.edgesOut V_D)).Reachable w_a w_b) :
    ∃ U₀ ∈ B.coset ∅, U₀ ∩ D = P := by
  obtain ⟨Q, hQsub, hQbd⟩ := B.exists_boundary_symmDiff_pair hreach
  have hex_a_notD : ex_a ∉ D := fun h => by
    have hin := (mem_filter.mp (hDsub h)).2
    have hm : w_a ∈ ({B.u ex_a, B.v ex_a} : Finset V) := by rw [hex_a]; simp
    rcases mem_insert.mp hm with h1 | h2
    · exact hwa (h1 ▸ hin.1)
    · exact hwa ((mem_singleton.mp h2) ▸ hin.2)
  have hex_b_notD : ex_b ∉ D := fun h => by
    have hin := (mem_filter.mp (hDsub h)).2
    have hm : w_b ∈ ({B.u ex_b, B.v ex_b} : Finset V) := by rw [hex_b]; simp
    rcases mem_insert.mp hm with h1 | h2
    · exact hwb (h1 ▸ hin.1)
    · exact hwb ((mem_singleton.mp h2) ▸ hin.2)
  have hQ_disj_D : Disjoint Q D := by
    rw [Finset.disjoint_left]
    intro e heQ heD
    exact (mem_filter.mp (hQsub heQ)).2.1 (mem_filter.mp (hDsub heD)).2.1
  have hbd_ex_a : B.boundary {ex_a} = {a, w_a} := by
    rw [B.boundary_singleton]; exact hex_a
  have hbd_ex_b : B.boundary {ex_b} = {b, w_b} := by
    rw [B.boundary_singleton]; exact hex_b
  let U₀ : Finset E := symmDiff (symmDiff P {ex_a}) (symmDiff {ex_b} Q)
  refine ⟨U₀, ?_, ?_⟩
  · simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and]
    simp only [U₀, Coset.Multigraph.boundary_symmDiff, hPbd, hbd_ex_a, hbd_ex_b, hQbd]
    have hwa_ne : a ≠ w_a := fun h => hwa (h ▸ haV)
    have hwb_ne : b ≠ w_b := fun h => hwb (h ▸ hbV)
    ext x
    simp only [mem_symmDiff, mem_insert, mem_singleton, notMem_empty, iff_false]
    by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : x = w_a <;> by_cases h4 : x = w_b <;>
      simp_all
  · ext e
    simp only [U₀, mem_inter, mem_symmDiff, mem_singleton]
    have h1 : e ∈ D → e ≠ ex_a := fun h heq => hex_a_notD (heq ▸ h)
    have h2 : e ∈ D → e ≠ ex_b := fun h heq => hex_b_notD (heq ▸ h)
    have h3 : e ∈ D → e ∉ Q := fun h hQ => Finset.disjoint_left.mp hQ_disj_D hQ h
    constructor
    · rintro ⟨hU, heD⟩
      have hn1 := h1 heD; have hn2 := h2 heD; have hn3 := h3 heD
      tauto
    · intro heP
      have heD := hPsub heP
      have hn1 := h1 heD; have hn2 := h2 heD; have hn3 := h3 heD
      exact ⟨Or.inl ⟨Or.inl ⟨heP, hn1⟩, by tauto⟩, heD⟩

/-- On a 10-element cycle `side : Fin 10 → Bool`, either `side` strictly alternates
(`∀ i, side i ≠ side (i + 1)`) OR there are at least 2 distinct indices `i₁ ≠ i₂`
with `side i = side (i + 1)`. -/
lemma fin10_bool_alt_or_two_equal (side : Fin 10 → Bool) :
    (∀ i : Fin 10, side i ≠ side (i + 1)) ∨
    2 ≤ (Finset.univ.filter fun i : Fin 10 => side i = side (i + 1)).card := by
  by_cases hall : ∀ i : Fin 10, side i ≠ side (i + 1)
  · exact Or.inl hall
  · right
    -- Parity of transitions around a cycle of even length 10 is even!
    have htrans_even : Even (Finset.univ.filter fun i : Fin 10 => side i ≠ side (i + 1)).card := by
      -- Sum mod 2 of `(if side i ≠ side (i+1) then 1 else 0)` = `∑ ((side i).toNat + (side (i+1)).toNat) = 2 * ∑ (side i).toNat`!
      have hmod : (Finset.univ.filter fun i : Fin 10 => side i ≠ side (i + 1)).card % 2 = 0 := by
        rw [Finset.card_filter, Finset.sum_nat_mod]
        have hstep : ∀ i : Fin 10,
            (if side i ≠ side (i + 1) then 1 else 0) % 2 =
            ((side i).toNat + (side (i + 1)).toNat) % 2 := fun i => by
          cases side i <;> cases side (i + 1) <;> decide
        rw [Finset.sum_congr rfl fun i _ => hstep i, ← Finset.sum_nat_mod, Finset.sum_add_distrib]
        have hshift : ∑ i : Fin 10, (side (i + 1)).toNat = ∑ i : Fin 10, (side i).toNat := by
          refine Fintype.sum_equiv (Equiv.addRight (1 : Fin 10)) _ _ (fun _ => rfl)
        rw [hshift]
        omega
      exact Nat.even_iff.mpr hmod
    have hsum10 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 10)))
      (p := fun i => side i = side (i + 1))
    simp only [Finset.card_univ, Fintype.card_fin] at hsum10
    have hneq_eq : (Finset.univ.filter fun i : Fin 10 => ¬ side i = side (i + 1)) =
        Finset.univ.filter fun i : Fin 10 => side i ≠ side (i + 1) := by ext i; simp
    rw [hneq_eq] at hsum10
    have hpos : 1 ≤ (Finset.univ.filter fun i : Fin 10 => side i = side (i + 1)).card := by
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      exact Finset.card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩⟩
    rcases htrans_even with ⟨t, ht⟩
    omega

/-- Complete Table 2 local trigger data for a non-Hamiltonian circuit `D = compEdges B BF.edges c`
of length `k ≤ 10` in a minimal cubic block `B` (`|V| ≥ 4`). -/
structure LocalTriggerSpec (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o)
    (c : (B.toSimpleGraph BF.edges).ConnectedComponent) where
  row : TriggerRow
  hk : (B.compVerts BF.edges c).card = row.k
  v : Fin row.k → V
  e : Fin row.k → E
  hv_inj : Function.Injective v
  he_inj : Function.Injective e
  hv_img : Finset.univ.image v = B.compVerts BF.edges c
  he_img : Finset.univ.image e = compEdges B BF.edges c
  hedge : ∀ i : Fin row.k, ({B.u (e i), B.v (e i)} : Finset V) = {v i, v (i + 1)}
  singletons : Finset (Fin row.k)
  card_singletons : singletons.card = row.delta
  pairs : Finset (Fin row.k)
  card_pairs : pairs.card = 4
  prob : Finset E → ℚ
  prob_bounds : ∀ U ∈ B.coset ∅, 0 ≤ prob U ∧ prob U ≤ 1
  prob_depends_on_D : ∀ U₁ U₂ : Finset E,
    U₁ ∩ compEdges B BF.edges c = U₂ ∩ compEdges B BF.edges c → prob U₁ = prob U₂
  prob_empty : ∀ U ∈ B.coset ∅, U ∩ compEdges B BF.edges c = ∅ → prob U = row.accept0
  prob_sing : ∀ U ∈ B.coset ∅, ∀ i ∈ singletons,
    U ∩ compEdges B BF.edges c = {e i} → prob U = row.accept1
  prob_pair : ∀ U ∈ B.coset ∅, ∀ i ∈ pairs,
    U ∩ compEdges B BF.edges c = {e i, e (i + 1)} → prob U = row.accept2
  prob_zero_other : ∀ U ∈ B.coset ∅,
    U ∩ compEdges B BF.edges c ≠ ∅ →
    (∀ i ∈ singletons, U ∩ compEdges B BF.edges c ≠ {e i}) →
    (∀ i ∈ pairs, U ∩ compEdges B BF.edges c ≠ {e i, e (i + 1)}) →
    prob U = 0
  mass_empty : row.P0 ≠ 0 →
    (((B.coset ∅).filter fun U => U ∩ compEdges B BF.edges c = ∅).card : ℚ) /
      ((B.coset ∅).card : ℚ) = row.availMass
  mass_sing : ∀ i ∈ singletons,
    (((B.coset ∅).filter fun U => U ∩ compEdges B BF.edges c = {e i}).card : ℚ) /
      ((B.coset ∅).card : ℚ) = row.availMass
  mass_pair : row.P2 ≠ 0 → ∀ i ∈ pairs,
    (((B.coset ∅).filter fun U => U ∩ compEdges B BF.edges c = {e i, e (i + 1)}).card : ℚ) /
      ((B.coset ∅).card : ℚ) = row.availMass

/-- Exact total trigger probability of any `LocalTriggerSpec` equals `row.P0 + row.P1 + row.P2 ≤ 3/50`. -/
lemma LocalTriggerSpec.avg_prob_eq {B : Coset.Multigraph V E} {o : V} {BF : BlockFactor B o}
    {c : (B.toSimpleGraph BF.edges).ConnectedComponent}
    (spec : LocalTriggerSpec B o BF c) :
    (∑ U ∈ B.coset ∅, spec.prob U) / ((B.coset ∅).card : ℚ) =
      spec.row.P0 + spec.row.P1 + spec.row.P2 := by
  let D := compEdges B BF.edges c
  let S0 := (B.coset ∅).filter fun U => U ∩ D = ∅
  let S1 (i : Fin spec.row.k) := (B.coset ∅).filter fun U => U ∩ D = {spec.e i}
  let S2 (i : Fin spec.row.k) := (B.coset ∅).filter fun U => U ∩ D = {spec.e i, spec.e (i + 1)}
  have hcard_pos : (0 : ℚ) < ((B.coset ∅).card : ℚ) :=
    Nat.cast_pos.mpr (coset_empty_card_pos B)
  -- `e i ≠ e (i + 1)` since `row.k ≥ 5`!
  have hk5 : 5 ≤ spec.row.k := by cases spec.row <;> decide
  have he_ne_next : ∀ i : Fin spec.row.k, spec.e i ≠ spec.e (i + 1) := fun i h => by
    have h1 := congrArg Fin.val (spec.he_inj h)
    have hadd : (i + 1).val = (i.val + 1) % spec.row.k := by simp [Fin.val_add]
    rw [hadd] at h1
    by_cases hlast : i.val + 1 = spec.row.k
    · rw [hlast, Nat.mod_self] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  -- Distinctness of patterns: `∅` has card 0, `{e i}` has card 1, `{e i, e (i+1)}` has card 2!
  have hpair_inj : ∀ i j : Fin spec.row.k,
      ({spec.e i, spec.e (i + 1)} : Finset E) = {spec.e j, spec.e (j + 1)} → i = j := by
    intro i j heq
    have hmem : spec.e i ∈ ({spec.e j, spec.e (j + 1)} : Finset E) := by rw [← heq]; simp
    have hmem2 : spec.e (i + 1) ∈ ({spec.e j, spec.e (j + 1)} : Finset E) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hmem hmem2
    rcases hmem with h1 | h1
    · exact spec.he_inj h1
    · rcases hmem2 with h2 | h2
      · -- `i = j + 1` and `i + 1 = j`, so `2 ≡ 0 (mod k)`, impossible for `k ≥ 5`!
        have hi : i = j + 1 := spec.he_inj h1
        have hj : i + 1 = j := spec.he_inj h2
        have h2eq : j + (1 + 1) = j + 0 := by rw [← add_assoc, add_zero]; exact hi ▸ hj
        have h2z : (1 + 1 : Fin spec.row.k) = 0 := add_left_cancel h2eq
        have hval := congrArg Fin.val h2z
        have h2val : (1 + 1 : Fin spec.row.k).val = 2 := by cases spec.row <;> decide
        have h0val : (0 : Fin spec.row.k).val = 0 := rfl
        omega
      · exact absurd (spec.he_inj h1) (fun h => he_ne_next i (congrArg spec.e (h.trans (spec.he_inj h2).symm)))
  -- Pointwise decomposition of `spec.prob U`:
  have hpt : ∀ U ∈ B.coset ∅,
      spec.prob U =
        (if U ∩ D = ∅ then spec.row.accept0 else 0) +
        (∑ i ∈ spec.singletons, if U ∩ D = {spec.e i} then spec.row.accept1 else 0) +
        (∑ i ∈ spec.pairs, if U ∩ D = {spec.e i, spec.e (i + 1)} then spec.row.accept2 else 0) := by
    intro U hU
    by_cases h0 : U ∩ D = ∅
    · have h1 : ∀ i ∈ spec.singletons, U ∩ D ≠ {spec.e i} := fun i _ h => by
        rw [h0] at h; exact (Finset.singleton_nonempty _).ne_empty h.symm
      have h2 : ∀ i ∈ spec.pairs, U ∩ D ≠ {spec.e i, spec.e (i + 1)} := fun i _ h => by
        rw [h0] at h; exact (Finset.insert_nonempty _ _).ne_empty h.symm
      rw [spec.prob_empty U hU h0, ite_eq_left h0,
        Finset.sum_eq_zero (fun i hi => ite_eq_right (h1 i hi)),
        Finset.sum_eq_zero (fun i hi => ite_eq_right (h2 i hi))]
      ring
    · by_cases h1 : ∃ i ∈ spec.singletons, U ∩ D = {spec.e i}
      · obtain ⟨i₀, hi₀, heq⟩ := h1
        have h2 : ∀ j ∈ spec.pairs, U ∩ D ≠ {spec.e j, spec.e (j + 1)} := fun j _ h => by
          have hc := congrArg Finset.card (heq.symm.trans h)
          rw [Finset.card_singleton, Finset.card_pair (he_ne_next j)] at hc; omega
        have hsum1 : ∑ i ∈ spec.singletons, (if U ∩ D = {spec.e i} then spec.row.accept1 else 0) =
            spec.row.accept1 := by
          rw [← Finset.add_sum_erase _ _ hi₀, ite_eq_left heq]
          have hrest : ∑ i ∈ spec.singletons.erase i₀,
              (if U ∩ D = {spec.e i} then spec.row.accept1 else 0) = 0 :=
            Finset.sum_eq_zero fun i hi => ite_eq_right fun h =>
              (mem_erase.mp hi).1 (spec.he_inj (Finset.singleton_injective (heq.symm.trans h)).symm)
          rw [hrest, add_zero]
        rw [spec.prob_sing U hU i₀ hi₀ heq, ite_eq_right h0, hsum1,
          Finset.sum_eq_zero (fun j hj => ite_eq_right (h2 j hj))]
        ring
      · push Not at h1
        by_cases h2 : ∃ i ∈ spec.pairs, U ∩ D = {spec.e i, spec.e (i + 1)}
        · obtain ⟨i₀, hi₀, heq⟩ := h2
          have hsum2 : ∑ i ∈ spec.pairs,
              (if U ∩ D = {spec.e i, spec.e (i + 1)} then spec.row.accept2 else 0) =
              spec.row.accept2 := by
            rw [← Finset.add_sum_erase _ _ hi₀, ite_eq_left heq]
            have hrest : ∑ i ∈ spec.pairs.erase i₀,
                (if U ∩ D = {spec.e i, spec.e (i + 1)} then spec.row.accept2 else 0) = 0 :=
              Finset.sum_eq_zero fun i hi => ite_eq_right fun h =>
                (mem_erase.mp hi).1 (hpair_inj i₀ i (heq.symm.trans h)).symm
            rw [hrest, add_zero]
          rw [spec.prob_pair U hU i₀ hi₀ heq, ite_eq_right h0,
            Finset.sum_eq_zero (fun i hi => ite_eq_right (h1 i hi)), hsum2]
          ring
        · push Not at h2
          rw [spec.prob_zero_other U hU h0 h1 h2, ite_eq_right h0,
            Finset.sum_eq_zero (fun i hi => ite_eq_right (h1 i hi)),
            Finset.sum_eq_zero (fun i hi => ite_eq_right (h2 i hi))]
          ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, add_div, add_div]
  have havail_ne : spec.row.availMass ≠ 0 := by cases spec.row <;> norm_num [TriggerRow.availMass]
  have hterm0 : (∑ U ∈ B.coset ∅, if U ∩ D = ∅ then spec.row.accept0 else 0) /
      ((B.coset ∅).card : ℚ) = spec.row.P0 := by
    by_cases hP0 : spec.row.P0 = 0
    · simp [TriggerRow.accept0, hP0]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_div_right_comm, spec.mass_empty hP0]
      unfold TriggerRow.accept0
      field_simp [havail_ne]
  have hterm1 : (∑ U ∈ B.coset ∅, ∑ i ∈ spec.singletons,
      if U ∩ D = {spec.e i} then spec.row.accept1 else 0) / ((B.coset ∅).card : ℚ) = spec.row.P1 := by
    rw [Finset.sum_comm, Finset.sum_div]
    have heach : ∀ i ∈ spec.singletons,
        (∑ U ∈ B.coset ∅, if U ∩ D = {spec.e i} then spec.row.accept1 else 0) /
          ((B.coset ∅).card : ℚ) =
        if spec.row.delta = 0 then 0 else spec.row.P1 / (spec.row.delta : ℚ) := by
      intro i hi
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_div_right_comm, spec.mass_sing i hi]
      unfold TriggerRow.accept1
      split_ifs with hd0
      · simp
      · field_simp [havail_ne]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, spec.card_singletons, nsmul_eq_mul]
    by_cases hd0 : spec.row.delta = 0
    · have hP10 : spec.row.P1 = 0 := by
        clear * - hd0
        generalize hr : spec.row = r at hd0 ⊢
        cases r <;> simp_all [TriggerRow.delta, TriggerRow.P1]
      simp [hd0, hP10]
    · rw [ite_eq_right hd0]
      have hdQ : (spec.row.delta : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      field_simp [hdQ]
  have hterm2 : (∑ U ∈ B.coset ∅, ∑ i ∈ spec.pairs,
      if U ∩ D = {spec.e i, spec.e (i + 1)} then spec.row.accept2 else 0) /
      ((B.coset ∅).card : ℚ) = spec.row.P2 := by
    by_cases hP2 : spec.row.P2 = 0
    · simp [TriggerRow.accept2, hP2]
    · rw [Finset.sum_comm, Finset.sum_div]
      have heach : ∀ i ∈ spec.pairs,
          (∑ U ∈ B.coset ∅, if U ∩ D = {spec.e i, spec.e (i + 1)} then spec.row.accept2 else 0) /
            ((B.coset ∅).card : ℚ) = spec.row.P2 / 4 := by
        intro i hi
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_div_right_comm, spec.mass_pair hP2 i hi]
        unfold TriggerRow.accept2
        field_simp [havail_ne]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, spec.card_pairs, nsmul_eq_mul]
      ring
  rw [hterm0, hterm1, hterm2]

lemma LocalTriggerSpec.avg_prob_le {B : Coset.Multigraph V E} {o : V} {BF : BlockFactor B o}
    {c : (B.toSimpleGraph BF.edges).ConnectedComponent}
    (spec : LocalTriggerSpec B o BF c) :
    (∑ U ∈ B.coset ∅, spec.prob U) / ((B.coset ∅).card : ℚ) ≤ 3 / 50 := by
  rw [spec.avg_prob_eq]
  have h := (triggerRow_feasible spec.row).2.2.2.2.2.2
  linarith

/-- **Existence of Table 2 Local Trigger Spec (§7.4)**:
Every non-Hamiltonian circuit `c` of length `k ≤ 10` in a `BlockFactor B o` of a minimal cubic
block `B` (`|V| ≥ 4`) admits a `LocalTriggerSpec B o BF c`! -/
theorem exists_localTriggerSpec (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (hV4 : 4 ≤ Fintype.card V) (o : V) (BF : BlockFactor B o)
    (c : (B.toSimpleGraph BF.edges).ConnectedComponent)
    (hnonHam : compEdges B BF.edges c ≠ BF.edges)
    (hle10 : (B.compVerts BF.edges c).card ≤ 10) :
    Nonempty (LocalTriggerSpec B o BF c) := by
  haveI : Nonempty V := hmin.1
  have hreg : IsRegular B 3 := hmin.2.1
  have h3 : IsKEdgeConnected B 3 := hmin.2.2.1
  have hconn : B.Connected := three_edge_connected_connected h3
  let V_D := B.compVerts BF.edges c
  let D := compEdges B BF.edges c
  let k := V_D.card
  have hDcard : D.card = k := compEdges_card_eq_compVerts_card B BF.isTwoFactor c
  have hDsub : D ⊆ B.edgesIn V_D := compEdges_subset_edgesIn B BF.edges c
  have hDdeg : ∀ v ∈ V_D, B.deg D v = 2 := fun v hv => by
    rw [deg_compEdges_eq, ite_eq_left (mem_filter.mp hv).2, BF.isTwoFactor]
  -- `V_D` is nonempty and proper (since `D ≠ BF.edges`) with `BF.edges ∩ B.edgesCut V_D = ∅`!
  have hVD_ne : V_D.Nonempty := ⟨c.out, mem_filter.mpr ⟨mem_univ _, c.out_eq⟩⟩
  have hVD_nu : V_D ≠ Finset.univ := by
    intro hall; apply hnonHam
    ext e; simp only [mem_compEdges_iff, and_iff_left_iff_imp]
    intro _
    have hm : B.u e ∈ V_D := hall.symm ▸ mem_univ (B.u e)
    exact (mem_filter.mp hm).2
  have hF_nocut_VD : BF.edges ∩ B.edgesCut V_D = ∅ := by
    ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
    intro heF hcut
    have hadj : (B.toSimpleGraph BF.edges).Adj (B.u e) (B.v e) := ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩
    have hmk := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rcases (mem_filter.mp hcut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hv (mem_filter.mpr ⟨mem_univ _, hmk.symm.trans (mem_filter.mp hu).2⟩)
    · exact hu (mem_filter.mpr ⟨mem_univ _, hmk.trans (mem_filter.mp hv).2⟩)
  have hcut_VD_ge5 : 5 ≤ (B.edgesCut V_D).card := by
    by_contra hle4
    have hm := BF.meetsCuts V_D hVD_ne hVD_nu (by omega)
    rw [hF_nocut_VD] at hm; exact hm.ne_empty rfl
  -- Count chords `j = |B.edgesIn V_D \ D|` and handshake: `k - 2 * j = |edgesCut V_D| ≥ 5`!
  let chords : Finset E := B.edgesIn V_D \ D
  let j := chords.card
  have hin_eq : (B.edgesIn V_D).card = k + j := by
    have h1 := Finset.card_sdiff_add_card_inter (B.edgesIn V_D) D
    rw [Finset.inter_eq_right.mpr hDsub, hDcard] at h1
    dsimp only [j, chords]
    omega
  have hhs_VD : 3 * k = 2 * (B.edgesIn V_D).card + (B.edgesCut V_D).card :=
    three_mul_card_eq_two_mul_edgesIn_add_edgesCut B hreg V_D
  have hk_le10 : k ≤ 10 := hle10
  have hk_ge5 : 5 ≤ k := by omega
  have h2j_le : 2 * j + 5 ≤ k := by omega
  have hcut_eq_kj : (B.edgesCut V_D).card = k - 2 * j := by omega
  -- Enumerate `D` as a simple `k`-cycle `v : Fin k → V`, `e : Fin k → E`!
  obtain ⟨hk3, v₀, e₀, hv₀_inj, he₀_inj, hv₀_img, he₀_img, hedge₀⟩ :
      ∃ (hk3 : 3 ≤ k) (v : Fin k → V) (e : Fin k → E),
        Function.Injective v ∧ Function.Injective e ∧
        Finset.univ.image v = V_D ∧ Finset.univ.image e = D ∧
        ∀ i : Fin k, ({B.u (e i), B.v (e i)} : Finset V) = {v i, v (GroupExpansion.nextMod (by omega) i)} :=
    enumerate_factor_circuit B hmin hV4 BF.isTwoFactor c
  -- Count exterior components `c_ext` of `B.edgesOut V_D` inside `V \ V_D`:
  let extComps : Finset (B.toSimpleGraph (B.edgesOut V_D)).ConnectedComponent :=
    (Finset.univ \ V_D).image (B.toSimpleGraph (B.edgesOut V_D)).connectedComponentMk
  let c_ext := extComps.card
  have hVD_iso_out : ∀ x ∈ V_D, ∀ y : V,
      (B.toSimpleGraph (B.edgesOut V_D)).Reachable x y ↔ x = y := by
    intro x hx y
    constructor
    · intro ⟨w⟩
      cases w with
      | nil => rfl
      | @cons a b _ hadj _ =>
        rcases hadj with ⟨e, heOut, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
        · exact absurd hx (mem_filter.mp heOut).2.1
        · exact absurd hx (mem_filter.mp heOut).2.2
    · rintro rfl; exact SimpleGraph.Reachable.refl _
  have hkappa_ext : B.kappa (B.edgesOut V_D) = k + c_ext := by
    let inComps : Finset (B.toSimpleGraph (B.edgesOut V_D)).ConnectedComponent :=
      V_D.image (B.toSimpleGraph (B.edgesOut V_D)).connectedComponentMk
    have hdisj : Disjoint inComps extComps := by
      rw [Finset.disjoint_left]
      intro comp h1 h2
      rcases mem_image.mp h1 with ⟨x, hx, rfl⟩
      rcases mem_image.mp h2 with ⟨y, hy, hEq⟩
      have hxy := (hVD_iso_out x hx y).mp (SimpleGraph.ConnectedComponent.exact hEq.symm)
      exact (mem_sdiff.mp hy).2 (hxy ▸ hx)
    have hunion : inComps ∪ extComps = Finset.univ := by
      ext comp; simp only [mem_union, mem_univ, iff_true]
      obtain ⟨w, rfl⟩ := comp.exists_rep
      by_cases hw : w ∈ V_D
      · exact Or.inl (mem_image_of_mem _ hw)
      · exact Or.inr (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, hw⟩))
    have hin_card : inComps.card = k := by
      rw [Finset.card_image_of_injOn]
      intro x hx y hy hEq
      exact (hVD_iso_out x hx y).mp (SimpleGraph.ConnectedComponent.exact hEq)
    have hcard_un : (inComps ∪ extComps).card = B.kappa (B.edgesOut V_D) := by
      rw [hunion]
      unfold Coset.Multigraph.kappa
      convert Finset.card_univ
    rw [← hcard_un, Finset.card_union_of_disjoint hdisj, hin_card]
  have hc_ext_pos : 1 ≤ c_ext := by
    have hne : (Finset.univ \ V_D).Nonempty := Finset.sdiff_nonempty.mpr (fun h =>
      hVD_nu (Finset.eq_univ_of_forall fun x => h (mem_univ x)))
    exact Finset.card_pos.mpr (hne.image _)
  -- Every exterior component `K` has `≥ 5` exits, all in `B.edgesCut V_D`, pairwise disjoint across `extComps`!
  have hext_cut_ge5 : ∀ comp ∈ extComps,
      5 ≤ (B.edgesCut (B.compVerts (B.edgesOut V_D) comp)).card := by
    intro comp hcomp
    rcases mem_image.mp hcomp with ⟨w, hw, rfl⟩
    let K := B.compVerts (B.edgesOut V_D) ((B.toSimpleGraph (B.edgesOut V_D)).connectedComponentMk w)
    have hK_sub : K ⊆ Finset.univ \ V_D := by
      intro y hy
      refine mem_sdiff.mpr ⟨mem_univ _, fun hyV => ?_⟩
      have hrew := (hVD_iso_out y hyV w).mp (SimpleGraph.ConnectedComponent.exact (mem_filter.mp hy).2)
      exact (mem_sdiff.mp hw).2 (hrew ▸ hyV)
    have hKne : K.Nonempty := ⟨w, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hKnu : K ≠ Finset.univ := fun hall => by
      obtain ⟨x, hx⟩ := hVD_ne
      exact (mem_sdiff.mp (hK_sub (hall.symm ▸ mem_univ x))).2 hx
    have hFnocut : BF.edges ∩ B.edgesCut K = ∅ := by
      ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro heF hcut
      have heOut : e ∈ B.edgesOut V_D := by
        -- `e ∈ BF.edges` has one end in `K ⊆ univ \ V_D`, and `BF.edges ∩ B.edgesCut V_D = ∅`,
        -- so BOTH ends are outside `V_D`!
        have hnotcut : e ∉ B.edgesCut V_D := fun hc => by
          have : e ∈ BF.edges ∩ B.edgesCut V_D := mem_inter.mpr ⟨heF, hc⟩
          rw [hF_nocut_VD] at this; exact notMem_empty e this
        rcases (mem_filter.mp hcut).2 with ⟨hu, _⟩ | ⟨_, hv⟩
        · have hu_not : B.u e ∉ V_D := (mem_sdiff.mp (hK_sub hu)).2
          have hv_not : B.v e ∉ V_D := fun hv => hnotcut (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hu_not, hv⟩⟩)
          exact mem_filter.mpr ⟨mem_univ _, hu_not, hv_not⟩
        · have hv_not : B.v e ∉ V_D := (mem_sdiff.mp (hK_sub hv)).2
          have hu_not : B.u e ∉ V_D := fun hu => hnotcut (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hu, hv_not⟩⟩)
          exact mem_filter.mpr ⟨mem_univ _, hu_not, hv_not⟩
      have hadj : (B.toSimpleGraph (B.edgesOut V_D)).Adj (B.u e) (B.v e) := ⟨e, heOut, Or.inl ⟨rfl, rfl⟩⟩
      have hmk := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      rcases (mem_filter.mp hcut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (mem_filter.mpr ⟨mem_univ _, hmk.symm.trans (mem_filter.mp hu).2⟩)
      · exact hu (mem_filter.mpr ⟨mem_univ _, hmk.trans (mem_filter.mp hv).2⟩)
    by_contra hle4
    have hKle4 : (B.edgesCut K).card ≤ 4 := by dsimp only [K]; omega
    have hm := BF.meetsCuts K hKne hKnu hKle4
    rw [hFnocut] at hm; exact hm.ne_empty rfl
  have hext_cut_sub : ∀ comp ∈ extComps,
      B.edgesCut (B.compVerts (B.edgesOut V_D) comp) ⊆ B.edgesCut V_D := by
    intro comp hcomp e he
    rcases mem_image.mp hcomp with ⟨w, hw, rfl⟩
    let K := B.compVerts (B.edgesOut V_D) ((B.toSimpleGraph (B.edgesOut V_D)).connectedComponentMk w)
    have hK_sub : K ⊆ Finset.univ \ V_D := by
      intro y hy
      refine mem_sdiff.mpr ⟨mem_univ _, fun hyV => ?_⟩
      have hrew := (hVD_iso_out y hyV w).mp (SimpleGraph.ConnectedComponent.exact (mem_filter.mp hy).2)
      exact (mem_sdiff.mp hw).2 (hrew ▸ hyV)
    rcases (mem_filter.mp he).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu_not : B.u e ∉ V_D := (mem_sdiff.mp (hK_sub hu)).2
      have hv_in : B.v e ∈ V_D := by
        by_contra hv_not
        have hadj : (B.toSimpleGraph (B.edgesOut V_D)).Adj (B.u e) (B.v e) :=
          ⟨e, mem_filter.mpr ⟨mem_univ _, hu_not, hv_not⟩, Or.inl ⟨rfl, rfl⟩⟩
        exact hv (mem_filter.mpr ⟨mem_univ _,
          (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans (mem_filter.mp hu).2⟩)
      exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hu_not, hv_in⟩⟩
    · have hv_not : B.v e ∉ V_D := (mem_sdiff.mp (hK_sub hv)).2
      have hu_in : B.u e ∈ V_D := by
        by_contra hu_not
        have hadj : (B.toSimpleGraph (B.edgesOut V_D)).Adj (B.u e) (B.v e) :=
          ⟨e, mem_filter.mpr ⟨mem_univ _, hu_not, hv_not⟩, Or.inl ⟨rfl, rfl⟩⟩
        exact hu (mem_filter.mpr ⟨mem_univ _,
          (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans (mem_filter.mp hv).2⟩)
      exact mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hu_in, hv_not⟩⟩
  have hext_cut_disj : (extComps : Set _).PairwiseDisjoint
      (fun comp => B.edgesCut (B.compVerts (B.edgesOut V_D) comp)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    have h1' := hext_cut_sub c₁ hc₁ h1
    rcases mem_image.mp hc₁ with ⟨w₁, hw₁, rfl⟩
    rcases mem_image.mp hc₂ with ⟨w₂, hw₂, rfl⟩
    have hKsub : ∀ (w : V), w ∈ Finset.univ \ V_D →
        B.compVerts (B.edgesOut V_D) ((B.toSimpleGraph (B.edgesOut V_D)).connectedComponentMk w) ⊆ Finset.univ \ V_D := by
      intro w hw y hy
      refine mem_sdiff.mpr ⟨mem_univ _, fun hyV => ?_⟩
      have hrew := (hVD_iso_out y hyV w).mp (SimpleGraph.ConnectedComponent.exact (mem_filter.mp hy).2)
      exact (mem_sdiff.mp hw).2 (hrew ▸ hyV)
    rcases (mem_filter.mp h1).2 with ⟨hu1, _⟩ | ⟨_, hv1⟩ <;>
    rcases (mem_filter.mp h2).2 with ⟨hu2, _⟩ | ⟨_, hv2⟩
    · exact hne ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)
    · -- `u e ∉ V_D` and `v e ∉ V_D`, contradicting `e ∈ B.edgesCut V_D`!
      rcases (mem_filter.mp h1').2 with ⟨huV, _⟩ | ⟨_, hvV⟩
      · exact (mem_sdiff.mp (hKsub w₁ hw₁ hu1)).2 huV
      · exact (mem_sdiff.mp (hKsub w₂ hw₂ hv2)).2 hvV
    · rcases (mem_filter.mp h1').2 with ⟨huV, _⟩ | ⟨_, hvV⟩
      · exact (mem_sdiff.mp (hKsub w₂ hw₂ hu2)).2 huV
      · exact (mem_sdiff.mp (hKsub w₁ hw₁ hv1)).2 hvV
    · exact hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  have h5cext : 5 * c_ext ≤ k - 2 * j := by
    calc 5 * c_ext = ∑ _comp ∈ extComps, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ comp ∈ extComps, (B.edgesCut (B.compVerts (B.edgesOut V_D) comp)).card :=
          Finset.sum_le_sum hext_cut_ge5
      _ = (extComps.biUnion fun comp => B.edgesCut (B.compVerts (B.edgesOut V_D) comp)).card :=
          (Finset.card_biUnion hext_cut_disj).symm
      _ ≤ (B.edgesCut V_D).card := Finset.card_le_card (Finset.biUnion_subset.mpr hext_cut_sub)
      _ = k - 2 * j := hcut_eq_kj
  -- Helper: at any vertex `x ∈ V_D`, the unique third edge outside `D`!
  have hthird_ex : ∀ x ∈ V_D, ∃ ex : E, ex ∉ D ∧ ex ∈ B.starAt x := by
    intro x hx
    have hsub : (D.filter fun e => B.u e = x ∨ B.v e = x) ⊆ B.starAt x :=
      fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
    have hdiff : (B.starAt x \ (D.filter fun e => B.u e = x ∨ B.v e = x)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, B.card_starAt x, hreg x]
      change 3 - B.deg D x = 1; rw [hDdeg x hx]
    obtain ⟨ex, hex⟩ := Finset.card_pos.mp (hdiff ▸ Nat.zero_lt_one)
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hex
    exact ⟨ex, fun hD => h2 (mem_filter.mpr ⟨hD, (mem_filter.mp h1).2⟩), h1⟩
  -- Helper: convert `(v₀, e₀)` on `Fin k` to `(v, e)` on `Fin r.k` when `k = r.k`!
  have hmake_spec : ∀ (r : TriggerRow) (hkr : k = r.k)
      (hmass : ∀ P : Finset E, P ⊆ D → (∃ U₀ ∈ B.coset ∅, U₀ ∩ D = P) →
        (((B.coset ∅).filter fun U => U ∩ D = P).card : ℚ) / ((B.coset ∅).card : ℚ) = r.availMass)
      (sings : Finset (Fin r.k)) (hsings_card : sings.card = r.delta)
      (hsings_feas : ∀ i ∈ sings, ∃ U₀ ∈ B.coset ∅,
        U₀ ∩ D = {e₀ ⟨i.val, by omega⟩})
      (prs : Finset (Fin r.k)) (hprs_card : prs.card = 4)
      (hprs_feas : r.P2 ≠ 0 → ∀ i ∈ prs, ∃ U₀ ∈ B.coset ∅,
        U₀ ∩ D = {e₀ ⟨i.val, by omega⟩, e₀ ⟨(i + 1).val, by have := (i + 1).isLt; omega⟩}),
      Nonempty (LocalTriggerSpec B o BF c) := by
    intro r hkr hmass sings hsings_card hsings_feas prs hprs_card hprs_feas
    let v : Fin r.k → V := fun i => v₀ ⟨i.val, by omega⟩
    let e : Fin r.k → E := fun i => e₀ ⟨i.val, by omega⟩
    have hv_inj : Function.Injective v := fun i j h =>
      Fin.ext (by have := congrArg Fin.val (hv₀_inj h); dsimp at this; exact this)
    have he_inj : Function.Injective e := fun i j h =>
      Fin.ext (by have := congrArg Fin.val (he₀_inj h); dsimp at this; exact this)
    have hv_img : Finset.univ.image v = V_D := by
      rw [← hv₀_img]; ext x; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, hi⟩⟩
    have he_img : Finset.univ.image e = D := by
      rw [← he₀_img]; ext x; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, hi⟩⟩
    have hedge : ∀ i : Fin r.k, ({B.u (e i), B.v (e i)} : Finset V) = {v i, v (i + 1)} := by
      intro i
      have h1 := hedge₀ ⟨i.val, by omega⟩
      have hnx : (GroupExpansion.nextMod (by omega) ⟨i.val, by omega⟩ : Fin k) =
          ⟨(i + 1).val, by have := (i + 1).isLt; omega⟩ := by
        ext; simp only [GroupExpansion.nextMod, Fin.val_add, hkr]
        have hr1 : (1 : Fin r.k).val = 1 := by cases r <;> decide
        rw [hr1]
      rw [hnx] at h1
      exact h1
    let prob : Finset E → ℚ := fun U =>
      if U ∩ D = ∅ then r.accept0
      else if ∃ i ∈ sings, U ∩ D = {e i} then r.accept1
      else if ∃ i ∈ prs, U ∩ D = {e i, e (i + 1)} then r.accept2
      else 0
    have hfeas := triggerRow_feasible r
    have he_mem_D : ∀ i : Fin r.k, e i ∈ D := fun i => he_img ▸ mem_image_of_mem e (mem_univ i)
    have hne_next : ∀ i : Fin r.k, e i ≠ e (i + 1) := fun i h => by
      have h1 := congrArg Fin.val (he_inj h)
      have hadd : (i + 1).val = (i.val + 1) % r.k := by simp [Fin.val_add]
      rw [hadd] at h1
      have hrk5 : 5 ≤ r.k := by cases r <;> decide
      by_cases hlast : i.val + 1 = r.k
      · rw [hlast, Nat.mod_self] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    refine ⟨{
      row := r
      hk := hkr
      v := v
      e := e
      hv_inj := hv_inj
      he_inj := he_inj
      hv_img := hv_img
      he_img := he_img
      hedge := hedge
      singletons := sings
      card_singletons := hsings_card
      pairs := prs
      card_pairs := hprs_card
      prob := prob
      prob_bounds := fun U _ => by
        dsimp only [prob]; split_ifs
        · exact ⟨hfeas.2.2.1, hfeas.2.2.2.1⟩
        · exact ⟨hfeas.1, hfeas.2.1⟩
        · exact ⟨hfeas.2.2.2.2.1, hfeas.2.2.2.2.2.1⟩
        · norm_num
      prob_depends_on_D := fun U₁ U₂ heq => by dsimp only [prob]; rw [heq]
      prob_empty := fun U _ h0 => by dsimp only [prob]; rw [ite_eq_left h0]
      prob_sing := fun U _ i hi heq => by
        dsimp only [prob]
        have hne0 : U ∩ D ≠ ∅ := by rw [heq]; exact (Finset.singleton_nonempty _).ne_empty
        rw [ite_eq_right hne0, ite_eq_left ⟨i, hi, heq⟩]
      prob_pair := fun U _ i hi heq => by
        dsimp only [prob]
        have hne0 : U ∩ D ≠ ∅ := by rw [heq]; exact (Finset.insert_nonempty _ _).ne_empty
        have hne1 : ¬ ∃ j ∈ sings, U ∩ D = {e j} := by
          rintro ⟨j, _, hj⟩
          have hc := congrArg Finset.card (heq.symm.trans hj)
          rw [Finset.card_pair (hne_next i), Finset.card_singleton] at hc; omega
        rw [ite_eq_right hne0, ite_eq_right hne1, ite_eq_left ⟨i, hi, heq⟩]
      prob_zero_other := fun U _ h0 h1 h2 => by
        dsimp only [prob]
        rw [ite_eq_right h0, ite_eq_right (by push Not; exact h1), ite_eq_right (by push Not; exact h2)]
      mass_empty := fun _ => hmass ∅ (Finset.empty_subset _) ⟨∅, by
        simp [Coset.Multigraph.coset, Coset.Multigraph.boundary_empty]⟩
      mass_sing := fun i hi => hmass {e i} (Finset.singleton_subset_iff.mpr (he_mem_D i))
        (hsings_feas i hi)
      mass_pair := fun hP2 i hi => hmass {e i, e (i + 1)} (by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact he_mem_D i
        · exact mem_singleton.mp hx ▸ he_mem_D (i + 1)) (hprs_feas hP2 i hi)
    }⟩
  -- Split on `c_ext = 1` (connected exterior) vs `c_ext = 2` (`k = 10, j = 0`, disconnected exterior)!
  by_cases hc1 : c_ext = 1
  · -- **Connected exterior (`c_ext = 1`)**: match `(k, j)` to exact `r : TriggerRow`!
    have hkappa1 : B.kappa (B.edgesOut V_D) = k + 1 := by omega
    have hreach_ext : ∀ w₁ ∉ V_D, ∀ w₂ ∉ V_D,
        (B.toSimpleGraph (B.edgesOut V_D)).Reachable w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂
      have hm1 : (B.toSimpleGraph (B.edgesOut V_D)).connectedComponentMk w₁ ∈ extComps :=
        mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, hw₁⟩)
      have hm2 : (B.toSimpleGraph (B.edgesOut V_D)).connectedComponentMk w₂ ∈ extComps :=
        mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, hw₂⟩)
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hc1
      rw [hc₀, mem_singleton] at hm1 hm2
      exact SimpleGraph.ConnectedComponent.exact (hm1.trans hm2.symm)
    -- Every vertex `x ∈ V_D` NOT incident to any chord has its third edge going to `V \ V_D`!
    let chordVerts : Finset V := chords.image B.u ∪ chords.image B.v
    have hcv_card : chordVerts.card ≤ 2 * j := by
      calc chordVerts.card ≤ (chords.image B.u).card + (chords.image B.v).card := Finset.card_union_le _ _
        _ ≤ chords.card + chords.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * j := by omega
    let goodIdx : Finset (Fin k) := Finset.univ.filter fun i : Fin k =>
      v₀ i ∉ chordVerts ∧ v₀ (GroupExpansion.nextMod (by omega) i) ∉ chordVerts
    have hgood_card : k - 4 * j ≤ goodIdx.card := by
      let bad1 : Finset (Fin k) := Finset.univ.filter fun i : Fin k => v₀ i ∈ chordVerts
      let bad2 : Finset (Fin k) := Finset.univ.filter fun i : Fin k =>
        v₀ (GroupExpansion.nextMod (by omega) i) ∈ chordVerts
      have hb1 : bad1.card ≤ chordVerts.card := by
        calc bad1.card = (bad1.image v₀).card := (Finset.card_image_of_injective _ hv₀_inj).symm
          _ ≤ chordVerts.card := Finset.card_le_card fun x hx => by
              rcases mem_image.mp hx with ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
      have hb2 : bad2.card ≤ chordVerts.card := by
        have hinj : Function.Injective (fun i : Fin k => v₀ (GroupExpansion.nextMod (by omega) i)) :=
          hv₀_inj.comp (GroupExpansion.nextMod_inj (by omega))
        calc bad2.card = (bad2.image (fun i => v₀ (GroupExpansion.nextMod (by omega) i))).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ chordVerts.card := Finset.card_le_card fun x hx => by
              rcases mem_image.mp hx with ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
      have hun : goodIdx ∪ (bad1 ∪ bad2) = Finset.univ := by
        ext i; simp only [goodIdx, bad1, bad2, mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
      have hc := Finset.card_union_le goodIdx (bad1 ∪ bad2)
      rw [hun, Finset.card_univ, Fintype.card_fin] at hc
      have hc2 := Finset.card_union_le bad1 bad2
      omega
    -- Every `i ∈ goodIdx` gives a feasible singleton `{e₀ i}`!
    have hgood_feas : ∀ i ∈ goodIdx, ∃ U₀ ∈ B.coset ∅, U₀ ∩ D = {e₀ i} := by
      intro i hi
      obtain ⟨ha_nc, hb_nc⟩ := (mem_filter.mp hi).2
      let a := v₀ i
      let b := v₀ (GroupExpansion.nextMod (by omega) i)
      have haV : a ∈ V_D := by rw [← hv₀_img]; exact mem_image_of_mem v₀ (mem_univ _)
      have hbV : b ∈ V_D := by rw [← hv₀_img]; exact mem_image_of_mem v₀ (mem_univ _)
      have hab : a ≠ b := fun h => GroupExpansion.nextMod_ne_self (by omega) i (hv₀_inj h).symm
      obtain ⟨ex_a, hexa_notD, hexa_star⟩ := hthird_ex a haV
      obtain ⟨ex_b, hexb_notD, hexb_star⟩ := hthird_ex b hbV
      let w_a := if B.u ex_a = a then B.v ex_a else B.u ex_a
      let w_b := if B.u ex_b = b then B.v ex_b else B.u ex_b
      have hexa_pair : ({B.u ex_a, B.v ex_a} : Finset V) = {a, w_a} := by
        dsimp only [w_a]; split_ifs with hu
        · rw [hu]
        · rw [(mem_filter.mp hexa_star).2.resolve_left hu, Finset.pair_comm]
      have hexb_pair : ({B.u ex_b, B.v ex_b} : Finset V) = {b, w_b} := by
        dsimp only [w_b]; split_ifs with hu
        · rw [hu]
        · rw [(mem_filter.mp hexb_star).2.resolve_left hu, Finset.pair_comm]
      have hwa_out : w_a ∉ V_D := by
        intro hwaV
        have hin : ex_a ∈ B.edgesIn V_D := by
          have hsub : ({B.u ex_a, B.v ex_a} : Finset V) ⊆ V_D := by
            rw [hexa_pair]; intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact haV
            · exact mem_singleton.mp hz ▸ hwaV
          exact mem_filter.mpr ⟨mem_univ _, hsub (by simp), hsub (by simp)⟩
        have hch : ex_a ∈ chords := mem_sdiff.mpr ⟨hin, hexa_notD⟩
        apply ha_nc
        rcases (mem_filter.mp hexa_star).2 with hu | hv
        · exact mem_union_left _ (by dsimp only [a] at hu; rw [← hu]; exact mem_image_of_mem B.u hch)
        · exact mem_union_right _ (by dsimp only [a] at hv; rw [← hv]; exact mem_image_of_mem B.v hch)
      have hwb_out : w_b ∉ V_D := by
        intro hwbV
        have hin : ex_b ∈ B.edgesIn V_D := by
          have hsub : ({B.u ex_b, B.v ex_b} : Finset V) ⊆ V_D := by
            rw [hexb_pair]; intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact hbV
            · exact mem_singleton.mp hz ▸ hwbV
          exact mem_filter.mpr ⟨mem_univ _, hsub (by simp), hsub (by simp)⟩
        have hch : ex_b ∈ chords := mem_sdiff.mpr ⟨hin, hexb_notD⟩
        apply hb_nc
        rcases (mem_filter.mp hexb_star).2 with hu | hv
        · exact mem_union_left _ (by dsimp only [b] at hu; rw [← hu]; exact mem_image_of_mem B.u hch)
        · exact mem_union_right _ (by dsimp only [b] at hv; rw [← hv]; exact mem_image_of_mem B.v hch)
      exact exists_circuit_completion_of_same_ext_comp B V_D D {e₀ i} hDsub
        (Finset.singleton_subset_iff.mpr (by rw [← he₀_img]; exact mem_image_of_mem e₀ (mem_univ i)))
        a b w_a w_b hab haV hbV hwa_out hwb_out
        (by rw [B.boundary_singleton]; exact hedge₀ i)
        ex_a ex_b hexa_pair hexb_pair (hreach_ext w_a hwa_out w_b hwb_out)
    -- Helper instantiating any connected row `r` with `r.k = k`, `r.j = j`, `r.P2 = 0`, `r.delta = k - 4 * j`,
    -- and `r.availMass = 1 / 2^(k - j)`!
    have hfinish_conn : ∀ (r : TriggerRow), k = r.k → j = r.j → r.P2 = 0 →
        r.delta = k - 4 * j → r.availMass = (1 : ℚ) / ((2 ^ (k - j) : ℕ) : ℚ) →
        Nonempty (LocalTriggerSpec B o BF c) := by
      intro r hkr hjr hP20 hdel hav
      have hsub_ex := Finset.exists_subset_card_eq (show r.delta ≤ goodIdx.card by omega)
      obtain ⟨s₀, hs₀sub, hs₀card⟩ := hsub_ex
      let sings : Finset (Fin r.k) := s₀.image fun i => ⟨i.val, by omega⟩
      have hsings_card : sings.card = r.delta := by
        rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)), hs₀card]
      let prs : Finset (Fin r.k) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
      have hprs_card : prs.card = 4 := by
        dsimp only [prs]
        rw [card_insert_of_notMem (by simp [Fin.ext_iff]), card_insert_of_notMem (by simp [Fin.ext_iff]),
          card_pair (by simp [Fin.ext_iff])]
      refine hmake_spec r hkr ?_ sings hsings_card ?_ prs hprs_card (fun h => absurd hP20 h)
      · intro P hPsub hfeas
        have hcm := circuit_pattern_mass_connected B hreg hconn V_D D k j rfl hDcard hDsub hDdeg
          rfl hkappa1 (by omega) P hPsub hfeas
        have hcmQ : (((B.coset ∅).filter fun U => U ∩ D = P).card : ℚ) * ((2 ^ (k - j) : ℕ) : ℚ) =
            ((B.coset ∅).card : ℚ) := by exact_mod_cast hcm
        have hcard_pos : (0 : ℚ) < ((B.coset ∅).card : ℚ) := Nat.cast_pos.mpr (coset_empty_card_pos B)
        have hpow_pos : (0 : ℚ) < ((2 ^ (k - j) : ℕ) : ℚ) := Nat.cast_pos.mpr (by positivity)
        rw [hav]; field_simp [hcard_pos.ne', hpow_pos.ne']; linarith
      · intro i hi
        rcases mem_image.mp hi with ⟨i₀, hi₀, rfl⟩
        exact hgood_feas i₀ (hs₀sub hi₀)
    -- Match `(k, j)` across all 12 connected rows of Table 2!
    have hkj : ∀ (k' j' : ℕ), 5 ≤ k' → k' ≤ 10 → j' ≤ 2 → 2 * j' + 5 ≤ k' → k = k' → j = j' →
        Nonempty (LocalTriggerSpec B o BF c) := by
      intro k' j' hk'5 hk'10 hj'2 h2j' hkeq hjeq
      interval_cases k' <;> interval_cases j' <;> try omega
      · exact hfinish_conn .r5_0 hkeq hjeq rfl (by simp [TriggerRow.delta, hkeq, hjeq]) (by simp [TriggerRow.availMass, hkeq, hjeq])
      · exact hfinish_conn .r6_0 hkeq hjeq rfl (by simp [TriggerRow.delta, hkeq, hjeq]) (by simp [TriggerRow.availMass, hkeq, hjeq])
      · exact hfinish_conn .r7_0 hkeq hjeq rfl (by simp [TriggerRow.delta, hkeq, hjeq]) (by simp [TriggerRow.availMass, hkeq, hjeq])
      · exact hfinish_conn .r7_1 hkeq hjeq rfl (by simp [TriggerRow.delta, hkeq, hjeq]) (by simp [TriggerRow.availMass, hkeq, hjeq])
      · exact hfinish_conn .r8_0 hkeq hjeq rfl (by simp [TriggerRow.delta, hkeq, hjeq]) (by simp [TriggerRow.availMass, hkeq, hjeq])
      · exact hfinish_conn .r8_1 hkeq hjeq rfl (by simp [TriggerRow.delta, hkeq, hjeq]) (by simp [TriggerRow.availMass, hkeq, hjeq])
      · exact hfinish_conn .r9_0 hkeq hjeq rfl (by simp [TriggerRow.delta, hkeq, hjeq]) (by simp [TriggerRow.availMass, hkeq, hjeq])
      · exact hfinish_conn .r9_1 hkeq hjeq rfl (by simp [TriggerRow.delta, hkeq, hjeq]) (by simp [TriggerRow.availMass, hkeq, hjeq])
      · exact hfinish_conn .r9_2 hkeq hjeq rfl (by simp [TriggerRow.delta, hkeq, hjeq]) (by simp [TriggerRow.availMass, hkeq, hjeq])
      · exact hfinish_conn .r10_0_conn hkeq hjeq rfl (by simp [TriggerRow.delta, hkeq, hjeq]) (by simp [TriggerRow.availMass, hkeq, hjeq])
      · exact hfinish_conn .r10_1 hkeq hjeq rfl (by simp [TriggerRow.delta, hkeq, hjeq]) (by simp [TriggerRow.availMass, hkeq, hjeq])
      · exact hfinish_conn .r10_2 hkeq hjeq rfl (by simp [TriggerRow.delta, hkeq, hjeq]) (by simp [TriggerRow.availMass, hkeq, hjeq])
    exact hkj k j hk_ge5 hk_le10 (by omega) h2j_le rfl rfl
  · -- **Disconnected exterior (`c_ext = 2`, `k = 10`, `j = 0`)**:
    have hc2 : c_ext = 2 := by omega
    have hk10 : k = 10 := by omega
    have hj0 : j = 0 := by omega
    have hkappa12 : B.kappa (B.edgesOut V_D) = 12 := by omega
    have hchords_empty : chords = ∅ := Finset.card_eq_zero.mp hj0
    obtain ⟨comp₀, comp₁, hcomp_ne, hext_eq⟩ := Finset.card_eq_two.mp hc2
    -- Every vertex `v₀ i` has a unique exit edge `ex i` going to `w i ∉ V_D`, landing in `comp₀` or `comp₁`!
    have hex_of : ∀ i : Fin 10, ∃ (ex : E) (w : V),
        ex ∉ D ∧ w ∉ V_D ∧ ({B.u ex, B.v ex} : Finset V) = {v₀ ⟨i.val, by omega⟩, w} := by
      intro i
      have hv_in : v₀ ⟨i.val, by omega⟩ ∈ V_D := hv₀_img ▸ mem_image_of_mem v₀ (mem_univ _)
      obtain ⟨ex, hex_notD, hex_star⟩ := hthird_ex _ hv_in
      let w := if B.u ex = v₀ ⟨i.val, by omega⟩ then B.v ex else B.u ex
      have hpair : ({B.u ex, B.v ex} : Finset V) = {v₀ ⟨i.val, by omega⟩, w} := by
        dsimp only [w]; split_ifs with hu
        · rw [hu]
        · rw [(mem_filter.mp hex_star).2.resolve_left hu, Finset.pair_comm]
      have hw_out : w ∉ V_D := by
        intro hwV
        have hin : ex ∈ B.edgesIn V_D := by
          have hsub : ({B.u ex, B.v ex} : Finset V) ⊆ V_D := by
            rw [hpair]; intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact hv_in
            · exact mem_singleton.mp hz ▸ hwV
          exact mem_filter.mpr ⟨mem_univ _, hsub (by simp), hsub (by simp)⟩
        have hmem : ex ∈ chords := mem_sdiff.mpr ⟨hin, hex_notD⟩
        rw [hchords_empty] at hmem; exact notMem_empty ex hmem
      exact ⟨ex, w, hex_notD, hw_out, hpair⟩
    choose exOf wOf hex_notD hw_out hex_pair using hex_of
    let side : Fin 10 → Bool := fun i =>
      decide ((B.toSimpleGraph (B.edgesOut V_D)).connectedComponentMk (wOf i) = comp₀)
    have hsame_reach : ∀ i₁ i₂ : Fin 10, side i₁ = side i₂ →
        (B.toSimpleGraph (B.edgesOut V_D)).Reachable (wOf i₁) (wOf i₂) := by
      intro i₁ i₂ hseq
      have hm1 : (B.toSimpleGraph (B.edgesOut V_D)).connectedComponentMk (wOf i₁) ∈ ({comp₀, comp₁} : Finset _) :=
        hext_eq ▸ mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, hw_out i₁⟩)
      have hm2 : (B.toSimpleGraph (B.edgesOut V_D)).connectedComponentMk (wOf i₂) ∈ ({comp₀, comp₁} : Finset _) :=
        hext_eq ▸ mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, hw_out i₂⟩)
      simp only [mem_insert, mem_singleton] at hm1 hm2
      apply SimpleGraph.ConnectedComponent.exact
      dsimp only [side] at hseq
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exact h1.trans h2.symm
      · simp [h1, h2, hcomp_ne.symm] at hseq
      · simp [h1, h2, hcomp_ne.symm] at hseq
      · exact h1.trans h2.symm
    have hmass10 : ∀ P : Finset E, P ⊆ D → (∃ U₀ ∈ B.coset ∅, U₀ ∩ D = P) →
        (((B.coset ∅).filter fun U => U ∩ D = P).card : ℚ) / ((B.coset ∅).card : ℚ) = 1 / 512 := by
      intro P hPsub hfeas
      have hcm := circuit_pattern_mass_disconnected10 B hreg hconn V_D D hk10 (hDcard.trans hk10)
        hDsub hDdeg hj0 hkappa12 P hPsub hfeas
      have hcmQ : (((B.coset ∅).filter fun U => U ∩ D = P).card : ℚ) * 512 =
          ((B.coset ∅).card : ℚ) := by exact_mod_cast hcm
      have hcard_pos : (0 : ℚ) < ((B.coset ∅).card : ℚ) := Nat.cast_pos.mpr (coset_empty_card_pos B)
      field_simp [hcard_pos.ne']; linarith
    -- Helper: `hedge₀` for `Fin 10`:
    have hedge10 : ∀ i : Fin 10,
        ({B.u (e₀ ⟨i.val, by omega⟩), B.v (e₀ ⟨i.val, by omega⟩)} : Finset V) =
          {v₀ ⟨i.val, by omega⟩, v₀ ⟨(i + 1).val, by omega⟩} := by
      intro i
      have h1 := hedge₀ ⟨i.val, by omega⟩
      have hnx : (GroupExpansion.nextMod (by omega) ⟨i.val, by omega⟩ : Fin k) =
          ⟨(i + 1).val, by have := (i + 1).isLt; omega⟩ := by
        ext; simp [GroupExpansion.nextMod, Fin.val_add, hk10]
      rw [hnx] at h1; exact h1
    rcases fin10_bool_alt_or_two_equal side with halt | htwo
    · -- **Alternating (`r10_0_alt`)**: every `i` has `side i = side (i + 2)`!
      let prs : Finset (Fin 10) := {0, 1, 2, 3}
      have hprs_card : prs.card = 4 := by decide
      refine hmake_spec .r10_0_alt hk10 hmass10 ∅ rfl (fun i hi => absurd hi (notMem_empty _))
        prs hprs_card ?_
      intro _ i_raw _
      let i : Fin 10 := i_raw
      have hadd2 : (i + 1) + 1 = i + 2 := add_assoc i 1 1
      have hside_eq : side i = side (i + 2) := by
        have h1 := halt i
        have h2 := halt (i + 1)
        rw [hadd2] at h2
        have h_bool : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
        exact h_bool _ _ _ h1 h2
      have hv_ne : v₀ ⟨i.val, by omega⟩ ≠ v₀ ⟨(i + 2).val, by omega⟩ := fun h => by
        have h1 := congrArg Fin.val (hv₀_inj h)
        dsimp at h1
        have h2 : (i + 2).val = (i.val + 2) % 10 := by simp [Fin.val_add]
        omega
      have he_ne : e₀ ⟨i.val, by omega⟩ ≠ e₀ ⟨(i + 1).val, by omega⟩ := fun h => by
        have h1 := congrArg Fin.val (he₀_inj h)
        dsimp at h1
        have h2 : (i + 1).val = (i.val + 1) % 10 := by simp [Fin.val_add]
        omega
      have hPbd : B.boundary ({e₀ ⟨i.val, by omega⟩, e₀ ⟨(i + 1).val, by omega⟩} : Finset E) =
          {v₀ ⟨i.val, by omega⟩, v₀ ⟨(i + 2).val, by omega⟩} := by
        have hpair_sd : ({e₀ ⟨i.val, by omega⟩, e₀ ⟨(i + 1).val, by omega⟩} : Finset E) =
            symmDiff {e₀ ⟨i.val, by omega⟩} {e₀ ⟨(i + 1).val, by omega⟩} := by
          ext x; simp only [mem_insert, mem_singleton, mem_symmDiff]
          by_cases hx1 : x = e₀ ⟨i.val, by omega⟩
          · subst hx1; simp [he_ne]
          · by_cases hx2 : x = e₀ ⟨(i + 1).val, by omega⟩
            · subst hx2; simp [he_ne.symm]
            · simp [hx1, hx2]
        have hv_add2 : v₀ ⟨((i + 1) + 1).val, by omega⟩ = v₀ ⟨(i + 2).val, by omega⟩ :=
          congrArg v₀ (Fin.ext (by dsimp; rw [hadd2]))
        rw [hpair_sd, B.boundary_symmDiff, B.boundary_singleton, B.boundary_singleton,
          hedge10 i, hedge10 (i + 1), hv_add2]
        have hne01 : v₀ ⟨i.val, by omega⟩ ≠ v₀ ⟨(i + 1).val, by omega⟩ := fun h => by
          have := congrArg Fin.val (hv₀_inj h); dsimp at this
          have : (i + 1).val = (i.val + 1) % 10 := by simp [Fin.val_add]
          omega
        have hne12 : v₀ ⟨(i + 1).val, by omega⟩ ≠ v₀ ⟨(i + 2).val, by omega⟩ := fun h => by
          have := congrArg Fin.val (hv₀_inj h); dsimp at this
          have h1 : (i + 1).val = (i.val + 1) % 10 := by simp [Fin.val_add]
          have h2 : (i + 2).val = (i.val + 2) % 10 := by simp [Fin.val_add]
          omega
        ext x; simp only [mem_symmDiff, mem_insert, mem_singleton]
        by_cases h1 : x = v₀ ⟨i.val, by omega⟩
        · subst h1; simp [hv_ne, hne01]
        · by_cases h2 : x = v₀ ⟨(i + 1).val, by omega⟩
          · subst h2; simp [hne01.symm, hne12]
          · by_cases h3 : x = v₀ ⟨(i + 2).val, by omega⟩
            · subst h3; simp [hv_ne.symm, hne12.symm]
            · simp [h1, h2, h3]
      exact exists_circuit_completion_of_same_ext_comp B V_D D
        {e₀ ⟨i.val, by omega⟩, e₀ ⟨(i + 1).val, by omega⟩} hDsub
        (by intro x hx; rcases mem_insert.mp hx with rfl | hx
            · rw [← he₀_img]; exact mem_image_of_mem e₀ (mem_univ _)
            · rw [mem_singleton.mp hx, ← he₀_img]; exact mem_image_of_mem e₀ (mem_univ _))
        (v₀ ⟨i.val, by omega⟩) (v₀ ⟨(i + 2).val, by omega⟩) (wOf i) (wOf (i + 2))
        hv_ne (by rw [← hv₀_img]; exact mem_image_of_mem v₀ (mem_univ _))
        (by rw [← hv₀_img]; exact mem_image_of_mem v₀ (mem_univ _))
        (hw_out i) (hw_out (i + 2)) hPbd (exOf i) (exOf (i + 2))
        (hex_pair i) (hex_pair (i + 2)) (hsame_reach i (i + 2) hside_eq)
    · -- **Equal neighbors (`r10_0_eqNbr`)**: pick 2 equal-neighbor indices!
      obtain ⟨sings, hsings_sub, hsings_card⟩ := Finset.exists_subset_card_eq htwo
      let prs : Finset (Fin 10) := {0, 1, 2, 3}
      have hprs_card : prs.card = 4 := by decide
      refine hmake_spec .r10_0_eqNbr hk10 hmass10 sings hsings_card ?_ prs hprs_card
        (fun h => absurd rfl h)
      intro i_raw hi
      let i : Fin 10 := i_raw
      have hseq : side i = side (i + 1) := (mem_filter.mp (hsings_sub hi)).2
      have hv_ne : v₀ ⟨i.val, by omega⟩ ≠ v₀ ⟨(i + 1).val, by omega⟩ := fun h => by
        have := congrArg Fin.val (hv₀_inj h); dsimp at this
        have : (i + 1).val = (i.val + 1) % 10 := by simp [Fin.val_add]
        omega
      exact exists_circuit_completion_of_same_ext_comp B V_D D {e₀ ⟨i.val, by omega⟩} hDsub
        (Finset.singleton_subset_iff.mpr (by rw [← he₀_img]; exact mem_image_of_mem e₀ (mem_univ _)))
        (v₀ ⟨i.val, by omega⟩) (v₀ ⟨(i + 1).val, by omega⟩) (wOf i) (wOf (i + 1))
        hv_ne (by rw [← hv₀_img]; exact mem_image_of_mem v₀ (mem_univ _))
        (by rw [← hv₀_img]; exact mem_image_of_mem v₀ (mem_univ _))
        (hw_out i) (hw_out (i + 1))
        (by rw [B.boundary_singleton]; exact hedge10 i)
        (exOf i) (exOf (i + 1)) (hex_pair i) (hex_pair (i + 1))
        (hsame_reach i (i + 1) hseq)

/-- Canonical chosen `LocalTriggerSpec` for any non-Hamiltonian circuit `c` of length `≤ 10`. -/
def chosenTriggerSpec (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (hV4 : 4 ≤ Fintype.card V) (o : V) (BF : BlockFactor B o)
    (c : (B.toSimpleGraph BF.edges).ConnectedComponent)
    (hnonHam : compEdges B BF.edges c ≠ BF.edges)
    (hle10 : (B.compVerts BF.edges c).card ≤ 10) : LocalTriggerSpec B o BF c :=
  Classical.choice (exists_localTriggerSpec B hmin hV4 o BF c hnonHam hle10)

/-- The Table 2 local trigger probability on a minimal cubic block `B` (`|V| ≥ 4`) for a circuit
`D ∈ factorCircuits B BF.edges`: `0` if Hamiltonian (`D = BF.edges`) or `|D| ≥ 11`, and otherwise
`(chosenTriggerSpec ...).prob U`. -/
def blockTrigger (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (hV4 : 4 ≤ Fintype.card V) (o : V) (BF : BlockFactor B o)
    (D : Finset E) (U : Finset E) : ℚ :=
  if h : ∃ c : (B.toSimpleGraph BF.edges).ConnectedComponent,
      compEdges B BF.edges c = D ∧ D ≠ BF.edges ∧ (B.compVerts BF.edges c).card ≤ 10 then
    (chosenTriggerSpec B hmin hV4 o BF h.choose
      (h.choose_spec.1.symm ▸ h.choose_spec.2.1) h.choose_spec.2.2).prob U
  else 0

lemma blockTrigger_eq_spec (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (hV4 : 4 ≤ Fintype.card V) (o : V) (BF : BlockFactor B o)
    (c : (B.toSimpleGraph BF.edges).ConnectedComponent)
    (hnonHam : compEdges B BF.edges c ≠ BF.edges)
    (hle10 : (B.compVerts BF.edges c).card ≤ 10) (U : Finset E) :
    blockTrigger B hmin hV4 o BF (compEdges B BF.edges c) U =
      (chosenTriggerSpec B hmin hV4 o BF c hnonHam hle10).prob U := by
  have hex : ∃ c' : (B.toSimpleGraph BF.edges).ConnectedComponent,
      compEdges B BF.edges c' = compEdges B BF.edges c ∧
      compEdges B BF.edges c ≠ BF.edges ∧ (B.compVerts BF.edges c').card ≤ 10 :=
    ⟨c, rfl, hnonHam, hle10⟩
  unfold blockTrigger
  rw [dite_eq_left hex]
  have hceq : hex.choose = c := compEdges_injective B BF.isTwoFactor hex.choose_spec.1
  have hcongr : ∀ {c₁ c₂ : (B.toSimpleGraph BF.edges).ConnectedComponent} (_ : c₁ = c₂)
      (h1 h2 h3 h4),
      (chosenTriggerSpec B hmin hV4 o BF c₁ h1 h2).prob U =
      (chosenTriggerSpec B hmin hV4 o BF c₂ h3 h4).prob U := by
    rintro c₁ _ rfl _ _ _ _; rfl
  exact hcongr hceq _ _ _ _

lemma blockTrigger_bounds (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (hV4 : 4 ≤ Fintype.card V) (o : V) (BF : BlockFactor B o)
    (D : Finset E) {U : Finset E} (hU : U ∈ B.coset ∅) :
    0 ≤ blockTrigger B hmin hV4 o BF D U ∧ blockTrigger B hmin hV4 o BF D U ≤ 1 := by
  unfold blockTrigger
  split_ifs with h
  · exact (chosenTriggerSpec B hmin hV4 o BF h.choose _ _).prob_bounds U hU
  · norm_num

lemma blockTrigger_avg_le (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (hV4 : 4 ≤ Fintype.card V) (o : V) (BF : BlockFactor B o) (D : Finset E) :
    (∑ U ∈ B.coset ∅, blockTrigger B hmin hV4 o BF D U) / ((B.coset ∅).card : ℚ) ≤ 3 / 50 := by
  unfold blockTrigger
  split_ifs with h
  · exact (chosenTriggerSpec B hmin hV4 o BF h.choose _ _).avg_prob_le
  · simp; norm_num

end LocalTriggers

/-! ## Section 3: Pointwise-to-Expected Local & Inherited Trail Gain Lemmas (§9.3 & §10.3) -/

section TrailGainBridge

variable {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
  [DecidableEq V] [DecidableEq E] [DecidableEq P]

/-- Pointwise Lemma 9.2 gain lower bound on a trail `T` with light vertex set `L_T` in `J`:
`2 * Z - |T| + 2 * 1_{i > 0} - 2 * 1_{Z = |T|}` where `Z = |{q ∈ L_T : J.deg A₀ q = 0}|`. -/
def trailLowerBound {P₀ E₀ : Type*} [Fintype P₀] [Fintype E₀] [DecidableEq P₀] [DecidableEq E₀]
    (J : Coset.Multigraph P₀ E₀) (A₀ T : Finset E₀) (L_T : Finset P₀) : ℚ :=
  let iso : Finset P₀ := L_T.filter fun q => J.deg A₀ q = 0
  2 * (iso.card : ℚ) - (T.card : ℚ) +
    (if (A₀ ∩ T).Nonempty then 2 else 0) -
    (if iso.card = T.card then 2 else 0)

/-- Multi-trail toggle gain with an optional distinguished trail `T_cap` toggled FIRST:
separating `T_cap` lets us apply `inherited_switch_bound` directly to `T_cap` while keeping
all local trail bounds evaluated in the ORIGINAL `A₀`! -/
theorem multi_trail_toggle_gain_with_cap {P₀ E₀ : Type*} [Fintype P₀] [Fintype E₀]
    [DecidableEq P₀] [DecidableEq E₀]
    (J : Coset.Multigraph P₀ E₀) (F_J : Finset E₀)
    {A₀ : Finset E₀} (hA₀ : A₀ ∈ J.coset ∅)
    (T_cap : Finset E₀) (hTcap_ev : T_cap ∈ J.coset ∅) (hTcap_sub : T_cap ⊆ F_J)
    (trails : Finset (Finset E₀))
    (hdisj_cap : ∀ T ∈ trails, Disjoint T_cap T)
    (hdisj : (trails : Set (Finset E₀)).PairwiseDisjoint id)
    (hsubF : ∀ T ∈ trails, T ⊆ F_J)
    (hclosed : ∀ T ∈ trails, IsClosedTrail J T)
    (L_of : Finset E₀ → Finset P₀)
    (hL_light : ∀ T ∈ trails, ∀ v ∈ L_of T, J.deg F_J v = 2 ∧ J.deg T v = 2) :
    ((J.ell A₀ : ℚ) - (J.ell (symmDiff A₀ T_cap) : ℚ)) +
      ∑ T ∈ trails, trailLowerBound J A₀ T (L_of T) ≤
      (J.ell A₀ : ℚ) - (J.ell (symmDiff (symmDiff A₀ T_cap) (trails.biUnion id)) : ℚ) := by
  let A₁ : Finset E₀ := symmDiff A₀ T_cap
  have hA₁_ev : A₁ ∈ J.coset ∅ := by
    simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and] at hA₀ hTcap_ev ⊢
    rw [Coset.Multigraph.boundary_symmDiff, hA₀, hTcap_ev, symmDiff_self, Finset.bot_eq_empty]
  -- For every `T ∈ trails`, `A₁ ∩ T = A₀ ∩ T` and for `v ∈ L_of T`, `J.deg A₁ v = 0 ↔ J.deg A₀ v = 0`!
  have hinter_eq : ∀ T ∈ trails, A₁ ∩ T = A₀ ∩ T := by
    intro T hT; ext e; simp only [A₁, mem_inter, mem_symmDiff]
    have hnd : e ∈ T → e ∉ T_cap := fun heT heC => Finset.disjoint_left.mp (hdisj_cap T hT) heC heT
    tauto
  have hdeg_Tcap0 : ∀ T ∈ trails, ∀ v ∈ L_of T, J.deg T_cap v = 0 := by
    intro T hT v hv
    obtain ⟨hF2, hT2⟩ := hL_light T hT v hv
    have hTeq : T.filter (fun e => J.u e = v ∨ J.v e = v) =
        F_J.filter (fun e => J.u e = v ∨ J.v e = v) := by
      apply Finset.eq_of_subset_of_card_le
      · intro e he; exact mem_filter.mpr ⟨hsubF T hT (mem_filter.mp he).1, (mem_filter.mp he).2⟩
      · change J.deg F_J v ≤ J.deg T v; omega
    apply Finset.card_eq_zero.mpr
    ext e; simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro heC hinc
    have heF : e ∈ F_J.filter (fun x => J.u x = v ∨ J.v x = v) := mem_filter.mpr ⟨hTcap_sub heC, hinc⟩
    rw [← hTeq] at heF
    exact Finset.disjoint_left.mp (hdisj_cap T hT) heC (mem_filter.mp heF).1
  have hdeg_A₁_iff : ∀ T ∈ trails, ∀ v ∈ L_of T, J.deg A₁ v = 0 ↔ J.deg A₀ v = 0 := by
    intro T hT v hv
    have hC0 := hdeg_Tcap0 T hT v hv
    have hCnot : ∀ e ∈ T_cap, ¬ (J.u e = v ∨ J.v e = v) := fun e heC hinc => by
      have : 0 < J.deg T_cap v := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heC, hinc⟩⟩
      omega
    have hfilt_eq : A₁.filter (fun e => J.u e = v ∨ J.v e = v) =
        A₀.filter (fun e => J.u e = v ∨ J.v e = v) := by
      ext e; simp only [A₁, mem_filter, mem_symmDiff]
      constructor
      · rintro ⟨⟨he0, _⟩ | ⟨heC, _⟩, hinc⟩
        · exact ⟨he0, hinc⟩
        · exact absurd hinc (hCnot e heC)
      · rintro ⟨he0, hinc⟩
        exact ⟨Or.inl ⟨he0, fun heC => hCnot e heC hinc⟩, hinc⟩
    unfold Coset.Multigraph.deg
    rw [hfilt_eq]
  have hmt := multi_trail_toggle_gain J F_J hA₁_ev trails hdisj hsubF hclosed
    (fun T => (L_of T).filter fun v => J.deg A₁ v = 0)
    (fun T hT v hv => ⟨(hL_light T hT v (mem_filter.mp hv).1).1,
                       (hL_light T hT v (mem_filter.mp hv).1).2,
                       (mem_filter.mp hv).2⟩)
  have hmtQ : (∑ T ∈ trails, trailLowerBound J A₀ T (L_of T)) ≤
      (J.ell A₁ : ℚ) - (J.ell (symmDiff A₁ (trails.biUnion id)) : ℚ) := by
    have hcast : ((∑ T ∈ trails,
        (2 * (((L_of T).filter fun v => J.deg A₁ v = 0).card : ℤ) - (T.card : ℤ) +
         (if (A₁ ∩ T).Nonempty then 2 else 0) -
         (if ((L_of T).filter fun v => J.deg A₁ v = 0).card = T.card then 2 else 0)) : ℤ) : ℚ) ≤
        (((J.ell A₁ : ℤ) - (J.ell (symmDiff A₁ (trails.biUnion id)) : ℤ)) : ℚ) := by
      exact_mod_cast hmt
    push_cast at hcast
    have hsum_eq : ∑ T ∈ trails, trailLowerBound J A₀ T (L_of T) =
        ∑ T ∈ trails,
          (2 * ((((L_of T).filter fun v => J.deg A₁ v = 0).card : ℕ) : ℚ) - (T.card : ℚ) +
           (if (A₁ ∩ T).Nonempty then (2 : ℚ) else 0) -
           (if ((L_of T).filter fun v => J.deg A₁ v = 0).card = T.card then (2 : ℚ) else 0)) := by
      refine Finset.sum_congr rfl fun T hT => ?_
      unfold trailLowerBound
      have hf : (L_of T).filter (fun v => J.deg A₁ v = 0) = (L_of T).filter (fun v => J.deg A₀ v = 0) := by
        ext v; simp only [mem_filter]
        exact and_congr_right fun hv => hdeg_A₁_iff T hT v hv
      rw [hf, hinter_eq T hT]
    rw [hsum_eq]
    convert hcast using 1
  linarith

/-- Nonempty projection of a factor circuit `compEdges B F c` into `J = B / π` is a closed trail
(`IsClosedTrail J T`) contained inside a single connected component of `(J, B.proj π F)`. -/
lemma proj_compEdges_isClosedTrail (B : Coset.Multigraph V E) {F : Finset E}
    (hF : IsTwoFactor B F) (π : V → P)
    (c : (B.toSimpleGraph F).ConnectedComponent)
    (hne : (B.proj π (compEdges B F c)).Nonempty) :
    IsClosedTrail (B.quotient π) (B.proj π (compEdges B F c)) := by
  let J := B.quotient π
  let D := compEdges B F c
  let T := B.proj π D
  refine ⟨hne, B.proj_mem_coset_empty π (compEdges_mem_coset_empty B (twoFactor_mem_coset_empty B hF) c), ?_⟩
  intro x y hx hy
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hx
  obtain ⟨he₁T, hinc₁⟩ := mem_filter.mp he₁
  obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp hy
  obtain ⟨he₂T, hinc₂⟩ := mem_filter.mp he₂
  have he₁D : e₁.1 ∈ D := (mem_filter.mp he₁T).2
  have he₂D : e₂.1 ∈ D := (mem_filter.mp he₂T).2
  let vx : V := if J.u e₁ = x then B.u e₁.1 else B.v e₁.1
  let vy : V := if J.u e₂ = y then B.u e₂.1 else B.v e₂.1
  have hπx : π vx = x := by
    dsimp only [vx]; split_ifs with h
    · exact h
    · exact hinc₁.resolve_left h
  have hπy : π vy = y := by
    dsimp only [vy]; split_ifs with h
    · exact h
    · exact hinc₂.resolve_left h
  have hvx_c : (B.toSimpleGraph F).connectedComponentMk vx = c := by
    dsimp only [vx]; split_ifs
    · exact ((mem_compEdges_iff B F c e₁.1).mp he₁D).2
    · exact compEdges_v_eq B F c he₁D
  have hvy_c : (B.toSimpleGraph F).connectedComponentMk vy = c := by
    dsimp only [vy]; split_ifs
    · exact ((mem_compEdges_iff B F c e₂.1).mp he₂D).2
    · exact compEdges_v_eq B F c he₂D
  have hrB : (B.toSimpleGraph F).Reachable vx vy :=
    SimpleGraph.ConnectedComponent.exact (hvx_c.trans hvy_c.symm)
  -- Project walk in `(B, F)` from `vx` to `vy` (every edge stays in component `c`, hence in `D`)!
  obtain ⟨w⟩ := hrB
  suffices ∀ {a b : V}, (B.toSimpleGraph F).Walk a b →
      (B.toSimpleGraph F).connectedComponentMk a = c →
      (J.toSimpleGraph T).Reachable (π a) (π b) by
    rw [← hπx, ← hπy]; exact this w hvx_c
  intro a b w'
  induction w' with
  | nil => intro _; exact SimpleGraph.Reachable.refl _
  | @cons a b d hadj _ ih =>
    intro hac
    rcases hadj with ⟨e, heF, hpair⟩
    have hadjB : (B.toSimpleGraph F).Adj a b := ⟨e, heF, hpair⟩
    have hbc : (B.toSimpleGraph F).connectedComponentMk b = c :=
      (SimpleGraph.ConnectedComponent.eq.mpr hadjB.symm.reachable).trans hac
    have heD : e ∈ D := by
      refine (mem_compEdges_iff B F c e).mpr ⟨heF, ?_⟩
      rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1.symm ▸ hac
      · exact h1.symm ▸ hbc
    by_cases hπab : π a = π b
    · rw [hπab]; exact ih hbc
    · have hcross : π (B.u e) ≠ π (B.v e) := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hπab
        · exact Ne.symm hπab
      have heT : (⟨e, hcross⟩ : B.Crossing π) ∈ T := mem_filter.mpr ⟨mem_univ _, heD⟩
      have hadjJ : (J.toSimpleGraph T).Adj (π a) (π b) := by
        refine ⟨⟨e, hcross⟩, heT, ?_⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      exact hadjJ.reachable.trans (ih hbc)

/-- Every nonempty projected trail `T = B.proj π (compEdges B F c)` touches vertices of a UNIQUE
group `g` of `(B.quotient π, B.proj π F)`. -/
lemma proj_compEdges_group_unique (B : Coset.Multigraph V E) {F : Finset E}
    (hF : IsTwoFactor B F) (π : V → P)
    (c : (B.toSimpleGraph F).ConnectedComponent)
    (hne : (B.proj π (compEdges B F c)).Nonempty) :
    ∃ g : ((B.quotient π).toSimpleGraph (B.proj π F)).ConnectedComponent,
      ∀ e ∈ B.proj π (compEdges B F c),
        ((B.quotient π).toSimpleGraph (B.proj π F)).connectedComponentMk ((B.quotient π).u e) = g ∧
        ((B.quotient π).toSimpleGraph (B.proj π F)).connectedComponentMk ((B.quotient π).v e) = g := by
  let J := B.quotient π
  let FJ := B.proj π F
  let T := B.proj π (compEdges B F c)
  have hTsub : T ⊆ FJ := fun e he => mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff B F c e.1).mp (mem_filter.mp he).2).1⟩
  have hcl := proj_compEdges_isClosedTrail B hF π c hne
  obtain ⟨e₀, he₀T⟩ := hne
  let g := (J.toSimpleGraph FJ).connectedComponentMk (J.u e₀)
  refine ⟨g, fun e heT => ?_⟩
  have hdeg0 : 0 < J.deg T (J.u e₀) := Finset.card_pos.mpr ⟨e₀, mem_filter.mpr ⟨he₀T, Or.inl rfl⟩⟩
  have hdegu : 0 < J.deg T (J.u e) := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heT, Or.inl rfl⟩⟩
  have hdegv : 0 < J.deg T (J.v e) := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heT, Or.inr rfl⟩⟩
  exact ⟨SimpleGraph.ConnectedComponent.eq.mpr (J.reachable_mono hTsub (hcl.2.2 _ _ hdegu hdeg0)),
         SimpleGraph.ConnectedComponent.eq.mpr (J.reachable_mono hTsub (hcl.2.2 _ _ hdegv hdeg0))⟩

/-- Light vertices on a projected trail `T` in `J = B / π`: degree-3 vertices of `J` with `deg T = 2`. -/
def trailLights (B : Coset.Multigraph V E) (π : V → P) (T : Finset (B.Crossing π)) : Finset P :=
  Finset.univ.filter fun q : P => (B.quotient π).deg Finset.univ q = 3 ∧ (B.quotient π).deg T q = 2

/-- Expected Lemma 9.2 gain of a local circuit `c` under `blockTrigger` on `B`. -/
def localTrailExpGain (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (hV4 : 4 ≤ Fintype.card V) (o : V) (BF : BlockFactor B o)
    (π : V → P) (c : (B.toSimpleGraph BF.edges).ConnectedComponent) : ℚ :=
  let T := B.proj π (compEdges B BF.edges c)
  (∑ U ∈ B.coset ∅,
    blockTrigger B hmin hV4 o BF (compEdges B BF.edges c) U *
      trailLowerBound (B.quotient π) (B.proj π U) T (trailLights B π T)) /
    ((B.coset ∅).card : ℚ)

/-- Cyclic rotation of a `LocalHeavyTrailData r` by `rot : Fin r.k` preserves `expectedGain`
EXACTLY! (Used to rotate the unique light run of an `s = 1` trail to start at `0` for `isContigRun`.) -/
def LocalHeavyTrailData.rotate {r : TriggerRow} (d : LocalHeavyTrailData r) (rot : Fin r.k) :
    LocalHeavyTrailData r where
  t := d.t
  s := d.s
  hs := d.hs
  hle := d.hle
  isLight i := d.isLight (i + rot)
  isVisEdge i := d.isVisEdge (i + rot)
  card_light := by
    rw [← d.card_light]
    exact Finset.card_bij (fun i _ => i + rot)
      (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => add_right_cancel h)
      (fun j hj => ⟨j - rot, mem_filter.mpr ⟨mem_univ _, by simpa [sub_add_cancel] using (mem_filter.mp hj).2⟩, sub_add_cancel j rot⟩)
  card_vis := by
    rw [← d.card_vis]
    exact Finset.card_bij (fun i _ => i + rot)
      (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => add_right_cancel h)
      (fun j hj => ⟨j - rot, mem_filter.mpr ⟨mem_univ _, by simpa [sub_add_cancel] using (mem_filter.mp hj).2⟩, sub_add_cancel j rot⟩)
  light_vis_right i hi := d.light_vis_right (i + rot) hi
  light_vis_left i hi := by
    have h := d.light_vis_left (i + rot) hi
    have heq : i + rot - 1 = i - 1 + rot := by abel
    rwa [heq] at h
  singletons := d.singletons.image fun j => j - rot
  card_singletons := by
    rw [Finset.card_image_of_injective _ (fun a b h => sub_left_inj.mp h), d.card_singletons]
  pairs := d.pairs.image fun j => j - rot
  card_pairs := by
    rw [Finset.card_image_of_injective _ (fun a b h => sub_left_inj.mp h), d.card_pairs]

lemma LocalHeavyTrailData.rotate_expectedGain {r : TriggerRow} (d : LocalHeavyTrailData r)
    (rot : Fin r.k) :
    (d.rotate rot).expectedGain = d.expectedGain := by
  have ht1 : ∀ e : Fin r.k, (d.rotate rot).touched1 (e - rot) = d.touched1 e := by
    intro e
    unfold LocalHeavyTrailData.touched1 LocalHeavyTrailData.rotate
    have h1 : e - rot + rot = e := sub_add_cancel e rot
    have h2 : e - rot + 1 + rot = e + 1 := by abel
    simp only [h1, h2]
  have ht2 : ∀ e : Fin r.k, (d.rotate rot).touched2 (e - rot) = d.touched2 e := by
    intro e
    unfold LocalHeavyTrailData.touched2 LocalHeavyTrailData.rotate
    have h1 : e - rot + rot = e := sub_add_cancel e rot
    have h2 : e - rot + 1 + rot = e + 1 := by abel
    have h3 : e - rot + 2 + rot = e + 2 := by abel
    simp only [h1, h2, h3]
  have hg1 : ∀ e : Fin r.k, (d.rotate rot).gain1 (e - rot) = d.gain1 e := by
    intro e; unfold LocalHeavyTrailData.gain1; rw [ht1 e]
    change (d.t : ℚ) - (d.s : ℚ) - 2 * (d.touched1 e : ℚ) +
        (if d.isVisEdge (e - rot + rot) = true then 2 else 0) = _
    rw [sub_add_cancel]
  have hg2 : ∀ e : Fin r.k, (d.rotate rot).gain2 (e - rot) = d.gain2 e := by
    intro e; unfold LocalHeavyTrailData.gain2; rw [ht2 e]
    change (d.t : ℚ) - (d.s : ℚ) - 2 * (d.touched2 e : ℚ) +
        (if d.isVisEdge (e - rot + rot) = true ∨ d.isVisEdge (e - rot + 1 + rot) = true then 2 else 0) = _
    have h1 : e - rot + rot = e := sub_add_cancel e rot
    have h2 : e - rot + 1 + rot = e + 1 := by abel
    rw [h1, h2]
  unfold LocalHeavyTrailData.expectedGain
  change r.P0 * ((d.t : ℚ) - (d.s : ℚ)) +
      (if r.delta = 0 then 0 else r.P1 / (r.delta : ℚ) *
        ∑ e ∈ d.singletons.image (fun j => j - rot), (d.rotate rot).gain1 e) +
      r.P2 / 4 * ∑ e ∈ d.pairs.image (fun j => j - rot), (d.rotate rot).gain2 e = _
  rw [Finset.sum_image (fun _ _ _ _ h => sub_left_inj.mp h),
      Finset.sum_image (fun _ _ _ _ h => sub_left_inj.mp h)]
  rw [Finset.sum_congr rfl fun e _ => hg1 e, Finset.sum_congr rfl fun e _ => hg2 e]

/-- Key combinatorial lemma for `s = 1`: if `|isVisEdge| = |isLight| + 1`, `isLight i → isVisEdge i ∧ isVisEdge (i - 1)`,
and `1 ≤ t < k`, then there is a UNIQUE start index `rot : Fin k` where `isLight rot = true` and `isLight (rot - 1) = false`,
and rotating by `rot` makes `isLight` a single contiguous run `isContigRun t`! -/
lemma exists_rotate_isContigRun_of_s_eq_one {r : TriggerRow} (d : LocalHeavyTrailData r)
    (hs1 : d.s = 1) (ht1 : 1 ≤ d.t) :
    ∃ rot : Fin r.k, isContigRun d.t (d.rotate rot).isLight := by
  have hk5 : 5 ≤ r.k := by cases r <;> decide
  have ht_lt : d.t < r.k := by have := d.hle; omega
  let A : Finset (Fin r.k) := Finset.univ.filter fun x => d.isLight x = true
  let Bv : Finset (Fin r.k) := Finset.univ.filter fun x => d.isVisEdge x = true
  let starts : Finset (Fin r.k) := Finset.univ.filter fun x => d.isLight x = true ∧ d.isLight (x - 1) = false
  have hAsubBv : A ⊆ Bv := fun x hx => mem_filter.mpr ⟨mem_univ _, d.light_vis_right x (mem_filter.mp hx).2⟩
  have hdiff_card : (Bv \ A).card = 1 := by
    rw [Finset.card_sdiff_of_subset hAsubBv, d.card_vis, d.card_light, hs1]; omega
  -- Map `x ∈ starts ↦ x - 1 ∈ Bv \ A` injectively!
  have hstarts_le1 : starts.card ≤ 1 := by
    rw [← hdiff_card]
    refine Finset.card_le_card_of_injOn (fun x => x - 1) ?_ (fun _ _ _ _ h => sub_left_inj.mp h)
    intro x hx
    obtain ⟨hxT, hxF⟩ := (mem_filter.mp hx).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, d.light_vis_left x hxT⟩, fun hm => ?_⟩
    have := (mem_filter.mp hm).2; rw [hxF] at this; exact Bool.false_ne_true this
  -- Since `1 ≤ |A| < r.k`, `starts` is nonempty!
  have hstarts_ne : starts.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < A.card by rw [d.card_light]; omega)
    have hex_false : ∃ y : Fin r.k, d.isLight y = false := by
      by_contra h
      push Not at h
      have hAu : A = Finset.univ := Finset.eq_univ_of_forall fun y =>
        mem_filter.mpr ⟨mem_univ _, by cases hy : d.isLight y <;> simp_all⟩
      have := congrArg Finset.card hAu
      rw [d.card_light, Finset.card_univ, Fintype.card_fin] at this
      omega
    -- Walk backwards from `x₀` until hitting `false`!
    have hstep : ∀ n : ℕ, (∀ m ≤ n, d.isLight (x₀ - Fin.ofNat r.k m) = true) ∨
        ∃ m < n, d.isLight (x₀ - Fin.ofNat r.k m) = true ∧ d.isLight (x₀ - Fin.ofNat r.k (m + 1)) = false := by
      intro n
      induction n with
      | zero =>
        left; intro m hm; have hm0 : m = 0 := by omega
        subst hm0; simpa using (mem_filter.mp hx₀).2
      | succ n ih =>
        rcases ih with hall | ⟨m, hm, h1, h2⟩
        · by_cases hn1 : d.isLight (x₀ - Fin.ofNat r.k (n + 1)) = true
          · left; intro m hm
            by_cases hmeq : m = n + 1
            · exact hmeq ▸ hn1
            · exact hall m (by omega)
          · right
            refine ⟨n, Nat.lt_succ_self n, hall n le_rfl, ?_⟩
            cases hval : d.isLight (x₀ - Fin.ofNat r.k (n + 1)) <;> simp_all
        · exact Or.inr ⟨m, by omega, h1, h2⟩
    rcases hstep r.k with hall | ⟨m, _, h1, h2⟩
    · obtain ⟨y, hy⟩ := hex_false
      let m : ℕ := (x₀ - y).val
      have hmle : m ≤ r.k := le_of_lt (x₀ - y).isLt
      have hcast : Fin.ofNat r.k m = x₀ - y := by
        ext; simp [m]
      have htrue := hall m hmle
      rw [hcast, sub_sub_cancel, hy] at htrue
      exact absurd htrue Bool.false_ne_true
    · refine ⟨x₀ - Fin.ofNat r.k m, mem_filter.mpr ⟨mem_univ _, h1, ?_⟩⟩
      have hof : Fin.ofNat r.k (m + 1) = Fin.ofNat r.k m + 1 := by
        ext; simp [Fin.val_add, Nat.add_mod]
      have heq : x₀ - Fin.ofNat r.k m - 1 = x₀ - Fin.ofNat r.k (m + 1) := by
        rw [hof]; abel
      rwa [heq]
  obtain ⟨rot, hrot_eq⟩ := Finset.card_eq_one.mp (le_antisymm hstarts_le1 (Finset.card_pos.mpr hstarts_ne))
  have hrot_mem : rot ∈ starts := hrot_eq ▸ mem_singleton_self rot
  have hrot_T : d.isLight rot = true := (mem_filter.mp hrot_mem).2.1
  have hrot_F : d.isLight (rot - 1) = false := (mem_filter.mp hrot_mem).2.2
  have huniq_start : ∀ x : Fin r.k, d.isLight x = true → d.isLight (x - 1) = false → x = rot := by
    intro x hT hF
    have : x ∈ starts := mem_filter.mpr ⟨mem_univ _, hT, hF⟩
    rwa [hrot_eq, mem_singleton] at this
  refine ⟨rot, ?_⟩
  let g : Fin r.k → Bool := (d.rotate rot).isLight
  have hg_mono_false : ∀ i : ℕ, (hi : i < r.k) → g ⟨i, hi⟩ = false →
      ∀ j : ℕ, (hj : j < r.k) → i ≤ j → g ⟨j, hj⟩ = false := by
    intro i hi hgi j hj hij
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      have hfin : (⟨i, hi⟩ : Fin r.k) = ⟨0, hj⟩ := Fin.ext hi0
      rwa [← hfin]
    | succ j ih =>
      by_cases hjeq : i = j + 1
      · have hfin : (⟨i, hi⟩ : Fin r.k) = ⟨j + 1, hj⟩ := Fin.ext hjeq
        rwa [← hfin]
      · have hjf : g ⟨j, by omega⟩ = false := ih (by omega) (by omega)
        by_contra hnt
        have hgt : g ⟨j + 1, hj⟩ = true := by cases hval : g ⟨j + 1, hj⟩ <;> simp_all
        have hsub : (⟨j + 1, hj⟩ : Fin r.k) - 1 = ⟨j, by omega⟩ := by
          ext; simp [Fin.val_sub_one_of_ne_zero (show (⟨j + 1, hj⟩ : Fin r.k) ≠ 0 by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        have hsub2 : (⟨j + 1, hj⟩ : Fin r.k) + rot - 1 = (⟨j, by omega⟩ : Fin r.k) + rot := by
          rw [← hsub]; abel
        dsimp only [g, LocalHeavyTrailData.rotate] at hgt hjf
        have heq := huniq_start (⟨j + 1, hj⟩ + rot) hgt (by rw [hsub2]; exact hjf)
        have h0 : (⟨j + 1, hj⟩ : Fin r.k) = 0 := by
          have : (⟨j + 1, hj⟩ : Fin r.k) + rot = 0 + rot := by rw [zero_add]; exact heq
          exact add_right_cancel this
        have := congrArg Fin.val h0; dsimp at this; omega
  -- If `g ⟨j, hj⟩ = true` and `i ≤ j`, then `g ⟨i, hi⟩ = true` (contrapositive of `hg_mono_false`)!
  have hg_down : ∀ i j : Fin r.k, i.val ≤ j.val → g j = true → g i = true := by
    intro i j hij hgj
    by_contra hnot
    have hif : g i = false := by cases h : g i <;> simp_all
    have := hg_mono_false i.val i.isLt hif j.val j.isLt hij
    rw [hgj] at this; exact Bool.false_ne_true this.symm
  -- Hence `{x : Fin r.k | g x = true} = {x : Fin r.k | x.val < d.t}`!
  have hcard_g : (Finset.univ.filter fun x : Fin r.k => g x = true).card = d.t := (d.rotate rot).card_light
  intro x
  constructor
  · intro hgx
    by_contra hge
    have hsub : (Finset.univ.filter fun y : Fin r.k => y.val ≤ x.val) ⊆
        (Finset.univ.filter fun y : Fin r.k => g y = true) := fun y hy =>
      mem_filter.mpr ⟨mem_univ _, hg_down y x (mem_filter.mp hy).2 hgx⟩
    have hcard_le : (Finset.univ.filter fun y : Fin r.k => y.val ≤ x.val).card = x.val + 1 := by
      have hbij : (Finset.univ.filter fun y : Fin r.k => y.val ≤ x.val).card =
          (Finset.range (x.val + 1)).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
        · intro y hy; exact Finset.mem_range.mpr (by have := (mem_filter.mp hy).2; omega)
        · intro n hn; exact ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            mem_filter.mpr ⟨mem_univ _, by have := Finset.mem_range.mp hn; dsimp; omega⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hsub
    rw [hcard_le, hcard_g] at hle
    omega
  · intro hlt
    by_contra hnot
    have hxf : g x = false := by cases h : g x <;> simp_all [g]
    have hsub : (Finset.univ.filter fun y : Fin r.k => g y = true) ⊆
        (Finset.univ.filter fun y : Fin r.k => y.val < x.val) := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hge
      have := hg_mono_false x.val x.isLt hxf y.val y.isLt (by omega)
      have hyt := (mem_filter.mp hy).2
      rw [this] at hyt; exact Bool.false_ne_true hyt
    have hcard_lt : (Finset.univ.filter fun y : Fin r.k => y.val < x.val).card = x.val := by
      have hbij : (Finset.univ.filter fun y : Fin r.k => y.val < x.val).card =
          (Finset.range x.val).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
        · intro y hy; exact Finset.mem_range.mpr (mem_filter.mp hy).2
        · intro n hn; exact ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            mem_filter.mpr ⟨mem_univ _, by have := Finset.mem_range.mp hn; exact this⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hsub
    rw [hcard_g, hcard_lt] at hle
    omega

/-- Key combinatorial lemma for `ν = 1, s = 2, t = 5`: if every visible edge has at least one
light endpoint, `s = 2`, `t = 5`, and no isolated 1-light run exists (`∀ x, isLight x = true → isLight (x - 1) = true ∨ isLight (x + 1) = true`),
then at most ONE 3-vertex window has 3 lights (`(univ.filter fun e => d.touched2 e = 3).card ≤ 1`)! -/
lemma touched2_eq_three_le_one_of_two_runs {r : TriggerRow} (d : LocalHeavyTrailData r)
    (hs2 : d.s = 2) (ht5 : d.t = 5)
    (hvis_light : ∀ i : Fin r.k, d.isVisEdge i = true → d.isLight i = true ∨ d.isLight (i + 1) = true)
    (hno1run : ∀ i : Fin r.k, d.isLight i = true → d.isLight (i - 1) = true ∨ d.isLight (i + 1) = true) :
    (Finset.univ.filter fun e : Fin r.k => d.touched2 e = 3).card ≤ 1 := by
  have hk5 : 5 ≤ r.k := by cases r <;> decide
  -- Every `i ∈ Bv \ A` has `isLight i = false` and `isLight (i + 1) = true`, so `i + 1` is a start!
  -- And conversely every start `x` has `x - 1 ∈ Bv \ A`, so `starts.card = s = 2`!
  let A : Finset (Fin r.k) := Finset.univ.filter fun x => d.isLight x = true
  let Bv : Finset (Fin r.k) := Finset.univ.filter fun x => d.isVisEdge x = true
  let starts : Finset (Fin r.k) := Finset.univ.filter fun x => d.isLight x = true ∧ d.isLight (x - 1) = false
  have hAsubBv : A ⊆ Bv := fun x hx => mem_filter.mpr ⟨mem_univ _, d.light_vis_right x (mem_filter.mp hx).2⟩
  have hdiff_card : (Bv \ A).card = 2 := by
    rw [Finset.card_sdiff_of_subset hAsubBv, d.card_vis, d.card_light, hs2]; omega
  have hstarts_card : starts.card = 2 := by
    rw [← hdiff_card]
    refine Finset.card_bij (fun x _ => x - 1) ?_ (fun _ _ _ _ h => sub_left_inj.mp h) ?_
    · intro x hx
      obtain ⟨hxT, hxF⟩ := (mem_filter.mp hx).2
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, d.light_vis_left x hxT⟩, fun hm => ?_⟩
      have := (mem_filter.mp hm).2; rw [hxF] at this; exact Bool.false_ne_true this
    · intro y hy
      obtain ⟨hyV, hyNA⟩ := mem_sdiff.mp hy
      have hyF : d.isLight y = false := by
        cases h : d.isLight y
        · rfl
        · exfalso; exact hyNA (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hy1T : d.isLight (y + 1) = true := (hvis_light y (mem_filter.mp hyV).2).resolve_left (by simp [hyF])
      exact ⟨y + 1, mem_filter.mpr ⟨mem_univ _, hy1T, by simpa [add_sub_cancel_right] using hyF⟩, add_sub_cancel_right y 1⟩
  -- For EVERY `x ∈ starts`, `x` AND `x + 1` are light (by `hno1run`), so `x, x + 1 ∈ A`!
  -- And for ANY `e` with `touched2 e = 3`, `e + 2 ∈ A` AND `e + 2 ∉ starts` AND `e + 2 ∉ starts.image (· + 1)`!
  -- Wait: `starts ∪ starts.image (· + 1) ⊆ A` has card `4` (since `starts` and `starts.image (· + 1)` are DISJOINT!),
  -- leaving AT MOST `5 - 4 = 1` element in `A \ (starts ∪ starts.image (· + 1))`!!
  -- OH!! WHAT A 5-LINE PROOF!!
  have hS_sub_A : starts ⊆ A := fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
  have hS1_sub_A : starts.image (fun x => x + 1) ⊆ A := by
    intro y hy
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    obtain ⟨hxT, hxF⟩ := (mem_filter.mp hx).2
    have hx1T : d.isLight (x + 1) = true := (hno1run x hxT).resolve_left (by simp [hxF])
    exact mem_filter.mpr ⟨mem_univ _, hx1T⟩
  have hS_disj_S1 : Disjoint starts (starts.image fun x => x + 1) := by
    rw [Finset.disjoint_left]
    intro y hyS hyS1
    rcases mem_image.mp hyS1 with ⟨x, hxS, rfl⟩
    have hxT : d.isLight x = true := (mem_filter.mp hxS).2.1
    have hx1F : d.isLight (x + 1 - 1) = false := (mem_filter.mp hyS).2.2
    rw [add_sub_cancel_right, hxT] at hx1F
    exact Bool.false_ne_true hx1F.symm
  have hcard_union : (starts ∪ starts.image (fun x => x + 1)).card = 4 := by
    rw [Finset.card_union_of_disjoint hS_disj_S1, Finset.card_image_of_injective _ (fun a b h => add_right_cancel h),
      hstarts_card]
  have hrem_card : (A \ (starts ∪ starts.image (fun x => x + 1))).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hS_sub_A hS1_sub_A), d.card_light, ht5, hcard_union]
  -- Map `e ∈ {touched2 e = 3} ↦ e + 2 ∈ A \ (starts ∪ starts.image (· + 1))` injectively!
  rw [← hrem_card]
  refine Finset.card_le_card_of_injOn (fun e => e + 2) ?_ (fun _ _ _ _ h => add_right_cancel h)
  intro e he
  have ht3 : d.touched2 e = 3 := (mem_filter.mp he).2
  unfold LocalHeavyTrailData.touched2 at ht3
  have h0 : d.isLight e = true := by by_contra h; simp [h] at ht3; split_ifs at ht3 <;> omega
  have h1 : d.isLight (e + 1) = true := by by_contra h; simp [h] at ht3; split_ifs at ht3 <;> omega
  have h2 : d.isLight (e + 2) = true := by by_contra h; simp [h, h0, h1] at ht3
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h2⟩, fun hm => ?_⟩
  rcases mem_union.mp hm with hS | hS1
  · have hF : d.isLight (e + 2 - 1) = false := (mem_filter.mp hS).2.2
    have h21 : e + 2 - 1 = e + 1 := by
      have : (2 : Fin r.k) = 1 + 1 := by cases r <;> decide
      rw [this, ← add_assoc, add_sub_cancel_right]
    rw [h21, h1] at hF; exact Bool.false_ne_true hF.symm
  · rcases mem_image.mp hS1 with ⟨x, hxS, hxEq⟩
    have hx_eq : x = e + 1 := by
      have h21 : e + 2 = (e + 1) + 1 := by
        have : (2 : Fin r.k) = 1 + 1 := by cases r <;> decide
        rw [this, add_assoc]
      exact add_right_cancel (hxEq.trans h21)
    have hF : d.isLight (x - 1) = false := (mem_filter.mp hxS).2.2
    rw [hx_eq, add_sub_cancel_right, h0] at hF
    exact Bool.false_ne_true hF.symm

/-- Core local trail analysis lemma: for ANY non-Hamiltonian circuit `c` of length `≤ 10` in a
minimal cubic block `B` (`4 ≤ |V|`) and ANY connected partition `π : V → P` with `3 ≤ |P|`
(or `|P| = 2 ∧ 4 ≤ |B.Crossing π|`), letting `T = B.proj π (compEdges B BF.edges c)` be nonempty,
`L_T = trailLights B π T`, `t = L_T.card`, `s = T.card - t`, and `spec = chosenTriggerSpec ...`:
1. `t ≤ T.card` and `t + s ≤ spec.row.k`;
2. If `s = 0`, then `t = spec.row.k` AND `pureGroupExpectedGain spec.row ≤ localTrailExpGain B hmin hV4 o BF π c`;
3. If `1 ≤ s`, there exists `d : LocalHeavyTrailData spec.row` with `d.t = t`, `d.s = s`,
   `d.expectedGain ≤ localTrailExpGain B hmin hV4 o BF π c`,
   `(∀ i, d.isLight i = true ↔ (B.quotient π).deg Finset.univ (π (spec.v i)) = 3)`, and
   `(∀ i, d.isVisEdge i = true ↔ π (spec.v i) ≠ π (spec.v (i + 1)))`! -/
theorem localTrailExpGain_spec_analysis
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (hV4 : 4 ≤ Fintype.card V)
    (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π)
    (hP_or : 3 ≤ Fintype.card P ∨ (Fintype.card P = 2 ∧ 4 ≤ Fintype.card (B.Crossing π)))
    (c : (B.toSimpleGraph BF.edges).ConnectedComponent)
    (hnonHam : compEdges B BF.edges c ≠ BF.edges)
    (hle10 : (B.compVerts BF.edges c).card ≤ 10)
    (hTne : (B.proj π (compEdges B BF.edges c)).Nonempty) :
    let J := B.quotient π
    let D := compEdges B BF.edges c
    let T := B.proj π D
    let t := (trailLights B π T).card
    let s := T.card - t
    let spec := chosenTriggerSpec B hmin hV4 o BF c hnonHam hle10
    t ≤ T.card ∧ T.card ≤ spec.row.k ∧
    (s = 0 → t = spec.row.k ∧ pureGroupExpectedGain spec.row ≤ localTrailExpGain B hmin hV4 o BF π c) ∧
    (1 ≤ s → ∃ d : LocalHeavyTrailData spec.row,
      d.t = t ∧ d.s = s ∧
      d.expectedGain ≤ localTrailExpGain B hmin hV4 o BF π c ∧
      (∀ i : Fin spec.row.k, d.isLight i = true ↔ J.deg Finset.univ (π (spec.v i)) = 3) ∧
      (∀ i : Fin spec.row.k, d.isVisEdge i = true ↔ π (spec.v i) ≠ π (spec.v (i + 1)))) := by
  intro J D T t s spec
  have hP2 : 2 ≤ Fintype.card P := by rcases hP_or with h | ⟨h, _⟩ <;> omega
  have hcard_pos : (0 : ℚ) < ((B.coset ∅).card : ℚ) := Nat.cast_pos.mpr (coset_empty_card_pos B)
  have hk5 : 5 ≤ spec.row.k := by cases spec.row <;> decide
  -- Every degree-3 part `q` of `J` is a singleton fiber `{w}` in `B`!
  -- (When `3 ≤ |P|`, by `light_fiber_card_one`; when `|P| = 2 ∧ 4 ≤ m`, no vertex has degree 3!)
  have hlight_sing : ∀ q : P, J.deg Finset.univ q = 3 → (B.fiber π q).card = 1 := by
    intro q hd3
    rcases hP_or with h3 | ⟨h2, hm4⟩
    · exact GroupExpansion.light_fiber_card_one B hmin π hcp h3 q hd3
    · exfalso
      -- On 2 vertices, every loopless edge is incident to `q`, so `J.deg univ q = m ≥ 4`!
      obtain ⟨q₀, q₁, hqne, _⟩ := Finset.card_eq_two.mp (by rw [Finset.card_univ (α := P)]; exact h2)
      have hq_all : ∀ x : P, x = q₀ ∨ x = q₁ := fun x => by
        have hu : ({q₀, q₁} : Finset P) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_pair hqne, h2])
        have hm : x ∈ ({q₀, q₁} : Finset P) := hu.symm ▸ mem_univ x
        simpa using hm
      have hdeg_m : J.deg Finset.univ q = Fintype.card (B.Crossing π) := by
        unfold Coset.Multigraph.deg
        have hfilt : (Finset.univ.filter fun e : B.Crossing π => J.u e = q ∨ J.v e = q) = Finset.univ := by
          ext e; simp only [mem_filter, mem_univ, true_and, iff_true]
          rcases hq_all q with rfl | rfl <;> rcases hq_all (J.u e) with hu | hu <;>
            rcases hq_all (J.v e) with hv | hv
          all_goals first | exact absurd (hu.trans hv.symm) (J.loopless e) | exact Or.inl hu | exact Or.inr hv
        rw [hfilt, Finset.card_univ]
      omega
  -- For `i : Fin spec.row.k`, `isLight i` and `isVisEdge i`:
  let isLight : Fin spec.row.k → Bool := fun i => decide (J.deg Finset.univ (π (spec.v i)) = 3)
  let isVisEdge : Fin spec.row.k → Bool := fun i => decide (π (spec.v i) ≠ π (spec.v (i + 1)))
  -- Endpoint correspondence: `spec.e i` has endpoints `{spec.v i, spec.v (i + 1)}`, so
  -- `π (B.u (spec.e i)) ≠ π (B.v (spec.e i)) ↔ π (spec.v i) ≠ π (spec.v (i + 1))`!
  have hcross_iff : ∀ i : Fin spec.row.k,
      (π (B.u (spec.e i)) ≠ π (B.v (spec.e i))) ↔ π (spec.v i) ≠ π (spec.v (i + 1)) := by
    intro i
    have hp := spec.hedge i
    have hpair_or : (B.u (spec.e i) = spec.v i ∧ B.v (spec.e i) = spec.v (i + 1)) ∨
                    (B.u (spec.e i) = spec.v (i + 1) ∧ B.v (spec.e i) = spec.v i) := by
      have hu : B.u (spec.e i) ∈ ({spec.v i, spec.v (i + 1)} : Finset V) := hp ▸ by simp
      have hv : B.v (spec.e i) ∈ ({spec.v i, spec.v (i + 1)} : Finset V) := hp ▸ by simp
      simp only [mem_insert, mem_singleton] at hu hv
      have hl := B.loopless (spec.e i)
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact absurd (hu.trans hv.symm) hl
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
      · exact absurd (hu.trans hv.symm) hl
    rcases hpair_or with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv]
    · rw [hu, hv]; exact ne_comm
  -- Every light vertex `i` has `B.fiber π (π (spec.v i)) = {spec.v i}`, so both incident edges are crossing!
  have hlight_fib : ∀ i : Fin spec.row.k, isLight i = true →
      B.fiber π (π (spec.v i)) = {spec.v i} := by
    intro i hi
    have hd3 : J.deg Finset.univ (π (spec.v i)) = 3 := of_decide_eq_true hi
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hlight_sing _ hd3)
    have hvm : spec.v i ∈ ({w} : Finset V) := by rw [← hw]; exact mem_filter.mpr ⟨mem_univ _, rfl⟩
    rw [← mem_singleton.mp hvm] at hw; exact hw
  have hlight_vis_right : ∀ i : Fin spec.row.k, isLight i = true → isVisEdge i = true := by
    intro i hi
    have hfib := hlight_fib i hi
    refine decide_eq_true fun heq => ?_
    have hm : spec.v (i + 1) ∈ ({spec.v i} : Finset V) := hfib ▸ mem_filter.mpr ⟨mem_univ _, heq.symm⟩
    have h1 := congrArg Fin.val (spec.hv_inj (mem_singleton.mp hm))
    have hadd : (i + 1).val = (i.val + 1) % spec.row.k := by simp [Fin.val_add]
    rw [hadd] at h1
    by_cases hlast : i.val + 1 = spec.row.k
    · rw [hlast, Nat.mod_self] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hlight_vis_left : ∀ i : Fin spec.row.k, isLight i = true → isVisEdge (i - 1) = true := by
    intro i hi
    have hfib := hlight_fib i hi
    refine decide_eq_true fun heq => ?_
    rw [sub_add_cancel] at heq
    have hm : spec.v (i - 1) ∈ ({spec.v i} : Finset V) := hfib ▸ mem_filter.mpr ⟨mem_univ _, heq⟩
    have h1 : i - 1 = i := spec.hv_inj (mem_singleton.mp hm)
    have h0 : (1 : Fin spec.row.k) = 0 := by
      have : i - 1 + 1 = i + 1 := congrArg (· + 1) h1
      rw [sub_add_cancel] at this
      exact (add_left_cancel (this.symm.trans (add_zero i).symm))
    have hval := congrArg Fin.val h0
    have h1val : (1 : Fin spec.row.k).val = 1 := by cases spec.row <;> decide
    have h0val : (0 : Fin spec.row.k).val = 0 := rfl
    omega
  -- Bijection between `{i | isLight i = true}` and `trailLights B π T`:
  have hcard_light : (Finset.univ.filter fun i : Fin spec.row.k => isLight i = true).card = t := by
    dsimp only [t, trailLights]
    refine Finset.card_bij (fun i _ => π (spec.v i)) ?_ ?_ ?_
    · intro i hi
      have hL : isLight i = true := (mem_filter.mp hi).2
      have hd3 : J.deg Finset.univ (π (spec.v i)) = 3 := of_decide_eq_true hL
      have hfib := hlight_fib i hL
      refine mem_filter.mpr ⟨mem_univ _, hd3, ?_⟩
      change (B.quotient π).deg (B.proj π D) (π (spec.v i)) = 2
      rw [B.deg_quotient_proj, hfib, GroupExpansion.edgesCut_singleton]
      have hDdeg : B.deg D (spec.v i) = 2 := by
        have hm : spec.v i ∈ B.compVerts BF.edges c := by rw [← spec.hv_img]; exact mem_image_of_mem _ (mem_univ _)
        rw [deg_compEdges_eq, ite_eq_left (mem_filter.mp hm).2, BF.isTwoFactor]
      have heq : (D ∩ B.starAt (spec.v i)).card = B.deg D (spec.v i) := by
        unfold Coset.Multigraph.deg Coset.Multigraph.starAt
        congr 1; ext x; simp only [mem_inter, mem_filter, mem_univ, true_and]
      rw [heq, hDdeg]
    · intro i hi j hj hπeq
      have hfib := hlight_fib i (mem_filter.mp hi).2
      have hm : spec.v j ∈ ({spec.v i} : Finset V) := hfib ▸ mem_filter.mpr ⟨mem_univ _, hπeq.symm⟩
      exact (spec.hv_inj (mem_singleton.mp hm)).symm
    · intro q hq
      obtain ⟨hd3, hT2⟩ := (mem_filter.mp hq).2
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hlight_sing q hd3)
      have hwm : w ∈ B.fiber π q := by rw [hw]; exact mem_singleton_self w
      have hπw : π w = q := (mem_filter.mp hwm).2
      -- Since `J.deg T q = 2 > 0`, some edge of `D` is incident to `w`, so `w ∈ V_D = image spec.v`!
      have hwVD : w ∈ B.compVerts BF.edges c := by
        have hpos : 0 < (D ∩ B.edgesCut (B.fiber π q)).card := by
          rw [← B.deg_quotient_proj]; dsimp only [J, T] at hT2; omega
        obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
        obtain ⟨heD, heCut⟩ := mem_inter.mp he
        rcases (mem_filter.mp heCut).2 with ⟨hu, _⟩ | ⟨_, hv⟩
        · rw [hw, mem_singleton] at hu
          exact mem_filter.mpr ⟨mem_univ _, hu ▸ ((mem_compEdges_iff B BF.edges c e).mp heD).2⟩
        · rw [hw, mem_singleton] at hv
          exact mem_filter.mpr ⟨mem_univ _, hv ▸ compEdges_v_eq B BF.edges c heD⟩
      rw [← spec.hv_img] at hwVD
      rcases mem_image.mp hwVD with ⟨i, _, rfl⟩
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, decide_eq_true (hπw.symm ▸ hd3)⟩, hπw⟩
  have hspec_he : Finset.univ.image spec.e = D := spec.he_img
  -- Bijection between `{i | isVisEdge i = true}` and `T = B.proj π D`:
  have hcard_vis : (Finset.univ.filter fun i : Fin spec.row.k => isVisEdge i = true).card = T.card := by
    refine Finset.card_bij (fun i hi => ⟨spec.e i, (hcross_iff i).mpr (of_decide_eq_true (mem_filter.mp hi).2)⟩) ?_ ?_ ?_
    · intro i _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← hspec_he]; exact mem_image_of_mem _ (mem_univ _)
    · intro i _ j _ heq
      exact spec.he_inj (congrArg Subtype.val heq)
    · intro e he
      have heD : e.1 ∈ D := (mem_filter.mp he).2
      rw [← hspec_he] at heD
      rcases mem_image.mp heD with ⟨i, _, hi⟩
      refine ⟨i, mem_filter.mpr ⟨mem_univ _, decide_eq_true ((hcross_iff i).mp (hi ▸ e.2))⟩, Subtype.ext hi⟩
  have ht_le_T : t ≤ T.card := by
    rw [← hcard_light, ← hcard_vis]
    exact Finset.card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hlight_vis_right i (mem_filter.mp hi).2⟩
  have hT_le_k : T.card ≤ spec.row.k := by
    rw [← hcard_vis]
    calc (Finset.univ.filter fun i : Fin spec.row.k => isVisEdge i = true).card
        ≤ (Finset.univ : Finset (Fin spec.row.k)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = spec.row.k := by rw [Finset.card_univ, Fintype.card_fin]
  -- Pointwise isolation lemma: for `U ∈ B.coset ∅` and light `i`, if `spec.e i ∉ U ∩ D` and `spec.e (i - 1) ∉ U ∩ D`,
  -- then `π (spec.v i) ∈ (trailLights B π T).filter (fun q => J.deg (B.proj π U) q = 0)`!
  have hiso_of_not_touched : ∀ (U : Finset E), U ∈ B.coset ∅ → ∀ i : Fin spec.row.k,
      isLight i = true → spec.e i ∉ U ∩ D → spec.e (i - 1) ∉ U ∩ D →
      J.deg (B.proj π U) (π (spec.v i)) = 0 := by
    intro U hU i hi hnot1 hnot2
    have hfib := hlight_fib i hi
    have h1 : spec.e i ∉ U := fun h => hnot1 (mem_inter.mpr ⟨h, by rw [← hspec_he]; exact mem_image_of_mem _ (mem_univ _)⟩)
    have h2 : spec.e (i - 1) ∉ U := fun h => hnot2 (mem_inter.mpr ⟨h, by rw [← hspec_he]; exact mem_image_of_mem _ (mem_univ _)⟩)
    have he1_inc : B.u (spec.e i) = spec.v i ∨ B.v (spec.e i) = spec.v i := by
      have hm : spec.v i ∈ ({B.u (spec.e i), B.v (spec.e i)} : Finset V) := by rw [spec.hedge i]; simp
      simp only [mem_insert, mem_singleton] at hm; exact hm.imp Eq.symm Eq.symm
    have he2_inc : B.u (spec.e (i - 1)) = spec.v i ∨ B.v (spec.e (i - 1)) = spec.v i := by
      have hm : spec.v i ∈ ({B.u (spec.e (i - 1)), B.v (spec.e (i - 1))} : Finset V) := by
        rw [spec.hedge (i - 1), sub_add_cancel]; simp
      simp only [mem_insert, mem_singleton] at hm; exact hm.imp Eq.symm Eq.symm
    have he12_ne : spec.e i ≠ spec.e (i - 1) := fun h => by
      have h1' : i = i - 1 := spec.he_inj h
      have h0 : (1 : Fin spec.row.k) = 0 := by
        have := congrArg (· + 1) h1'.symm
        rw [sub_add_cancel] at this
        exact add_left_cancel (this.symm.trans (add_zero i).symm)
      have hval := congrArg Fin.val h0
      have h1val : (1 : Fin spec.row.k).val = 1 := by cases spec.row <;> decide
      have h0val : (0 : Fin spec.row.k).val = 0 := rfl
      omega
    have hsub : U.filter (fun e => B.u e = spec.v i ∨ B.v e = spec.v i) ⊆
        B.starAt (spec.v i) \ {spec.e i, spec.e (i - 1)} := by
      intro e he
      obtain ⟨heU, hinc⟩ := mem_filter.mp he
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hinc⟩, fun hm => ?_⟩
      rcases mem_insert.mp hm with rfl | hm
      · exact h1 heU
      · exact h2 (mem_singleton.mp hm ▸ heU)
    have hpair_sub : ({spec.e i, spec.e (i - 1)} : Finset E) ⊆ B.starAt (spec.v i) := by
      intro e he; rcases mem_insert.mp he with rfl | he
      · exact mem_filter.mpr ⟨mem_univ _, he1_inc⟩
      · exact mem_singleton.mp he ▸ mem_filter.mpr ⟨mem_univ _, he2_inc⟩
    have hdegU_le1 : B.deg U (spec.v i) ≤ 1 := by
      calc B.deg U (spec.v i) ≤ (B.starAt (spec.v i) \ {spec.e i, spec.e (i - 1)}).card := Finset.card_le_card hsub
        _ = (B.starAt (spec.v i)).card - ({spec.e i, spec.e (i - 1)} : Finset E).card :=
            Finset.card_sdiff_of_subset hpair_sub
        _ = 3 - 2 := by rw [B.card_starAt, hmin.2.1, Finset.card_pair he12_ne]
        _ = 1 := rfl
    have hev : Even (B.deg U (spec.v i)) := B.even_deg_of_mem_coset_empty hU (spec.v i)
    have hdegU0 : B.deg U (spec.v i) = 0 := by rcases hev with ⟨m, hm⟩; omega
    change (B.quotient π).deg (B.proj π U) (π (spec.v i)) = 0
    rw [B.deg_quotient_proj, hfib, GroupExpansion.edgesCut_singleton]
    have heq : (U ∩ B.starAt (spec.v i)).card = B.deg U (spec.v i) := by
      unfold Coset.Multigraph.deg Coset.Multigraph.starAt
      congr 1; ext x; simp only [mem_inter, mem_filter, mem_univ, true_and]
    rw [heq, hdegU0]
  -- Helper: inject `π ∘ spec.v` on light indices into `iso U`!
  have hlight_inj : Set.InjOn (fun i : Fin spec.row.k => π (spec.v i))
      (Finset.univ.filter fun i : Fin spec.row.k => isLight i = true) := by
    intro i hi j hj hπeq
    have hfib := hlight_fib i (mem_filter.mp hi).2
    have hm : spec.v j ∈ ({spec.v i} : Finset V) := hfib ▸ mem_filter.mpr ⟨mem_univ _, hπeq.symm⟩
    exact (spec.hv_inj (mem_singleton.mp hm)).symm
  have hlight_mem_LT : ∀ i : Fin spec.row.k, isLight i = true → π (spec.v i) ∈ trailLights B π T := by
    intro i hi
    have hfib := hlight_fib i hi
    refine mem_filter.mpr ⟨mem_univ _, of_decide_eq_true hi, ?_⟩
    change (B.quotient π).deg (B.proj π D) (π (spec.v i)) = 2
    rw [B.deg_quotient_proj, hfib, GroupExpansion.edgesCut_singleton]
    have hDdeg : B.deg D (spec.v i) = 2 := by
      have hm : spec.v i ∈ B.compVerts BF.edges c := by rw [← spec.hv_img]; exact mem_image_of_mem _ (mem_univ _)
      rw [deg_compEdges_eq, ite_eq_left (mem_filter.mp hm).2, BF.isTwoFactor]
    have heq : (D ∩ B.starAt (spec.v i)).card = B.deg D (spec.v i) := by
      unfold Coset.Multigraph.deg Coset.Multigraph.starAt
      congr 1; ext x; simp only [mem_inter, mem_filter, mem_univ, true_and]
    rw [heq, hDdeg]
  -- Express `localTrailExpGain` via pattern decomposition of `spec.prob U`!
  have hblock_eq : ∀ U : Finset E, blockTrigger B hmin hV4 o BF D U = spec.prob U :=
    blockTrigger_eq_spec B hmin hV4 o BF c hnonHam hle10
  have he_ne_next : ∀ i : Fin spec.row.k, spec.e i ≠ spec.e (i + 1) := fun i h => by
    have h1 := congrArg Fin.val (spec.he_inj h)
    have hadd : (i + 1).val = (i.val + 1) % spec.row.k := by simp [Fin.val_add]
    rw [hadd] at h1
    by_cases hlast : i.val + 1 = spec.row.k
    · rw [hlast, Nat.mod_self] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hpair_inj : ∀ i j : Fin spec.row.k,
      ({spec.e i, spec.e (i + 1)} : Finset E) = {spec.e j, spec.e (j + 1)} → i = j := by
    intro i j heq
    have hmem : spec.e i ∈ ({spec.e j, spec.e (j + 1)} : Finset E) := by rw [← heq]; simp
    have hmem2 : spec.e (i + 1) ∈ ({spec.e j, spec.e (j + 1)} : Finset E) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hmem hmem2
    rcases hmem with h1 | h1
    · exact spec.he_inj h1
    · rcases hmem2 with h2 | h2
      · have hi : i = j + 1 := spec.he_inj h1
        have hj : i + 1 = j := spec.he_inj h2
        have h2eq : j + (1 + 1) = j + 0 := by rw [← add_assoc, add_zero]; exact hi ▸ hj
        have h2z : (1 + 1 : Fin spec.row.k) = 0 := add_left_cancel h2eq
        have hval := congrArg Fin.val h2z
        have h2val : (1 + 1 : Fin spec.row.k).val = 2 := by cases spec.row <;> decide
        have h0val : (0 : Fin spec.row.k).val = 0 := rfl
        omega
      · exact absurd (spec.he_inj h1) (fun h => he_ne_next i (congrArg spec.e (h.trans (spec.he_inj h2).symm)))
  -- Pattern expectation lower-bound helper: given lower bounds `b0`, `b1 i`, `b2 i` on `trailLowerBound`
  -- on each pattern (`∅`, `{e i}`, `{e i, e (i+1)}`), conclude
  -- `row.P0 * b0 + (if delta=0 then 0 else P1/delta * ∑ b1) + P2/4 * ∑ b2 ≤ localTrailExpGain`!
  have hexp_ge : ∀ (b0 : ℚ) (b1 b2 : Fin spec.row.k → ℚ),
      (∀ U ∈ B.coset ∅, U ∩ D = ∅ → b0 ≤ trailLowerBound J (B.proj π U) T (trailLights B π T)) →
      (∀ i ∈ spec.singletons, ∀ U ∈ B.coset ∅, U ∩ D = {spec.e i} →
        b1 i ≤ trailLowerBound J (B.proj π U) T (trailLights B π T)) →
      (∀ i ∈ spec.pairs, ∀ U ∈ B.coset ∅, U ∩ D = {spec.e i, spec.e (i + 1)} →
        b2 i ≤ trailLowerBound J (B.proj π U) T (trailLights B π T)) →
      spec.row.P0 * b0 +
        (if spec.row.delta = 0 then 0 else spec.row.P1 / (spec.row.delta : ℚ) * ∑ i ∈ spec.singletons, b1 i) +
        spec.row.P2 / 4 * ∑ i ∈ spec.pairs, b2 i ≤
        localTrailExpGain B hmin hV4 o BF π c := by
    intro b0 b1 b2 hb0 hb1 hb2
    have hfeas := triggerRow_feasible spec.row
    have havail_ne : spec.row.availMass ≠ 0 := by cases spec.row <;> norm_num [TriggerRow.availMass]
    have hpt_le : ∀ U ∈ B.coset ∅,
        (if U ∩ D = ∅ then spec.row.accept0 * b0 else 0) +
        (∑ i ∈ spec.singletons, if U ∩ D = {spec.e i} then spec.row.accept1 * b1 i else 0) +
        (∑ i ∈ spec.pairs, if U ∩ D = {spec.e i, spec.e (i + 1)} then spec.row.accept2 * b2 i else 0) ≤
        spec.prob U * trailLowerBound J (B.proj π U) T (trailLights B π T) := by
      intro U hU
      by_cases h0 : U ∩ D = ∅
      · have h1 : ∀ i ∈ spec.singletons, U ∩ D ≠ {spec.e i} := fun i _ h => by
          rw [h0] at h; exact (Finset.singleton_nonempty _).ne_empty h.symm
        have h2 : ∀ i ∈ spec.pairs, U ∩ D ≠ {spec.e i, spec.e (i + 1)} := fun i _ h => by
          rw [h0] at h; exact (Finset.insert_nonempty _ _).ne_empty h.symm
        rw [spec.prob_empty U hU h0, ite_eq_left h0,
          Finset.sum_eq_zero (fun i hi => ite_eq_right (h1 i hi)),
          Finset.sum_eq_zero (fun i hi => ite_eq_right (h2 i hi)), add_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (hb0 U hU h0) hfeas.2.2.1
      · by_cases h1 : ∃ i ∈ spec.singletons, U ∩ D = {spec.e i}
        · obtain ⟨i₀, hi₀, heq⟩ := h1
          have h2 : ∀ j ∈ spec.pairs, U ∩ D ≠ {spec.e j, spec.e (j + 1)} := fun j _ h => by
            have hc := congrArg Finset.card (heq.symm.trans h)
            rw [Finset.card_singleton, Finset.card_pair (he_ne_next j)] at hc; omega
          have hsum1 : ∑ i ∈ spec.singletons,
              (if U ∩ D = {spec.e i} then spec.row.accept1 * b1 i else 0) = spec.row.accept1 * b1 i₀ := by
            rw [← Finset.add_sum_erase _ _ hi₀, ite_eq_left heq]
            have hrest : ∑ i ∈ spec.singletons.erase i₀,
                (if U ∩ D = {spec.e i} then spec.row.accept1 * b1 i else 0) = 0 :=
              Finset.sum_eq_zero fun i hi => ite_eq_right fun h =>
                (mem_erase.mp hi).1 (spec.he_inj (Finset.singleton_injective (heq.symm.trans h)).symm)
            rw [hrest, add_zero]
          rw [spec.prob_sing U hU i₀ hi₀ heq, ite_eq_right h0, zero_add, hsum1,
            Finset.sum_eq_zero (fun j hj => ite_eq_right (h2 j hj)), add_zero]
          exact mul_le_mul_of_nonneg_left (hb1 i₀ hi₀ U hU heq) hfeas.1
        · push Not at h1
          by_cases h2 : ∃ i ∈ spec.pairs, U ∩ D = {spec.e i, spec.e (i + 1)}
          · obtain ⟨i₀, hi₀, heq⟩ := h2
            have hsum2 : ∑ i ∈ spec.pairs,
                (if U ∩ D = {spec.e i, spec.e (i + 1)} then spec.row.accept2 * b2 i else 0) =
                spec.row.accept2 * b2 i₀ := by
              rw [← Finset.add_sum_erase _ _ hi₀, ite_eq_left heq]
              have hrest : ∑ i ∈ spec.pairs.erase i₀,
                  (if U ∩ D = {spec.e i, spec.e (i + 1)} then spec.row.accept2 * b2 i else 0) = 0 :=
                Finset.sum_eq_zero fun i hi => ite_eq_right fun h =>
                  (mem_erase.mp hi).1 (hpair_inj i₀ i (heq.symm.trans h)).symm
              rw [hrest, add_zero]
            rw [spec.prob_pair U hU i₀ hi₀ heq, ite_eq_right h0,
              Finset.sum_eq_zero (fun i hi => ite_eq_right (h1 i hi)), hsum2, zero_add, zero_add]
            exact mul_le_mul_of_nonneg_left (hb2 i₀ hi₀ U hU heq) hfeas.2.2.2.2.1
          · push Not at h2
            rw [spec.prob_zero_other U hU h0 h1 h2, ite_eq_right h0,
              Finset.sum_eq_zero (fun i hi => ite_eq_right (h1 i hi)),
              Finset.sum_eq_zero (fun i hi => ite_eq_right (h2 i hi))]
            norm_num
    have hsum_le := div_le_div_of_nonneg_right (Finset.sum_le_sum hpt_le) hcard_pos.le
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_div, add_div] at hsum_le
    have hterm0 : (∑ U ∈ B.coset ∅, if U ∩ D = ∅ then spec.row.accept0 * b0 else 0) /
        ((B.coset ∅).card : ℚ) = spec.row.P0 * b0 := by
      by_cases hP0 : spec.row.P0 = 0
      · simp [TriggerRow.accept0, hP0]
      · have hm0 : (((B.coset ∅).filter fun U => U ∩ D = ∅).card : ℚ) / ((B.coset ∅).card : ℚ) =
            spec.row.availMass := spec.mass_empty hP0
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_div_right_comm, hm0]
        unfold TriggerRow.accept0; field_simp [havail_ne]
    have hterm1 : (∑ U ∈ B.coset ∅, ∑ i ∈ spec.singletons,
        if U ∩ D = {spec.e i} then spec.row.accept1 * b1 i else 0) / ((B.coset ∅).card : ℚ) =
        if spec.row.delta = 0 then 0 else spec.row.P1 / (spec.row.delta : ℚ) * ∑ i ∈ spec.singletons, b1 i := by
      rw [Finset.sum_comm, Finset.sum_div]
      by_cases hd0 : spec.row.delta = 0
      · rw [ite_eq_left hd0]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [TriggerRow.accept1, hd0]
      · rw [ite_eq_right hd0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hmi : (((B.coset ∅).filter fun U => U ∩ D = {spec.e i}).card : ℚ) / ((B.coset ∅).card : ℚ) =
            spec.row.availMass := spec.mass_sing i hi
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_div_right_comm, hmi]
        unfold TriggerRow.accept1
        rw [ite_eq_right hd0]
        field_simp [havail_ne]
    have hterm2 : (∑ U ∈ B.coset ∅, ∑ i ∈ spec.pairs,
        if U ∩ D = {spec.e i, spec.e (i + 1)} then spec.row.accept2 * b2 i else 0) /
        ((B.coset ∅).card : ℚ) = spec.row.P2 / 4 * ∑ i ∈ spec.pairs, b2 i := by
      by_cases hP2 : spec.row.P2 = 0
      · simp [TriggerRow.accept2, hP2]
      · rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hmi : (((B.coset ∅).filter fun U => U ∩ D = {spec.e i, spec.e (i + 1)}).card : ℚ) / ((B.coset ∅).card : ℚ) =
            spec.row.availMass := spec.mass_pair hP2 i hi
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_div_right_comm, hmi]
        unfold TriggerRow.accept2; field_simp [havail_ne]
    unfold localTrailExpGain
    have hrew : ∑ U ∈ B.coset ∅, blockTrigger B hmin hV4 o BF (compEdges B BF.edges c) U *
          trailLowerBound (B.quotient π) (B.proj π U) (B.proj π (compEdges B BF.edges c))
            (trailLights B π (B.proj π (compEdges B BF.edges c))) =
        ∑ U ∈ B.coset ∅, spec.prob U *
          trailLowerBound J (B.proj π U) T (trailLights B π T) :=
      Finset.sum_congr rfl fun U _ => by rw [hblock_eq U]
    dsimp only
    rw [hrew]
    rw [hterm0, hterm1, hterm2] at hsum_le
    exact hsum_le
  refine ⟨ht_le_T, hT_le_k, ?_, ?_⟩
  · -- **Case `s = 0`**: prove `t = spec.row.k` and `pureGroupExpectedGain spec.row ≤ localTrailExpGain`!
    intro hs0
    have hT_eq_t : T.card = t := by omega
    have hA_eq_Bv : (Finset.univ.filter fun i : Fin spec.row.k => isLight i = true) =
        (Finset.univ.filter fun i : Fin spec.row.k => isVisEdge i = true) := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi; exact mem_filter.mpr ⟨mem_univ _, hlight_vis_right i (mem_filter.mp hi).2⟩
      · rw [hcard_light, hcard_vis, hT_eq_t]
    -- Every `i` must have `isLight i = true` (since `T.Nonempty`, some `i₀` has `isLight i₀ = true`,
    -- and `isLight i = true → isVisEdge (i - 1) = true → isLight (i - 1) = true`)!
    have ht_pos : 0 < t := by rw [← hT_eq_t]; exact Finset.card_pos.mpr hTne
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun i => isLight i = true).card by rw [hcard_light]; omega)
    have hstep_back : ∀ n : ℕ, isLight (i₀ - Fin.ofNat spec.row.k n) = true := by
      intro n
      induction n with
      | zero => simpa using (mem_filter.mp hi₀).2
      | succ n ih =>
        have hv : isVisEdge (i₀ - Fin.ofNat spec.row.k n - 1) = true := hlight_vis_left _ ih
        have hm : i₀ - Fin.ofNat spec.row.k n - 1 ∈ Finset.univ.filter fun i => isLight i = true := by
          rw [hA_eq_Bv]; exact mem_filter.mpr ⟨mem_univ _, hv⟩
        have hof : Fin.ofNat spec.row.k (n + 1) = Fin.ofNat spec.row.k n + 1 := by
          ext; simp [Fin.val_add, Nat.add_mod]
        have heq : i₀ - Fin.ofNat spec.row.k (n + 1) = i₀ - Fin.ofNat spec.row.k n - 1 := by
          rw [hof]; abel
        rw [heq]; exact (mem_filter.mp hm).2
    have hall_light : ∀ i : Fin spec.row.k, isLight i = true := fun i => by
      have h := hstep_back (i₀ - i).val
      have hcast : Fin.ofNat spec.row.k (i₀ - i).val = i₀ - i := by
        ext; simp
      rwa [hcast, sub_sub_cancel] at h
    have ht_eq_k : t = spec.row.k := by
      rw [← hcard_light]
      have hu : (Finset.univ.filter fun i : Fin spec.row.k => isLight i = true) = Finset.univ :=
        Finset.eq_univ_of_forall fun i => mem_filter.mpr ⟨mem_univ _, hall_light i⟩
      rw [hu, Finset.card_univ, Fintype.card_fin]
    have hT_eq_k : T.card = spec.row.k := by omega
    refine ⟨ht_eq_k, ?_⟩
    -- Apply `hexp_ge` with `b0 = k - 2`, `b1 = k - 2`, `b2 = k - 4`!
    have hlow := hexp_ge ((spec.row.k : ℚ) - 2) (fun _ => (spec.row.k : ℚ) - 2) (fun _ => (spec.row.k : ℚ) - 4)
      (fun U hU hU0 => by
        -- Empty pattern: ALL `k` lights are isolated (`iso.card = k = T.card`), so `2k - k + 0 - 2 = k - 2`!
        unfold trailLowerBound; dsimp only
        have hiso_eq : ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card = spec.row.k := by
          have hle : ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card ≤ t :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have hge : spec.row.k ≤ ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card := by
            have h1 : (Finset.univ : Finset (Fin spec.row.k)).card = spec.row.k := by rw [Finset.card_univ, Fintype.card_fin]
            rw [← h1]
            refine Finset.card_le_card_of_injOn (fun i => π (spec.v i)) ?_ (fun i _ j _ h =>
              hlight_inj (mem_filter.mpr ⟨mem_univ _, hall_light i⟩) (mem_filter.mpr ⟨mem_univ _, hall_light j⟩) h)
            intro i _
            exact mem_filter.mpr ⟨hlight_mem_LT i (hall_light i),
              hiso_of_not_touched U hU i (hall_light i) (by rw [hU0]; simp) (by rw [hU0]; simp)⟩
          omega
        rw [hiso_eq, hT_eq_k]
        split_ifs <;> linarith)
      (fun j _ U hU hUj => by
        -- Singleton `{e j}`: `e j` is visible (so `(proj π U ∩ T).Nonempty`), and the `k - 2` vertices
        -- other than `j, j + 1` are isolated (`iso.card ≥ k - 2`), giving `≥ k - 2`!
        unfold trailLowerBound; dsimp only
        have hinter_ne : (B.proj π U ∩ T).Nonempty := by
          have hvis : isVisEdge j = true := hlight_vis_right j (hall_light j)
          let ej : B.Crossing π := ⟨spec.e j, (hcross_iff j).mpr (of_decide_eq_true hvis)⟩
          refine ⟨ej, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
          · have hm : spec.e j ∈ U ∩ D := hUj.symm ▸ mem_singleton_self _
            exact (mem_inter.mp hm).1
          · rw [← hspec_he]; exact mem_image_of_mem _ (mem_univ _)
        have hiso_ge : spec.row.k - 2 ≤ ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card := by
          have hcard_rem : ((Finset.univ : Finset (Fin spec.row.k)) \ {j, j + 1}).card = spec.row.k - 2 := by
            have hne : j ≠ j + 1 := fun h => by
              have h0 : (1 : Fin spec.row.k) = 0 := add_left_cancel (h.symm.trans (add_zero j).symm)
              have hval := congrArg Fin.val h0
              have h1val : (1 : Fin spec.row.k).val = 1 := by cases spec.row <;> decide
              have h0val : (0 : Fin spec.row.k).val = 0 := rfl
              omega
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
              Finset.card_pair hne]
          rw [← hcard_rem]
          refine Finset.card_le_card_of_injOn (fun i => π (spec.v i)) ?_ (fun i _ i' _ h =>
            hlight_inj (mem_filter.mpr ⟨mem_univ _, hall_light i⟩) (mem_filter.mpr ⟨mem_univ _, hall_light i'⟩) h)
          intro i hi
          have hnot : i ≠ j ∧ i ≠ j + 1 := by
            have := (mem_sdiff.mp hi).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
          refine mem_filter.mpr ⟨hlight_mem_LT i (hall_light i),
            hiso_of_not_touched U hU i (hall_light i) ?_ ?_⟩
          · rw [hUj, mem_singleton]; exact fun h => hnot.1 (spec.he_inj h)
          · rw [hUj, mem_singleton]; intro h
            have hsub : i - 1 = j := spec.he_inj h
            exact hnot.2 (by rw [← hsub, sub_add_cancel])
        have hiso_le : ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card ≤ spec.row.k := by
          have := Finset.card_le_card (Finset.filter_subset (fun q => J.deg (B.proj π U) q = 0) (trailLights B π T))
          omega
        -- Note `iso.card < k` because `spec.v j` is NOT isolated (`spec.e j ∈ U` crosses at `π (spec.v j)`)!
        have hiso_lt : ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card < spec.row.k := by
          have hnotiso : π (spec.v j) ∉ (trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0 := by
            intro hm
            have h0 := (mem_filter.mp hm).2
            have hvis : isVisEdge j = true := hlight_vis_right j (hall_light j)
            let ej : B.Crossing π := ⟨spec.e j, (hcross_iff j).mpr (of_decide_eq_true hvis)⟩
            have hejU : ej ∈ B.proj π U := mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (hUj.symm ▸ mem_singleton_self _)).1⟩
            have hinc : J.u ej = π (spec.v j) ∨ J.v ej = π (spec.v j) := by
              have hvm : spec.v j ∈ ({B.u (spec.e j), B.v (spec.e j)} : Finset V) := by rw [spec.hedge j]; simp
              rcases mem_insert.mp hvm with h1 | h2
              · exact Or.inl (congrArg π h1.symm)
              · exact Or.inr (congrArg π (mem_singleton.mp h2).symm)
            have hpos : 0 < J.deg (B.proj π U) (π (spec.v j)) := Finset.card_pos.mpr ⟨ej, mem_filter.mpr ⟨hejU, hinc⟩⟩
            omega
          have hss : ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0) ⊂ trailLights B π T :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq =>
              hnotiso (heq.symm ▸ hlight_mem_LT j (hall_light j))⟩
          have := Finset.card_lt_card hss; omega
        rw [hT_eq_k, ite_eq_left hinter_ne, ite_eq_right (Nat.ne_of_lt hiso_lt)]
        have hgeQ : (spec.row.k : ℚ) - 2 ≤ (((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card : ℚ) := by
          have : ((spec.row.k - 2 : ℕ) : ℚ) ≤ (((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card : ℚ) := by
            exact_mod_cast hiso_ge
          rw [Nat.cast_sub (by omega)] at this; norm_num at this; linarith
        linarith)
      (fun j _ U hU hUj => by
        -- Consecutive pair `{e j, e (j+1)}`: `(proj π U ∩ T).Nonempty`, `iso.card ≥ k - 3`, `iso.card < k`!
        unfold trailLowerBound; dsimp only
        have hinter_ne : (B.proj π U ∩ T).Nonempty := by
          have hvis : isVisEdge j = true := hlight_vis_right j (hall_light j)
          let ej : B.Crossing π := ⟨spec.e j, (hcross_iff j).mpr (of_decide_eq_true hvis)⟩
          refine ⟨ej, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
          · exact (mem_inter.mp (hUj.symm ▸ mem_insert_self _ _)).1
          · rw [← hspec_he]; exact mem_image_of_mem _ (mem_univ _)
        have hiso_ge : spec.row.k - 3 ≤ ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card := by
          have hcard_rem : spec.row.k - 3 ≤ ((Finset.univ : Finset (Fin spec.row.k)) \ {j, j + 1, j + 2}).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
            have hle3 : ({j, j + 1, j + 2} : Finset (Fin spec.row.k)).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
            omega
          refine hcard_rem.trans (Finset.card_le_card_of_injOn (fun i => π (spec.v i)) ?_ (fun i _ i' _ h =>
            hlight_inj (mem_filter.mpr ⟨mem_univ _, hall_light i⟩) (mem_filter.mpr ⟨mem_univ _, hall_light i'⟩) h))
          intro i hi
          have hnot : i ≠ j ∧ i ≠ j + 1 ∧ i ≠ j + 2 := by
            have := (mem_sdiff.mp hi).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
          refine mem_filter.mpr ⟨hlight_mem_LT i (hall_light i),
            hiso_of_not_touched U hU i (hall_light i) ?_ ?_⟩
          · rw [hUj]; simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => hnot.1 (spec.he_inj h), fun h => hnot.2.1 (spec.he_inj h)⟩
          · rw [hUj]; simp only [mem_insert, mem_singleton, not_or]
            refine ⟨fun h => hnot.2.1 (by rw [← spec.he_inj h, sub_add_cancel]), fun h => hnot.2.2 ?_⟩
            have hsub : i - 1 = j + 1 := spec.he_inj h
            have h2eq : (2 : Fin spec.row.k) = 1 + 1 := by cases spec.row <;> decide
            rw [h2eq, ← add_assoc, ← hsub, sub_add_cancel]
        have hiso_lt : ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card < spec.row.k := by
          have hnotiso : π (spec.v j) ∉ (trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0 := by
            intro hm
            have h0 := (mem_filter.mp hm).2
            have hvis : isVisEdge j = true := hlight_vis_right j (hall_light j)
            let ej : B.Crossing π := ⟨spec.e j, (hcross_iff j).mpr (of_decide_eq_true hvis)⟩
            have hejU : ej ∈ B.proj π U := mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (hUj.symm ▸ mem_insert_self _ _)).1⟩
            have hinc : J.u ej = π (spec.v j) ∨ J.v ej = π (spec.v j) := by
              have hvm : spec.v j ∈ ({B.u (spec.e j), B.v (spec.e j)} : Finset V) := by rw [spec.hedge j]; simp
              rcases mem_insert.mp hvm with h1 | h2
              · exact Or.inl (congrArg π h1.symm)
              · exact Or.inr (congrArg π (mem_singleton.mp h2).symm)
            have hpos : 0 < J.deg (B.proj π U) (π (spec.v j)) := Finset.card_pos.mpr ⟨ej, mem_filter.mpr ⟨hejU, hinc⟩⟩
            omega
          have hss : ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0) ⊂ trailLights B π T :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq =>
              hnotiso (heq.symm ▸ hlight_mem_LT j (hall_light j))⟩
          have := Finset.card_lt_card hss; omega
        rw [hT_eq_k, ite_eq_left hinter_ne, ite_eq_right (Nat.ne_of_lt hiso_lt)]
        have hgeQ : (spec.row.k : ℚ) - 3 ≤ (((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card : ℚ) := by
          have : ((spec.row.k - 3 : ℕ) : ℚ) ≤ (((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card : ℚ) := by
            exact_mod_cast hiso_ge
          rw [Nat.cast_sub (by omega)] at this; norm_num at this; linarith
        linarith)
    -- Simplify `hlow` LHS = `pureGroupExpectedGain spec.row`!
    have hlhs : spec.row.P0 * ((spec.row.k : ℚ) - 2) +
        (if spec.row.delta = 0 then 0 else spec.row.P1 / (spec.row.delta : ℚ) *
          ∑ _i ∈ spec.singletons, ((spec.row.k : ℚ) - 2)) +
        spec.row.P2 / 4 * ∑ _i ∈ spec.pairs, ((spec.row.k : ℚ) - 4) =
        pureGroupExpectedGain spec.row := by
      unfold pureGroupExpectedGain
      rw [Finset.sum_const, spec.card_singletons, Finset.sum_const, spec.card_pairs, nsmul_eq_mul, nsmul_eq_mul]
      by_cases hd0 : spec.row.delta = 0
      · have hP10 : spec.row.P1 = 0 := by
          clear * - hd0; generalize hr : spec.row = r at hd0 ⊢
          cases r <;> simp_all [TriggerRow.delta, TriggerRow.P1]
        rw [ite_eq_left hd0, hP10]; ring
      · rw [ite_eq_right hd0]
        have hdQ : (spec.row.delta : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
        field_simp [hdQ]; ring
    linarith
  · -- **Case `1 ≤ s`**: construct `d : LocalHeavyTrailData spec.row` and prove `d.expectedGain ≤ localTrailExpGain`!
    intro hs1
    have hts_eq : t + s = T.card := by omega
    let d : LocalHeavyTrailData spec.row := {
      t := t
      s := s
      hs := hs1
      hle := by omega
      isLight := isLight
      isVisEdge := isVisEdge
      card_light := hcard_light
      card_vis := by rw [hcard_vis, hts_eq]
      light_vis_right := hlight_vis_right
      light_vis_left := hlight_vis_left
      singletons := spec.singletons
      card_singletons := spec.card_singletons
      pairs := spec.pairs
      card_pairs := spec.card_pairs
    }
    refine ⟨d, rfl, rfl, ?_, fun i => decide_eq_true_iff, fun i => decide_eq_true_iff⟩
    -- Notice `iso.card ≤ t < t + s = T.card` ALWAYS, so the `if iso.card = T.card` penalty is ALWAYS `0`!
    have hiso_lt_T : ∀ U : Finset E,
        ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card ≠ T.card := fun U => by
      have hle : ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card ≤ t :=
        Finset.card_le_card (Finset.filter_subset _ _)
      omega
    have hT_cast : (T.card : ℚ) = (t : ℚ) + (s : ℚ) := by exact_mod_cast hts_eq.symm
    -- Apply `hexp_ge` with `b0 = t - s`, `b1 j = d.gain1 j`, `b2 j = d.gain2 j`!
    have hlow := hexp_ge ((t : ℚ) - (s : ℚ)) d.gain1 d.gain2
      (fun U hU hU0 => by
        unfold trailLowerBound; dsimp only
        rw [ite_eq_right (hiso_lt_T U), hT_cast]
        have hiso_ge : t ≤ ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card := by
          rw [← hcard_light]
          refine Finset.card_le_card_of_injOn (fun i => π (spec.v i)) ?_ hlight_inj
          intro i hi
          have hL := (mem_filter.mp hi).2
          exact mem_filter.mpr ⟨hlight_mem_LT i hL,
            hiso_of_not_touched U hU i hL (by rw [hU0]; simp) (by rw [hU0]; simp)⟩
        have hisoQ : (t : ℚ) ≤ (((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card : ℚ) := by
          exact_mod_cast hiso_ge
        split_ifs <;> linarith)
      (fun j _ U hU hUj => by
        unfold trailLowerBound LocalHeavyTrailData.gain1; dsimp only
        rw [ite_eq_right (hiso_lt_T U), hT_cast]
        -- `iso.card ≥ t - d.touched1 j`!
        let A_L : Finset (Fin spec.row.k) := Finset.univ.filter fun i => isLight i = true
        let touched : Finset (Fin spec.row.k) := A_L.filter fun i => i = j ∨ i = j + 1
        have htouched_card : touched.card = d.touched1 j := by
          have hne : j ≠ j + 1 := fun h => by
            have h0 : (1 : Fin spec.row.k) = 0 := add_left_cancel (h.symm.trans (add_zero j).symm)
            have hval := congrArg Fin.val h0
            have h1val : (1 : Fin spec.row.k).val = 1 := by cases spec.row <;> decide
            have h0val : (0 : Fin spec.row.k).val = 0 := rfl
            omega
          have hteq : touched = ({j, j + 1} : Finset (Fin spec.row.k)).filter fun i => isLight i = true := by
            ext i; simp only [touched, A_L, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; tauto
          rw [hteq, Finset.filter_insert, Finset.filter_singleton]
          unfold LocalHeavyTrailData.touched1
          change _ = (if isLight j = true then 1 else 0) + (if isLight (j + 1) = true then 1 else 0)
          by_cases h1 : isLight j = true <;> by_cases h2 : isLight (j + 1) = true <;>
            simp [h1, h2, hne]
        have hiso_ge : t - d.touched1 j ≤ ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card := by
          have hcard_rem : (A_L \ touched).card = t - d.touched1 j := by
            rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcard_light, htouched_card]
          rw [← hcard_rem]
          refine Finset.card_le_card_of_injOn (fun i => π (spec.v i)) ?_
            (hlight_inj.mono (Finset.sdiff_subset))
          intro i hi
          obtain ⟨hiL, hiNT⟩ := mem_sdiff.mp hi
          have hL : isLight i = true := (mem_filter.mp hiL).2
          have hnot : i ≠ j ∧ i ≠ j + 1 := by
            simp only [touched, mem_filter, hiL, true_and, not_or] at hiNT; exact hiNT
          refine mem_filter.mpr ⟨hlight_mem_LT i hL, hiso_of_not_touched U hU i hL ?_ ?_⟩
          · rw [hUj, mem_singleton]; exact fun h => hnot.1 (spec.he_inj h)
          · rw [hUj, mem_singleton]; intro h
            exact hnot.2 (by rw [← spec.he_inj h, sub_add_cancel])
        have ht1_le : d.touched1 j ≤ t := by
          rw [← htouched_card, ← hcard_light]; exact Finset.card_le_card (Finset.filter_subset _ _)
        have hisoQ : (t : ℚ) - (d.touched1 j : ℚ) ≤
            (((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card : ℚ) := by
          have : ((t - d.touched1 j : ℕ) : ℚ) ≤
              (((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card : ℚ) := by
            exact_mod_cast hiso_ge
          rwa [Nat.cast_sub ht1_le] at this
        have hvis_imp : d.isVisEdge j = true → (B.proj π U ∩ T).Nonempty := fun hvis => by
          let ej : B.Crossing π := ⟨spec.e j, (hcross_iff j).mpr (of_decide_eq_true hvis)⟩
          refine ⟨ej, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
          · exact (mem_inter.mp (hUj.symm ▸ mem_singleton_self _)).1
          · rw [← hspec_he]; exact mem_image_of_mem _ (mem_univ _)
        by_cases hv : d.isVisEdge j = true
        · rw [ite_eq_left hv, ite_eq_left (hvis_imp hv)]; dsimp only [d]; linarith
        · rw [ite_eq_right hv]; dsimp only [d]; split_ifs <;> linarith)
      (fun j _ U hU hUj => by
        unfold trailLowerBound LocalHeavyTrailData.gain2; dsimp only
        rw [ite_eq_right (hiso_lt_T U), hT_cast]
        let A_L : Finset (Fin spec.row.k) := Finset.univ.filter fun i => isLight i = true
        let touched : Finset (Fin spec.row.k) := A_L.filter fun i => i = j ∨ i = j + 1 ∨ i = j + 2
        have htouched_le : touched.card ≤ d.touched2 j := by
          have hsub : touched ⊆ ({j} : Finset _).filter (fun i => isLight i = true) ∪
              (({j + 1} : Finset _).filter (fun i => isLight i = true) ∪
               ({j + 2} : Finset _).filter (fun i => isLight i = true)) := by
            intro i hi; obtain ⟨hiL, hor⟩ := mem_filter.mp hi
            have hL := (mem_filter.mp hiL).2
            rcases hor with rfl | rfl | rfl
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_singleton_self _, hL⟩)
            · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_singleton_self _, hL⟩))
            · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_singleton_self _, hL⟩))
          have hc1 : (({j} : Finset _).filter fun i => isLight i = true).card = if isLight j = true then 1 else 0 := by
            rw [Finset.filter_singleton]; split_ifs <;> simp
          have hc2 : (({j + 1} : Finset _).filter fun i => isLight i = true).card = if isLight (j + 1) = true then 1 else 0 := by
            rw [Finset.filter_singleton]; split_ifs <;> simp
          have hc3 : (({j + 2} : Finset _).filter fun i => isLight i = true).card = if isLight (j + 2) = true then 1 else 0 := by
            rw [Finset.filter_singleton]; split_ifs <;> simp
          calc touched.card ≤ _ := Finset.card_le_card hsub
            _ ≤ (({j} : Finset _).filter fun i => isLight i = true).card +
                ((({j + 1} : Finset _).filter fun i => isLight i = true).card +
                 (({j + 2} : Finset _).filter fun i => isLight i = true).card) :=
                (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
            _ = d.touched2 j := by rw [hc1, hc2, hc3]; unfold LocalHeavyTrailData.touched2; dsimp only [d]; omega
        have hiso_ge : t - touched.card ≤ ((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card := by
          have hcard_rem : (A_L \ touched).card = t - touched.card := by
            rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcard_light]
          rw [← hcard_rem]
          refine Finset.card_le_card_of_injOn (fun i => π (spec.v i)) ?_
            (hlight_inj.mono Finset.sdiff_subset)
          intro i hi
          obtain ⟨hiL, hiNT⟩ := mem_sdiff.mp hi
          have hL : isLight i = true := (mem_filter.mp hiL).2
          have hnot : i ≠ j ∧ i ≠ j + 1 ∧ i ≠ j + 2 := by
            simp only [touched, mem_filter, hiL, true_and, not_or] at hiNT; exact hiNT
          refine mem_filter.mpr ⟨hlight_mem_LT i hL, hiso_of_not_touched U hU i hL ?_ ?_⟩
          · rw [hUj]; simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => hnot.1 (spec.he_inj h), fun h => hnot.2.1 (spec.he_inj h)⟩
          · rw [hUj]; simp only [mem_insert, mem_singleton, not_or]
            refine ⟨fun h => hnot.2.1 (by rw [← spec.he_inj h, sub_add_cancel]), fun h => hnot.2.2 ?_⟩
            have h2eq : (2 : Fin spec.row.k) = 1 + 1 := by cases spec.row <;> decide
            rw [h2eq, ← add_assoc, ← spec.he_inj h, sub_add_cancel]
        have ht_le_t : touched.card ≤ t := by
          rw [← hcard_light]; exact Finset.card_le_card (Finset.filter_subset _ _)
        have hisoQ : (t : ℚ) - (d.touched2 j : ℚ) ≤
            (((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card : ℚ) := by
          have h1 : ((t - touched.card : ℕ) : ℚ) ≤
              (((trailLights B π T).filter fun q => J.deg (B.proj π U) q = 0).card : ℚ) := by
            exact_mod_cast hiso_ge
          rw [Nat.cast_sub ht_le_t] at h1
          have h2 : (touched.card : ℚ) ≤ (d.touched2 j : ℚ) := by exact_mod_cast htouched_le
          linarith
        have hvis_imp : (d.isVisEdge j = true ∨ d.isVisEdge (j + 1) = true) → (B.proj π U ∩ T).Nonempty := by
          rintro (hvis | hvis)
          · let ej : B.Crossing π := ⟨spec.e j, (hcross_iff j).mpr (of_decide_eq_true hvis)⟩
            refine ⟨ej, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
            · exact (mem_inter.mp (hUj.symm ▸ mem_insert_self _ _)).1
            · rw [← hspec_he]; exact mem_image_of_mem _ (mem_univ _)
          · let ej1 : B.Crossing π := ⟨spec.e (j + 1), (hcross_iff (j + 1)).mpr (of_decide_eq_true hvis)⟩
            refine ⟨ej1, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
            · exact (mem_inter.mp (hUj.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
            · rw [← hspec_he]; exact mem_image_of_mem _ (mem_univ _)
        by_cases hv : d.isVisEdge j = true ∨ d.isVisEdge (j + 1) = true
        · rw [ite_eq_left hv, ite_eq_left (hvis_imp hv)]; dsimp only [d]; linarith
        · rw [ite_eq_right hv]; dsimp only [d]; split_ifs <;> linarith)
    exact hlow

/-- Universal local heavy-trail loss bound (`-lam * s ≤ localTrailExpGain`) holding for ALL
circuits `c` (including Hamiltonian and `k ≥ 11`, where `localTrailExpGain = 0 ≥ -lam * s`)! -/
theorem localTrailExpGain_ge_neg_lam
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (hV4 : 4 ≤ Fintype.card V)
    (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π)
    (hP_or : 3 ≤ Fintype.card P ∨ (Fintype.card P = 2 ∧ 4 ≤ Fintype.card (B.Crossing π)))
    (c : (B.toSimpleGraph BF.edges).ConnectedComponent)
    (hTne : (B.proj π (compEdges B BF.edges c)).Nonempty)
    (hs1 : 1 ≤ (B.proj π (compEdges B BF.edges c)).card - (trailLights B π (B.proj π (compEdges B BF.edges c))).card) :
    -lam * (((B.proj π (compEdges B BF.edges c)).card -
        (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) ≤
      localTrailExpGain B hmin hV4 o BF π c := by
  by_cases hact : compEdges B BF.edges c ≠ BF.edges ∧ (B.compVerts BF.edges c).card ≤ 10
  · obtain ⟨_, _, _, hheavy⟩ := localTrailExpGain_spec_analysis B hmin hV4 o BF π hcp hP_or c hact.1 hact.2 hTne
    obtain ⟨d, _, hds, hge, _, _⟩ := hheavy hs1
    have hl := local_heavy_trail_loss d
    rw [hds] at hl
    exact hl.trans hge
  · -- Inactive (`blockTrigger = 0`): `localTrailExpGain = 0 ≥ -lam * s`!
    have hzero : localTrailExpGain B hmin hV4 o BF π c = 0 := by
      unfold localTrailExpGain blockTrigger
      have hno : ¬ ∃ c' : (B.toSimpleGraph BF.edges).ConnectedComponent,
          compEdges B BF.edges c' = compEdges B BF.edges c ∧
          compEdges B BF.edges c ≠ BF.edges ∧ (B.compVerts BF.edges c').card ≤ 10 := by
        rintro ⟨c', hceq, hnh, hle⟩
        have hc := compEdges_injective B BF.isTwoFactor hceq
        subst hc; exact hact ⟨hnh, hle⟩
      simp [dite_eq_right hno]
    rw [hzero]
    have hlam : (0 : ℚ) ≤ lam := by unfold lam; norm_num
    have hs0 : (0 : ℚ) ≤ (((B.proj π (compEdges B BF.edges c)).card -
        (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) := Nat.cast_nonneg _
    nlinarith

/-- Unconditional version of `localTrailExpGain_ge_neg_lam` valid for ALL `s ≥ 0` (including `s = 0` pure trails,
whose expected gain is nonnegative on every row of Table 2). -/
theorem localTrailExpGain_ge_neg_lam_all
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (hV4 : 4 ≤ Fintype.card V)
    (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π)
    (hP_or : 3 ≤ Fintype.card P ∨ (Fintype.card P = 2 ∧ 4 ≤ Fintype.card (B.Crossing π)))
    (c : (B.toSimpleGraph BF.edges).ConnectedComponent)
    (hTne : (B.proj π (compEdges B BF.edges c)).Nonempty) :
    let T := B.proj π (compEdges B BF.edges c)
    let t := (trailLights B π T).card
    (-lam) * ((T.card - t : ℕ) : ℚ) ≤ localTrailExpGain B hmin hV4 o BF π c := by
  intro T t
  by_cases hs1 : 1 ≤ T.card - t
  · exact localTrailExpGain_ge_neg_lam B hmin hV4 o BF π hcp hP_or c hTne hs1
  · have hs0 : T.card - t = 0 := by omega
    rw [hs0, Nat.cast_zero, mul_zero]
    by_cases hact : compEdges B BF.edges c ≠ BF.edges ∧ (B.compVerts BF.edges c).card ≤ 10
    · obtain ⟨_, _, hpure, _⟩ := localTrailExpGain_spec_analysis B hmin hV4 o BF π hcp hP_or c hact.1 hact.2 hTne
      have hge := (hpure hs0).2
      have hnn : 0 ≤ pureGroupExpectedGain (chosenTriggerSpec B hmin hV4 o BF c hact.1 hact.2).row := by
        set r := (chosenTriggerSpec B hmin hV4 o BF c hact.1 hact.2).row
        cases r <;>
          simp [pureGroupExpectedGain, TriggerRow.k, TriggerRow.P0, TriggerRow.P1, TriggerRow.P2] <;> norm_num
      linarith
    · unfold localTrailExpGain blockTrigger
      have hno : ¬ ∃ c' : (B.toSimpleGraph BF.edges).ConnectedComponent,
          compEdges B BF.edges c' = compEdges B BF.edges c ∧
          compEdges B BF.edges c ≠ BF.edges ∧ (B.compVerts BF.edges c').card ≤ 10 := by
        rintro ⟨c', hceq, hnh, hle⟩
        have hc := compEdges_injective B BF.isTwoFactor hceq
        subst hc; exact hact ⟨hnh, hle⟩
      simp [dite_eq_right hno]

/-- Sharp local heavy-trail bounds for `s = 4, t = 5`, `s = 2, t ≥ 3`, `s = 1, t ≥ 2`, and
sole-`(4,4)` `s = 2, t ≥ 5` (holding for ALL circuits `c`, active or inactive!). -/
theorem localTrailExpGain_sharp_bounds
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (hV4 : 4 ≤ Fintype.card V)
    (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π)
    (hP_or : 3 ≤ Fintype.card P ∨ (Fintype.card P = 2 ∧ 4 ≤ Fintype.card (B.Crossing π)))
    (c : (B.toSimpleGraph BF.edges).ConnectedComponent)
    (hTne : (B.proj π (compEdges B BF.edges c)).Nonempty) :
    let T := B.proj π (compEdges B BF.edges c)
    let t := (trailLights B π T).card
    let s := T.card - t
    (s = 4 → t = 5 → -(12 / 512 : ℚ) ≤ localTrailExpGain B hmin hV4 o BF π c) ∧
    (s = 2 → 3 ≤ t → -(1 / 40 : ℚ) ≤ localTrailExpGain B hmin hV4 o BF π c) ∧
    (s = 1 → 2 ≤ t → 0 ≤ localTrailExpGain B hmin hV4 o BF π c) := by
  intro T t s
  by_cases hact : compEdges B BF.edges c ≠ BF.edges ∧ (B.compVerts BF.edges c).card ≤ 10
  · obtain ⟨_, _, _, hheavy⟩ := localTrailExpGain_spec_analysis B hmin hV4 o BF π hcp hP_or c hact.1 hact.2 hTne
    refine ⟨?_, ?_, ?_⟩
    · intro hs4 ht5
      have hs1 : 1 ≤ T.card - t := by dsimp only [s] at hs4; omega
      obtain ⟨d, hdt, hds, hge, _, _⟩ := hheavy hs1
      exact (local_heavy_trail_loss_s4_t5 d (hds.trans hs4) (hdt.trans ht5)).trans hge
    · intro hs2 ht3
      have hs1 : 1 ≤ T.card - t := by dsimp only [s] at hs2; omega
      obtain ⟨d, hdt, hds, hge, _, _⟩ := hheavy hs1
      exact (local_heavy_trail_loss_s2_t_ge3 d (hds.trans hs2) (hdt.symm ▸ ht3)).trans hge
    · intro hs1 ht2
      have hsge1 : 1 ≤ T.card - t := by dsimp only [s] at hs1; omega
      obtain ⟨d, hdt, hds, hge, _, _⟩ := hheavy hsge1
      have hdt1 : 1 ≤ d.t := by rw [hdt]; exact le_trans (by decide : 1 ≤ 2) ht2
      obtain ⟨rot, hrun⟩ := exists_rotate_isContigRun_of_s_eq_one d (hds.trans hs1) hdt1
      have hnn := degree_four_return_nonneg (d.rotate rot) (hds.trans hs1) (hdt.symm ▸ ht2) hrun
      rw [LocalHeavyTrailData.rotate_expectedGain] at hnn
      exact hnn.trans hge
  · have hzero : localTrailExpGain B hmin hV4 o BF π c = 0 := by
      unfold localTrailExpGain blockTrigger
      have hno : ¬ ∃ c' : (B.toSimpleGraph BF.edges).ConnectedComponent,
          compEdges B BF.edges c' = compEdges B BF.edges c ∧
          compEdges B BF.edges c ≠ BF.edges ∧ (B.compVerts BF.edges c').card ≤ 10 := by
        rintro ⟨c', hceq, hnh, hle⟩
        have hc := compEdges_injective B BF.isTwoFactor hceq
        subst hc; exact hact ⟨hnh, hle⟩
      simp [dite_eq_right hno]
    rw [hzero]
    exact ⟨fun _ _ => by norm_num, fun _ _ => by norm_num, fun _ _ => le_rfl⟩

/-- **Inherited Cap-Trail Expected Gain Bound (Lemmas 5.3 & 8.3)**:
Given a global graph `G₀` projecting to a minimal cubic block `(B, o)` (`4 ≤ |V(B)|`) via a
connected partition `Φ : V₀ → V` (with edge equivalence `eΦ : E ≃ G₀.crossEdge Φ` and shore
`S := {v : V₀ | Φ v ≠ o}`), an ancestor trigger `p_trig : Finset E₀ → ℚ` reading NO edge of
`G₀.edgesIn S`, `0 ≤ p_trig ≤ 1`, `(∑ U₀ ∈ G₀.coset ∅, p_trig U₀) / |G₀.coset ∅| ≤ 3/50`,
a connected partition `π : V → P` (`3 ≤ |P|`, `{o}` a singleton part), and the cap circuit `D_o`
through `o`:
the expected increase in `J.ell` from toggling `T_u = B.proj π D_o` is at most
`(3/100) * t + (3/50) * s - 3/100`! -/
theorem inherited_trail_exp_gain_ge
    {V₀ E₀ : Type*} [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E₀]
    (G₀ : Coset.Multigraph V₀ E₀) (Φ : V₀ → V) (hΦcp : G₀.ConnectedPartition Φ)
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (hV4 : 4 ≤ Fintype.card V)
    (eΦ : E ≃ G₀.crossEdge Φ)
    (heΦ_u : ∀ e : E, Φ (G₀.u (eΦ e).1) = B.u e)
    (heΦ_v : ∀ e : E, Φ (G₀.v (eΦ e).1) = B.v e)
    (o : V) (BF : BlockFactor B o)
    (p_trig : Finset E₀ → ℚ)
    (hp_nn : ∀ U₀ ∈ G₀.coset ∅, 0 ≤ p_trig U₀)
    (hp_avg : (∑ U₀ ∈ G₀.coset ∅, p_trig U₀) / ((G₀.coset ∅).card : ℚ) ≤ 3 / 50)
    (hp_ext : ∀ U₁ U₂ : Finset E₀,
      U₁ \ G₀.edgesIn (Finset.univ.filter fun v : V₀ => Φ v ≠ o) =
      U₂ \ G₀.edgesIn (Finset.univ.filter fun v : V₀ => Φ v ≠ o) →
      p_trig U₁ = p_trig U₂)
    (π : V → P) (hπcp : B.ConnectedPartition π) (hP3 : 3 ≤ Fintype.card P)
    (ho_sing : ∀ x : V, π x = π o → x = o)
    (c_o : (B.toSimpleGraph BF.edges).ConnectedComponent)
    (hco : (B.toSimpleGraph BF.edges).connectedComponentMk o = c_o) :
    let J := B.quotient π
    let D_o := compEdges B BF.edges c_o
    let T_u := B.proj π D_o
    let L_u := trailLights B π T_u
    let t := L_u.card
    let s := T_u.card - t
    let projΦ : Finset E₀ → Finset E := fun U₀ => Finset.univ.filter fun e : E => (eΦ e).1 ∈ U₀
    (-((3 / 100 : ℚ) * (t : ℚ) + (3 / 50 : ℚ) * (s : ℚ) - 3 / 100)) ≤
      (∑ U₀ ∈ G₀.coset ∅, p_trig U₀ *
        ((J.ell (B.proj π (projΦ U₀)) : ℚ) -
         (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ))) / ((G₀.coset ∅).card : ℚ) := by
  intro J D_o T_u L_u t s projΦ
  have hcard0_pos : (0 : ℚ) < ((G₀.coset ∅).card : ℚ) := Nat.cast_pos.mpr (coset_empty_card_pos G₀)
  -- Check `B.deg D_o o = 2` and `π o ∈ L_u`, so `1 ≤ t` and `T_u.Nonempty`!
  have hDo_deg_o : B.deg D_o o = 2 := by rw [deg_compEdges_eq, ite_eq_left hco, BF.isTwoFactor]
  have hfib_o : B.fiber π (π o) = {o} := by
    ext x; simp only [Coset.Multigraph.fiber, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨ho_sing x, fun h => h ▸ rfl⟩
  have hdeg_J_o : J.deg Finset.univ (π o) = 3 := by
    change (B.quotient π).deg Finset.univ (π o) = 3
    rw [B.deg_quotient_univ, hfib_o, GroupExpansion.edgesCut_singleton, B.card_starAt, hmin.2.1]
  have hdeg_Tu_o : J.deg T_u (π o) = 2 := by
    change (B.quotient π).deg (B.proj π D_o) (π o) = 2
    rw [B.deg_quotient_proj, hfib_o, GroupExpansion.edgesCut_singleton]
    have heq : (D_o ∩ B.starAt o).card = B.deg D_o o := by
      unfold Coset.Multigraph.deg Coset.Multigraph.starAt
      congr 1; ext e; simp only [mem_inter, mem_filter, mem_univ, true_and]
    rw [heq, hDo_deg_o]
  have ho_in_Lu : π o ∈ L_u := mem_filter.mpr ⟨mem_univ _, hdeg_J_o, hdeg_Tu_o⟩
  have ht1 : 1 ≤ t := Finset.card_pos.mpr ⟨π o, ho_in_Lu⟩
  have hTu_ne : T_u.Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < J.deg T_u (π o) by omega)
    exact ⟨e, (mem_filter.mp he).1⟩
  have hTu_closed : IsClosedTrail J T_u := proj_compEdges_isClosedTrail B BF.isTwoFactor π c_o hTu_ne
  -- Every `q ∈ L_u` is a singleton fiber `{v}` in `B` with `J.deg T_u q = 2`, and `t ≤ T_u.card`!
  have hLu_sing : ∀ q ∈ L_u, ∃ v : V, π v = q ∧ (∀ x : V, π x = q → x = v) ∧ J.deg T_u q = 2 := by
    intro q hq
    obtain ⟨hd3, hT2⟩ := (mem_filter.mp hq).2
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (GroupExpansion.light_fiber_card_one B hmin π hπcp hP3 q hd3)
    have hvmem : v ∈ B.fiber π q := by rw [hv]; exact mem_singleton_self v
    have hπv : π v = q := (mem_filter.mp hvmem).2
    refine ⟨v, hπv, fun x hx => ?_, hT2⟩
    have : x ∈ ({v} : Finset V) := hv ▸ mem_filter.mpr ⟨mem_univ _, hx⟩
    exact mem_singleton.mp this
  have hts_eq : T_u.card = t + s := by
    -- Handshaking on `T_u`: `2 * T_u.card = ∑ q, J.deg T_u q ≥ ∑ q ∈ L_u, 2 = 2 * t`!
    have hhs := J.sum_deg_eq_two_mul_in_add_cut T_u Finset.univ
    have h1 : (T_u.filter fun e => J.u e ∈ (Finset.univ : Finset P) ∧ J.v e ∈ (Finset.univ : Finset P)) = T_u := by
      ext e; simp
    have h2 : (T_u.filter fun e => (J.u e ∈ (Finset.univ : Finset P) ∧ J.v e ∉ (Finset.univ : Finset P)) ∨
        (J.u e ∉ (Finset.univ : Finset P) ∧ J.v e ∈ (Finset.univ : Finset P))) = ∅ := by ext e; simp
    rw [h1, h2, card_empty, add_zero] at hhs
    have hle : 2 * t ≤ ∑ q : P, J.deg T_u q := by
      calc 2 * t = ∑ _q ∈ L_u, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ q ∈ L_u, J.deg T_u q := Finset.sum_congr rfl fun q hq => ((mem_filter.mp hq).2.2).symm
        _ ≤ ∑ q : P, J.deg T_u q := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  -- If `s = 0`, then `4 ≤ t` (because `L_u` covers ALL vertices of `T_u`, so `D_o` is a pure circuit
  -- in `B`, and `minimal_block_circuit_length_ge_four` gives `4 ≤ D_o.card = T_u.card = t`)!
  have hs0_t4 : s = 0 → 4 ≤ t := by
    intro hs0
    have hT_eq_t : T_u.card = t := by omega
    -- Show `D_o.card ≤ T_u.card` (every edge of `D_o` crosses `π`, because every vertex of `D_o` is in `L_u`!)
    -- Actually even simpler: every vertex `q` with `0 < J.deg T_u q` has `J.deg T_u q ≥ 2` (even!),
    -- and `2 * T_u.card = ∑ q, J.deg T_u q`, so `s = 0` forces `J.deg T_u q = 0` for all `q ∉ L_u`!
    -- Therefore EVERY endpoint of `T_u` is in `L_u` (a singleton fiber of `B`), so every edge of `D_o`
    -- incident to a vertex in `B.compVerts BF.edges c_o` is in `T_u`, hence `B.compVerts BF.edges c_o`
    -- bijects with `L_u`, and `4 ≤ (B.compVerts BF.edges c_o).card` by `minimal_block_circuit_length_ge_four`!
    have hhs_T : ∑ q : P, J.deg T_u q = 2 * T_u.card := by
      have h := J.sum_deg_eq_two_mul_in_add_cut T_u Finset.univ
      have h1 : (T_u.filter fun e => J.u e ∈ (Finset.univ : Finset P) ∧ J.v e ∈ (Finset.univ : Finset P)) = T_u := by ext e; simp
      have h2 : (T_u.filter fun e => (J.u e ∈ (Finset.univ : Finset P) ∧ J.v e ∉ (Finset.univ : Finset P)) ∨
          (J.u e ∉ (Finset.univ : Finset P) ∧ J.v e ∈ (Finset.univ : Finset P))) = ∅ := by ext e; simp
      rw [h1, h2, card_empty, add_zero] at h; exact h
    have hsum_Lu : ∑ q ∈ L_u, J.deg T_u q = 2 * t := by
      calc ∑ q ∈ L_u, J.deg T_u q = ∑ _q ∈ L_u, 2 := Finset.sum_congr rfl fun q hq => (mem_filter.mp hq).2.2
        _ = 2 * t := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_out : ∑ q ∈ Finset.univ \ L_u, J.deg T_u q = 0 := by
      have hsp := Finset.sum_sdiff (Finset.subset_univ L_u) (f := fun q => J.deg T_u q)
      omega
    have hdeg_out0 : ∀ q ∉ L_u, J.deg T_u q = 0 := fun q hq =>
      (Finset.sum_eq_zero_iff.mp hsum_out) q (mem_sdiff.mpr ⟨mem_univ _, hq⟩)
    -- Show every `x ∈ B.compVerts BF.edges c_o` has `π x ∈ L_u` by induction on walk from `o`!
    have hall_Lu : ∀ x ∈ B.compVerts BF.edges c_o, π x ∈ L_u := by
      intro x hx
      have hr : (B.toSimpleGraph BF.edges).Reachable o x :=
        SimpleGraph.ConnectedComponent.exact (hco.trans (mem_filter.mp hx).2.symm)
      obtain ⟨w⟩ := hr
      suffices ∀ {a b : V}, (B.toSimpleGraph BF.edges).Walk a b →
          (B.toSimpleGraph BF.edges).connectedComponentMk a = c_o → π a ∈ L_u → π b ∈ L_u from
        this w hco ho_in_Lu
      intro a b w'
      induction w' with
      | nil => intro _ ha; exact ha
      | @cons a b d hadj _ ih =>
        intro hac haLu
        rcases hadj with ⟨e, heF, hpair⟩
        have hbc : (B.toSimpleGraph BF.edges).connectedComponentMk b = c_o :=
          (SimpleGraph.ConnectedComponent.eq.mpr
            (SimpleGraph.Adj.reachable (show (B.toSimpleGraph BF.edges).Adj a b from ⟨e, heF, hpair⟩)).symm).trans hac
        obtain ⟨va, hπva, hva_uniq, _⟩ := hLu_sing (π a) haLu
        have ha_eq : a = va := hva_uniq a rfl
        have hne_ab : a ≠ b := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact B.loopless e
          · exact (B.loopless e).symm
        have hπne : π a ≠ π b := fun h => hne_ab (ha_eq.trans (hva_uniq b h.symm).symm)
        have hcr : π (B.u e) ≠ π (B.v e) := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hπne
          · exact hπne.symm
        have heDo : e ∈ D_o := (mem_compEdges_iff B BF.edges c_o e).mpr ⟨heF, by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hac; exact hbc]⟩
        have heTu : (⟨e, hcr⟩ : B.Crossing π) ∈ T_u := mem_filter.mpr ⟨mem_univ _, heDo⟩
        have hinc_b : J.u ⟨e, hcr⟩ = π b ∨ J.v ⟨e, hcr⟩ = π b := by
          rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]
        have hpos_b : 0 < J.deg T_u (π b) := Finset.card_pos.mpr ⟨⟨e, hcr⟩, mem_filter.mpr ⟨heTu, hinc_b⟩⟩
        have hbLu : π b ∈ L_u := by by_contra hnot; have := hdeg_out0 (π b) hnot; omega
        exact ih hbc hbLu
    -- Inject `B.compVerts BF.edges c_o` into `L_u` via `π`!
    have hcard_VD_le_t : (B.compVerts BF.edges c_o).card ≤ t := by
      refine Finset.card_le_card_of_injOn π (fun x hx => hall_Lu x hx) ?_
      intro x hx y hy hπeq
      obtain ⟨v, _, hv_uniq, _⟩ := hLu_sing (π x) (hall_Lu x hx)
      exact (hv_uniq x rfl).trans (hv_uniq y hπeq.symm).symm
    have hge4 : 4 ≤ D_o.card :=
      minimal_block_circuit_length_ge_four B hmin hV4 BF.edges BF.isTwoFactor D_o
        (fun e he => ((mem_compEdges_iff B BF.edges c_o e).mp he).1)
        (compEdges_nonempty B BF.isTwoFactor c_o)
        (fun v => by rw [deg_compEdges_eq]; split_ifs <;> [exact Or.inr (BF.isTwoFactor v); exact Or.inl rfl])
    have hDcard := compEdges_card_eq_compVerts_card B BF.isTwoFactor c_o
    dsimp only [D_o] at hge4
    omega
  -- Now transport `incoming_trace_uniform` across `eΦ : E ≃ G₀.crossEdge Φ`!
  let S : Finset V₀ := Finset.univ.filter fun v : V₀ => Φ v ≠ o
  have hS_cap : ∀ v : V₀, Φ v = o ↔ v ∉ S := fun v => by simp [S]
  -- Equivalence `mapB : Finset (G₀.crossEdge Φ) ≃ Finset E` induced by `eΦ.symm`!
  have hprojΦ_eq : ∀ U₀ : Finset E₀,
      (projΦ U₀).map eΦ.toEmbedding = G₀.projEdges Φ U₀ := by
    intro U₀; ext e'
    simp only [projΦ, Coset.Multigraph.projEdges, mem_map, mem_filter, mem_univ, true_and,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨e, he, hEq⟩ => hEq ▸ he, fun he => ⟨eΦ.symm e', by simpa using he, eΦ.apply_symm_apply e'⟩⟩
  have hmap_deg : ∀ (A : Finset E) (x : V),
      (G₀.quotientGraph Φ).deg (A.map eΦ.toEmbedding) x = B.deg A x := by
    intro A x; unfold Coset.Multigraph.deg
    refine (Finset.card_bij (fun e _ => eΦ e) ?_ (fun _ _ _ _ h => eΦ.injective h) ?_).symm
    · intro e he; obtain ⟨heA, hinc⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_map.mpr ⟨e, heA, rfl⟩, by
        change Φ (G₀.u (eΦ e).1) = x ∨ Φ (G₀.v (eΦ e).1) = x; rw [heΦ_u, heΦ_v]; exact hinc⟩
    · intro e' he'; obtain ⟨he'm, hinc⟩ := mem_filter.mp he'
      rcases mem_map.mp he'm with ⟨e, heA, rfl⟩
      refine ⟨e, mem_filter.mpr ⟨heA, ?_⟩, rfl⟩
      change Φ (G₀.u (eΦ e).1) = x ∨ Φ (G₀.v (eΦ e).1) = x at hinc
      rwa [heΦ_u, heΦ_v] at hinc
  have hmap_coset : ∀ A : Finset E, A ∈ B.coset ∅ ↔ A.map eΦ.toEmbedding ∈ (G₀.quotientGraph Φ).coset ∅ := by
    intro A; simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and]
    have hbd : (G₀.quotientGraph Φ).boundary (A.map eΦ.toEmbedding) = B.boundary A := by
      ext x; simp only [Coset.Multigraph.mem_boundary, hmap_deg]
    rw [hbd]
  have hprojΦ_mem : ∀ U₀ ∈ G₀.coset ∅, projΦ U₀ ∈ B.coset ∅ := fun U₀ hU₀ =>
    (hmap_coset (projΦ U₀)).mpr (by rw [hprojΦ_eq]; exact G₀.projEdges_mem_coset_empty Φ hU₀)
  -- Fiber weight `wB A := ∑_{U₀ ∈ G₀.coset ∅, projΦ U₀ = A} p_trig U₀` is constant on every trace class `Ω_τ`!
  let wB : Finset E → ℚ := fun A =>
    ∑ U₀ ∈ (G₀.coset ∅).filter (fun U₀ => projΦ U₀ = A), p_trig U₀
  have hwB_const : ∀ A₁ ∈ B.coset ∅, ∀ A₂ ∈ B.coset ∅,
      A₁ ∩ incidentEdges B o = A₂ ∩ incidentEdges B o → wB A₁ = wB A₂ := by
    intro A₁ hA₁ A₂ hA₂ htr
    have hfilt_eq : ∀ A : Finset E,
        ((G₀.coset ∅).filter fun U₀ => projΦ U₀ = A) =
        ((G₀.coset ∅).filter fun U₀ => G₀.projEdges Φ U₀ = A.map eΦ.toEmbedding) := by
      intro A; ext U₀; simp only [mem_filter]
      refine and_congr_right fun _ => ?_
      rw [← hprojΦ_eq U₀]
      exact ⟨fun h => congrArg (fun X => X.map eΦ.toEmbedding) h, fun h => by
        ext e; have := congrArg (fun X => eΦ e ∈ X) h; simpa using this⟩
    have htr' : A₁.map eΦ.toEmbedding ∩ incidentEdges (G₀.quotientGraph Φ) o =
        A₂.map eΦ.toEmbedding ∩ incidentEdges (G₀.quotientGraph Φ) o := by
      ext e'
      obtain ⟨e, rfl⟩ := eΦ.surjective e'
      simp only [mem_inter, mem_map, Equiv.coe_toEmbedding, incidentEdges, mem_filter, mem_univ, true_and]
      have hinc : (Φ (G₀.u (eΦ e).1) = o ∨ Φ (G₀.v (eΦ e).1) = o) ↔ (B.u e = o ∨ B.v e = o) := by
        rw [heΦ_u, heΦ_v]
      have h1 : (∃ a ∈ A₁, eΦ a = eΦ e) ↔ e ∈ A₁ := ⟨fun ⟨a, ha, h⟩ => eΦ.injective h ▸ ha, fun h => ⟨e, h, rfl⟩⟩
      have h2 : (∃ a ∈ A₂, eΦ a = eΦ e) ↔ e ∈ A₂ := ⟨fun ⟨a, ha, h⟩ => eΦ.injective h ▸ ha, fun h => ⟨e, h, rfl⟩⟩
      have htr_e := Finset.ext_iff.mp htr e
      simp only [mem_inter, incidentEdges, mem_filter, mem_univ, true_and] at htr_e
      change (∃ a ∈ A₁, eΦ a = eΦ e) ∧ (Φ (G₀.u (eΦ e).1) = o ∨ Φ (G₀.v (eΦ e).1) = o) ↔
        (∃ a ∈ A₂, eΦ a = eΦ e) ∧ (Φ (G₀.u (eΦ e).1) = o ∨ Φ (G₀.v (eΦ e).1) = o)
      rw [h1, h2, hinc]; exact htr_e
    dsimp only [wB]
    rw [hfilt_eq A₁, hfilt_eq A₂]
    exact incoming_trace_uniform G₀ S Φ o ((isConnectedPartition_iff_connectedPartition G₀ Φ).mpr hΦcp).2
      hS_cap p_trig hp_ext ((hmap_coset A₁).mp hA₁) ((hmap_coset A₂).mp hA₂) htr'
  -- Group the expectation by `A = projΦ U₀`, then by trace `τ = A ∩ incidentEdges B o`!
  let Δ : Finset E → ℚ := fun A =>
    (J.ell (symmDiff (B.proj π A) T_u) : ℚ) - (J.ell (B.proj π A) : ℚ)
  have hsum_group : ∑ U₀ ∈ G₀.coset ∅, p_trig U₀ * Δ (projΦ U₀) =
      ∑ A ∈ B.coset ∅, wB A * Δ A := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := projΦ) hprojΦ_mem]
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only [wB]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun U₀ hU₀ => by rw [(mem_filter.mp hU₀).2]
  have hsum_wB : ∑ A ∈ B.coset ∅, wB A = ∑ U₀ ∈ G₀.coset ∅, p_trig U₀ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := projΦ) hprojΦ_mem]
  -- Group `B.coset ∅` by trace `τ ∈ (incidentEdges B o).powerset`!
  have hmaps_tr : ∀ A ∈ B.coset ∅, A ∩ incidentEdges B o ∈ (incidentEdges B o).powerset := fun A _ =>
    Finset.mem_powerset.mpr Finset.inter_subset_right
  have htrace_bound : ∑ A ∈ B.coset ∅, wB A * Δ A ≤
      (∑ A ∈ B.coset ∅, wB A) * ((t : ℚ) / 2 + (s : ℚ) - 1 / 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_tr, ← Finset.sum_fiberwise_of_maps_to hmaps_tr,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun τ hτ => ?_
    let Ω_τ := (B.coset ∅).filter fun A => A ∩ incidentEdges B o = τ
    by_cases hne : Ω_τ.Nonempty
    · obtain ⟨A₀, hA₀⟩ := hne
      obtain ⟨hA₀ev, hA₀tr⟩ := mem_filter.mp hA₀
      have hτ_sub : τ ⊆ incidentEdges B o := Finset.mem_powerset.mp hτ
      have hτ_even : Even τ.card := by
        have hdeg_eq : τ.card = B.deg A₀ o := by
          rw [← hA₀tr]; unfold Coset.Multigraph.deg incidentEdges
          congr 1; ext e; simp only [mem_inter, mem_filter, mem_univ, true_and]
        rw [hdeg_eq]; exact B.even_deg_of_mem_coset_empty hA₀ev o
      have hw_eq : ∀ A ∈ Ω_τ, wB A = wB A₀ := fun A hA =>
        hwB_const A (mem_filter.mp hA).1 A₀ hA₀ev ((mem_filter.mp hA).2.trans hA₀tr.symm)
      have hw0_nn : 0 ≤ wB A₀ := Finset.sum_nonneg fun U₀ hU₀ => hp_nn U₀ (mem_filter.mp hU₀).1
      have hinh := inherited_switch_bound B hmin hV4 o π ho_sing D_o hDo_deg_o hTu_closed
        L_u t s ho_in_Lu rfl hts_eq hLu_sing hs0_t4 τ hτ_sub hτ_even
      have hΩ_pos : (0 : ℚ) < (Ω_τ.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨A₀, hA₀⟩)
      have hsumΔ_le : ∑ A ∈ Ω_τ, Δ A ≤ (Ω_τ.card : ℚ) * ((t : ℚ) / 2 + (s : ℚ) - 1 / 2) := by
        have h1 : (∑ A ∈ Ω_τ, Δ A) / (Ω_τ.card : ℚ) ≤ (t : ℚ) / 2 + (s : ℚ) - 1 / 2 := hinh
        rwa [div_le_iff₀ hΩ_pos, mul_comm] at h1
      calc ∑ A ∈ Ω_τ, wB A * Δ A
          = ∑ A ∈ Ω_τ, wB A₀ * Δ A := Finset.sum_congr rfl fun A hA => by rw [hw_eq A hA]
        _ = wB A₀ * ∑ A ∈ Ω_τ, Δ A := (Finset.mul_sum _ _ _).symm
        _ ≤ wB A₀ * ((Ω_τ.card : ℚ) * ((t : ℚ) / 2 + (s : ℚ) - 1 / 2)) :=
            mul_le_mul_of_nonneg_left hsumΔ_le hw0_nn
        _ = (∑ A ∈ Ω_τ, wB A) * ((t : ℚ) / 2 + (s : ℚ) - 1 / 2) := by
            have hsw : ∑ A ∈ Ω_τ, wB A = (Ω_τ.card : ℚ) * wB A₀ := by
              calc ∑ A ∈ Ω_τ, wB A = ∑ _A ∈ Ω_τ, wB A₀ := Finset.sum_congr rfl hw_eq
                _ = (Ω_τ.card : ℚ) * wB A₀ := by rw [Finset.sum_const, nsmul_eq_mul]
            rw [hsw]; ring
    · have hΩ0 : (B.coset ∅).filter (fun A => A ∩ incidentEdges B o = τ) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hΩ0, Finset.sum_empty, Finset.sum_empty, zero_mul]
  -- Combine with `inherited_switch_expected_charge_le`!
  have hcharge := inherited_switch_expected_charge_le t s ht1
    ((∑ U₀ ∈ G₀.coset ∅, p_trig U₀) / ((G₀.coset ∅).card : ℚ))
    (div_nonneg (Finset.sum_nonneg hp_nn) hcard0_pos.le) hp_avg
  have hinc_le : (∑ U₀ ∈ G₀.coset ∅, p_trig U₀ * Δ (projΦ U₀)) / ((G₀.coset ∅).card : ℚ) ≤
      (3 / 100 : ℚ) * (t : ℚ) + (3 / 50 : ℚ) * (s : ℚ) - 3 / 100 := by
    rw [hsum_group]
    have h1 := div_le_div_of_nonneg_right htrace_bound hcard0_pos.le
    rw [hsum_wB, mul_div_right_comm] at h1
    exact h1.trans hcharge
  have hneg : (∑ U₀ ∈ G₀.coset ∅, p_trig U₀ *
        ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ))) /
      ((G₀.coset ∅).card : ℚ) =
      -((∑ U₀ ∈ G₀.coset ∅, p_trig U₀ * Δ (projΦ U₀)) / ((G₀.coset ∅).card : ℚ)) := by
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun U₀ _ => by dsimp only [Δ]; ring
  rw [hneg]; linarith

/-- **No 2-Edge Parallel Connection Between a Degree-4 Heavy Vertex and a Light Vertex:**
In a minimal cubic block `B` with a connected partition `π : V → P` having `4 ≤ |P|`,
no degree-4 part `q_H` and degree-3 part `q_L` can have `≥ 2` edges between them in `B.quotient π`
(otherwise `S = B.fiber π q_H ∪ B.fiber π q_L` is a proper 3-edge cut of `B`)! -/
lemma no_two_edges_deg4_light
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (π : V → P) (hcp : B.ConnectedPartition π) (hP4 : 4 ≤ Fintype.card P)
    (q_H q_L : P)
    (hdH : (B.quotient π).deg Finset.univ q_H = 4)
    (hdL : (B.quotient π).deg Finset.univ q_L = 3)
    (e₁ e₂ : B.Crossing π) (hne : e₁ ≠ e₂)
    (he₁ : { (B.quotient π).u e₁, (B.quotient π).v e₁ } = ({q_H, q_L} : Finset P))
    (he₂ : { (B.quotient π).u e₂, (B.quotient π).v e₂ } = ({q_H, q_L} : Finset P)) : False := by
  let J := B.quotient π
  have hq_ne : q_H ≠ q_L := fun h => by rw [h] at hdH; omega
  let S : Finset V := B.fiber π q_H ∪ B.fiber π q_L
  have hdisj : Disjoint (B.fiber π q_H) (B.fiber π q_L) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact hq_ne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  have hfib_ne : ∀ q : P, (B.fiber π q).Nonempty := fun q => by
    obtain ⟨v, hv⟩ := hcp.1 q; exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hS_ge2 : 2 ≤ S.card := by
    rw [Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_pos.mpr (hfib_ne q_H)
    have h2 := Finset.card_pos.mpr (hfib_ne q_L)
    omega
  have hcompl_ge2 : 2 ≤ (Finset.univ \ S).card := by
    have hrem : 2 ≤ (Finset.univ \ ({q_H, q_L} : Finset P)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hq_ne]
      omega
    obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ ({q_H, q_L} : Finset P)).card)
    obtain ⟨v₁, hv₁⟩ := hfib_ne q₁
    obtain ⟨v₂, hv₂⟩ := hfib_ne q₂
    have hv1_out : v₁ ∈ Finset.univ \ S := by
      refine mem_sdiff.mpr ⟨mem_univ _, fun hm => ?_⟩
      have hπ1 : π v₁ = q₁ := (mem_filter.mp hv₁).2
      rcases mem_union.mp hm with hH | hL
      · exact (mem_sdiff.mp hq₁).2 (by rw [← hπ1, (mem_filter.mp hH).2]; simp)
      · exact (mem_sdiff.mp hq₁).2 (by rw [← hπ1, (mem_filter.mp hL).2]; simp)
    have hv2_out : v₂ ∈ Finset.univ \ S := by
      refine mem_sdiff.mpr ⟨mem_univ _, fun hm => ?_⟩
      have hπ2 : π v₂ = q₂ := (mem_filter.mp hv₂).2
      rcases mem_union.mp hm with hH | hL
      · exact (mem_sdiff.mp hq₂).2 (by rw [← hπ2, (mem_filter.mp hH).2]; simp)
      · exact (mem_sdiff.mp hq₂).2 (by rw [← hπ2, (mem_filter.mp hL).2]; simp)
    have hv12 : v₁ ≠ v₂ := fun h => hq12 ((mem_filter.mp hv₁).2.symm.trans (h ▸ (mem_filter.mp hv₂).2))
    have hsub : ({v₁, v₂} : Finset V) ⊆ Finset.univ \ S := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact hv1_out
      · rw [mem_singleton.mp hx]; exact hv2_out
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hv12] at this
  -- Handshaking on `{q_H, q_L}` in `J`: `7 = 2 * |edgesIn {q_H, q_L}| + |J.edgesCut {q_H, q_L}|`!
  have hhs := J.sum_deg_eq_two_mul_in_add_cut Finset.univ ({q_H, q_L} : Finset P)
  rw [Finset.sum_pair hq_ne, hdH, hdL] at hhs
  have hin_ge2 : 2 ≤ (Finset.univ.filter fun e : B.Crossing π =>
      J.u e ∈ ({q_H, q_L} : Finset P) ∧ J.v e ∈ ({q_H, q_L} : Finset P)).card := by
    have hsub : ({e₁, e₂} : Finset (B.Crossing π)) ⊆
        Finset.univ.filter fun e : B.Crossing π => J.u e ∈ ({q_H, q_L} : Finset P) ∧ J.v e ∈ ({q_H, q_L} : Finset P) := by
      intro e he
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp he with rfl | he
      · exact ⟨by rw [← he₁]; exact mem_insert_self _ _, by rw [← he₁]; exact mem_insert_of_mem (mem_singleton_self _)⟩
      · rw [mem_singleton.mp he]
        exact ⟨by rw [← he₂]; exact mem_insert_self _ _, by rw [← he₂]; exact mem_insert_of_mem (mem_singleton_self _)⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  have hJcut_le3 : (J.edgesCut ({q_H, q_L} : Finset P)).card ≤ 3 := by
    have hcut_eq : J.edgesCut ({q_H, q_L} : Finset P) =
        Finset.univ.filter fun e : B.Crossing π =>
          (J.u e ∈ ({q_H, q_L} : Finset P) ∧ J.v e ∉ ({q_H, q_L} : Finset P)) ∨
          (J.u e ∉ ({q_H, q_L} : Finset P) ∧ J.v e ∈ ({q_H, q_L} : Finset P)) := rfl
    rw [hcut_eq]; omega
  -- Bijection between `B.edgesCut S` and `J.edgesCut {q_H, q_L}`!
  have hcut_card_eq : (B.edgesCut S).card = (J.edgesCut ({q_H, q_L} : Finset P)).card := by
    have hmemS : ∀ v : V, v ∈ S ↔ π v ∈ ({q_H, q_L} : Finset P) := fun v => by
      simp [S, Coset.Multigraph.fiber]
    refine Finset.card_bij (fun e he => ⟨e, by
      rcases (mem_filter.mp he).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · intro hπ; exact hv ((hmemS _).mpr (hπ ▸ (hmemS _).mp hu))
      · intro hπ; exact hu ((hmemS _).mpr (hπ.symm ▸ (hmemS _).mp hv))⟩) ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
    · intro e he
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases (mem_filter.mp he).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨(hmemS _).mp hu, fun h => hv ((hmemS _).mpr h)⟩
      · exact Or.inr ⟨fun h => hu ((hmemS _).mpr h), (hmemS _).mp hv⟩
    · intro e' he'
      refine ⟨e'.1, mem_filter.mpr ⟨mem_univ _, ?_⟩, Subtype.ext rfl⟩
      rcases (mem_filter.mp he').2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨(hmemS _).mpr hu, fun h => hv ((hmemS _).mp h)⟩
      · exact Or.inr ⟨fun h => hu ((hmemS _).mp h), (hmemS _).mpr hv⟩
  have hcut_ge3 : 3 ≤ (B.edgesCut S).card :=
    hmin.2.2.1 S (Finset.card_pos.mp (by omega)) (by
      intro hU; have : (Finset.univ \ S).card = 0 := by rw [hU, Finset.sdiff_self, card_empty]
      omega)
  exact hmin.2.2.2 S ⟨hS_ge2, hcompl_ge2, by omega⟩

/-- **Sole `(4,4)` Heavy Vertex Single-Trail Nonnegativity (Lemma 9.4, `s = 2`, `5 ≤ t`):**
In a minimal cubic block `B` with `4 ≤ |V|`, connected partition `π : V → P` (`4 ≤ |P|`),
if a non-Hamiltonian circuit `c` projects to a trail `T` with `s = 2`, `5 ≤ t`, AND all heavy
vertices touched by `T` are equal to a SINGLE degree-4 vertex `q_H`, then
`0 ≤ localTrailExpGain B hmin hV4 o BF π c`! -/
theorem localTrailExpGain_s2_sole_deg4_nonneg
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (hV4 : 4 ≤ Fintype.card V)
    (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π) (hP4 : 4 ≤ Fintype.card P)
    (c : (B.toSimpleGraph BF.edges).ConnectedComponent)
    (hTne : (B.proj π (compEdges B BF.edges c)).Nonempty)
    (q_H : P) (hdH : (B.quotient π).deg Finset.univ q_H = 4)
    (hsole : ∀ q : P, (B.quotient π).deg (B.proj π (compEdges B BF.edges c)) q ≠ 0 →
      (B.quotient π).deg Finset.univ q = 3 ∨ q = q_H)
    (hs2 : (B.proj π (compEdges B BF.edges c)).card - (trailLights B π (B.proj π (compEdges B BF.edges c))).card = 2)
    (ht5 : 5 ≤ (trailLights B π (B.proj π (compEdges B BF.edges c))).card) :
    0 ≤ localTrailExpGain B hmin hV4 o BF π c := by
  let J := B.quotient π
  let D := compEdges B BF.edges c
  let T := B.proj π D
  by_cases hact : D ≠ BF.edges ∧ (B.compVerts BF.edges c).card ≤ 10
  · obtain ⟨_, _, _, hheavy⟩ := localTrailExpGain_spec_analysis B hmin hV4 o BF π hcp
      (Or.inl (by omega)) c hact.1 hact.2 hTne
    obtain ⟨d, hdt, hds, hge, hL_iff, hV_iff⟩ := hheavy (by omega)
    let spec := chosenTriggerSpec B hmin hV4 o BF c hact.1 hact.2
    have hnn := sole_deg4_single_trail_nonneg d (hds.trans hs2) (hdt.symm ▸ ht5) (fun ht5' => by
      refine touched2_eq_three_le_one_of_two_runs d (hds.trans hs2) ht5' ?_ ?_
      · -- Every visible edge has at least one light endpoint (otherwise both endpoints are `q_H`, impossible!).
        intro i hi
        have hne : π (spec.v i) ≠ π (spec.v (i + 1)) := (hV_iff i).mp hi
        have heD : spec.e i ∈ D := by dsimp only [D]; rw [← spec.he_img]; exact mem_image_of_mem _ (mem_univ _)
        have hpair := spec.hedge i
        have hcr : π (B.u (spec.e i)) ≠ π (B.v (spec.e i)) := by
          have hu : B.u (spec.e i) ∈ ({spec.v i, spec.v (i + 1)} : Finset V) := hpair ▸ by simp
          have hv : B.v (spec.e i) ∈ ({spec.v i, spec.v (i + 1)} : Finset V) := hpair ▸ by simp
          simp only [mem_insert, mem_singleton] at hu hv
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exact absurd (hu.trans hv.symm) (B.loopless _)
          · rwa [hu, hv]
          · rwa [hu, hv, ne_comm]
          · exact absurd (hu.trans hv.symm) (B.loopless _)
        have heT : (⟨spec.e i, hcr⟩ : B.Crossing π) ∈ T := mem_filter.mpr ⟨mem_univ _, heD⟩
        have hinc_i : J.u ⟨spec.e i, hcr⟩ = π (spec.v i) ∨ J.v ⟨spec.e i, hcr⟩ = π (spec.v i) := by
          have hm : spec.v i ∈ ({B.u (spec.e i), B.v (spec.e i)} : Finset V) := hpair.symm ▸ by simp
          rcases mem_insert.mp hm with h | h
          · exact Or.inl (congrArg π h.symm)
          · exact Or.inr (congrArg π (mem_singleton.mp h).symm)
        have hinc_i1 : J.u ⟨spec.e i, hcr⟩ = π (spec.v (i + 1)) ∨ J.v ⟨spec.e i, hcr⟩ = π (spec.v (i + 1)) := by
          have hm : spec.v (i + 1) ∈ ({B.u (spec.e i), B.v (spec.e i)} : Finset V) := hpair.symm ▸ by simp
          rcases mem_insert.mp hm with h | h
          · exact Or.inl (congrArg π h.symm)
          · exact Or.inr (congrArg π (mem_singleton.mp h).symm)
        have hd_i : J.deg T (π (spec.v i)) ≠ 0 :=
          (Finset.card_pos.mpr ⟨⟨spec.e i, hcr⟩, mem_filter.mpr ⟨heT, hinc_i⟩⟩).ne'
        have hd_i1 : J.deg T (π (spec.v (i + 1))) ≠ 0 :=
          (Finset.card_pos.mpr ⟨⟨spec.e i, hcr⟩, mem_filter.mpr ⟨heT, hinc_i1⟩⟩).ne'
        rcases hsole _ hd_i with h3 | hH1
        · exact Or.inl ((hL_iff i).mpr h3)
        · rcases hsole _ hd_i1 with h3 | hH2
          · exact Or.inr ((hL_iff (i + 1)).mpr h3)
          · exact absurd (hH1.trans hH2.symm) hne
      · -- No 1-light run (otherwise `spec.e (i - 1)` and `spec.e i` are 2 distinct edges between `q_H` and `π (spec.v i)`)!
        intro i hi
        by_contra hnot
        push Not at hnot
        have hL_i : J.deg Finset.univ (π (spec.v i)) = 3 := (hL_iff i).mp hi
        have hvL : d.isVisEdge (i - 1) = true := d.light_vis_left i hi
        have hvR : d.isVisEdge i = true := d.light_vis_right i hi
        have hneL : π (spec.v (i - 1)) ≠ π (spec.v i) := by
          have := (hV_iff (i - 1)).mp hvL; rwa [sub_add_cancel] at this
        have hneR : π (spec.v i) ≠ π (spec.v (i + 1)) := (hV_iff i).mp hvR
        -- Construct the two distinct crossing edges `e₁ = spec.e (i - 1)` and `e₂ = spec.e i`!
        have mkEdge : ∀ j : Fin spec.row.k, π (spec.v j) ≠ π (spec.v (j + 1)) →
            ∃ e : B.Crossing π, e.1 = spec.e j ∧ {J.u e, J.v e} = ({π (spec.v j), π (spec.v (j + 1))} : Finset P) ∧ e ∈ T := by
          intro j hnej
          have hpair := spec.hedge j
          have hpair_or : (B.u (spec.e j) = spec.v j ∧ B.v (spec.e j) = spec.v (j + 1)) ∨
                          (B.u (spec.e j) = spec.v (j + 1) ∧ B.v (spec.e j) = spec.v j) := by
            have hu : B.u (spec.e j) ∈ ({spec.v j, spec.v (j + 1)} : Finset V) := hpair ▸ by simp
            have hv : B.v (spec.e j) ∈ ({spec.v j, spec.v (j + 1)} : Finset V) := hpair ▸ by simp
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with hu | hu <;> rcases hv with hv | hv
            · exact absurd (hu.trans hv.symm) (B.loopless _)
            · exact Or.inl ⟨hu, hv⟩
            · exact Or.inr ⟨hu, hv⟩
            · exact absurd (hu.trans hv.symm) (B.loopless _)
          have hcr : π (B.u (spec.e j)) ≠ π (B.v (spec.e j)) := by
            rcases hpair_or with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · rwa [hu, hv]
            · rwa [hu, hv, ne_comm]
          have heD : spec.e j ∈ D := by dsimp only [D]; rw [← spec.he_img]; exact mem_image_of_mem _ (mem_univ _)
          refine ⟨⟨spec.e j, hcr⟩, rfl, ?_, mem_filter.mpr ⟨mem_univ _, heD⟩⟩
          rcases hpair_or with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · change ({π (B.u (spec.e j)), π (B.v (spec.e j))} : Finset P) = _; rw [hu, hv]
          · change ({π (B.u (spec.e j)), π (B.v (spec.e j))} : Finset P) = _; rw [hu, hv, Finset.pair_comm]
        obtain ⟨e₁, he1_val, he1_ep, he1T⟩ := mkEdge (i - 1) (by simpa [sub_add_cancel] using hneL)
        obtain ⟨e₂, he2_val, he2_ep, he2T⟩ := mkEdge i hneR
        rw [sub_add_cancel] at he1_ep
        -- Both `π (spec.v (i - 1))` and `π (spec.v (i + 1))` must equal `q_H`!
        have hH_prev : π (spec.v (i - 1)) = q_H := by
          have hd_ne0 : J.deg T (π (spec.v (i - 1))) ≠ 0 := by
            have hinc : J.u e₁ = π (spec.v (i - 1)) ∨ J.v e₁ = π (spec.v (i - 1)) := by
              have hm : π (spec.v (i - 1)) ∈ ({J.u e₁, J.v e₁} : Finset P) := he1_ep.symm ▸ by simp
              rcases mem_insert.mp hm with h | h
              · exact Or.inl h.symm
              · exact Or.inr (mem_singleton.mp h).symm
            exact (Finset.card_pos.mpr ⟨e₁, mem_filter.mpr ⟨he1T, hinc⟩⟩).ne'
          rcases hsole _ hd_ne0 with h3 | hq
          · exact absurd ((hL_iff (i - 1)).mpr h3) hnot.1
          · exact hq
        have hH_next : π (spec.v (i + 1)) = q_H := by
          have hd_ne0 : J.deg T (π (spec.v (i + 1))) ≠ 0 := by
            have hinc : J.u e₂ = π (spec.v (i + 1)) ∨ J.v e₂ = π (spec.v (i + 1)) := by
              have hm : π (spec.v (i + 1)) ∈ ({J.u e₂, J.v e₂} : Finset P) := he2_ep.symm ▸ by simp
              rcases mem_insert.mp hm with h | h
              · exact Or.inl h.symm
              · exact Or.inr (mem_singleton.mp h).symm
            exact (Finset.card_pos.mpr ⟨e₂, mem_filter.mpr ⟨he2T, hinc⟩⟩).ne'
          rcases hsole _ hd_ne0 with h3 | hq
          · exact absurd ((hL_iff (i + 1)).mpr h3) hnot.2
          · exact hq
        have he12_ne : e₁ ≠ e₂ := by
          intro h
          have hv : spec.e (i - 1) = spec.e i := he1_val.symm.trans ((congrArg Subtype.val h).trans he2_val)
          have h1 : i - 1 = i := spec.he_inj hv
          have h0 : (1 : Fin spec.row.k) = 0 := by
            have := congrArg (· + 1) h1
            rw [sub_add_cancel] at this
            exact add_left_cancel (this.symm.trans (add_zero i).symm)
          have hval := congrArg Fin.val h0
          have h1val : (1 : Fin spec.row.k).val = 1 := by cases spec.row <;> decide
          have h0val : (0 : Fin spec.row.k).val = 0 := rfl
          omega
        rw [hH_prev] at he1_ep
        exact no_two_edges_deg4_light B hmin π hcp hP4 q_H (π (spec.v i)) hdH hL_i e₁ e₂ he12_ne
          he1_ep (he2_ep.trans (by rw [hH_next, Finset.pair_comm])))
    exact hnn.trans hge
  · have hzero : localTrailExpGain B hmin hV4 o BF π c = 0 := by
      unfold localTrailExpGain blockTrigger
      have hno : ¬ ∃ c' : (B.toSimpleGraph BF.edges).ConnectedComponent,
          compEdges B BF.edges c' = compEdges B BF.edges c ∧
          compEdges B BF.edges c ≠ BF.edges ∧ (B.compVerts BF.edges c').card ≤ 10 := by
        rintro ⟨c', hceq, hnh, hle⟩
        have hc := compEdges_injective B BF.isTwoFactor hceq
        subst hc; exact hact ⟨hnh, hle⟩
      simp [dite_eq_right hno]
    rw [hzero]

end TrailGainBridge

/-! ## Section 4: Global Tree Switch Law & Leaf Linearization -/

section GlobalTreeLaw

/-- Every 3-regular multigraph with at least `3` vertices has at least `4` vertices (handshaking: `|V|` is even). -/
lemma card_ge_four_of_regular_three_ge_three
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (hreg : IsRegular G 3) (h3 : 3 ≤ Fintype.card V) :
    4 ≤ Fintype.card V := by
  have hhs : ∑ v : V, G.deg Finset.univ v = 2 * Fintype.card E := by
    have h := G.sum_deg_eq_two_mul_in_add_cut Finset.univ Finset.univ
    have h1 : (Finset.univ.filter fun e : E => G.u e ∈ (Finset.univ : Finset V) ∧
        G.v e ∈ (Finset.univ : Finset V)) = Finset.univ := by ext e; simp
    have h2 : (Finset.univ.filter fun e : E =>
        (G.u e ∈ (Finset.univ : Finset V) ∧ G.v e ∉ (Finset.univ : Finset V)) ∨
        (G.u e ∉ (Finset.univ : Finset V) ∧ G.v e ∈ (Finset.univ : Finset V))) = ∅ := by ext e; simp
    rw [h1, h2, card_empty, add_zero, Finset.card_univ] at h; exact h
  have hsum : ∑ v : V, G.deg Finset.univ v = 3 * Fintype.card V := by
    calc ∑ v : V, G.deg Finset.univ v = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ => hreg v
      _ = 3 * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  omega

lemma leftBlock_card_ge_four {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (hreg : IsRegular G 3) {S : Finset V} (hS : IsProperThreeEdgeCut G S) :
    4 ≤ Fintype.card (Option {x : V // x ∈ S}) := by
  refine card_ge_four_of_regular_three_ge_three (leftBlock G S) (leftBlock_regular hreg hS) ?_
  rw [Fintype.card_option, Fintype.card_coe]; have := hS.1; omega

lemma rightBlock_card_ge_four {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (hreg : IsRegular G 3) {S : Finset V} (hS : IsProperThreeEdgeCut G S) :
    4 ≤ Fintype.card (Option {x : V // x ∉ S}) := by
  refine card_ge_four_of_regular_three_ge_three (rightBlock G S) (rightBlock_regular hreg hS) ?_
  rw [Fintype.card_option]
  have hc : Fintype.card {x : V // x ∉ S} = (Finset.univ \ S).card := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (mem_sdiff.mp hx).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have := hS.2.1; omega

/-- Helper: in a 3-edge-connected multigraph `G`, any proper set `T` with `|G.edgesCut T| ≤ 5`
induces a connected subgraph `G.edgesIn T`! (Used for both shores of a proper 3-edge cut.) -/
lemma connected_edgesIn_of_cut_le_five
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (h3 : IsKEdgeConnected G 3)
    {T : Finset V} (hTnu : T ≠ Finset.univ) (hcut : (G.edgesCut T).card ≤ 5) :
    ∀ x ∈ T, ∀ y ∈ T, (G.toSimpleGraph (G.edgesIn T)).Reachable x y := by
  intro x hx y hy
  by_contra hnr
  let C : Finset V := T.filter fun z => (G.toSimpleGraph (G.edgesIn T)).Reachable x z
  let D : Finset V := T \ C
  have hxC : x ∈ C := mem_filter.mpr ⟨hx, SimpleGraph.Reachable.refl x⟩
  have hyD : y ∈ D := mem_sdiff.mpr ⟨hy, fun h => hnr (mem_filter.mp h).2⟩
  have hCsub : C ⊆ T := Finset.filter_subset _ _
  have hDsub : D ⊆ T := Finset.sdiff_subset
  have hCnu : C ≠ Finset.univ := fun h => hTnu (Finset.eq_univ_iff_forall.mpr fun z => hCsub (h.symm ▸ mem_univ z))
  have hDnu : D ≠ Finset.univ := fun h => hTnu (Finset.eq_univ_iff_forall.mpr fun z => hDsub (h.symm ▸ mem_univ z))
  have hno_between : ∀ e : E, ¬ ((G.u e ∈ C ∧ G.v e ∈ D) ∨ (G.u e ∈ D ∧ G.v e ∈ C)) := by
    intro e hbet
    have heIn : e ∈ G.edgesIn T := mem_filter.mpr ⟨mem_univ _, by
      rcases hbet with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨hCsub hu, hDsub hv⟩
      · exact ⟨hDsub hu, hCsub hv⟩⟩
    rcases hbet with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hr := (mem_filter.mp hu).2.trans (SimpleGraph.Adj.reachable (show (G.toSimpleGraph (G.edgesIn T)).Adj (G.u e) (G.v e) from ⟨e, heIn, Or.inl ⟨rfl, rfl⟩⟩))
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hDsub hv, hr⟩)
    · have hr := (mem_filter.mp hv).2.trans (SimpleGraph.Adj.reachable (show (G.toSimpleGraph (G.edgesIn T)).Adj (G.v e) (G.u e) from ⟨e, heIn, Or.inr ⟨rfl, rfl⟩⟩))
      exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨hDsub hu, hr⟩)
  have hsubC : G.edgesCut C ⊆ G.edgesCut T := by
    intro e he
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases (mem_filter.mp he).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine Or.inl ⟨hCsub hu, fun hvT => hno_between e (Or.inl ⟨hu, mem_sdiff.mpr ⟨hvT, hv⟩⟩)⟩
    · refine Or.inr ⟨fun huT => hno_between e (Or.inr ⟨mem_sdiff.mpr ⟨huT, hu⟩, hv⟩), hCsub hv⟩
  have hsubD : G.edgesCut D ⊆ G.edgesCut T := by
    intro e he
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases (mem_filter.mp he).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine Or.inl ⟨hDsub hu, fun hvT => ?_⟩
      by_cases hvC : G.v e ∈ C
      · exact hno_between e (Or.inr ⟨hu, hvC⟩)
      · exact hv (mem_sdiff.mpr ⟨hvT, hvC⟩)
    · refine Or.inr ⟨fun huT => ?_, hDsub hv⟩
      by_cases huC : G.u e ∈ C
      · exact hno_between e (Or.inl ⟨huC, hv⟩)
      · exact hu (mem_sdiff.mpr ⟨huT, huC⟩)
  have hdisjCD : Disjoint (G.edgesCut C) (G.edgesCut D) := by
    rw [Finset.disjoint_left]
    intro e heC heD
    rcases (mem_filter.mp heC).2 with ⟨huC, hvNC⟩ | ⟨huNC, hvC⟩
    · rcases (mem_filter.mp heD).2 with ⟨huD, _⟩ | ⟨_, hvD⟩
      · exact (mem_sdiff.mp huD).2 huC
      · exact hno_between e (Or.inl ⟨huC, hvD⟩)
    · rcases (mem_filter.mp heD).2 with ⟨huD, _⟩ | ⟨_, hvD⟩
      · exact hno_between e (Or.inr ⟨huD, hvC⟩)
      · exact (mem_sdiff.mp hvD).2 hvC
  have hcC : 3 ≤ (G.edgesCut C).card := h3 C ⟨x, hxC⟩ hCnu
  have hcD : 3 ≤ (G.edgesCut D).card := h3 D ⟨y, hyD⟩ hDnu
  have hle := Finset.card_le_card (Finset.union_subset hsubC hsubD)
  rw [Finset.card_union_of_disjoint hdisjCD] at hle
  omega

lemma leftProj_connectedPartition {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (h3 : IsKEdgeConnected G 3) {S : Finset V} (hS : IsProperThreeEdgeCut G S) :
    G.ConnectedPartition (leftProj S) := by
  refine ⟨?_, ?_⟩
  · intro q
    cases q with
    | none =>
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by have := hS.2.1; omega : 0 < (Finset.univ \ S).card)
      exact ⟨y, by simp [leftProj, (mem_sdiff.mp hy).2]⟩
    | some x => exact ⟨x.1, by simp [leftProj, x.2]⟩
  · intro q x hx y hy
    cases q with
    | none =>
      have hfib : G.fiber (leftProj S) none = Finset.univ \ S := by
        ext v; simp [Coset.Multigraph.fiber, leftProj]
      rw [hfib] at hx hy ⊢
      have hnu : Finset.univ \ S ≠ Finset.univ := by
        intro h; obtain ⟨s, hs⟩ := Finset.card_pos.mp (by have := hS.1; omega : 0 < S.card)
        have : s ∈ Finset.univ \ S := h.symm ▸ mem_univ s
        exact (mem_sdiff.mp this).2 hs
      have hcut : (G.edgesCut (Finset.univ \ S)).card ≤ 5 := by
        have hcomp := isProperThreeEdgeCut_compl hS
        have := hcomp.2.2; omega
      exact connected_edgesIn_of_cut_le_five G h3 hnu hcut x hx y hy
    | some z =>
      have hx' : x = z.1 := by
        have hm := (mem_filter.mp hx).2; unfold leftProj at hm
        split_ifs at hm; exact congrArg Subtype.val (Option.some.inj hm)
      have hy' : y = z.1 := by
        have hm := (mem_filter.mp hy).2; unfold leftProj at hm
        split_ifs at hm; exact congrArg Subtype.val (Option.some.inj hm)
      rw [hx', hy']

lemma rightProj_connectedPartition {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (h3 : IsKEdgeConnected G 3) {S : Finset V} (hS : IsProperThreeEdgeCut G S) :
    G.ConnectedPartition (rightProj S) := by
  refine ⟨?_, ?_⟩
  · intro q
    cases q with
    | none =>
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by have := hS.1; omega : 0 < S.card)
      exact ⟨s, by simp [rightProj, hs]⟩
    | some x => exact ⟨x.1, by simp [rightProj, x.2]⟩
  · intro q x hx y hy
    cases q with
    | none =>
      have hfib : G.fiber (rightProj S) none = S := by
        ext v; simp [Coset.Multigraph.fiber, rightProj]
      rw [hfib] at hx hy ⊢
      have hnu : S ≠ Finset.univ := by
        intro h; have : (Finset.univ \ S).card = 0 := by rw [h, Finset.sdiff_self, card_empty]
        have := hS.2.1; omega
      exact connected_edgesIn_of_cut_le_five G h3 hnu (by have := hS.2.2; omega) x hx y hy
    | some z =>
      have hx' : x = z.1 := by
        have hm := (mem_filter.mp hx).2; unfold rightProj at hm
        split_ifs at hm; exact congrArg Subtype.val (Option.some.inj hm)
      have hy' : y = z.1 := by
        have hm := (mem_filter.mp hy).2; unfold rightProj at hm
        split_ifs at hm; exact congrArg Subtype.val (Option.some.inj hm)
      rw [hx', hy']

/-- **Circuit Decomposition Across a Proper 3-Edge Cut `S`:**
For any 2-factor `F` meeting every 3- and 4-edge cut of a 3-regular multigraph `G` and any
proper 3-edge cut `S`:
1. `F₁ = G.projEdges (leftProj S) F` is a 2-factor of `leftBlock G S` meeting all 3/4-cuts;
2. `F₂ = G.projEdges (rightProj S) F` is a 2-factor of `rightBlock G S` meeting all 3/4-cuts;
3. For every circuit `D ∈ factorCircuits G F`:
   - `(proj_L D).Nonempty → proj_L D ∈ factorCircuits (leftBlock G S) F₁`, and for every `x ∈ S`,
     `(leftBlock G S).deg (proj_L D) (some x) = G.deg D x.1`;
   - `(proj_R D).Nonempty → proj_R D ∈ factorCircuits (rightBlock G S) F₂`;
   - `(proj_L D).Nonempty → (proj_R D).Nonempty → (rightBlock G S).deg (proj_R D) none = 2`;
   - `proj_L` bijects `{D ∈ factorCircuits G F | (proj_L D).Nonempty}` onto `factorCircuits (leftBlock G S) F₁`;
   - `proj_R` bijects `{D ∈ factorCircuits G F | (proj_R D).Nonempty}` onto `factorCircuits (rightBlock G S) F₂`! -/
lemma split_factorCircuits_behavior
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) {S : Finset V} (hS : IsProperThreeEdgeCut G S)
    {F : Finset E} (hF2 : IsTwoFactor G F) (hFm : MeetsThreeFourCuts G F) :
    let B₁ := leftBlock G S
    let B₂ := rightBlock G S
    let F₁ := G.projEdges (leftProj S) F
    let F₂ := G.projEdges (rightProj S) F
    IsTwoFactor B₁ F₁ ∧ MeetsThreeFourCuts B₁ F₁ ∧
    IsTwoFactor B₂ F₂ ∧ MeetsThreeFourCuts B₂ F₂ ∧
    (∀ D ∈ factorCircuits G F,
      ((G.projEdges (leftProj S) D).Nonempty →
        G.projEdges (leftProj S) D ∈ factorCircuits B₁ F₁ ∧
        ∀ x : {v : V // v ∈ S}, B₁.deg (G.projEdges (leftProj S) D) (some x) = G.deg D x.1) ∧
      ((G.projEdges (rightProj S) D).Nonempty →
        G.projEdges (rightProj S) D ∈ factorCircuits B₂ F₂) ∧
      ((G.projEdges (leftProj S) D).Nonempty → (G.projEdges (rightProj S) D).Nonempty →
        B₂.deg (G.projEdges (rightProj S) D) none = 2)) ∧
    ((factorCircuits G F).filter fun D => (G.projEdges (leftProj S) D).Nonempty).image
        (G.projEdges (leftProj S)) = factorCircuits B₁ F₁ ∧
    (∀ D₁ ∈ factorCircuits G F, ∀ D₂ ∈ factorCircuits G F,
      (G.projEdges (leftProj S) D₁).Nonempty →
      G.projEdges (leftProj S) D₁ = G.projEdges (leftProj S) D₂ → D₁ = D₂) ∧
    ((factorCircuits G F).filter fun D => (G.projEdges (rightProj S) D).Nonempty).image
        (G.projEdges (rightProj S)) = factorCircuits B₂ F₂ ∧
    (∀ D₁ ∈ factorCircuits G F, ∀ D₂ ∈ factorCircuits G F,
      (G.projEdges (rightProj S) D₁).Nonempty →
      G.projEdges (rightProj S) D₁ = G.projEdges (rightProj S) D₂ → D₁ = D₂) := by
  intro B₁ B₂ F₁ F₂
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by have := hS.1; omega)
  have hS_nu : S ≠ Finset.univ := fun h => by
    have : (Finset.univ \ S).card = 0 := by rw [h, Finset.sdiff_self, card_empty]
    have := hS.2.1; omega
  -- Helper: `(A ∩ G.edgesCut S).card` is even for every `A ∈ G.coset ∅`.
  have heven_cut : ∀ A ∈ G.coset ∅, Even (A ∩ G.edgesCut S).card := by
    intro A hA
    have hhs := G.sum_deg_eq_two_mul_in_add_cut A S
    have hsum_ev : Even (∑ v ∈ S, G.deg A v) := by
      have : ∀ U : Finset V, Even (∑ v ∈ U, G.deg A v) := fun U => by
        induction U using Finset.induction_on with
        | empty => simp
        | @insert v U hv ih =>
          rw [Finset.sum_insert hv]
          exact (G.even_deg_of_mem_coset_empty hA v).add ih
      exact this S
    have hcut_eq : (A.filter fun e => (G.u e ∈ S ∧ G.v e ∉ S) ∨ (G.u e ∉ S ∧ G.v e ∈ S)) =
        A ∩ G.edgesCut S := by
      ext e; simp [Coset.Multigraph.edgesCut]
    rw [hhs, hcut_eq] at hsum_ev
    exact (Nat.even_add.mp hsum_ev).mp (even_two_mul _)
  have hF_ev : F ∈ G.coset ∅ := twoFactor_mem_coset_empty G hF2
  have hF_cut2 : (F ∩ G.edgesCut S).card = 2 := by
    have hev := heven_cut F hF_ev
    have hle : (F ∩ G.edgesCut S).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by rw [hS.2.2])
    have hpos : 0 < (F ∩ G.edgesCut S).card :=
      Finset.card_pos.mpr (hFm S hS_ne hS_nu (by rw [hS.2.2]; omega))
    rcases hev with ⟨k, hk⟩; omega
  -- Degree transport for `leftProj S` and `rightProj S` on ANY `A : Finset E`:
  have hdeg_L_some : ∀ (A : Finset E) (x : {v : V // v ∈ S}),
      B₁.deg (G.projEdges (leftProj S) A) (some x) = G.deg A x.1 := by
    intro A x
    change (G.quotient (leftProj S)).deg (G.proj (leftProj S) A) (some x) = G.deg A x.1
    rw [G.deg_quotient_proj]
    have hfib : G.fiber (leftProj S) (some x) = {x.1} := by
      ext v; simp only [Coset.Multigraph.fiber, mem_filter, mem_univ, true_and, mem_singleton]
      unfold leftProj; split_ifs with hv
      · exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => by subst h; rfl⟩
      · exact ⟨False.elim, fun h => absurd (h ▸ x.2) hv⟩
    rw [hfib, GroupExpansion.edgesCut_singleton]
    unfold Coset.Multigraph.deg Coset.Multigraph.starAt
    congr 1; ext e; simp only [mem_inter, mem_filter, mem_univ, true_and]
  have hdeg_L_none : ∀ (A : Finset E),
      B₁.deg (G.projEdges (leftProj S) A) none = (A ∩ G.edgesCut S).card := by
    intro A
    change (G.quotient (leftProj S)).deg (G.proj (leftProj S) A) none = (A ∩ G.edgesCut S).card
    rw [G.deg_quotient_proj]
    have hfib : G.fiber (leftProj S) none = Finset.univ \ S := by
      ext v; simp [Coset.Multigraph.fiber, leftProj]
    rw [hfib]
    congr 1; ext e; simp only [mem_inter, Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and,
      mem_sdiff]; tauto
  have hdeg_R_some : ∀ (A : Finset E) (x : {v : V // v ∉ S}),
      B₂.deg (G.projEdges (rightProj S) A) (some x) = G.deg A x.1 := by
    intro A x
    change (G.quotient (rightProj S)).deg (G.proj (rightProj S) A) (some x) = G.deg A x.1
    rw [G.deg_quotient_proj]
    have hfib : G.fiber (rightProj S) (some x) = {x.1} := by
      ext v; simp only [Coset.Multigraph.fiber, mem_filter, mem_univ, true_and, mem_singleton]
      unfold rightProj; split_ifs with hv
      · exact ⟨False.elim, fun h => absurd (h ▸ hv) x.2⟩
      · exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => by subst h; rfl⟩
    rw [hfib, GroupExpansion.edgesCut_singleton]
    unfold Coset.Multigraph.deg Coset.Multigraph.starAt
    congr 1; ext e; simp only [mem_inter, mem_filter, mem_univ, true_and]
  have hdeg_R_none : ∀ (A : Finset E),
      B₂.deg (G.projEdges (rightProj S) A) none = (A ∩ G.edgesCut S).card := by
    intro A
    change (G.quotient (rightProj S)).deg (G.proj (rightProj S) A) none = (A ∩ G.edgesCut S).card
    rw [G.deg_quotient_proj]
    have hfib : G.fiber (rightProj S) none = S := by
      ext v; simp [Coset.Multigraph.fiber, rightProj]
    rw [hfib]
  have hF1_2 : IsTwoFactor B₁ F₁ := fun v => by
    cases v with
    | none => rw [hdeg_L_none, hF_cut2]
    | some x => rw [hdeg_L_some, hF2 x.1]
  have hF2_2 : IsTwoFactor B₂ F₂ := fun v => by
    cases v with
    | none => rw [hdeg_R_none, hF_cut2]
    | some x => rw [hdeg_R_some, hF2 x.1]
  -- `MeetsThreeFourCuts` pulls back along any surjective projection `π`:
  have hmeets_pull : ∀ {Q : Type _} [Fintype Q] [DecidableEq Q] (π : V → Q),
      Function.Surjective π → MeetsThreeFourCuts (G.quotientGraph π) (G.projEdges π F) := by
    intro Q _ _ π hsurj T hTne hTnu hcut4
    let U : Finset V := Finset.univ.filter fun v => π v ∈ T
    obtain ⟨q, hq⟩ := hTne
    obtain ⟨v₀, hv₀⟩ := hsurj q
    have hUne : U.Nonempty := ⟨v₀, mem_filter.mpr ⟨mem_univ _, hv₀.symm ▸ hq⟩⟩
    have hUnu : U ≠ Finset.univ := fun hall => hTnu (Finset.eq_univ_of_forall fun q' => by
      obtain ⟨w, hw⟩ := hsurj q'
      have hwm : w ∈ U := hall.symm ▸ mem_univ w
      exact hw ▸ (mem_filter.mp hwm).2)
    have hcutU : (G.edgesCut U).card ≤ 4 := by
      have heq := G.card_edgesCut_quotient π T
      dsimp only [U]
      rw [← heq]
      exact hcut4
    obtain ⟨e, he⟩ := hFm U hUne hUnu hcutU
    obtain ⟨heF, heCut⟩ := mem_inter.mp he
    have hcr : π (G.u e) ≠ π (G.v e) := by
      rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · intro h; exact hv (mem_filter.mpr ⟨mem_univ _, h ▸ (mem_filter.mp hu).2⟩)
      · intro h; exact hu (mem_filter.mpr ⟨mem_univ _, h.symm ▸ (mem_filter.mp hv).2⟩)
    refine ⟨⟨e, hcr⟩, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, heF⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
    rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨(mem_filter.mp hu).2, fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    · exact Or.inr ⟨fun h => hu (mem_filter.mpr ⟨mem_univ _, h⟩), (mem_filter.mp hv).2⟩
  have hL_surj : Function.Surjective (leftProj S) := fun q => by
    cases q with
    | none =>
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by have := hS.2.1; omega : 0 < (Finset.univ \ S).card)
      exact ⟨y, by simp [leftProj, (mem_sdiff.mp hy).2]⟩
    | some x => exact ⟨x.1, by simp [leftProj, x.2]⟩
  have hR_surj : Function.Surjective (rightProj S) := fun q => by
    cases q with
    | none =>
      obtain ⟨s, hs⟩ := hS_ne; exact ⟨s, by simp [rightProj, hs]⟩
    | some x => exact ⟨x.1, by simp [rightProj, x.2]⟩
  have hF1_m : MeetsThreeFourCuts B₁ F₁ := hmeets_pull (leftProj S) hL_surj
  have hF2_m : MeetsThreeFourCuts B₂ F₂ := hmeets_pull (rightProj S) hR_surj
  -- Core circuit-projection lemma for BOTH `leftProj S` and `rightProj S`:
  -- If `D ∈ factorCircuits G F` and `D₁ = G.projEdges (leftProj S) D` is nonempty, then `D₁ ∈ factorCircuits B₁ F₁`!
  -- Proof: `D = compEdges G F c` has `D₁ ⊆ F₁` and `∀ v, B₁.deg D₁ v = 0 ∨ B₁.deg D₁ v = 2`.
  -- Moreover, EVERY edge `e' ∈ D₁` is connected in `B₁.toSimpleGraph F₁` to every other edge `e'' ∈ D₁`!
  -- Wait: even simpler! Every `e' ∈ D₁` belongs to some `c₁` of `B₁.toSimpleGraph F₁`.
  -- Let `e' ∈ D₁` and `c₁ = (B₁.toSimpleGraph F₁).connectedComponentMk (B₁.u e')`.
  -- Any `e'' ∈ compEdges B₁ F₁ c₁` is reachable from `B₁.u e'` by a walk in `F₁`.
  -- By induction on a walk in `F₁`, every vertex `v` of `B₁` reachable from `B₁.u e'` in `F₁` has ALL its
  -- preimage endpoints in `c` (if `D ∩ G.edgesCut S = ∅`, the walk never visits `none`; if `D ∩ G.edgesCut S = F ∩ G.edgesCut S`,
  -- both edges at `none` belong to `D`, so passing through `none` STAYS in `c`!)!!
  have hproj_circuit_L : ∀ D ∈ factorCircuits G F, (G.projEdges (leftProj S) D).Nonempty →
      G.projEdges (leftProj S) D ∈ factorCircuits B₁ F₁ := by
    intro D hD hne
    rcases mem_image.mp hD with ⟨c, _, rfl⟩
    let D' := G.projEdges (leftProj S) (compEdges G F c)
    have hD_ev : compEdges G F c ∈ G.coset ∅ := compEdges_mem_coset_empty G hF_ev c
    have hcut_cases : (compEdges G F c ∩ G.edgesCut S).card = 0 ∨
        compEdges G F c ∩ G.edgesCut S = F ∩ G.edgesCut S := by
      have hev := heven_cut _ hD_ev
      have hsub : compEdges G F c ∩ G.edgesCut S ⊆ F ∩ G.edgesCut S :=
        Finset.inter_subset_inter_right (Finset.subset_iff.mpr fun e he => ((mem_compEdges_iff G F c e).mp he).1)
      have hle := Finset.card_le_card hsub
      rw [hF_cut2] at hle
      rcases hev with ⟨k, hk⟩
      by_cases h0 : k = 0
      · exact Or.inl (by omega)
      · exact Or.inr (Finset.eq_of_subset_of_card_le hsub (by rw [hF_cut2]; omega))
    obtain ⟨e₀, he₀⟩ := hne
    let c₁ := (B₁.toSimpleGraph F₁).connectedComponentMk (B₁.u e₀)
    have he₀D : e₀.1 ∈ compEdges G F c := (mem_filter.mp he₀).2
    have hD'_sub_F1 : D' ⊆ F₁ := fun e he =>
      mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff G F c e.1).mp (mem_filter.mp he).2).1⟩
    -- Key invariant: a vertex `q` of `B₁` is "in `c`" iff `B₁.deg D' q = 2`!
    -- Show `∀ e ∈ F₁, B₁.deg D' (B₁.u e) = 2 ↔ B₁.deg D' (B₁.v e) = 2` AND `e ∈ D' ↔ B₁.deg D' (B₁.u e) = 2`!
    have hdeg_D'_02 : ∀ q : Option {v : V // v ∈ S}, B₁.deg D' q = 0 ∨ B₁.deg D' q = 2 := by
      intro q
      cases q with
      | none =>
        rw [hdeg_L_none]
        rcases hcut_cases with h0 | heq
        · exact Or.inl h0
        · rw [heq, hF_cut2]; exact Or.inr rfl
      | some x =>
        rw [hdeg_L_some, deg_compEdges_eq]
        split_ifs
        · exact Or.inr (hF2 x.1)
        · exact Or.inl rfl
    have he_in_iff : ∀ e ∈ F₁, e ∈ D' ↔ B₁.deg D' (B₁.u e) = 2 := by
      intro e heF1
      have heF : e.1 ∈ F := (mem_filter.mp heF1).2
      have hdeg_le : ∀ q, B₁.deg D' q = 2 → ∀ x ∈ F₁, (B₁.u x = q ∨ B₁.v x = q) → x ∈ D' := by
        intro q hq x hxF1 hinc
        have hsub : (D'.filter fun y => B₁.u y = q ∨ B₁.v y = q) ⊆ (F₁.filter fun y => B₁.u y = q ∨ B₁.v y = q) :=
          Finset.filter_subset_filter _ hD'_sub_F1
        have heq := Finset.eq_of_subset_of_card_le hsub (by change B₁.deg F₁ q ≤ B₁.deg D' q; rw [hF1_2 q, hq])
        have hx_in : x ∈ D'.filter fun y => B₁.u y = q ∨ B₁.v y = q := heq.symm ▸ mem_filter.mpr ⟨hxF1, hinc⟩
        exact (mem_filter.mp hx_in).1
      constructor
      · intro heD'
        have hpos : 0 < B₁.deg D' (B₁.u e) := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heD', Or.inl rfl⟩⟩
        rcases hdeg_D'_02 (B₁.u e) with h0 | h2 <;> omega
      · intro h2; exact hdeg_le (B₁.u e) h2 e heF1 (Or.inl rfl)
    have hdeg_adj : ∀ {a b : Option {v : V // v ∈ S}}, (B₁.toSimpleGraph F₁).Adj a b →
        (B₁.deg D' a = 2 ↔ B₁.deg D' b = 2) := by
      intro a b ⟨e, heF1, hpair⟩
      have he_v : e ∈ D' ↔ B₁.deg D' (B₁.v e) = 2 := by
        have hdeg_le : ∀ q, B₁.deg D' q = 2 → ∀ x ∈ F₁, (B₁.u x = q ∨ B₁.v x = q) → x ∈ D' := by
          intro q hq x hxF1 hinc
          have hsub : (D'.filter fun y => B₁.u y = q ∨ B₁.v y = q) ⊆ (F₁.filter fun y => B₁.u y = q ∨ B₁.v y = q) :=
            Finset.filter_subset_filter _ hD'_sub_F1
          have heq := Finset.eq_of_subset_of_card_le hsub (by change B₁.deg F₁ q ≤ B₁.deg D' q; rw [hF1_2 q, hq])
          exact (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨hxF1, hinc⟩)).1
        constructor
        · intro heD'
          have hpos : 0 < B₁.deg D' (B₁.v e) := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heD', Or.inr rfl⟩⟩
          rcases hdeg_D'_02 (B₁.v e) with h0 | h2 <;> omega
        · intro h2; exact hdeg_le (B₁.v e) h2 e heF1 (Or.inr rfl)
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (he_in_iff e heF1).symm.trans he_v
      · exact he_v.symm.trans (he_in_iff e heF1)
    have hdeg_reach : ∀ {a b : Option {v : V // v ∈ S}}, (B₁.toSimpleGraph F₁).Reachable a b →
        (B₁.deg D' a = 2 ↔ B₁.deg D' b = 2) := by
      intro a b ⟨w⟩
      induction w with
      | nil => exact Iff.rfl
      | cons hadj _ ih => exact (hdeg_adj hadj).trans ih
    -- Show every `e ∈ D'` has `B₁.u e` reachable from `B₁.u e₀` in `B₁.toSimpleGraph F₁`!
    -- Wait: in `G`, `G.u e.1` is reachable from `G.u e₀.1` in `F` (both are in `c`)!
    -- Project that walk along `leftProj S`: every step in `F` either stays at `none` (both endpoints `∉ S`)
    -- OR becomes an edge of `F₁` in `B₁`! So `leftProj S (G.u e.1) = B₁.u e` is reachable from `B₁.u e₀` in `B₁.toSimpleGraph F₁`!!
    have hwalk_proj : ∀ {x y : V}, (G.toSimpleGraph F).Reachable x y →
        (B₁.toSimpleGraph F₁).Reachable (leftProj S x) (leftProj S y) := by
      intro x y ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b d hadj _ ih =>
        rcases hadj with ⟨e, heF, hpair⟩
        by_cases hcr : leftProj S a = leftProj S b
        · rwa [hcr]
        · have hcr_e : leftProj S (G.u e) ≠ leftProj S (G.v e) := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hcr
            · exact Ne.symm hcr
          have hadj1 : (B₁.toSimpleGraph F₁).Adj (leftProj S a) (leftProj S b) := by
            refine ⟨⟨e, hcr_e⟩, mem_filter.mpr ⟨mem_univ _, heF⟩, ?_⟩
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          exact hadj1.reachable.trans ih
    have hD'_eq : D' = compEdges B₁ F₁ c₁ := by
      ext e
      rw [mem_compEdges_iff]
      constructor
      · intro heD'
        refine ⟨hD'_sub_F1 heD', ?_⟩
        have hrG : (G.toSimpleGraph F).Reachable (G.u e₀.1) (G.u e.1) :=
          SimpleGraph.ConnectedComponent.exact
            (((mem_compEdges_iff G F c e₀.1).mp he₀D).2.trans
              ((mem_compEdges_iff G F c e.1).mp (mem_filter.mp heD').2).2.symm)
        exact SimpleGraph.ConnectedComponent.eq.mpr (hwalk_proj hrG).symm
      · rintro ⟨heF1, hcomp⟩
        have hr1 : (B₁.toSimpleGraph F₁).Reachable (B₁.u e₀) (B₁.u e) :=
          SimpleGraph.ConnectedComponent.exact hcomp.symm
        have h2₀ : B₁.deg D' (B₁.u e₀) = 2 := (he_in_iff e₀ (hD'_sub_F1 he₀)).mp he₀
        exact (he_in_iff e heF1).mpr ((hdeg_reach hr1).mp h2₀)
    change D' ∈ factorCircuits B₁ F₁
    rw [hD'_eq]
    exact mem_image_of_mem _ (mem_univ c₁)
  -- Identical proof for `rightProj S`!
  have hproj_circuit_R : ∀ D ∈ factorCircuits G F, (G.projEdges (rightProj S) D).Nonempty →
      G.projEdges (rightProj S) D ∈ factorCircuits B₂ F₂ := by
    intro D hD hne
    rcases mem_image.mp hD with ⟨c, _, rfl⟩
    let D' := G.projEdges (rightProj S) (compEdges G F c)
    have hD_ev : compEdges G F c ∈ G.coset ∅ := compEdges_mem_coset_empty G hF_ev c
    have hcut_cases : (compEdges G F c ∩ G.edgesCut S).card = 0 ∨
        compEdges G F c ∩ G.edgesCut S = F ∩ G.edgesCut S := by
      have hev := heven_cut _ hD_ev
      have hsub : compEdges G F c ∩ G.edgesCut S ⊆ F ∩ G.edgesCut S :=
        Finset.inter_subset_inter_right (Finset.subset_iff.mpr fun e he => ((mem_compEdges_iff G F c e).mp he).1)
      have hle := Finset.card_le_card hsub
      rw [hF_cut2] at hle
      rcases hev with ⟨k, hk⟩
      by_cases h0 : k = 0
      · exact Or.inl (by omega)
      · exact Or.inr (Finset.eq_of_subset_of_card_le hsub (by rw [hF_cut2]; omega))
    obtain ⟨e₀, he₀⟩ := hne
    let c₂ := (B₂.toSimpleGraph F₂).connectedComponentMk (B₂.u e₀)
    have he₀D : e₀.1 ∈ compEdges G F c := (mem_filter.mp he₀).2
    have hD'_sub_F2 : D' ⊆ F₂ := fun e he =>
      mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff G F c e.1).mp (mem_filter.mp he).2).1⟩
    have hdeg_D'_02 : ∀ q : Option {v : V // v ∉ S}, B₂.deg D' q = 0 ∨ B₂.deg D' q = 2 := by
      intro q
      cases q with
      | none =>
        rw [hdeg_R_none]
        rcases hcut_cases with h0 | heq
        · exact Or.inl h0
        · rw [heq, hF_cut2]; exact Or.inr rfl
      | some x =>
        rw [hdeg_R_some, deg_compEdges_eq]
        split_ifs
        · exact Or.inr (hF2 x.1)
        · exact Or.inl rfl
    have he_in_iff : ∀ e ∈ F₂, e ∈ D' ↔ B₂.deg D' (B₂.u e) = 2 := by
      intro e heF2
      have hdeg_le : ∀ q, B₂.deg D' q = 2 → ∀ x ∈ F₂, (B₂.u x = q ∨ B₂.v x = q) → x ∈ D' := by
        intro q hq x hxF2 hinc
        have hsub : (D'.filter fun y => B₂.u y = q ∨ B₂.v y = q) ⊆ (F₂.filter fun y => B₂.u y = q ∨ B₂.v y = q) :=
          Finset.filter_subset_filter _ hD'_sub_F2
        have heq := Finset.eq_of_subset_of_card_le hsub (by change B₂.deg F₂ q ≤ B₂.deg D' q; rw [hF2_2 q, hq])
        exact (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨hxF2, hinc⟩)).1
      constructor
      · intro heD'
        have hpos : 0 < B₂.deg D' (B₂.u e) := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heD', Or.inl rfl⟩⟩
        rcases hdeg_D'_02 (B₂.u e) with h0 | h2 <;> omega
      · intro h2; exact hdeg_le (B₂.u e) h2 e heF2 (Or.inl rfl)
    have hdeg_adj : ∀ {a b : Option {v : V // v ∉ S}}, (B₂.toSimpleGraph F₂).Adj a b →
        (B₂.deg D' a = 2 ↔ B₂.deg D' b = 2) := by
      intro a b ⟨e, heF2, hpair⟩
      have he_v : e ∈ D' ↔ B₂.deg D' (B₂.v e) = 2 := by
        have hdeg_le : ∀ q, B₂.deg D' q = 2 → ∀ x ∈ F₂, (B₂.u x = q ∨ B₂.v x = q) → x ∈ D' := by
          intro q hq x hxF2 hinc
          have hsub : (D'.filter fun y => B₂.u y = q ∨ B₂.v y = q) ⊆ (F₂.filter fun y => B₂.u y = q ∨ B₂.v y = q) :=
            Finset.filter_subset_filter _ hD'_sub_F2
          have heq := Finset.eq_of_subset_of_card_le hsub (by change B₂.deg F₂ q ≤ B₂.deg D' q; rw [hF2_2 q, hq])
          exact (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨hxF2, hinc⟩)).1
        constructor
        · intro heD'
          have hpos : 0 < B₂.deg D' (B₂.v e) := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heD', Or.inr rfl⟩⟩
          rcases hdeg_D'_02 (B₂.v e) with h0 | h2 <;> omega
        · intro h2; exact hdeg_le (B₂.v e) h2 e heF2 (Or.inr rfl)
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (he_in_iff e heF2).symm.trans he_v
      · exact he_v.symm.trans (he_in_iff e heF2)
    have hdeg_reach : ∀ {a b : Option {v : V // v ∉ S}}, (B₂.toSimpleGraph F₂).Reachable a b →
        (B₂.deg D' a = 2 ↔ B₂.deg D' b = 2) := by
      intro a b ⟨w⟩
      induction w with
      | nil => exact Iff.rfl
      | cons hadj _ ih => exact (hdeg_adj hadj).trans ih
    have hwalk_proj : ∀ {x y : V}, (G.toSimpleGraph F).Reachable x y →
        (B₂.toSimpleGraph F₂).Reachable (rightProj S x) (rightProj S y) := by
      intro x y ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b d hadj _ ih =>
        rcases hadj with ⟨e, heF, hpair⟩
        by_cases hcr : rightProj S a = rightProj S b
        · rwa [hcr]
        · have hcr_e : rightProj S (G.u e) ≠ rightProj S (G.v e) := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hcr
            · exact Ne.symm hcr
          have hadj2 : (B₂.toSimpleGraph F₂).Adj (rightProj S a) (rightProj S b) := by
            refine ⟨⟨e, hcr_e⟩, mem_filter.mpr ⟨mem_univ _, heF⟩, ?_⟩
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          exact hadj2.reachable.trans ih
    have hD'_eq : D' = compEdges B₂ F₂ c₂ := by
      ext e
      rw [mem_compEdges_iff]
      constructor
      · intro heD'
        refine ⟨hD'_sub_F2 heD', ?_⟩
        have hrG : (G.toSimpleGraph F).Reachable (G.u e₀.1) (G.u e.1) :=
          SimpleGraph.ConnectedComponent.exact
            (((mem_compEdges_iff G F c e₀.1).mp he₀D).2.trans
              ((mem_compEdges_iff G F c e.1).mp (mem_filter.mp heD').2).2.symm)
        exact SimpleGraph.ConnectedComponent.eq.mpr (hwalk_proj hrG).symm
      · rintro ⟨heF2, hcomp⟩
        have hr2 : (B₂.toSimpleGraph F₂).Reachable (B₂.u e₀) (B₂.u e) :=
          SimpleGraph.ConnectedComponent.exact hcomp.symm
        have h2₀ : B₂.deg D' (B₂.u e₀) = 2 := (he_in_iff e₀ (hD'_sub_F2 he₀)).mp he₀
        exact (he_in_iff e heF2).mpr ((hdeg_reach hr2).mp h2₀)
    change D' ∈ factorCircuits B₂ F₂
    rw [hD'_eq]
    exact mem_image_of_mem _ (mem_univ c₂)
  -- If BOTH `proj_L D` and `proj_R D` are nonempty, then `D` crosses `edgesCut S`, so `B₂.deg (proj_R D) none = 2`!
  have hboth_cap : ∀ D ∈ factorCircuits G F, (G.projEdges (leftProj S) D).Nonempty →
      (G.projEdges (rightProj S) D).Nonempty → B₂.deg (G.projEdges (rightProj S) D) none = 2 := by
    intro D hD ⟨eL, heL⟩ ⟨eR, heR⟩
    rcases mem_image.mp hD with ⟨c, _, rfl⟩
    have heLD : eL.1 ∈ compEdges G F c := (mem_filter.mp heL).2
    have heRD : eR.1 ∈ compEdges G F c := (mem_filter.mp heR).2
    have hL_inS : ∃ x ∈ G.compVerts F c, x ∈ S := by
      rcases (leftProj_cross_iff G S eL.1).mp eL.2 with hu | hv
      · exact ⟨G.u eL.1, mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff G F c eL.1).mp heLD).2⟩, hu⟩
      · exact ⟨G.v eL.1, mem_filter.mpr ⟨mem_univ _, compEdges_v_eq G F c heLD⟩, hv⟩
    have hR_outS : ∃ y ∈ G.compVerts F c, y ∉ S := by
      rcases (rightProj_cross_iff G S eR.1).mp eR.2 with hu | hv
      · exact ⟨G.u eR.1, mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff G F c eR.1).mp heRD).2⟩, hu⟩
      · exact ⟨G.v eR.1, mem_filter.mpr ⟨mem_univ _, compEdges_v_eq G F c heRD⟩, hv⟩
    obtain ⟨x, hx, hxS⟩ := hL_inS
    obtain ⟨y, hy, hyS⟩ := hR_outS
    have hr : (G.toSimpleGraph F).Reachable x y :=
      SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    -- Walk from `x ∈ S` to `y ∉ S` in `F` must cross `G.edgesCut S` via some edge of `compEdges G F c`!
    obtain ⟨w⟩ := hr
    have hcross_ex : ∃ e ∈ compEdges G F c, e ∈ G.edgesCut S := by
      suffices ∀ {a b : V}, (G.toSimpleGraph F).Walk a b →
          (G.toSimpleGraph F).connectedComponentMk a = c → a ∈ S → b ∉ S →
          ∃ e ∈ compEdges G F c, e ∈ G.edgesCut S from
        this w (mem_filter.mp hx).2 hxS hyS
      intro a b w'
      induction w' with
      | nil => intro _ ha hna; exact absurd ha hna
      | @cons a b d hadj _ ih =>
        intro hac haS hdnS
        by_cases hbS : b ∈ S
        · rcases hadj with ⟨e, heF, hpair⟩
          have hbc : (G.toSimpleGraph F).connectedComponentMk b = c :=
            (SimpleGraph.ConnectedComponent.eq.mpr
              (SimpleGraph.Adj.reachable (show (G.toSimpleGraph F).Adj a b from ⟨e, heF, hpair⟩)).symm).trans hac
          exact ih hbc hbS hdnS
        · rcases hadj with ⟨e, heF, hpair⟩
          have hbc : (G.toSimpleGraph F).connectedComponentMk b = c :=
            (SimpleGraph.ConnectedComponent.eq.mpr
              (SimpleGraph.Adj.reachable (show (G.toSimpleGraph F).Adj a b from ⟨e, heF, hpair⟩)).symm).trans hac
          refine ⟨e, (mem_compEdges_iff G F c e).mpr ⟨heF, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hac; exact hbc]
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨haS, hbS⟩
            · exact Or.inr ⟨hbS, haS⟩
    obtain ⟨e_cut, he_c, he_cut⟩ := hcross_ex
    rw [hdeg_R_none]
    have hev := heven_cut _ (compEdges_mem_coset_empty G hF_ev c)
    have hpos : 0 < (compEdges G F c ∩ G.edgesCut S).card :=
      Finset.card_pos.mpr ⟨e_cut, mem_inter.mpr ⟨he_c, he_cut⟩⟩
    have hle : (compEdges G F c ∩ G.edgesCut S).card ≤ 2 := by
      have hsub : compEdges G F c ∩ G.edgesCut S ⊆ F ∩ G.edgesCut S :=
        Finset.inter_subset_inter_right (Finset.subset_iff.mpr fun e he => ((mem_compEdges_iff G F c e).mp he).1)
      exact (Finset.card_le_card hsub).trans (le_of_eq hF_cut2)
    rcases hev with ⟨k, hk⟩; omega
  -- Surjectivity & injectivity of `proj_L` and `proj_R` on circuits:
  have hdisj_G := factorCircuits_pairwiseDisjoint G F
  have hdisj_B1 := factorCircuits_pairwiseDisjoint B₁ F₁
  have hdisj_B2 := factorCircuits_pairwiseDisjoint B₂ F₂
  refine ⟨hF1_2, hF1_m, hF2_2, hF2_m, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD
    refine ⟨fun hne => ⟨hproj_circuit_L D hD hne, fun x => hdeg_L_some D x⟩,
            fun hne => hproj_circuit_R D hD hne,
            fun hL hR => hboth_cap D hD hL hR⟩
  · ext D₁
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨D, ⟨hD, hne⟩, rfl⟩; exact hproj_circuit_L D hD hne
    · intro hD₁
      rcases mem_image.mp hD₁ with ⟨c₁, _, rfl⟩
      obtain ⟨e', he'⟩ := compEdges_nonempty B₁ hF1_2 c₁
      have heF : e'.1 ∈ F := (mem_filter.mp ((mem_compEdges_iff B₁ F₁ c₁ e').mp he').1).2
      let c := (G.toSimpleGraph F).connectedComponentMk (G.u e'.1)
      let D := compEdges G F c
      have hD : D ∈ factorCircuits G F := mem_image_of_mem _ (mem_univ c)
      have he'D : e' ∈ G.projEdges (leftProj S) D :=
        mem_filter.mpr ⟨mem_univ _, (mem_compEdges_iff G F c e'.1).mpr ⟨heF, rfl⟩⟩
      have hD'mem : G.projEdges (leftProj S) D ∈ factorCircuits B₁ F₁ :=
        hproj_circuit_L D hD ⟨e', he'D⟩
      have heq : G.projEdges (leftProj S) D = compEdges B₁ F₁ c₁ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj_B1 hD'mem hD₁ hne) he'D he'
      exact ⟨D, ⟨hD, ⟨e', he'D⟩⟩, heq⟩
  · intro D₁ hD₁ D₂ hD₂ ⟨e', he'⟩ heq
    have he1 : e'.1 ∈ D₁ := (mem_filter.mp he').2
    have he'2 : e' ∈ G.projEdges (leftProj S) D₂ := heq ▸ he'
    have he2 : e'.1 ∈ D₂ := (mem_filter.mp he'2).2
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj_G hD₁ hD₂ hne) he1 he2
  · ext D₂
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨D, ⟨hD, hne⟩, rfl⟩; exact hproj_circuit_R D hD hne
    · intro hD₂
      rcases mem_image.mp hD₂ with ⟨c₂, _, rfl⟩
      obtain ⟨e', he'⟩ := compEdges_nonempty B₂ hF2_2 c₂
      have heF : e'.1 ∈ F := (mem_filter.mp ((mem_compEdges_iff B₂ F₂ c₂ e').mp he').1).2
      let c := (G.toSimpleGraph F).connectedComponentMk (G.u e'.1)
      let D := compEdges G F c
      have hD : D ∈ factorCircuits G F := mem_image_of_mem _ (mem_univ c)
      have he'D : e' ∈ G.projEdges (rightProj S) D :=
        mem_filter.mpr ⟨mem_univ _, (mem_compEdges_iff G F c e'.1).mpr ⟨heF, rfl⟩⟩
      have hD'mem : G.projEdges (rightProj S) D ∈ factorCircuits B₂ F₂ :=
        hproj_circuit_R D hD ⟨e', he'D⟩
      have heq : G.projEdges (rightProj S) D = compEdges B₂ F₂ c₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj_B2 hD'mem hD₂ hne) he'D he'
      exact ⟨D, ⟨hD, ⟨e', he'D⟩⟩, heq⟩
  · intro D₁ hD₁ D₂ hD₂ ⟨e', he'⟩ heq
    have he1 : e'.1 ∈ D₁ := (mem_filter.mp he').2
    have he'2 : e' ∈ G.projEdges (rightProj S) D₂ := heq ▸ he'
    have he2 : e'.1 ∈ D₂ := (mem_filter.mp he'2).2
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj_G hD₁ hD₂ hne) he1 he2

/-- **Global Recursive Tree Trigger Function (`treeTrigger`, Sections 7.3 & 9.3):**
Defined recursively on `T : RootedBlockTree G o`. At a leaf block `(B, o)`, assigns `0` to the
cap circuit (if `isRoot = false`) and `blockTrigger B ...` to every other circuit. At a 3-cut
`split`, sums the left-child trigger and right-child trigger on the projected circuit (where at
most one term is nonzero because the unique crossing circuit is the cap circuit of `right`!). -/
noncomputable def treeTrigger.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Coset.Multigraph V E} {o : V}
    (T : RootedBlockTree G o) :
    Bool → IsRegular G 3 → IsKEdgeConnected G 3 → 4 ≤ Fintype.card V →
      (F : Finset E) → IsTwoFactor G F → MeetsThreeFourCuts G F → IsSplicedBlockFactor T F →
      Finset E → Finset E → ℚ :=
  RootedBlockTree.rec
    (motive := fun {V' E'} _ _ _ _ G' _ T' =>
      Bool → IsRegular G' 3 → IsKEdgeConnected G' 3 → 4 ≤ Fintype.card V' →
        (F : Finset E') → IsTwoFactor G' F → MeetsThreeFourCuts G' F → IsSplicedBlockFactor T' F →
        Finset E' → Finset E' → ℚ)
    (fun B o hmin isRoot _ _ hV4 F _ _ hSpl D U =>
      if isRoot = false ∧ B.deg D o = 2 then 0
      else blockTrigger B hmin hV4 o ⟨F, hSpl.1, hSpl.2.1, hSpl.2.2⟩ D U)
    (fun G _ S _ hS _ _ ihL ihR isRoot hreg h3 _ F hF2 hFm hSpl D U =>
      have hsp := split_factorCircuits_behavior G hS hF2 hFm
      (if (G.projEdges (leftProj S) D).Nonempty then
        ihL isRoot (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS)
          (leftBlock_card_ge_four G hreg hS) (G.projEdges (leftProj S) F)
          hsp.1 hsp.2.1 hSpl.1 (G.projEdges (leftProj S) D) (G.projEdges (leftProj S) U)
       else 0) +
      (if (G.projEdges (rightProj S) D).Nonempty then
        ihR false (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS)
          (rightBlock_card_ge_four G hreg hS) (G.projEdges (rightProj S) F)
          hsp.2.2.1 hsp.2.2.2.1 hSpl.2 (G.projEdges (rightProj S) D) (G.projEdges (rightProj S) U)
       else 0))
    T

/-- **Cap-Circuit Zero Property:** When `isRoot = false`, any circuit `D ∈ factorCircuits G F`
passing through the cap vertex `o` (`G.deg D o = 2`) has `treeTrigger = 0` identically! -/
lemma treeTrigger_cap_eq_zero.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Coset.Multigraph V E} {o : V}
    (T : RootedBlockTree G o) :
    ∀ (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) (hV4 : 4 ≤ Fintype.card V)
      (F : Finset E) (hF2 : IsTwoFactor G F) (hFm : MeetsThreeFourCuts G F)
      (hSpl : IsSplicedBlockFactor T F)
      (D : Finset E), D ∈ factorCircuits G F → G.deg D o = 2 →
      ∀ U : Finset E, treeTrigger T false hreg h3 hV4 F hF2 hFm hSpl D U = 0 := by
  induction T with
  | leaf B o hmin =>
    intro hreg h3 hV4 F hF2 hFm hSpl D _ hdo U
    change (if false = false ∧ B.deg D o = 2 then 0 else _) = 0
    rw [ite_eq_left ⟨rfl, hdo⟩]
  | split G o S ho hS left right ihL ihR =>
    intro hreg h3 hV4 F hF2 hFm hSpl D hD hdo U
    have hsp := split_factorCircuits_behavior G hS hF2 hFm
    have hD_info := hsp.2.2.2.2.1 D hD
    change (if (G.projEdges (leftProj S) D).Nonempty then
        treeTrigger left false (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS)
          (leftBlock_card_ge_four G hreg hS) (G.projEdges (leftProj S) F)
          hsp.1 hsp.2.1 hSpl.1 (G.projEdges (leftProj S) D) (G.projEdges (leftProj S) U) else 0) +
      (if (G.projEdges (rightProj S) D).Nonempty then
        treeTrigger right false (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS)
          (rightBlock_card_ge_four G hreg hS) (G.projEdges (rightProj S) F)
          hsp.2.2.1 hsp.2.2.2.1 hSpl.2 (G.projEdges (rightProj S) D) (G.projEdges (rightProj S) U) else 0) = 0
    have hL_ne : (G.projEdges (leftProj S) D).Nonempty := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < G.deg D o)
      obtain ⟨heD, hinc⟩ := mem_filter.mp he
      have hinS : G.u e ∈ S ∨ G.v e ∈ S := hinc.elim (fun h => Or.inl (h ▸ ho)) (fun h => Or.inr (h ▸ ho))
      exact ⟨⟨e, (leftProj_cross_iff G S e).mpr hinS⟩, mem_filter.mpr ⟨mem_univ _, heD⟩⟩
    have hL_info := hD_info.1 hL_ne
    have hL0 : treeTrigger left false (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS)
        (leftBlock_card_ge_four G hreg hS) (G.projEdges (leftProj S) F)
        hsp.1 hsp.2.1 hSpl.1 (G.projEdges (leftProj S) D) (G.projEdges (leftProj S) U) = 0 :=
      ihL _ _ _ _ _ _ _ _ hL_info.1 (by rw [hL_info.2 ⟨o, ho⟩, hdo]) _
    rw [ite_eq_left hL_ne, hL0, zero_add]
    by_cases hR_ne : (G.projEdges (rightProj S) D).Nonempty
    · rw [ite_eq_left hR_ne]
      exact ihR _ _ _ _ _ _ _ _ (hD_info.2.1 hR_ne) (hD_info.2.2 hL_ne hR_ne) _
    · rw [ite_eq_right hR_ne]

/-- **Split Reduction Identities:** At a `split`, if `proj_L D` is nonempty then `treeTrigger`
equals the LEFT child trigger (since the right child term is `0`!), and if `proj_L D = ∅`
and `proj_R D` is nonempty then `treeTrigger` equals the RIGHT child trigger! -/
lemma treeTrigger_split_eq_left.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Coset.Multigraph V E} {o : V} {S : Finset V} {ho : o ∈ S} {hS : IsProperThreeEdgeCut G S}
    (left : RootedBlockTree (leftBlock G S) (some ⟨o, ho⟩))
    (right : RootedBlockTree (rightBlock G S) none)
    (isRoot : Bool) (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) (hV4 : 4 ≤ Fintype.card V)
    (F : Finset E) (hF2 : IsTwoFactor G F) (hFm : MeetsThreeFourCuts G F)
    (hSpl : IsSplicedBlockFactor (RootedBlockTree.split G o S ho hS left right) F)
    (D : Finset E) (hD : D ∈ factorCircuits G F) (hL_ne : (G.projEdges (leftProj S) D).Nonempty)
    (U : Finset E) :
    have hsp := split_factorCircuits_behavior G hS hF2 hFm
    treeTrigger (RootedBlockTree.split G o S ho hS left right) isRoot hreg h3 hV4 F hF2 hFm hSpl D U =
      treeTrigger left isRoot (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS)
        (leftBlock_card_ge_four G hreg hS) (G.projEdges (leftProj S) F)
        hsp.1 hsp.2.1 hSpl.1 (G.projEdges (leftProj S) D) (G.projEdges (leftProj S) U) := by
  intro hsp
  have hD_info := hsp.2.2.2.2.1 D hD
  change (if (G.projEdges (leftProj S) D).Nonempty then
      treeTrigger left isRoot (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS)
        (leftBlock_card_ge_four G hreg hS) (G.projEdges (leftProj S) F)
        hsp.1 hsp.2.1 hSpl.1 (G.projEdges (leftProj S) D) (G.projEdges (leftProj S) U) else 0) +
    (if (G.projEdges (rightProj S) D).Nonempty then
      treeTrigger right false (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS)
        (rightBlock_card_ge_four G hreg hS) (G.projEdges (rightProj S) F)
        hsp.2.2.1 hsp.2.2.2.1 hSpl.2 (G.projEdges (rightProj S) D) (G.projEdges (rightProj S) U) else 0) = _
  rw [ite_eq_left hL_ne]
  have hR0 : (if (G.projEdges (rightProj S) D).Nonempty then
      treeTrigger right false (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS)
        (rightBlock_card_ge_four G hreg hS) (G.projEdges (rightProj S) F)
        hsp.2.2.1 hsp.2.2.2.1 hSpl.2 (G.projEdges (rightProj S) D) (G.projEdges (rightProj S) U) else 0) = 0 := by
    by_cases hR : (G.projEdges (rightProj S) D).Nonempty
    · rw [ite_eq_left hR]
      exact treeTrigger_cap_eq_zero right _ _ _ _ _ _ _ _ (hD_info.2.1 hR) (hD_info.2.2 hL_ne hR) _
    · rw [ite_eq_right hR]
  rw [hR0, add_zero]

lemma treeTrigger_split_eq_right.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Coset.Multigraph V E} {o : V} {S : Finset V} {ho : o ∈ S} {hS : IsProperThreeEdgeCut G S}
    (left : RootedBlockTree (leftBlock G S) (some ⟨o, ho⟩))
    (right : RootedBlockTree (rightBlock G S) none)
    (isRoot : Bool) (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) (hV4 : 4 ≤ Fintype.card V)
    (F : Finset E) (hF2 : IsTwoFactor G F) (hFm : MeetsThreeFourCuts G F)
    (hSpl : IsSplicedBlockFactor (RootedBlockTree.split G o S ho hS left right) F)
    (D : Finset E) (hL_emp : ¬ (G.projEdges (leftProj S) D).Nonempty)
    (hR_ne : (G.projEdges (rightProj S) D).Nonempty) (U : Finset E) :
    have hsp := split_factorCircuits_behavior G hS hF2 hFm
    treeTrigger (RootedBlockTree.split G o S ho hS left right) isRoot hreg h3 hV4 F hF2 hFm hSpl D U =
      treeTrigger right false (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS)
        (rightBlock_card_ge_four G hreg hS) (G.projEdges (rightProj S) F)
        hsp.2.2.1 hsp.2.2.2.1 hSpl.2 (G.projEdges (rightProj S) D) (G.projEdges (rightProj S) U) := by
  intro hsp
  change (if (G.projEdges (leftProj S) D).Nonempty then _ else 0) +
    (if (G.projEdges (rightProj S) D).Nonempty then
      treeTrigger right false (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS)
        (rightBlock_card_ge_four G hreg hS) (G.projEdges (rightProj S) F)
        hsp.2.2.1 hsp.2.2.2.1 hSpl.2 (G.projEdges (rightProj S) D) (G.projEdges (rightProj S) U) else 0) = _
  rw [ite_eq_right hL_emp, ite_eq_left hR_ne, zero_add]

/-- **Universal Bounds & `3/50` Trigger Marginal on `treeTrigger`:**
For EVERY circuit `D ∈ factorCircuits G F`:
1. `0 ≤ treeTrigger ... D U ≤ 1` for every `U ∈ G.coset ∅`;
2. `(∑ U ∈ G.coset ∅, treeTrigger ... D U) / |G.coset ∅| ≤ 3 / 50`! -/
theorem treeTrigger_bounds_and_avg.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Coset.Multigraph V E} {o : V}
    (T : RootedBlockTree G o) :
    ∀ (isRoot : Bool) (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) (hV4 : 4 ≤ Fintype.card V)
      (F : Finset E) (hF2 : IsTwoFactor G F) (hFm : MeetsThreeFourCuts G F)
      (hSpl : IsSplicedBlockFactor T F)
      (D : Finset E), D ∈ factorCircuits G F →
      (∀ U ∈ G.coset ∅,
        0 ≤ treeTrigger T isRoot hreg h3 hV4 F hF2 hFm hSpl D U ∧
        treeTrigger T isRoot hreg h3 hV4 F hF2 hFm hSpl D U ≤ 1) ∧
      (∑ U ∈ G.coset ∅, treeTrigger T isRoot hreg h3 hV4 F hF2 hFm hSpl D U) /
        ((G.coset ∅).card : ℚ) ≤ 3 / 50 := by
  induction T with
  | leaf B o hmin =>
    intro isRoot hreg h3 hV4 F hF2 hFm hSpl D _
    by_cases hcap : isRoot = false ∧ B.deg D o = 2
    · refine ⟨fun U _ => ?_, ?_⟩
      · change 0 ≤ (if isRoot = false ∧ B.deg D o = 2 then 0 else _) ∧
          (if isRoot = false ∧ B.deg D o = 2 then 0 else _) ≤ 1
        rw [ite_eq_left hcap]; norm_num
      · have h0 : ∑ U ∈ B.coset ∅, treeTrigger (RootedBlockTree.leaf B o hmin) isRoot hreg h3 hV4 F hF2 hFm hSpl D U = 0 :=
          Finset.sum_eq_zero fun U _ => by
            change (if isRoot = false ∧ B.deg D o = 2 then 0 else _) = 0
            rw [ite_eq_left hcap]
        rw [h0, zero_div]; norm_num
    · have heq : ∀ U, treeTrigger (RootedBlockTree.leaf B o hmin) isRoot hreg h3 hV4 F hF2 hFm hSpl D U =
          blockTrigger B hmin hV4 o ⟨F, hSpl.1, hSpl.2.1, hSpl.2.2⟩ D U := fun U => by
        change (if isRoot = false ∧ B.deg D o = 2 then 0 else _) = _
        rw [ite_eq_right hcap]
      refine ⟨fun U hU => by rw [heq U]; exact blockTrigger_bounds B hmin hV4 o ⟨F, hSpl.1, hSpl.2.1, hSpl.2.2⟩ D hU, ?_⟩
      rw [Finset.sum_congr rfl fun U _ => heq U]
      exact blockTrigger_avg_le B hmin hV4 o ⟨F, hSpl.1, hSpl.2.1, hSpl.2.2⟩ D
  | split G o S ho hS left right ihL ihR =>
    intro isRoot hreg h3 hV4 F hF2 hFm hSpl D hD
    have hsp := split_factorCircuits_behavior G hS hF2 hFm
    have hD_info := hsp.2.2.2.2.1 D hD
    by_cases hL_ne : (G.projEdges (leftProj S) D).Nonempty
    · have heq : ∀ U, treeTrigger (RootedBlockTree.split G o S ho hS left right) isRoot hreg h3 hV4 F hF2 hFm hSpl D U =
          treeTrigger left isRoot (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS)
            (leftBlock_card_ge_four G hreg hS) (G.projEdges (leftProj S) F)
            hsp.1 hsp.2.1 hSpl.1 (G.projEdges (leftProj S) D) (G.projEdges (leftProj S) U) :=
        fun U => treeTrigger_split_eq_left left right isRoot hreg h3 hV4 F hF2 hFm hSpl D hD hL_ne U
      have hih := ihL isRoot (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS)
        (leftBlock_card_ge_four G hreg hS) (G.projEdges (leftProj S) F)
        hsp.1 hsp.2.1 hSpl.1 (G.projEdges (leftProj S) D) (hD_info.1 hL_ne).1
      refine ⟨fun U hU => by rw [heq U]; exact hih.1 _ (G.projEdges_mem_coset_empty (leftProj S) hU), ?_⟩
      rw [Finset.sum_congr rfl fun U _ => heq U]
      change (∑ U ∈ G.coset ∅, treeTrigger left isRoot (leftBlock_regular hreg hS)
          (leftBlock_three_edge_connected h3 hS) (leftBlock_card_ge_four G hreg hS)
          (G.projEdges (leftProj S) F) hsp.1 hsp.2.1 hSpl.1 (G.projEdges (leftProj S) D)
          (G.proj (leftProj S) U)) / ((G.coset ∅).card : ℚ) ≤ 3 / 50
      rw [avg_proj_eq G (leftProj_connectedPartition G h3 hS)]
      exact hih.2
    · have hR_ne : (G.projEdges (rightProj S) D).Nonempty := by
        rcases mem_image.mp hD with ⟨c, _, rfl⟩
        obtain ⟨e, he⟩ := compEdges_nonempty G hF2 c
        have hnotS : ¬ (G.u e ∈ S ∨ G.v e ∈ S) := fun hinS =>
          hL_ne ⟨⟨e, (leftProj_cross_iff G S e).mpr hinS⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩
        push Not at hnotS
        exact ⟨⟨e, (rightProj_cross_iff G S e).mpr (Or.inl hnotS.1)⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩
      have heq : ∀ U, treeTrigger (RootedBlockTree.split G o S ho hS left right) isRoot hreg h3 hV4 F hF2 hFm hSpl D U =
          treeTrigger right false (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS)
            (rightBlock_card_ge_four G hreg hS) (G.projEdges (rightProj S) F)
            hsp.2.2.1 hsp.2.2.2.1 hSpl.2 (G.projEdges (rightProj S) D) (G.projEdges (rightProj S) U) :=
        fun U => treeTrigger_split_eq_right left right isRoot hreg h3 hV4 F hF2 hFm hSpl D hL_ne hR_ne U
      have hih := ihR false (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS)
        (rightBlock_card_ge_four G hreg hS) (G.projEdges (rightProj S) F)
        hsp.2.2.1 hsp.2.2.2.1 hSpl.2 (G.projEdges (rightProj S) D) (hD_info.2.1 hR_ne)
      refine ⟨fun U hU => by rw [heq U]; exact hih.1 _ (G.projEdges_mem_coset_empty (rightProj S) hU), ?_⟩
      rw [Finset.sum_congr rfl fun U _ => heq U]
      change (∑ U ∈ G.coset ∅, treeTrigger right false (rightBlock_regular hreg hS)
          (rightBlock_three_edge_connected h3 hS) (rightBlock_card_ge_four G hreg hS)
          (G.projEdges (rightProj S) F) hsp.2.2.1 hsp.2.2.2.1 hSpl.2 (G.projEdges (rightProj S) D)
          (G.proj (rightProj S) U)) / ((G.coset ∅).card : ℚ) ≤ 3 / 50
      rw [avg_proj_eq G (rightProj_connectedPartition G h3 hS)]
      exact hih.2

/-- **Tree Descent Invariant (`TreeDescentData`):**
Tracks the exact projection from the global graph `(G₀, F₀, p₀, μ₀)` down to ANY node
`(G, o, T, isRoot, F, μ)` of the rooted block decomposition tree! -/
structure TreeDescentData.{u}
    {V₀ E₀ V E : Type u} [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E₀]
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G₀ : Coset.Multigraph V₀ E₀) (F₀ : Finset E₀) (p₀ : Finset E₀ → Finset E₀ → ℚ)
    (G : Coset.Multigraph V E) (o : V) (T : RootedBlockTree G o)
    (isRoot : Bool) (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) (hV4 : 4 ≤ Fintype.card V)
    (F : Finset E) (hF2 : IsTwoFactor G F) (hFm : MeetsThreeFourCuts G F)
    (hSpl : IsSplicedBlockFactor T F) (μ : Finset E → ℚ) where
  Φ : V₀ → V
  hΦcp : G₀.ConnectedPartition Φ
  eΦ : E ≃ G₀.crossEdge Φ
  heΦ_u : ∀ e : E, Φ (G₀.u (eΦ e).1) = G.u e
  heΦ_v : ∀ e : E, Φ (G₀.v (eΦ e).1) = G.v e
  hF_eq : (Finset.univ.filter fun e : E => (eΦ e).1 ∈ F₀) = F
  hμ_eq : ∀ f : Finset E → ℚ,
    ∑ A ∈ G.coset ∅, μ A * f A =
      ∑ A₀ ∈ G₀.coset ∅, mixtureLaw G₀ (factorCircuits G₀ F₀) p₀ F₀ A₀ *
        f (Finset.univ.filter fun e : E => (eΦ e).1 ∈ A₀)
  hcirc_img : ((factorCircuits G₀ F₀).filter fun D₀ =>
      (Finset.univ.filter fun e : E => (eΦ e).1 ∈ D₀).Nonempty).image
      (fun D₀ => Finset.univ.filter fun e : E => (eΦ e).1 ∈ D₀) = factorCircuits G F
  hcirc_inj : ∀ D₁ ∈ factorCircuits G₀ F₀, ∀ D₂ ∈ factorCircuits G₀ F₀,
    (Finset.univ.filter fun e : E => (eΦ e).1 ∈ D₁).Nonempty →
    (Finset.univ.filter fun e : E => (eΦ e).1 ∈ D₁) =
    (Finset.univ.filter fun e : E => (eΦ e).1 ∈ D₂) → D₁ = D₂
  hloc : ∀ D₀ ∈ factorCircuits G₀ F₀,
    let D := Finset.univ.filter fun e : E => (eΦ e).1 ∈ D₀
    D.Nonempty → (isRoot = true ∨ G.deg D o ≠ 2) →
    ∀ U₀ : Finset E₀, p₀ D₀ U₀ =
      treeTrigger T isRoot hreg h3 hV4 F hF2 hFm hSpl D
        (Finset.univ.filter fun e : E => (eΦ e).1 ∈ U₀)
  hcap : ∀ D₀ ∈ factorCircuits G₀ F₀,
    let D := Finset.univ.filter fun e : E => (eΦ e).1 ∈ D₀
    D.Nonempty → isRoot = false → G.deg D o = 2 →
    ∀ U₁ U₂ : Finset E₀,
      U₁ \ G₀.edgesIn (Finset.univ.filter fun v : V₀ => Φ v ≠ o) =
      U₂ \ G₀.edgesIn (Finset.univ.filter fun v : V₀ => Φ v ≠ o) →
      p₀ D₀ U₁ = p₀ D₀ U₂

/-- Base case: `TreeDescentData` at the root `(G₀, ρ, T₀, isRoot = true)`. -/
noncomputable def treeDescent_root.{u}
    {V₀ E₀ : Type u} [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E₀]
    (G₀ : Coset.Multigraph V₀ E₀) (ρ : V₀) (T₀ : RootedBlockTree G₀ ρ)
    (hreg : IsRegular G₀ 3) (h3 : IsKEdgeConnected G₀ 3) (hV4 : 4 ≤ Fintype.card V₀)
    (F₀ : Finset E₀) (hF2 : IsTwoFactor G₀ F₀) (hFm : MeetsThreeFourCuts G₀ F₀)
    (hSpl : IsSplicedBlockFactor T₀ F₀) :
    let p₀ := treeTrigger T₀ true hreg h3 hV4 F₀ hF2 hFm hSpl
    TreeDescentData G₀ F₀ p₀ G₀ ρ T₀ true hreg h3 hV4 F₀ hF2 hFm hSpl
      (mixtureLaw G₀ (factorCircuits G₀ F₀) p₀ F₀) where
  Φ := id
  hΦcp := ⟨Function.surjective_id, fun q x hx y hy => by
    have hx' : x = q := (mem_filter.mp hx).2
    have hy' : y = q := (mem_filter.mp hy).2
    rw [hx', hy']⟩
  eΦ :=
    { toFun := fun e => ⟨e, G₀.loopless e⟩
      invFun := fun e => e.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  heΦ_u := fun _ => rfl
  heΦ_v := fun _ => rfl
  hF_eq := by ext e; simp
  hμ_eq := fun f => Finset.sum_congr rfl fun A₀ _ => by congr 1; congr 1; ext e; simp
  hcirc_img := by
    ext D; simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨D₀, ⟨hD₀, _⟩, hEq⟩
      have h1 : D₀ = D := by
        rw [← hEq]; ext e; simp
      rwa [← h1]
    · intro hD
      have hne : D.Nonempty := by
        rcases mem_image.mp hD with ⟨c, _, rfl⟩
        exact compEdges_nonempty G₀ hF2 c
      have h1 : (Finset.univ.filter fun e : E₀ =>
          (({ toFun := fun e => ⟨e, G₀.loopless e⟩, invFun := fun e => e.1,
              left_inv := fun _ => rfl, right_inv := fun ⟨_, _⟩ => rfl } : E₀ ≃ G₀.crossEdge id) e).1 ∈ D) = D := by
        ext e; simp
      exact ⟨D, ⟨hD, h1.symm ▸ hne⟩, h1⟩
  hcirc_inj := fun D₁ _ D₂ _ _ hEq => by
    have h1 : (Finset.univ.filter fun e : E₀ => e ∈ D₁) = D₁ := by ext e; simp
    have h2 : (Finset.univ.filter fun e : E₀ => e ∈ D₂) = D₂ := by ext e; simp
    simpa [h1, h2] using hEq
  hloc := fun D₀ _ _ _ U₀ => by
    have h1 : (Finset.univ.filter fun e : E₀ => e ∈ D₀) = D₀ := by ext e; simp
    have h2 : (Finset.univ.filter fun e : E₀ => e ∈ U₀) = U₀ := by ext e; simp
    simp [h1, h2]
  hcap := fun _ _ _ hF _ _ _ _ => absurd hF Bool.false_ne_true.symm

/-- Left-child descent step along `split G o S ho hS left right`. -/
noncomputable def treeDescent_left.{u}
    {V₀ E₀ V E : Type u} [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E₀]
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G₀ : Coset.Multigraph V₀ E₀} {F₀ : Finset E₀} {p₀ : Finset E₀ → Finset E₀ → ℚ}
    {G : Coset.Multigraph V E} {o : V} {S : Finset V} {ho : o ∈ S} {hS : IsProperThreeEdgeCut G S}
    (left : RootedBlockTree (leftBlock G S) (some ⟨o, ho⟩))
    (right : RootedBlockTree (rightBlock G S) none)
    {isRoot : Bool} {hreg : IsRegular G 3} {h3 : IsKEdgeConnected G 3} {hV4 : 4 ≤ Fintype.card V}
    {F : Finset E} {hF2 : IsTwoFactor G F} {hFm : MeetsThreeFourCuts G F}
    {hSpl : IsSplicedBlockFactor (RootedBlockTree.split G o S ho hS left right) F}
    {μ : Finset E → ℚ}
    (td : TreeDescentData G₀ F₀ p₀ G o (RootedBlockTree.split G o S ho hS left right)
      isRoot hreg h3 hV4 F hF2 hFm hSpl μ) :
    have hsp := split_factorCircuits_behavior G hS hF2 hFm
    TreeDescentData G₀ F₀ p₀ (leftBlock G S) (some ⟨o, ho⟩) left
      isRoot (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS)
      (leftBlock_card_ge_four G hreg hS) (G.projEdges (leftProj S) F)
      hsp.1 hsp.2.1 hSpl.1 (projDist G (leftProj S) μ) := by
  intro hsp
  let Φ₁ : V₀ → Option {x : V // x ∈ S} := leftProj S ∘ td.Φ
  have hΦ₁cp : G₀.ConnectedPartition Φ₁ :=
    GroupExpansion.connectedPartition_comp G₀ G td.Φ (leftProj S) td.hΦcp
      (leftProj_connectedPartition G h3 hS) td.eΦ td.heΦ_u td.heΦ_v
  let eΦ₁ : G.crossEdge (leftProj S) ≃ G₀.crossEdge Φ₁ :=
    { toFun := fun e => ⟨(td.eΦ e.1).1, by
        change leftProj S (td.Φ (G₀.u (td.eΦ e.1).1)) ≠ leftProj S (td.Φ (G₀.v (td.eΦ e.1).1))
        rw [td.heΦ_u, td.heΦ_v]; exact e.2⟩
      invFun := fun e =>
        have hcr0 : td.Φ (G₀.u e.1) ≠ td.Φ (G₀.v e.1) := fun h => e.2 (congrArg (leftProj S) h)
        let eG := td.eΦ.symm ⟨e.1, hcr0⟩
        ⟨eG, by
          have hu := td.heΦ_u eG; have hv := td.heΦ_v eG
          simp only [eG, Equiv.apply_symm_apply] at hu hv
          rw [← hu, ← hv]; exact e.2⟩
      left_inv := fun e => Subtype.ext (by
        dsimp only; convert td.eΦ.symm_apply_apply e.1)
      right_inv := fun e => Subtype.ext (by
        dsimp only; exact congrArg Subtype.val (td.eΦ.apply_symm_apply _)) }
  have hproj_comp : ∀ A₀ : Finset E₀,
      (Finset.univ.filter fun e : G.crossEdge (leftProj S) => (eΦ₁ e).1 ∈ A₀) =
      G.projEdges (leftProj S) (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ A₀) := by
    intro A₀; ext e; simp [Coset.Multigraph.projEdges, eΦ₁]
  refine
    { Φ := Φ₁
      hΦcp := hΦ₁cp
      eΦ := eΦ₁
      heΦ_u := fun e => by
        change leftProj S (td.Φ (G₀.u (td.eΦ e.1).1)) = leftProj S (G.u e.1)
        rw [td.heΦ_u]
      heΦ_v := fun e => by
        change leftProj S (td.Φ (G₀.v (td.eΦ e.1).1)) = leftProj S (G.v e.1)
        rw [td.heΦ_v]
      hF_eq := by rw [hproj_comp, td.hF_eq]
      hμ_eq := fun f => by
        change ∑ A ∈ (G.quotientGraph (leftProj S)).coset ∅, projDist G (leftProj S) μ A * f A = _
        rw [projDist_expectation_rat, td.hμ_eq (fun A => f (G.projEdges (leftProj S) A))]
        refine Finset.sum_congr rfl fun A₀ _ => by rw [hproj_comp]
      hcirc_img := ?_
      hcirc_inj := ?_
      hloc := ?_
      hcap := ?_ }
  · -- `hcirc_img`
    ext D₁
    simp only [hproj_comp, mem_image, mem_filter]
    constructor
    · rintro ⟨D₀, ⟨hD₀, hne₁⟩, rfl⟩
      have hneG : (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₀).Nonempty := by
        obtain ⟨e, he⟩ := hne₁; exact ⟨e.1, (mem_filter.mp he).2⟩
      have hDG : (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₀) ∈ factorCircuits G F := by
        rw [← td.hcirc_img]; exact mem_image.mpr ⟨D₀, mem_filter.mpr ⟨hD₀, hneG⟩, rfl⟩
      exact (hsp.2.2.2.2.1 _ hDG).1 hne₁ |>.1
    · intro hD₁
      rw [← hsp.2.2.2.2.2.1] at hD₁
      rcases mem_image.mp hD₁ with ⟨D, hDf, rfl⟩
      obtain ⟨hDG, hneL⟩ := mem_filter.mp hDf
      rw [← td.hcirc_img] at hDG
      rcases mem_image.mp hDG with ⟨D₀, hD₀f, rfl⟩
      exact ⟨D₀, ⟨(mem_filter.mp hD₀f).1, hneL⟩, rfl⟩
  · -- `hcirc_inj`
    intro D₁ hD₁ D₂ hD₂ hne₁ hEq
    rw [hproj_comp] at hne₁ hEq
    rw [hproj_comp] at hEq
    have hneG₁ : (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₁).Nonempty := by
      obtain ⟨e, he⟩ := hne₁; exact ⟨e.1, (mem_filter.mp he).2⟩
    have hneG₂ : (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₂).Nonempty := by
      obtain ⟨e, he⟩ := hne₁
      have he2 : e ∈ G.projEdges (leftProj S) (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₂) := hEq ▸ he
      exact ⟨e.1, (mem_filter.mp he2).2⟩
    have hG₁ : (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₁) ∈ factorCircuits G F := by
      rw [← td.hcirc_img]; exact mem_image.mpr ⟨D₁, mem_filter.mpr ⟨hD₁, hneG₁⟩, rfl⟩
    have hG₂ : (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₂) ∈ factorCircuits G F := by
      rw [← td.hcirc_img]; exact mem_image.mpr ⟨D₂, mem_filter.mpr ⟨hD₂, hneG₂⟩, rfl⟩
    have hEqG := hsp.2.2.2.2.2.2.1 _ hG₁ _ hG₂ hne₁ hEq
    exact td.hcirc_inj D₁ hD₁ D₂ hD₂ hneG₁ hEqG
  · -- `hloc`
    intro D₀ hD₀ D₁ hne₁ hor U₀
    dsimp only [D₁] at hne₁ hor ⊢
    rw [hproj_comp] at hne₁ hor ⊢
    let D := Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₀
    have hneG : D.Nonempty := by obtain ⟨e, he⟩ := hne₁; exact ⟨e.1, (mem_filter.mp he).2⟩
    have hDG : D ∈ factorCircuits G F := by
      rw [← td.hcirc_img]; exact mem_image.mpr ⟨D₀, mem_filter.mpr ⟨hD₀, hneG⟩, rfl⟩
    have hdeg_eq : (leftBlock G S).deg (G.projEdges (leftProj S) D) (some ⟨o, ho⟩) = G.deg D o :=
      (hsp.2.2.2.2.1 D hDG).1 hne₁ |>.2 ⟨o, ho⟩
    have horG : isRoot = true ∨ G.deg D o ≠ 2 := by rwa [← hdeg_eq]
    rw [td.hloc D₀ hD₀ hneG horG U₀,
      treeTrigger_split_eq_left left right isRoot hreg h3 hV4 F hF2 hFm hSpl D hDG hne₁,
      hproj_comp]
  · -- `hcap`
    intro D₀ hD₀ D₁ hne₁ hF hdeg₁ U₁ U₂ hUeq
    dsimp only [D₁] at hne₁ hdeg₁
    rw [hproj_comp] at hne₁ hdeg₁
    let D := Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₀
    have hneG : D.Nonempty := by obtain ⟨e, he⟩ := hne₁; exact ⟨e.1, (mem_filter.mp he).2⟩
    have hDG : D ∈ factorCircuits G F := by
      rw [← td.hcirc_img]; exact mem_image.mpr ⟨D₀, mem_filter.mpr ⟨hD₀, hneG⟩, rfl⟩
    have hdegG : G.deg D o = 2 := by
      rw [← ((hsp.2.2.2.2.1 D hDG).1 hne₁).2 ⟨o, ho⟩]; exact hdeg₁
    have hset_eq : (Finset.univ.filter fun v : V₀ => Φ₁ v ≠ some ⟨o, ho⟩) =
        (Finset.univ.filter fun v : V₀ => td.Φ v ≠ o) := by
      ext v; simp only [mem_filter, mem_univ, true_and, Φ₁, Function.comp_apply]
      unfold leftProj
      split_ifs with hv
      · constructor
        · intro h hEq; exact h (by congr 1; exact Subtype.ext hEq)
        · intro h hEq; exact h (congrArg Subtype.val (Option.some.inj hEq))
      · exact ⟨fun _ hEq => hv (hEq.symm ▸ ho), fun _ hEq => nomatch hEq⟩
    rw [hset_eq] at hUeq
    exact td.hcap D₀ hD₀ hneG hF hdegG U₁ U₂ hUeq

/-- Right-child descent step along `split G o S ho hS left right`. -/
noncomputable def treeDescent_right.{u}
    {V₀ E₀ V E : Type u} [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E₀]
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G₀ : Coset.Multigraph V₀ E₀} {F₀ : Finset E₀} {p₀ : Finset E₀ → Finset E₀ → ℚ}
    {G : Coset.Multigraph V E} {o : V} {S : Finset V} {ho : o ∈ S} {hS : IsProperThreeEdgeCut G S}
    (left : RootedBlockTree (leftBlock G S) (some ⟨o, ho⟩))
    (right : RootedBlockTree (rightBlock G S) none)
    {isRoot : Bool} {hreg : IsRegular G 3} {h3 : IsKEdgeConnected G 3} {hV4 : 4 ≤ Fintype.card V}
    {F : Finset E} {hF2 : IsTwoFactor G F} {hFm : MeetsThreeFourCuts G F}
    {hSpl : IsSplicedBlockFactor (RootedBlockTree.split G o S ho hS left right) F}
    {μ : Finset E → ℚ}
    (td : TreeDescentData G₀ F₀ p₀ G o (RootedBlockTree.split G o S ho hS left right)
      isRoot hreg h3 hV4 F hF2 hFm hSpl μ) :
    have hsp := split_factorCircuits_behavior G hS hF2 hFm
    TreeDescentData G₀ F₀ p₀ (rightBlock G S) none right
      false (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS)
      (rightBlock_card_ge_four G hreg hS) (G.projEdges (rightProj S) F)
      hsp.2.2.1 hsp.2.2.2.1 hSpl.2 (projDist G (rightProj S) μ) := by
  intro hsp
  let Φ₂ : V₀ → Option {x : V // x ∉ S} := rightProj S ∘ td.Φ
  have hΦ₂cp : G₀.ConnectedPartition Φ₂ :=
    GroupExpansion.connectedPartition_comp G₀ G td.Φ (rightProj S) td.hΦcp
      (rightProj_connectedPartition G h3 hS) td.eΦ td.heΦ_u td.heΦ_v
  let eΦ₂ : G.crossEdge (rightProj S) ≃ G₀.crossEdge Φ₂ :=
    { toFun := fun e => ⟨(td.eΦ e.1).1, by
        change rightProj S (td.Φ (G₀.u (td.eΦ e.1).1)) ≠ rightProj S (td.Φ (G₀.v (td.eΦ e.1).1))
        rw [td.heΦ_u, td.heΦ_v]; exact e.2⟩
      invFun := fun e =>
        have hcr0 : td.Φ (G₀.u e.1) ≠ td.Φ (G₀.v e.1) := fun h => e.2 (congrArg (rightProj S) h)
        let eG := td.eΦ.symm ⟨e.1, hcr0⟩
        ⟨eG, by
          have hu := td.heΦ_u eG; have hv := td.heΦ_v eG
          simp only [eG, Equiv.apply_symm_apply] at hu hv
          rw [← hu, ← hv]; exact e.2⟩
      left_inv := fun e => Subtype.ext (by
        dsimp only; convert td.eΦ.symm_apply_apply e.1)
      right_inv := fun e => Subtype.ext (by
        dsimp only; exact congrArg Subtype.val (td.eΦ.apply_symm_apply _)) }
  have hproj_comp : ∀ A₀ : Finset E₀,
      (Finset.univ.filter fun e : G.crossEdge (rightProj S) => (eΦ₂ e).1 ∈ A₀) =
      G.projEdges (rightProj S) (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ A₀) := by
    intro A₀; ext e; simp [Coset.Multigraph.projEdges, eΦ₂]
  refine
    { Φ := Φ₂
      hΦcp := hΦ₂cp
      eΦ := eΦ₂
      heΦ_u := fun e => by
        change rightProj S (td.Φ (G₀.u (td.eΦ e.1).1)) = rightProj S (G.u e.1)
        rw [td.heΦ_u]
      heΦ_v := fun e => by
        change rightProj S (td.Φ (G₀.v (td.eΦ e.1).1)) = rightProj S (G.v e.1)
        rw [td.heΦ_v]
      hF_eq := by rw [hproj_comp, td.hF_eq]
      hμ_eq := fun f => by
        change ∑ A ∈ (G.quotientGraph (rightProj S)).coset ∅, projDist G (rightProj S) μ A * f A = _
        rw [projDist_expectation_rat, td.hμ_eq (fun A => f (G.projEdges (rightProj S) A))]
        refine Finset.sum_congr rfl fun A₀ _ => by rw [hproj_comp]
      hcirc_img := ?_
      hcirc_inj := ?_
      hloc := ?_
      hcap := ?_ }
  · -- `hcirc_img`
    ext D₂
    simp only [hproj_comp, mem_image, mem_filter]
    constructor
    · rintro ⟨D₀, ⟨hD₀, hne₂⟩, rfl⟩
      have hneG : (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₀).Nonempty := by
        obtain ⟨e, he⟩ := hne₂; exact ⟨e.1, (mem_filter.mp he).2⟩
      have hDG : (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₀) ∈ factorCircuits G F := by
        rw [← td.hcirc_img]; exact mem_image.mpr ⟨D₀, mem_filter.mpr ⟨hD₀, hneG⟩, rfl⟩
      exact (hsp.2.2.2.2.1 _ hDG).2.1 hne₂
    · intro hD₂
      rw [← hsp.2.2.2.2.2.2.2.1] at hD₂
      rcases mem_image.mp hD₂ with ⟨D, hDf, rfl⟩
      obtain ⟨hDG, hneR⟩ := mem_filter.mp hDf
      rw [← td.hcirc_img] at hDG
      rcases mem_image.mp hDG with ⟨D₀, hD₀f, rfl⟩
      exact ⟨D₀, ⟨(mem_filter.mp hD₀f).1, hneR⟩, rfl⟩
  · -- `hcirc_inj`
    intro D₁ hD₁ D₂ hD₂ hne₂ hEq
    rw [hproj_comp] at hne₂ hEq
    rw [hproj_comp] at hEq
    have hneG₁ : (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₁).Nonempty := by
      obtain ⟨e, he⟩ := hne₂; exact ⟨e.1, (mem_filter.mp he).2⟩
    have hneG₂ : (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₂).Nonempty := by
      obtain ⟨e, he⟩ := hne₂
      have he2 : e ∈ G.projEdges (rightProj S) (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₂) := hEq ▸ he
      exact ⟨e.1, (mem_filter.mp he2).2⟩
    have hG₁ : (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₁) ∈ factorCircuits G F := by
      rw [← td.hcirc_img]; exact mem_image.mpr ⟨D₁, mem_filter.mpr ⟨hD₁, hneG₁⟩, rfl⟩
    have hG₂ : (Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₂) ∈ factorCircuits G F := by
      rw [← td.hcirc_img]; exact mem_image.mpr ⟨D₂, mem_filter.mpr ⟨hD₂, hneG₂⟩, rfl⟩
    have hEqG := hsp.2.2.2.2.2.2.2.2 _ hG₁ _ hG₂ hne₂ hEq
    exact td.hcirc_inj D₁ hD₁ D₂ hD₂ hneG₁ hEqG
  · -- `hloc`: `D₂` avoids cap `none`, so `proj_L D = ∅` and `G.deg D o = 0 ≠ 2`!
    intro D₀ hD₀ D₂ hne₂ hor U₀
    dsimp only [D₂] at hne₂ hor ⊢
    rw [hproj_comp] at hne₂ hor ⊢
    let D := Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₀
    have hneG : D.Nonempty := by obtain ⟨e, he⟩ := hne₂; exact ⟨e.1, (mem_filter.mp he).2⟩
    have hDG : D ∈ factorCircuits G F := by
      rw [← td.hcirc_img]; exact mem_image.mpr ⟨D₀, mem_filter.mpr ⟨hD₀, hneG⟩, rfl⟩
    have hdeg_ne2 : (rightBlock G S).deg (G.projEdges (rightProj S) D) none ≠ 2 :=
      hor.resolve_left Bool.false_ne_true
    have hL_emp : ¬ (G.projEdges (leftProj S) D).Nonempty := fun hL_ne =>
      hdeg_ne2 ((hsp.2.2.2.2.1 D hDG).2.2 hL_ne hne₂)
    have hdo_ne2 : G.deg D o ≠ 2 := by
      intro hdo2
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < G.deg D o)
      obtain ⟨heD, hinc⟩ := mem_filter.mp he
      have hinS : G.u e ∈ S ∨ G.v e ∈ S := hinc.elim (fun h => Or.inl (h ▸ ho)) (fun h => Or.inr (h ▸ ho))
      exact hL_emp ⟨⟨e, (leftProj_cross_iff G S e).mpr hinS⟩, mem_filter.mpr ⟨mem_univ _, heD⟩⟩
    rw [td.hloc D₀ hD₀ hneG (Or.inr hdo_ne2) U₀,
      treeTrigger_split_eq_right left right isRoot hreg h3 hV4 F hF2 hFm hSpl D hL_emp hne₂,
      hproj_comp]
  · -- `hcap`: `D₂` passes through cap `none`, so `p₀ D₀` reads NO edge of `G₀.edgesIn {v | Φ₂ v ≠ none}`!
    intro D₀ hD₀ D₂ hne₂ _ hdeg₂ U₁ U₂ hUeq
    dsimp only [D₂] at hne₂ hdeg₂
    rw [hproj_comp] at hne₂ hdeg₂
    let D := Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ D₀
    have hneG : D.Nonempty := by obtain ⟨e, he⟩ := hne₂; exact ⟨e.1, (mem_filter.mp he).2⟩
    have hDG : D ∈ factorCircuits G F := by
      rw [← td.hcirc_img]; exact mem_image.mpr ⟨D₀, mem_filter.mpr ⟨hD₀, hneG⟩, rfl⟩
    have hset_Φ2 : (Finset.univ.filter fun v : V₀ => Φ₂ v ≠ none) =
        (Finset.univ.filter fun v : V₀ => td.Φ v ∉ S) := by
      ext v; simp only [mem_filter, mem_univ, true_and, Φ₂, Function.comp_apply]
      unfold rightProj
      split_ifs with hv <;> simp [hv]
    rw [hset_Φ2] at hUeq
    by_cases hcap_parent : isRoot = false ∧ G.deg D o = 2
    · -- Parent already guaranteed external measurability on `G₀.edgesIn {v | td.Φ v ≠ o}`,
      -- and `{v | td.Φ v ∉ S} ⊆ {v | td.Φ v ≠ o}` since `o ∈ S`!
      have hsub_in : G₀.edgesIn (Finset.univ.filter fun v : V₀ => td.Φ v ∉ S) ⊆
          G₀.edgesIn (Finset.univ.filter fun v : V₀ => td.Φ v ≠ o) := by
        intro e he
        obtain ⟨hu, hv⟩ := (mem_filter.mp he).2
        refine mem_filter.mpr ⟨mem_univ _,
          mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hu).2 (h.symm ▸ ho)⟩,
          mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hv).2 (h.symm ▸ ho)⟩⟩
      have hUeq_big : U₁ \ G₀.edgesIn (Finset.univ.filter fun v : V₀ => td.Φ v ≠ o) =
          U₂ \ G₀.edgesIn (Finset.univ.filter fun v : V₀ => td.Φ v ≠ o) := by
        ext e; simp only [mem_sdiff]
        by_cases hm : e ∈ G₀.edgesIn (Finset.univ.filter fun v : V₀ => td.Φ v ≠ o)
        · simp [hm]
        · have hmS : e ∉ G₀.edgesIn (Finset.univ.filter fun v : V₀ => td.Φ v ∉ S) := fun h => hm (hsub_in h)
          have h1 := Finset.ext_iff.mp hUeq e
          simp only [mem_sdiff, hmS, not_false_eq_true, and_true] at h1
          simp [hm, h1]
      exact td.hcap D₀ hD₀ hneG hcap_parent.1 hcap_parent.2 U₁ U₂ hUeq_big
    · -- Otherwise `p₀ D₀ U₀ = treeTrigger (split ...) D (projΦ U₀) = treeTrigger left ... (proj_L D) (proj_L (projΦ U₀))`!
      have horG : isRoot = true ∨ G.deg D o ≠ 2 := by
        cases isRoot
        · exact Or.inr (fun h => hcap_parent ⟨rfl, h⟩)
        · exact Or.inl rfl
      -- Since `(rightBlock G S).deg (proj_R D) none = 2`, `D` has an edge in `G.edgesCut S`, so `proj_L D` is nonempty!
      have hL_ne : (G.projEdges (leftProj S) D).Nonempty := by
        have hpos : 0 < (rightBlock G S).deg (G.projEdges (rightProj S) D) none := by
          dsimp only [D]; omega
        obtain ⟨eR, heR⟩ := Finset.card_pos.mp hpos
        obtain ⟨heRD, hinc⟩ := mem_filter.mp heR
        have heD : eR.1 ∈ D := (mem_filter.mp heRD).2
        have hinS : G.u eR.1 ∈ S ∨ G.v eR.1 ∈ S := by
          rcases hinc with hu | hv
          · left; change rightProj S (G.u eR.1) = none at hu; unfold rightProj at hu
            by_contra hn; simp [hn] at hu
          · right; change rightProj S (G.v eR.1) = none at hv; unfold rightProj at hv
            by_contra hn; simp [hn] at hv
        exact ⟨⟨eR.1, (leftProj_cross_iff G S eR.1).mpr hinS⟩, mem_filter.mpr ⟨mem_univ _, heD⟩⟩
      rw [td.hloc D₀ hD₀ hneG horG U₁, td.hloc D₀ hD₀ hneG horG U₂,
        treeTrigger_split_eq_left left right isRoot hreg h3 hV4 F hF2 hFm hSpl D hDG hL_ne,
        treeTrigger_split_eq_left left right isRoot hreg h3 hV4 F hF2 hFm hSpl D hDG hL_ne]
      -- Show `G.projEdges (leftProj S) (projΦ U₁) = G.projEdges (leftProj S) (projΦ U₂)`!
      congr 1
      ext eL
      simp only [Coset.Multigraph.projEdges, mem_filter, mem_univ, true_and]
      have hnot_in : (td.eΦ eL.1).1 ∉ G₀.edgesIn (Finset.univ.filter fun v : V₀ => td.Φ v ∉ S) := by
        intro hm
        obtain ⟨hu, hv⟩ := (mem_filter.mp hm).2
        have hu' : G.u eL.1 ∉ S := td.heΦ_u eL.1 ▸ (mem_filter.mp hu).2
        have hv' : G.v eL.1 ∉ S := td.heΦ_v eL.1 ▸ (mem_filter.mp hv).2
        exact ((leftProj_cross_iff G S eL.1).mp eL.2).elim hu' hv'
      have h1 := Finset.ext_iff.mp hUeq (td.eΦ eL.1).1
      simpa [mem_sdiff, hnot_in] using h1

/-- **Global-to-Leaf Linearization Theorem:**
At any leaf `(B, o)` (`isRoot = true` for the root block, `isRoot = false` for a child block)
with `TreeDescentData` from `(G₀, F₀, p₀)` and any connected partition `π : V → P` of `B`:
letting `J = B.quotient π`, `FJ = B.proj π BF.edges`, and `groups` be the connected components of
`(P, FJ)`:
1. The exact mixture expectation is `(25/32) * L_U' + (7/32) * (J.ell FJ : ℚ)`;
2. `L_U' ≤ L_uniform J - ∑ g : (J.toSimpleGraph FJ).ConnectedComponent, groupGain g`, where
   `groupGain g` is the sum of `localTrailExpGain B hmin hV4 o BF π c` over all local (non-cap, or
   all if `isRoot = true`) circuits `c` projecting into group `g`, PLUS the inherited cap-trail
   expected gain (bounded by `inherited_trail_exp_gain_ge`!) when `isRoot = false` and `g` is the
   group of `π o`! -/
theorem global_to_leaf_linearization.{u}
    {V₀ E₀ V E P : Type u} [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E₀]
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype P] [DecidableEq P]
    {G₀ : Coset.Multigraph V₀ E₀} {F₀ : Finset E₀} (hF₀2 : IsTwoFactor G₀ F₀)
    {p₀ : Finset E₀ → Finset E₀ → ℚ}
    (hp₀_b : ∀ D₀ ∈ factorCircuits G₀ F₀, ∀ U₀ ∈ G₀.coset ∅, 0 ≤ p₀ D₀ U₀ ∧ p₀ D₀ U₀ ≤ 1)
    (hp₀_avg : ∀ D₀ ∈ factorCircuits G₀ F₀,
      (∑ U₀ ∈ G₀.coset ∅, p₀ D₀ U₀) / ((G₀.coset ∅).card : ℚ) ≤ 3 / 50)
    (B : Coset.Multigraph V E) (o : V) (hmin : IsMinimalCubicBlock B)
    (hreg : IsRegular B 3) (h3 : IsKEdgeConnected B 3) (hV4 : 4 ≤ Fintype.card V)
    (isRoot : Bool) (F : Finset E) (hF2 : IsTwoFactor B F) (hFm : MeetsThreeFourCuts B F)
    (hSpl : IsSplicedBlockFactor (RootedBlockTree.leaf B o hmin) F)
    (μ : Finset E → ℚ)
    (td : TreeDescentData G₀ F₀ p₀ B o (RootedBlockTree.leaf B o hmin)
      isRoot hreg h3 hV4 F hF2 hFm hSpl μ)
    (π : V → P) (hπcp : B.ConnectedPartition π)
    (hP2 : 2 ≤ Fintype.card P)
    (hroot_or_cap : isRoot = true ∨ (3 ≤ Fintype.card P ∧ ∀ x : V, π x = π o → x = o)) :
    let BF : BlockFactor B o := ⟨F, hSpl.1, hSpl.2.1, hSpl.2.2⟩
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    let c_o := (B.toSimpleGraph BF.edges).connectedComponentMk o
    let D_o := compEdges B BF.edges c_o
    let T_u := B.proj π D_o
    let t_u := (trailLights B π T_u).card
    let s_u := T_u.card - t_u
    let isLocalCircuit : (B.toSimpleGraph BF.edges).ConnectedComponent → Prop :=
      fun c => (B.proj π (compEdges B BF.edges c)).Nonempty ∧ (isRoot = true ∨ c ≠ c_o)
    let localGainOf (g : (J.toSimpleGraph FJ).ConnectedComponent) : ℚ :=
      ∑ c ∈ Finset.univ.filter (fun c => isLocalCircuit c ∧
          ∀ e ∈ B.proj π (compEdges B BF.edges c), (J.toSimpleGraph FJ).connectedComponentMk (J.u e) = g),
        localTrailExpGain B hmin hV4 o BF π c
    let capGainOf (g : (J.toSimpleGraph FJ).ConnectedComponent) : ℚ :=
      if isRoot = false ∧ (J.toSimpleGraph FJ).connectedComponentMk (π o) = g then
        -((3 / 100 : ℚ) * (t_u : ℚ) + (3 / 50 : ℚ) * (s_u : ℚ) - 3 / 100)
      else 0
    ∃ L_U' : ℚ,
      (∑ A ∈ B.coset ∅, μ A * (J.ell (B.proj π A) : ℚ)) =
        (25 / 32 : ℚ) * L_U' + (7 / 32 : ℚ) * (J.ell FJ : ℚ) ∧
      L_U' ≤ L_uniform J - ∑ g : (J.toSimpleGraph FJ).ConnectedComponent, (localGainOf g + capGainOf g) := by
  intro BF J FJ c_o D_o T_u t_u s_u isLocalCircuit localGainOf capGainOf
  let Cs₀ := factorCircuits G₀ F₀
  let projΦ : Finset E₀ → Finset E := fun A₀ => Finset.univ.filter fun e : E => (td.eΦ e).1 ∈ A₀
  have hF₀_ev : F₀ ∈ G₀.coset ∅ := twoFactor_mem_coset_empty G₀ hF₀2
  have hCs₀_disj : (Cs₀ : Set (Finset E₀)).PairwiseDisjoint id := factorCircuits_pairwiseDisjoint G₀ F₀
  have hCs₀_ev : ∀ D₀ ∈ Cs₀, D₀ ∈ G₀.coset ∅ := fun D₀ hD₀ => by
    rcases mem_image.mp hD₀ with ⟨c, _, rfl⟩
    exact compEdges_mem_coset_empty G₀ hF₀_ev c
  -- Define `L_U'` as the switched-law expectation on `G₀`!
  let L_U' : ℚ := ∑ A₀ ∈ G₀.coset ∅, switchedLaw G₀ Cs₀ p₀ A₀ * (J.ell (B.proj π (projΦ A₀)) : ℚ)
  refine ⟨L_U', ?_, ?_⟩
  · -- Part 1: Exact `(25/32) * L_U' + (7/32) * (J.ell FJ)`!
    rw [td.hμ_eq (fun A => (J.ell (B.proj π A) : ℚ))]
    have hmix : ∑ A₀ ∈ G₀.coset ∅, mixtureLaw G₀ Cs₀ p₀ F₀ A₀ * (J.ell (B.proj π (projΦ A₀)) : ℚ) =
        (25 / 32 : ℚ) * L_U' +
        (7 / 32 : ℚ) * ∑ A₀ ∈ G₀.coset ∅, (if A₀ = F₀ then (1 : ℚ) else 0) * (J.ell (B.proj π (projΦ A₀)) : ℚ) := by
      unfold mixtureLaw L_U'
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A₀ _ => by ring
    rw [hmix]
    congr 2
    have hdelta : ∑ A₀ ∈ G₀.coset ∅, (if A₀ = F₀ then (1 : ℚ) else 0) * (J.ell (B.proj π (projΦ A₀)) : ℚ) =
        (J.ell (B.proj π (projΦ F₀)) : ℚ) := by
      rw [Finset.sum_eq_single F₀]
      · simp
      · intro A₀ _ hne; simp [hne]
      · intro hnot; exact absurd hF₀_ev hnot
    rw [hdelta]
    have hF_proj : projΦ F₀ = BF.edges := td.hF_eq
    rw [hF_proj]
  · -- Part 2: Linearization of `L_U'` via `switchedLaw_expectation` + `multi_trail_toggle_gain_with_cap`!
    have hcard0_pos : (0 : ℚ) < ((G₀.coset ∅).card : ℚ) := Nat.cast_pos.mpr (coset_empty_card_pos G₀)
    -- Helper: uniform average transport from `G₀.coset ∅` to `B.coset ∅`!
    have hmap_deg : ∀ (A : Finset E) (x : V),
        (G₀.quotient td.Φ).deg (A.map td.eΦ.toEmbedding) x = B.deg A x := by
      intro A x; unfold Coset.Multigraph.deg
      refine (Finset.card_bij (fun e _ => td.eΦ e) ?_ (fun _ _ _ _ h => td.eΦ.injective h) ?_).symm
      · intro e he; obtain ⟨heA, hinc⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_map.mpr ⟨e, heA, rfl⟩, by
          change td.Φ (G₀.u (td.eΦ e).1) = x ∨ td.Φ (G₀.v (td.eΦ e).1) = x
          rw [td.heΦ_u, td.heΦ_v]; exact hinc⟩
      · intro e' he'; obtain ⟨he'm, hinc⟩ := mem_filter.mp he'
        rcases mem_map.mp he'm with ⟨e, heA, rfl⟩
        refine ⟨e, mem_filter.mpr ⟨heA, ?_⟩, rfl⟩
        change td.Φ (G₀.u (td.eΦ e).1) = x ∨ td.Φ (G₀.v (td.eΦ e).1) = x at hinc
        rwa [td.heΦ_u, td.heΦ_v] at hinc
    have hmap_coset : ∀ A : Finset E, A ∈ B.coset ∅ ↔ A.map td.eΦ.toEmbedding ∈ (G₀.quotient td.Φ).coset ∅ := by
      intro A; simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and]
      have hbd : (G₀.quotient td.Φ).boundary (A.map td.eΦ.toEmbedding) = B.boundary A := by
        ext x; simp only [Coset.Multigraph.mem_boundary, hmap_deg]
      rw [hbd]
    have hprojΦ_mem : ∀ U₀ ∈ G₀.coset ∅, projΦ U₀ ∈ B.coset ∅ := fun U₀ hU₀ => by
      refine (hmap_coset (projΦ U₀)).mpr ?_
      have heq : (projΦ U₀).map td.eΦ.toEmbedding = G₀.projEdges td.Φ U₀ := by
        ext e'; obtain ⟨e, rfl⟩ := td.eΦ.surjective e'
        simp [projΦ, Coset.Multigraph.projEdges]
      rw [heq]; exact G₀.projEdges_mem_coset_empty td.Φ hU₀
    have havg_B : ∀ f : Finset E → ℚ,
        (∑ U₀ ∈ G₀.coset ∅, f (projΦ U₀)) / ((G₀.coset ∅).card : ℚ) =
        (∑ A ∈ B.coset ∅, f A) / ((B.coset ∅).card : ℚ) := by
      intro f
      let fQ : Finset (G₀.crossEdge td.Φ) → ℚ := fun A' =>
        f (Finset.univ.filter fun e : E => td.eΦ e ∈ A')
      have hrew : ∀ U₀ : Finset E₀, f (projΦ U₀) = fQ (G₀.proj td.Φ U₀) := fun U₀ => by
        dsimp only [fQ, projΦ]; congr 1; ext e; simp [Coset.Multigraph.proj]
      rw [Finset.sum_congr rfl fun U₀ _ => hrew U₀, avg_proj_eq G₀ td.hΦcp fQ]
      have hcard_eq : ((G₀.quotient td.Φ).coset ∅).card = (B.coset ∅).card := by
        symm
        refine Finset.card_bij (fun A _ => A.map td.eΦ.toEmbedding)
          (fun A hA => (hmap_coset A).mp hA)
          (fun A₁ _ A₂ _ h => by ext e; have := congrArg (fun X => td.eΦ e ∈ X) h; simpa using this) ?_
        intro A' hA'
        let A := Finset.univ.filter fun e : E => td.eΦ e ∈ A'
        have hAeq : A.map td.eΦ.toEmbedding = A' := by
          ext e'; obtain ⟨e, rfl⟩ := td.eΦ.surjective e'; simp [A]
        exact ⟨A, (hmap_coset A).mpr (hAeq.symm ▸ hA'), hAeq⟩
      have hsum_eq : ∑ A' ∈ (G₀.quotient td.Φ).coset ∅, fQ A' = ∑ A ∈ B.coset ∅, f A := by
        symm
        refine Finset.sum_bij (fun A _ => A.map td.eΦ.toEmbedding)
          (fun A hA => (hmap_coset A).mp hA)
          (fun A₁ _ A₂ _ h => by ext e; have := congrArg (fun X => td.eΦ e ∈ X) h; simpa using this) ?_ ?_
        · intro A' hA'
          let A := Finset.univ.filter fun e : E => td.eΦ e ∈ A'
          have hAeq : A.map td.eΦ.toEmbedding = A' := by
            ext e'; obtain ⟨e, rfl⟩ := td.eΦ.surjective e'; simp [A]
          exact ⟨A, (hmap_coset A).mpr (hAeq.symm ▸ hA'), hAeq⟩
        · intro A _; dsimp only [fQ]; congr 1; ext e; simp
      rw [hsum_eq, hcard_eq]
    have hLU_eq : (∑ U₀ ∈ G₀.coset ∅, (J.ell (B.proj π (projΦ U₀)) : ℚ)) / ((G₀.coset ∅).card : ℚ) =
        L_uniform J := by
      rw [havg_B (fun A => (J.ell (B.proj π A) : ℚ)), avg_proj_eq B hπcp (fun X => (J.ell X : ℚ))]
      rfl
    -- Map each circuit `c` of `BF.edges` to its unique preimage `D0Of c ∈ Cs₀`:
    have hcap_cond : ∀ (c : (B.toSimpleGraph BF.edges).ConnectedComponent),
        ∃! D₀ : Finset E₀, D₀ ∈ Cs₀ ∧ projΦ D₀ = compEdges B BF.edges c := by
      intro c
      have hmem : compEdges B BF.edges c ∈ factorCircuits B F := mem_image_of_mem _ (mem_univ c)
      rw [← td.hcirc_img] at hmem
      rcases mem_image.mp hmem with ⟨D₀, hD₀f, hEq⟩
      refine ⟨D₀, ⟨(mem_filter.mp hD₀f).1, hEq⟩, fun D₁ ⟨hD₁, hEq₁⟩ => ?_⟩
      exact td.hcirc_inj D₁ hD₁ D₀ (mem_filter.mp hD₀f).1
        (by change (projΦ D₁).Nonempty; rw [hEq₁]; exact compEdges_nonempty B BF.isTwoFactor c)
        (hEq₁.trans hEq.symm)
    let D0Of (c : (B.toSimpleGraph BF.edges).ConnectedComponent) : Finset E₀ := (hcap_cond c).choose
    have hD0_mem : ∀ c, D0Of c ∈ Cs₀ := fun c => (hcap_cond c).choose_spec.1.1
    have hD0_proj : ∀ c, projΦ (D0Of c) = compEdges B BF.edges c := fun c => (hcap_cond c).choose_spec.1.2
    let LocalComps : Finset (B.toSimpleGraph BF.edges).ConnectedComponent := Finset.univ.filter isLocalCircuit
    -- Pointwise multi-trail bound for every `U₀ ∈ G₀.coset ∅` and `S ∈ Cs₀.powerset`:
    have hpt_bound : ∀ U₀ ∈ G₀.coset ∅, ∀ S ∈ Cs₀.powerset,
        (J.ell (B.proj π (projΦ (symmDiff U₀ (S.biUnion id)))) : ℚ) ≤
          (J.ell (B.proj π (projΦ U₀)) : ℚ) -
          (if isRoot = false ∧ D0Of c_o ∈ S then
            ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) else 0) -
          ∑ c ∈ LocalComps.filter (fun c => D0Of c ∈ S),
            trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
              (trailLights B π (B.proj π (compEdges B BF.edges c))) := by
      intro U₀ hU₀ S hS
      have hSsub : S ⊆ Cs₀ := Finset.mem_powerset.mp hS
      let A₀ := B.proj π (projΦ U₀)
      have hA₀_ev : A₀ ∈ J.coset ∅ := B.proj_mem_coset_empty π (hprojΦ_mem U₀ hU₀)
      let T_cap : Finset (B.Crossing π) := if isRoot = false ∧ D0Of c_o ∈ S then T_u else ∅
      have hTcap_ev : T_cap ∈ J.coset ∅ := by
        dsimp only [T_cap]; split_ifs
        · exact B.proj_mem_coset_empty π (compEdges_mem_coset_empty B (twoFactor_mem_coset_empty B BF.isTwoFactor) c_o)
        · simp [Coset.Multigraph.coset, Coset.Multigraph.boundary_empty]
      have hTcap_sub : T_cap ⊆ FJ := by
        dsimp only [T_cap]; split_ifs
        · intro e he; exact mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff B BF.edges c_o e.1).mp (mem_filter.mp he).2).1⟩
        · exact Finset.empty_subset _
      let S_loc_c := LocalComps.filter fun c => D0Of c ∈ S
      let Tof : (B.toSimpleGraph BF.edges).ConnectedComponent → Finset (B.Crossing π) :=
        fun c => B.proj π (compEdges B BF.edges c)
      let trails := S_loc_c.image Tof
      have hTof_inj : Set.InjOn Tof (S_loc_c : Set _) := by
        intro c₁ hc₁ c₂ hc₂ hEq
        obtain ⟨e, he⟩ := (mem_filter.mp (mem_filter.mp hc₁).1).2.1
        have he1 : e.1 ∈ compEdges B BF.edges c₁ := (mem_filter.mp he).2
        dsimp only [Tof] at hEq
        have he2' : e ∈ B.proj π (compEdges B BF.edges c₂) := hEq ▸ he
        have he2 : e.1 ∈ compEdges B BF.edges c₂ := (mem_filter.mp he2').2
        exact ((mem_compEdges_iff B BF.edges c₁ e.1).mp he1).2.symm.trans
          ((mem_compEdges_iff B BF.edges c₂ e.1).mp he2).2
      have hdisj_cap : ∀ T ∈ trails, Disjoint T_cap T := by
        intro T hT
        rcases mem_image.mp hT with ⟨c, hc, rfl⟩
        dsimp only [T_cap]; split_ifs with hcap
        · rw [Finset.disjoint_left]; intro e he1 he2
          have hc_ne : c ≠ c_o := ((mem_filter.mp (mem_filter.mp hc).1).2.2).resolve_left (by rw [hcap.1]; decide)
          have h1 := ((mem_compEdges_iff B BF.edges c_o e.1).mp (mem_filter.mp he1).2).2
          have h2 := ((mem_compEdges_iff B BF.edges c e.1).mp (mem_filter.mp he2).2).2
          exact hc_ne (h2.symm.trans h1)
        · exact Finset.disjoint_empty_left _
      have hdisj_tr : (trails : Set (Finset (B.Crossing π))).PairwiseDisjoint id := by
        intro T₁ hT₁ T₂ hT₂ hne
        rcases mem_image.mp (Finset.mem_coe.mp hT₁) with ⟨c₁, _, rfl⟩
        rcases mem_image.mp (Finset.mem_coe.mp hT₂) with ⟨c₂, _, rfl⟩
        have hcne : c₁ ≠ c₂ := fun h => hne (congrArg Tof h)
        change Disjoint (Tof c₁) (Tof c₂)
        rw [Finset.disjoint_left]; intro e he1 he2
        exact hcne (((mem_compEdges_iff B BF.edges c₁ e.1).mp (mem_filter.mp he1).2).2.symm.trans
          ((mem_compEdges_iff B BF.edges c₂ e.1).mp (mem_filter.mp he2).2).2)
      have hsubF_tr : ∀ T ∈ trails, T ⊆ FJ := by
        intro T hT; rcases mem_image.mp hT with ⟨c, _, rfl⟩
        intro e he; exact mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff B BF.edges c e.1).mp (mem_filter.mp he).2).1⟩
      have hclosed_tr : ∀ T ∈ trails, IsClosedTrail J T := by
        intro T hT; rcases mem_image.mp hT with ⟨c, hc, rfl⟩
        exact proj_compEdges_isClosedTrail B BF.isTwoFactor π c (mem_filter.mp (mem_filter.mp hc).1).2.1
      have hL_light : ∀ T ∈ trails, ∀ v ∈ trailLights B π T, J.deg FJ v = 2 ∧ J.deg T v = 2 := by
        intro T _ v hv
        obtain ⟨hd3, hT2⟩ := (mem_filter.mp hv).2
        exact ⟨GroupExpansion.light_factor_deg_two B o BF π hπcp hP2 v hd3, hT2⟩
      -- Exact set identity: `B.proj π (projΦ (symmDiff U₀ (S.biUnion id))) = symmDiff (symmDiff A₀ T_cap) (trails.biUnion id)`!
      have hsd_eq : B.proj π (projΦ (symmDiff U₀ (S.biUnion id))) =
          symmDiff (symmDiff A₀ T_cap) (trails.biUnion id) := by
        ext e
        simp only [Coset.Multigraph.proj, projΦ, A₀, mem_filter, mem_univ, true_and, mem_symmDiff]
        have he_union_iff : (td.eΦ e.1).1 ∈ S.biUnion id ↔ e ∈ T_cap ∨ e ∈ trails.biUnion id := by
          constructor
          · intro hm
            rcases mem_biUnion.mp hm with ⟨D₀, hD₀S, heD₀⟩
            have hD₀Cs : D₀ ∈ Cs₀ := hSsub hD₀S
            have hneD : (projΦ D₀).Nonempty := ⟨e.1, mem_filter.mpr ⟨mem_univ _, heD₀⟩⟩
            have hDmem : projΦ D₀ ∈ factorCircuits B F := by
              rw [← td.hcirc_img]; exact mem_image.mpr ⟨D₀, mem_filter.mpr ⟨hD₀Cs, hneD⟩, rfl⟩
            rcases mem_image.mp hDmem with ⟨c, _, hEqc⟩
            have hD0eq : D₀ = D0Of c := td.hcirc_inj D₀ hD₀Cs (D0Of c) (hD0_mem c) hneD (hEqc.symm.trans (hD0_proj c).symm)
            have heT : e ∈ Tof c := mem_filter.mpr ⟨mem_univ _, hEqc ▸ mem_filter.mpr ⟨mem_univ _, heD₀⟩⟩
            by_cases hcap : isRoot = false ∧ c = c_o
            · left
              have hTc : T_cap = T_u := by
                dsimp only [T_cap]; rw [ite_eq_left ⟨hcap.1, hcap.2 ▸ hD0eq ▸ hD₀S⟩]
              rw [hTc]; dsimp only [T_u, D_o]
              rwa [← hcap.2]
            · right
              have hloc : isLocalCircuit c := ⟨⟨e, heT⟩, by
                cases isRoot
                · exact Or.inr (fun h => hcap ⟨rfl, h⟩)
                · exact Or.inl rfl⟩
              exact mem_biUnion.mpr ⟨Tof c, mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hloc⟩, hD0eq ▸ hD₀S⟩, rfl⟩, heT⟩
          · rintro (hcap | htr)
            · dsimp only [T_cap] at hcap; split_ifs at hcap with hc
              · have hmem : e.1 ∈ projΦ (D0Of c_o) := by rw [hD0_proj c_o]; exact (mem_filter.mp hcap).2
                exact mem_biUnion.mpr ⟨D0Of c_o, hc.2, (mem_filter.mp hmem).2⟩
              · exact absurd hcap (notMem_empty _)
            · rcases mem_biUnion.mp htr with ⟨T, hT, heT⟩
              rcases mem_image.mp hT with ⟨c, hc, rfl⟩
              have hmem : e.1 ∈ projΦ (D0Of c) := by rw [hD0_proj c]; exact (mem_filter.mp heT).2
              exact mem_biUnion.mpr ⟨D0Of c, (mem_filter.mp hc).2, (mem_filter.mp hmem).2⟩
        have hdisj_e : ¬ (e ∈ T_cap ∧ e ∈ trails.biUnion id) := by
          rintro ⟨h1, h2⟩
          rcases mem_biUnion.mp h2 with ⟨T, hT, heT⟩
          exact Finset.disjoint_left.mp (hdisj_cap T hT) h1 heT
        rw [he_union_iff]
        by_cases h1 : (td.eΦ e.1).1 ∈ U₀ <;> by_cases h2 : e ∈ T_cap <;> by_cases h3 : e ∈ trails.biUnion id
        · exact absurd ⟨h2, h3⟩ hdisj_e
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · exact absurd ⟨h2, h3⟩ hdisj_e
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
      have hmt := multi_trail_toggle_gain_with_cap J FJ hA₀_ev T_cap hTcap_ev hTcap_sub
        trails hdisj_cap hdisj_tr hsubF_tr hclosed_tr (trailLights B π) hL_light
      rw [← hsd_eq] at hmt
      have hsum_tr : ∑ T ∈ trails, trailLowerBound J A₀ T (trailLights B π T) =
          ∑ c ∈ S_loc_c, trailLowerBound J A₀ (Tof c) (trailLights B π (Tof c)) :=
        Finset.sum_image hTof_inj
      rw [hsum_tr] at hmt
      have hcap_term : ((J.ell A₀ : ℚ) - (J.ell (symmDiff A₀ T_cap) : ℚ)) =
          if isRoot = false ∧ D0Of c_o ∈ S then ((J.ell A₀ : ℚ) - (J.ell (symmDiff A₀ T_u) : ℚ)) else 0 := by
        dsimp only [T_cap]; split_ifs
        · rfl
        · rw [← Finset.bot_eq_empty, symmDiff_bot, sub_self]
      rw [hcap_term] at hmt
      linarith
    -- Multiply `hpt_bound` by `switchKernel Cs₀ p₀ U₀ S ≥ 0` and sum over `S ∈ Cs₀.powerset`, then `U₀ ∈ G₀.coset ∅`!
    have hsw_exp : L_U' = (∑ U₀ ∈ G₀.coset ∅, ∑ S ∈ Cs₀.powerset,
        switchKernel Cs₀ p₀ U₀ S * (J.ell (B.proj π (projΦ (symmDiff U₀ (S.biUnion id)))) : ℚ)) /
        ((G₀.coset ∅).card : ℚ) :=
      switchedLaw_expectation G₀ Cs₀ p₀ hCs₀_disj hCs₀_ev (fun A₀ => (J.ell (B.proj π (projΦ A₀)) : ℚ))
    have hinner_le : ∀ U₀ ∈ G₀.coset ∅,
        ∑ S ∈ Cs₀.powerset,
          switchKernel Cs₀ p₀ U₀ S * (J.ell (B.proj π (projΦ (symmDiff U₀ (S.biUnion id)))) : ℚ) ≤
        (J.ell (B.proj π (projΦ U₀)) : ℚ) -
        (if isRoot = false then p₀ (D0Of c_o) U₀ *
          ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) else 0) -
        ∑ c ∈ LocalComps, p₀ (D0Of c) U₀ *
          trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
            (trailLights B π (B.proj π (compEdges B BF.edges c))) := by
      intro U₀ hU₀
      have hker_nn : ∀ S ∈ Cs₀.powerset, 0 ≤ switchKernel Cs₀ p₀ U₀ S := fun S _ =>
        switchKernel_nonneg Cs₀ p₀ U₀ S (fun D₀ hD₀ => hp₀_b D₀ hD₀ U₀ hU₀)
      have h1 : ∑ S ∈ Cs₀.powerset,
            switchKernel Cs₀ p₀ U₀ S * (J.ell (B.proj π (projΦ (symmDiff U₀ (S.biUnion id)))) : ℚ) ≤
          ∑ S ∈ Cs₀.powerset, switchKernel Cs₀ p₀ U₀ S *
            ((J.ell (B.proj π (projΦ U₀)) : ℚ) -
            (if isRoot = false ∧ D0Of c_o ∈ S then
              ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) else 0) -
            ∑ c ∈ LocalComps.filter (fun c => D0Of c ∈ S),
              trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
                (trailLights B π (B.proj π (compEdges B BF.edges c)))) :=
        Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hpt_bound U₀ hU₀ S hS) (hker_nn S hS)
      have h2 : ∑ S ∈ Cs₀.powerset, switchKernel Cs₀ p₀ U₀ S * (J.ell (B.proj π (projΦ U₀)) : ℚ) =
          (J.ell (B.proj π (projΦ U₀)) : ℚ) := by
        rw [← Finset.sum_mul, sum_powerset_switchKernel, one_mul]
      have h3 : ∑ S ∈ Cs₀.powerset, switchKernel Cs₀ p₀ U₀ S *
            (if isRoot = false ∧ D0Of c_o ∈ S then
              ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) else 0) =
          if isRoot = false then p₀ (D0Of c_o) U₀ *
            ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) else 0 := by
        by_cases hr : isRoot = false
        · simp only [hr, true_and, ↓reduceIte]
          calc ∑ S ∈ Cs₀.powerset, switchKernel Cs₀ p₀ U₀ S *
                (if D0Of c_o ∈ S then ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) else 0)
              = ∑ S ∈ Cs₀.powerset.filter (fun S => D0Of c_o ∈ S),
                  switchKernel Cs₀ p₀ U₀ S * ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
            _ = (∑ S ∈ Cs₀.powerset.filter (fun S => D0Of c_o ∈ S), switchKernel Cs₀ p₀ U₀ S) *
                  ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) :=
                (Finset.sum_mul _ _ _).symm
            _ = p₀ (D0Of c_o) U₀ * ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) := by
                rw [sum_powerset_switchKernel_mem Cs₀ p₀ U₀ (hD0_mem c_o)]
        · simp [hr]
      have h4 : ∑ S ∈ Cs₀.powerset, switchKernel Cs₀ p₀ U₀ S *
            ∑ c ∈ LocalComps.filter (fun c => D0Of c ∈ S),
              trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
                (trailLights B π (B.proj π (compEdges B BF.edges c))) =
          ∑ c ∈ LocalComps, p₀ (D0Of c) U₀ *
            trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
              (trailLights B π (B.proj π (compEdges B BF.edges c))) := by
        calc ∑ S ∈ Cs₀.powerset, switchKernel Cs₀ p₀ U₀ S *
              ∑ c ∈ LocalComps.filter (fun c => D0Of c ∈ S),
                trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
                  (trailLights B π (B.proj π (compEdges B BF.edges c)))
            = ∑ S ∈ Cs₀.powerset, ∑ c ∈ LocalComps,
                if D0Of c ∈ S then switchKernel Cs₀ p₀ U₀ S *
                  trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
                    (trailLights B π (B.proj π (compEdges B BF.edges c))) else 0 := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
          _ = ∑ c ∈ LocalComps, ∑ S ∈ Cs₀.powerset,
                if D0Of c ∈ S then switchKernel Cs₀ p₀ U₀ S *
                  trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
                    (trailLights B π (B.proj π (compEdges B BF.edges c))) else 0 := Finset.sum_comm
          _ = ∑ c ∈ LocalComps, p₀ (D0Of c) U₀ *
                trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
                  (trailLights B π (B.proj π (compEdges B BF.edges c))) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [← Finset.sum_filter, ← Finset.sum_mul, sum_powerset_switchKernel_mem Cs₀ p₀ U₀ (hD0_mem c)]
      have hsplit : ∑ S ∈ Cs₀.powerset, switchKernel Cs₀ p₀ U₀ S *
            ((J.ell (B.proj π (projΦ U₀)) : ℚ) -
            (if isRoot = false ∧ D0Of c_o ∈ S then
              ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) else 0) -
            ∑ c ∈ LocalComps.filter (fun c => D0Of c ∈ S),
              trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
                (trailLights B π (B.proj π (compEdges B BF.edges c)))) =
          (J.ell (B.proj π (projΦ U₀)) : ℚ) -
          (if isRoot = false then p₀ (D0Of c_o) U₀ *
            ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) else 0) -
          ∑ c ∈ LocalComps, p₀ (D0Of c) U₀ *
            trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
              (trailLights B π (B.proj π (compEdges B BF.edges c))) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [h2, h3, h4]
        by_cases hr : isRoot = false <;> simp [hr, mul_sub]
      linarith
    -- Sum `hinner_le` over `U₀ ∈ G₀.coset ∅` and divide by `(G₀.coset ∅).card`!
    have houter := div_le_div_of_nonneg_right (Finset.sum_le_sum hinner_le) hcard0_pos.le
    rw [← hsw_exp, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_div, sub_div, hLU_eq] at houter
    -- Evaluate each local term via `td.hloc` + `havg_B`!
    have hloc_sum : (∑ U₀ ∈ G₀.coset ∅, ∑ c ∈ LocalComps, p₀ (D0Of c) U₀ *
          trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
            (trailLights B π (B.proj π (compEdges B BF.edges c)))) / ((G₀.coset ∅).card : ℚ) =
        ∑ g : (J.toSimpleGraph FJ).ConnectedComponent, localGainOf g := by
      rw [Finset.sum_comm, Finset.sum_div]
      have hterm : ∀ c ∈ LocalComps,
          (∑ U₀ ∈ G₀.coset ∅, p₀ (D0Of c) U₀ *
            trailLowerBound J (B.proj π (projΦ U₀)) (B.proj π (compEdges B BF.edges c))
              (trailLights B π (B.proj π (compEdges B BF.edges c)))) / ((G₀.coset ∅).card : ℚ) =
          localTrailExpGain B hmin hV4 o BF π c := by
        intro c hc
        have hloc_c := (mem_filter.mp hc).2
        have hdeg_or : isRoot = true ∨ B.deg (compEdges B BF.edges c) o ≠ 2 := by
          rcases hloc_c.2 with hr | hne
          · exact Or.inl hr
          · refine Or.inr ?_; rw [deg_compEdges_eq, ite_eq_right (Ne.symm hne)]; decide
        have hp_eq : ∀ U₀ : Finset E₀, p₀ (D0Of c) U₀ =
            blockTrigger B hmin hV4 o BF (compEdges B BF.edges c) (projΦ U₀) := fun U₀ => by
          have h1 := td.hloc (D0Of c) (hD0_mem c)
            (by change (projΦ (D0Of c)).Nonempty; rw [hD0_proj]; exact compEdges_nonempty B BF.isTwoFactor c)
            (by change isRoot = true ∨ B.deg (projΦ (D0Of c)) o ≠ 2; rw [hD0_proj]; exact hdeg_or) U₀
          change p₀ (D0Of c) U₀ = treeTrigger (RootedBlockTree.leaf B o hmin) isRoot hreg h3 hV4 F hF2 hFm hSpl
            (projΦ (D0Of c)) (projΦ U₀) at h1
          rw [hD0_proj] at h1
          rw [h1]
          change (if isRoot = false ∧ B.deg (compEdges B BF.edges c) o = 2 then 0 else _) = _
          have hnotcap : ¬ (isRoot = false ∧ B.deg (compEdges B BF.edges c) o = 2) := by
            rintro ⟨hr, hd2⟩
            rcases hdeg_or with ht | hne
            · rw [hr] at ht; exact Bool.false_ne_true ht
            · exact hne hd2
          rw [ite_eq_right hnotcap]
        rw [Finset.sum_congr rfl fun U₀ _ => by rw [hp_eq U₀]]
        exact havg_B (fun A => blockTrigger B hmin hV4 o BF (compEdges B BF.edges c) A *
          trailLowerBound J (B.proj π A) (B.proj π (compEdges B BF.edges c))
            (trailLights B π (B.proj π (compEdges B BF.edges c))))
      rw [Finset.sum_congr rfl hterm]
      -- Partition `LocalComps` by the unique group `g` of `B.proj π (compEdges B BF.edges c)`!
      let grpOf (c : (B.toSimpleGraph BF.edges).ConnectedComponent) : (J.toSimpleGraph FJ).ConnectedComponent :=
        if hne : (B.proj π (compEdges B BF.edges c)).Nonempty then
          (proj_compEdges_group_unique B BF.isTwoFactor π c hne).choose
        else (J.toSimpleGraph FJ).connectedComponentMk (π o)
      have hgrp_iff : ∀ c ∈ LocalComps, ∀ g : (J.toSimpleGraph FJ).ConnectedComponent,
          grpOf c = g ↔ ∀ e ∈ B.proj π (compEdges B BF.edges c), (J.toSimpleGraph FJ).connectedComponentMk (J.u e) = g := by
        intro c hc g
        have hne : (B.proj π (compEdges B BF.edges c)).Nonempty := (mem_filter.mp hc).2.1
        dsimp only [grpOf]; rw [dite_eq_left hne]
        have hspec := (proj_compEdges_group_unique B BF.isTwoFactor π c hne).choose_spec
        constructor
        · rintro rfl e he; exact (hspec e he).1
        · intro hall
          obtain ⟨e₀, he₀⟩ := hne
          exact (hspec e₀ he₀).1.symm.trans (hall e₀ he₀)
      rw [← Finset.sum_fiberwise_of_maps_to (g := grpOf) (fun _ _ => mem_univ _)]
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [localGainOf]
      congr 1; ext c; simp only [LocalComps, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hloc, hgrp⟩; exact ⟨hloc, (hgrp_iff c (mem_filter.mpr ⟨mem_univ _, hloc⟩) g).mp hgrp⟩
      · rintro ⟨hloc, hall⟩; exact ⟨hloc, (hgrp_iff c (mem_filter.mpr ⟨mem_univ _, hloc⟩) g).mpr hall⟩
    -- Evaluate the cap term via `inherited_trail_exp_gain_ge`!
    have hcap_ge : ∑ g : (J.toSimpleGraph FJ).ConnectedComponent, capGainOf g ≤
        (∑ U₀ ∈ G₀.coset ∅, if isRoot = false then p₀ (D0Of c_o) U₀ *
          ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) else 0) /
          ((G₀.coset ∅).card : ℚ) := by
      by_cases hr : isRoot = false
      · have ⟨hP3, ho_sing⟩ := hroot_or_cap.resolve_left (by rw [hr]; decide)
        have hsum_cap : ∑ g : (J.toSimpleGraph FJ).ConnectedComponent, capGainOf g =
            -((3 / 100 : ℚ) * (t_u : ℚ) + (3 / 50 : ℚ) * (s_u : ℚ) - 3 / 100) := by
          rw [Finset.sum_eq_single ((J.toSimpleGraph FJ).connectedComponentMk (π o))]
          · dsimp only [capGainOf]; rw [ite_eq_left ⟨hr, rfl⟩]
          · intro g _ hne; dsimp only [capGainOf]; rw [ite_eq_right (fun h => hne h.2.symm)]
          · intro hnot; exact absurd (mem_univ _) hnot
        rw [hsum_cap]
        simp only [hr, ↓reduceIte]
        have hDo_deg_o : B.deg D_o o = 2 := by rw [deg_compEdges_eq, ite_eq_left rfl, BF.isTwoFactor]
        exact inherited_trail_exp_gain_ge G₀ td.Φ td.hΦcp B hmin hV4 td.eΦ td.heΦ_u td.heΦ_v o BF
          (p₀ (D0Of c_o))
          (fun U₀ hU₀ => (hp₀_b (D0Of c_o) (hD0_mem c_o) U₀ hU₀).1)
          (hp₀_avg (D0Of c_o) (hD0_mem c_o))
          (td.hcap (D0Of c_o) (hD0_mem c_o)
            (by change (projΦ (D0Of c_o)).Nonempty; rw [hD0_proj]; exact compEdges_nonempty B BF.isTwoFactor c_o) hr
            (by change B.deg (projΦ (D0Of c_o)) o = 2; rw [hD0_proj]; exact hDo_deg_o))
          π hπcp hP3 ho_sing c_o rfl
      · have h0L : ∑ g : (J.toSimpleGraph FJ).ConnectedComponent, capGainOf g = 0 :=
          Finset.sum_eq_zero fun g _ => by dsimp only [capGainOf]; rw [ite_eq_right (fun h => hr h.1)]
        have h0R : (∑ U₀ ∈ G₀.coset ∅, if isRoot = false then p₀ (D0Of c_o) U₀ *
            ((J.ell (B.proj π (projΦ U₀)) : ℚ) - (J.ell (symmDiff (B.proj π (projΦ U₀)) T_u) : ℚ)) else 0) /
            ((G₀.coset ∅).card : ℚ) = 0 := by simp [hr]
        rw [h0L, h0R]
    rw [Finset.sum_add_distrib]
    linarith

end GlobalTreeLaw

/-! ## Section 5: Leaf Partition Bounds, Tree Induction & End-to-End Theorems -/

section EndToEndMain

/-- **Group Degree, Light-Count, Heavy-Visit & Five-Exit Identities:**
In `J = B.quotient π` with `FJ = B.proj π BF.edges` and any group `g` of `(J, FJ)`:
letting `R = J.compVerts FJ g`, `L_R = R.filter (fun v => J.deg univ v = 3)`, `H_R = R \ L_R`,
and `trs` be all circuits `c` of `BF.edges` projecting nonemptily into `g`:
1. `∀ v ∈ R, ∑ c ∈ trs, J.deg (B.proj π (compEdges B BF.edges c)) v = J.deg FJ v`;
2. `∑ c ∈ trs, (trailLights B π (B.proj π (compEdges B BF.edges c))).card = L_R.card`;
3. `2 * ∑ c ∈ trs, ((B.proj π (compEdges B BF.edges c)).card - (trailLights B π (B.proj π (compEdges B BF.edges c))).card) = ∑ v ∈ H_R, J.deg FJ v`;
4. `∀ c ∈ trs, (trailLights B π (B.proj π (compEdges B BF.edges c))).card ≤ (B.proj π (compEdges B BF.edges c)).card`;
5. `2 ≤ Fintype.card (J.toSimpleGraph FJ).ConnectedComponent → 5 ≤ L_R.card + ∑ v ∈ H_R, (J.deg Finset.univ v - J.deg FJ v)`! -/
lemma group_deg_sum_identities
    {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
    [DecidableEq V] [DecidableEq E] [DecidableEq P]
    (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hπcp : B.ConnectedPartition π) (hP2 : 2 ≤ Fintype.card P)
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent) :
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    let R := J.compVerts FJ g
    let L_R := R.filter fun v => J.deg Finset.univ v = 3
    let H_R := R \ L_R
    let trs := Finset.univ.filter fun c : (B.toSimpleGraph BF.edges).ConnectedComponent =>
      (B.proj π (compEdges B BF.edges c)).Nonempty ∧
      ∀ e ∈ B.proj π (compEdges B BF.edges c), (J.toSimpleGraph FJ).connectedComponentMk (J.u e) = g
    (∀ v ∈ R, ∑ c ∈ trs, J.deg (B.proj π (compEdges B BF.edges c)) v = J.deg FJ v) ∧
    (∑ c ∈ trs, (trailLights B π (B.proj π (compEdges B BF.edges c))).card = L_R.card) ∧
    (2 * ∑ c ∈ trs, ((B.proj π (compEdges B BF.edges c)).card -
        (trailLights B π (B.proj π (compEdges B BF.edges c))).card) =
      ∑ v ∈ H_R, J.deg FJ v) ∧
    (∀ c ∈ trs, (trailLights B π (B.proj π (compEdges B BF.edges c))).card ≤
      (B.proj π (compEdges B BF.edges c)).card) ∧
    (2 ≤ Fintype.card (J.toSimpleGraph FJ).ConnectedComponent →
      5 ≤ L_R.card + ∑ v ∈ H_R, (J.deg Finset.univ v - J.deg FJ v)) := by
  intro J FJ R L_R H_R trs
  -- Helper: every edge `e ∈ FJ` with an endpoint in `R` belongs to a UNIQUE `c ∈ trs`!
  have hedge_in_R : ∀ e ∈ FJ, ∀ v ∈ R, (J.u e = v ∨ J.v e = v) →
      ∃! c : (B.toSimpleGraph BF.edges).ConnectedComponent, c ∈ trs ∧ e ∈ B.proj π (compEdges B BF.edges c) := by
    intro e heFJ v hvR hinc
    have heF : e.1 ∈ BF.edges := (mem_filter.mp heFJ).2
    let c := (B.toSimpleGraph BF.edges).connectedComponentMk (B.u e.1)
    have heTc : e ∈ B.proj π (compEdges B BF.edges c) :=
      mem_filter.mpr ⟨mem_univ _, (mem_compEdges_iff B BF.edges c e.1).mpr ⟨heF, rfl⟩⟩
    have hgu : (J.toSimpleGraph FJ).connectedComponentMk (J.u e) = g := by
      have hv_g : (J.toSimpleGraph FJ).connectedComponentMk v = g := (mem_filter.mp hvR).2
      rcases hinc with rfl | rfl
      · exact hv_g
      · have hadj : (J.toSimpleGraph FJ).Adj (J.u e) (J.v e) := ⟨e, heFJ, Or.inl ⟨rfl, rfl⟩⟩
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hv_g
    have hctrs : c ∈ trs := by
      refine mem_filter.mpr ⟨mem_univ _, ⟨e, heTc⟩, ?_⟩
      obtain ⟨g', hg'⟩ := proj_compEdges_group_unique B BF.isTwoFactor π c ⟨e, heTc⟩
      have hgg' : g' = g := (hg' e heTc).1.symm.trans hgu
      intro e' he'; rw [← hgg']; exact (hg' e' he').1
    refine ⟨c, ⟨hctrs, heTc⟩, fun c' ⟨_, he'⟩ => ?_⟩
    exact ((mem_compEdges_iff B BF.edges c' e.1).mp (mem_filter.mp he').2).2.symm
  -- 1. Degree partition identity:
  have hsum_deg : ∀ v ∈ R, ∑ c ∈ trs, J.deg (B.proj π (compEdges B BF.edges c)) v = J.deg FJ v := by
    intro v hvR
    have hdisj : (trs : Set _).PairwiseDisjoint (fun c =>
        (B.proj π (compEdges B BF.edges c)).filter fun e => J.u e = v ∨ J.v e = v) := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro e he1 he2
      have h1 := ((mem_compEdges_iff B BF.edges c₁ e.1).mp (mem_filter.mp (mem_filter.mp he1).1).2).2
      have h2 := ((mem_compEdges_iff B BF.edges c₂ e.1).mp (mem_filter.mp (mem_filter.mp he2).1).2).2
      exact hne (h1.symm.trans h2)
    have hunion : trs.biUnion (fun c => (B.proj π (compEdges B BF.edges c)).filter fun e => J.u e = v ∨ J.v e = v) =
        FJ.filter (fun e => J.u e = v ∨ J.v e = v) := by
      ext e; simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨c, _, ⟨heTc, hinc⟩⟩
        exact ⟨mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff B BF.edges c e.1).mp (mem_filter.mp heTc).2).1⟩, hinc⟩
      · rintro ⟨heFJ, hinc⟩
        obtain ⟨c, ⟨hctrs, heTc⟩, _⟩ := hedge_in_R e heFJ v hvR hinc
        exact ⟨c, hctrs, heTc, hinc⟩
    change ∑ c ∈ trs, ((B.proj π (compEdges B BF.edges c)).filter fun e => J.u e = v ∨ J.v e = v).card =
      (FJ.filter fun e => J.u e = v ∨ J.v e = v).card
    rw [← Finset.card_biUnion hdisj, hunion]
  -- Helper: every edge of `T c` (`c ∈ trs`) has BOTH endpoints in `R`!
  have hTc_in_R : ∀ c ∈ trs, ∀ e ∈ B.proj π (compEdges B BF.edges c), J.u e ∈ R ∧ J.v e ∈ R := by
    intro c hc e he
    have hu : (J.toSimpleGraph FJ).connectedComponentMk (J.u e) = g := (mem_filter.mp hc).2.2 e he
    have heFJ : e ∈ FJ := mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff B BF.edges c e.1).mp (mem_filter.mp he).2).1⟩
    have hadj : (J.toSimpleGraph FJ).Adj (J.u e) (J.v e) := ⟨e, heFJ, Or.inl ⟨rfl, rfl⟩⟩
    have hv : (J.toSimpleGraph FJ).connectedComponentMk (J.v e) = g :=
      (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hu
    exact ⟨mem_filter.mpr ⟨mem_univ _, hu⟩, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  -- 2. Light vertex partition identity:
  have hsum_t : ∑ c ∈ trs, (trailLights B π (B.proj π (compEdges B BF.edges c))).card = L_R.card := by
    have hdisj : (trs : Set _).PairwiseDisjoint (fun c => trailLights B π (B.proj π (compEdges B BF.edges c))) := by
      intro c₁ hc₁ c₂ hc₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro v hv1 hv2
      have hvR : v ∈ R := by
        have hdeg2 : J.deg (B.proj π (compEdges B BF.edges c₁)) v = 2 := (mem_filter.mp hv1).2.2
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < J.deg (B.proj π (compEdges B BF.edges c₁)) v)
        obtain ⟨heT, hinc⟩ := mem_filter.mp he
        rcases hinc with rfl | rfl
        · exact (hTc_in_R c₁ hc₁ e heT).1
        · exact (hTc_in_R c₁ hc₁ e heT).2
      have hdFJ : J.deg FJ v = 2 := GroupExpansion.light_factor_deg_two B o BF π hπcp hP2 v (mem_filter.mp hv1).2.1
      have hge4 : 4 ≤ ∑ c ∈ trs, J.deg (B.proj π (compEdges B BF.edges c)) v := by
        have hsub : ({c₁, c₂} : Finset _) ⊆ trs := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact hc₁
          · rw [mem_singleton.mp hx]; exact hc₂
        have hle := Finset.sum_le_sum_of_subset (f := fun c => J.deg (B.proj π (compEdges B BF.edges c)) v) hsub
        rw [Finset.sum_pair hne, (mem_filter.mp hv1).2.2, (mem_filter.mp hv2).2.2] at hle
        exact hle
      rw [hsum_deg v hvR, hdFJ] at hge4; omega
    have hunion : trs.biUnion (fun c => trailLights B π (B.proj π (compEdges B BF.edges c))) = L_R := by
      ext v; simp only [mem_biUnion, trailLights, L_R, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, hd3, hT2⟩
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by change 0 < (B.quotient π).deg (B.proj π (compEdges B BF.edges c)) v; omega)
        obtain ⟨heT, hinc⟩ := mem_filter.mp he
        refine ⟨?_, hd3⟩
        rcases hinc with rfl | rfl
        · exact (hTc_in_R c hc e heT).1
        · exact (hTc_in_R c hc e heT).2
      · rintro ⟨hvR, hd3⟩
        have hdFJ : J.deg FJ v = 2 := GroupExpansion.light_factor_deg_two B o BF π hπcp hP2 v hd3
        have hsum2 : ∑ c ∈ trs, J.deg (B.proj π (compEdges B BF.edges c)) v = 2 := by
          rw [hsum_deg v hvR, hdFJ]
        have hex : ∃ c ∈ trs, 0 < J.deg (B.proj π (compEdges B BF.edges c)) v := by
          by_contra h0; push Not at h0
          have : ∑ c ∈ trs, J.deg (B.proj π (compEdges B BF.edges c)) v = 0 :=
            Finset.sum_eq_zero fun c hc => Nat.eq_zero_of_le_zero (h0 c hc)
          omega
        obtain ⟨c, hc, hpos⟩ := hex
        have hev : Even (J.deg (B.proj π (compEdges B BF.edges c)) v) :=
          J.even_deg_of_mem_coset_empty
            (B.proj_mem_coset_empty π (compEdges_mem_coset_empty B (twoFactor_mem_coset_empty B BF.isTwoFactor) c)) v
        have hle2 : J.deg (B.proj π (compEdges B BF.edges c)) v ≤ 2 := by
          rw [← hsum2]
          exact Finset.single_le_sum (f := fun x => J.deg (B.proj π (compEdges B BF.edges x)) v) (fun _ _ => Nat.zero_le _) hc
        have h2 : J.deg (B.proj π (compEdges B BF.edges c)) v = 2 := by rcases hev with ⟨k, hk⟩; omega
        exact ⟨c, hc, hd3, h2⟩
    rw [← Finset.card_biUnion hdisj, hunion]
  -- 4 & 3. Handshaking on each `T c` (`c ∈ trs`):
  have hTc_hs : ∀ c ∈ trs,
      2 * (B.proj π (compEdges B BF.edges c)).card =
        2 * (trailLights B π (B.proj π (compEdges B BF.edges c))).card +
        ∑ v ∈ H_R, J.deg (B.proj π (compEdges B BF.edges c)) v := by
    intro c hc
    let T := B.proj π (compEdges B BF.edges c)
    have hhs := J.sum_deg_eq_two_mul_in_add_cut T Finset.univ
    have h1 : (T.filter fun e => J.u e ∈ (Finset.univ : Finset P) ∧ J.v e ∈ (Finset.univ : Finset P)) = T := by ext e; simp
    have h2 : (T.filter fun e => (J.u e ∈ (Finset.univ : Finset P) ∧ J.v e ∉ (Finset.univ : Finset P)) ∨
        (J.u e ∉ (Finset.univ : Finset P) ∧ J.v e ∈ (Finset.univ : Finset P))) = ∅ := by ext e; simp
    rw [h1, h2, card_empty, add_zero] at hhs
    have hout0 : ∀ v ∉ R, J.deg T v = 0 := fun v hv => by
      by_contra hne
      obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨heT, hinc⟩ := mem_filter.mp he
      rcases hinc with rfl | rfl
      · exact hv (hTc_in_R c hc e heT).1
      · exact hv (hTc_in_R c hc e heT).2
    have hsumR : ∑ v : P, J.deg T v = ∑ v ∈ R, J.deg T v := by
      symm; refine Finset.sum_subset (Finset.subset_univ R) fun v _ hv => hout0 v hv
    have hpartR : R = L_R ∪ H_R := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hdisjLH : Disjoint L_R H_R := Finset.disjoint_sdiff
    have hsumL : ∑ v ∈ L_R, J.deg T v = 2 * (trailLights B π T).card := by
      have hsub : trailLights B π T ⊆ L_R := by
        intro v hv
        obtain ⟨hd3, hT2⟩ := (mem_filter.mp hv).2
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by change 0 < (B.quotient π).deg T v; omega)
        obtain ⟨heT, hinc⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨?_, hd3⟩
        rcases hinc with rfl | rfl
        · exact (hTc_in_R c hc e heT).1
        · exact (hTc_in_R c hc e heT).2
      have hrest0 : ∀ v ∈ L_R, v ∉ trailLights B π T → J.deg T v = 0 := by
        intro v hvL hvNT
        have hd3 : J.deg Finset.univ v = 3 := (mem_filter.mp hvL).2
        have hdFJ : J.deg FJ v = 2 := GroupExpansion.light_factor_deg_two B o BF π hπcp hP2 v hd3
        have hle2 : J.deg T v ≤ 2 := by
          rw [← hdFJ, ← hsum_deg v (Finset.filter_subset _ _ hvL)]
          exact Finset.single_le_sum (f := fun x => J.deg (B.proj π (compEdges B BF.edges x)) v) (fun _ _ => Nat.zero_le _) hc
        have hev : Even (J.deg T v) :=
          J.even_deg_of_mem_coset_empty
            (B.proj_mem_coset_empty π (compEdges_mem_coset_empty B (twoFactor_mem_coset_empty B BF.isTwoFactor) c)) v
        have hne2 : J.deg T v ≠ 2 := fun h2 => hvNT (mem_filter.mpr ⟨mem_univ _, hd3, h2⟩)
        rcases hev with ⟨k, hk⟩; omega
      calc ∑ v ∈ L_R, J.deg T v = ∑ v ∈ trailLights B π T, J.deg T v :=
            (Finset.sum_subset hsub hrest0).symm
        _ = ∑ _v ∈ trailLights B π T, 2 := Finset.sum_congr rfl fun v hv => (mem_filter.mp hv).2.2
        _ = 2 * (trailLights B π T).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hhs, hsumR, hpartR, Finset.sum_union hdisjLH, hsumL]
  have ht_le : ∀ c ∈ trs, (trailLights B π (B.proj π (compEdges B BF.edges c))).card ≤
      (B.proj π (compEdges B BF.edges c)).card := fun c hc => by
    have := hTc_hs c hc; omega
  have hsum_s : 2 * ∑ c ∈ trs, ((B.proj π (compEdges B BF.edges c)).card -
      (trailLights B π (B.proj π (compEdges B BF.edges c))).card) = ∑ v ∈ H_R, J.deg FJ v := by
    have hpt : ∀ c ∈ trs, 2 * ((B.proj π (compEdges B BF.edges c)).card -
        (trailLights B π (B.proj π (compEdges B BF.edges c))).card) =
        ∑ v ∈ H_R, J.deg (B.proj π (compEdges B BF.edges c)) v := fun c hc => by
      have h1 := hTc_hs c hc; have h2 := ht_le c hc; omega
    rw [Finset.mul_sum, Finset.sum_congr rfl hpt, Finset.sum_comm]
    exact Finset.sum_congr rfl fun v hv => hsum_deg v (Finset.sdiff_subset hv)
  -- 5. Five-exit bound:
  have hfive : 2 ≤ Fintype.card (J.toSimpleGraph FJ).ConnectedComponent →
      5 ≤ L_R.card + ∑ v ∈ H_R, (J.deg Finset.univ v - J.deg FJ v) := by
    intro hq2
    have hcut5 : 5 ≤ (J.edgesCut R).card :=
      GroupExpansion.single_group_cut_ge_five B o BF π hπcp (by convert hq2) g
    -- Every `e ∈ J.edgesCut R` is NOT in `FJ` and has an endpoint in `R`!
    have hsub : J.edgesCut R ⊆ R.biUnion (fun v => (Finset.univ \ FJ).filter fun e => J.u e = v ∨ J.v e = v) := by
      intro e he
      have hneFJ : e ∉ FJ := by
        intro heFJ
        have hadj : (J.toSimpleGraph FJ).Adj (J.u e) (J.v e) := ⟨e, heFJ, Or.inl ⟨rfl, rfl⟩⟩
        have hmk := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
        rcases (mem_filter.mp he).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hv (mem_filter.mpr ⟨mem_univ _, hmk.symm.trans (mem_filter.mp hu).2⟩)
        · exact hu (mem_filter.mpr ⟨mem_univ _, hmk.trans (mem_filter.mp hv).2⟩)
      rcases (mem_filter.mp he).2 with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact mem_biUnion.mpr ⟨J.u e, hu, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hneFJ⟩, Or.inl rfl⟩⟩
      · exact mem_biUnion.mpr ⟨J.v e, hv, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hneFJ⟩, Or.inr rfl⟩⟩
    have hle_sum : (J.edgesCut R).card ≤ ∑ v ∈ R, (J.deg Finset.univ v - J.deg FJ v) := by
      calc (J.edgesCut R).card
          ≤ (R.biUnion (fun v => (Finset.univ \ FJ).filter fun e => J.u e = v ∨ J.v e = v)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ v ∈ R, ((Finset.univ \ FJ).filter fun e => J.u e = v ∨ J.v e = v).card := Finset.card_biUnion_le
        _ = ∑ v ∈ R, (J.deg Finset.univ v - J.deg FJ v) := Finset.sum_congr rfl fun v _ => by
            have hsubF : (FJ.filter fun e => J.u e = v ∨ J.v e = v) ⊆
                (Finset.univ.filter fun e => J.u e = v ∨ J.v e = v) :=
              Finset.filter_subset_filter _ (Finset.subset_univ _)
            have heq : ((Finset.univ \ FJ).filter fun e => J.u e = v ∨ J.v e = v) =
                (Finset.univ.filter fun e => J.u e = v ∨ J.v e = v) \ (FJ.filter fun e => J.u e = v ∨ J.v e = v) := by
              ext e; simp only [mem_filter, mem_sdiff, mem_univ, true_and]; tauto
            rw [heq, Finset.card_sdiff_of_subset hsubF]; rfl
    have hpartR : R = L_R ∪ H_R := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hL_sum : ∑ v ∈ L_R, (J.deg Finset.univ v - J.deg FJ v) = L_R.card := by
      calc ∑ v ∈ L_R, (J.deg Finset.univ v - J.deg FJ v)
          = ∑ _v ∈ L_R, 1 := Finset.sum_congr rfl fun v hv => by
              have hd3 : J.deg Finset.univ v = 3 := (mem_filter.mp hv).2
              have hf2 : J.deg FJ v = 2 := GroupExpansion.light_factor_deg_two B o BF π hπcp hP2 v hd3
              omega
        _ = L_R.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hle_sum' : (J.edgesCut R).card ≤ L_R.card + ∑ v ∈ H_R, (J.deg Finset.univ v - J.deg FJ v) := by
      calc (J.edgesCut R).card ≤ ∑ v ∈ R, (J.deg Finset.univ v - J.deg FJ v) := hle_sum
        _ = ∑ v ∈ L_R ∪ H_R, (J.deg Finset.univ v - J.deg FJ v) := by rw [← hpartR]
        _ = (∑ v ∈ L_R, (J.deg Finset.univ v - J.deg FJ v)) + ∑ v ∈ H_R, (J.deg Finset.univ v - J.deg FJ v) :=
            Finset.sum_union Finset.disjoint_sdiff
        _ = L_R.card + ∑ v ∈ H_R, (J.deg Finset.univ v - J.deg FJ v) := by rw [hL_sum]
    omega
  exact ⟨hsum_deg, hsum_t, hsum_s, ht_le, hfive⟩

/-- **Proposition 10.1 Wired to Minimal Blocks (`local_group_credit_ge_two_a`):**
For ANY minimal cubic block `(B, o)` (`4 ≤ |V|`), `BF : BlockFactor B o`, connected partition
`π : V → P` with `3 ≤ |P|` and `2 ≤ q = J.kappa FJ`, and ANY group `g` of `(J, FJ)`:
allowing a fictitious bonus `b = 1/8` ONLY if `g` is the group of `π o` (and `0` otherwise),
the local group credit satisfies `2 * a ≤ groupCredit + b`! -/
theorem local_group_credit_ge_two_a
    {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
    [DecidableEq V] [DecidableEq E] [DecidableEq P]
    (tp : TargetParam)
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B) (hV4 : 4 ≤ Fintype.card V)
    (o : V) (BF : BlockFactor B o)
    (π : V → P) (hπcp : B.ConnectedPartition π) (hP3 : 3 ≤ Fintype.card P)
    (hq2 : 2 ≤ Fintype.card ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent) :
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    let R := J.compVerts FJ g
    let trs := Finset.univ.filter fun c : (B.toSimpleGraph BF.edges).ConnectedComponent =>
      (B.proj π (compEdges B BF.edges c)).Nonempty ∧
      ∀ e ∈ B.proj π (compEdges B BF.edges c), (J.toSimpleGraph FJ).connectedComponentMk (J.u e) = g
    let b : ℚ := if (J.toSimpleGraph FJ).connectedComponentMk (π o) = g then 1 / 8 else 0
    2 * a ≤ (∑ v ∈ R, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v)) +
      markedBonus B o BF π g + (∑ c ∈ trs, localTrailExpGain B hmin hV4 o BF π c) + b := by
  intro J FJ R trs b
  have hP2 : 2 ≤ Fintype.card P := by omega
  have hJ3 : IsKEdgeConnected J 3 := GroupExpansion.quotient_threeEC B π hπcp hmin.2.2.1
  have hdeg_ge3 : ∀ v : P, 3 ≤ J.deg Finset.univ v := fun v =>
    GroupExpansion.deg_ge_three_of_threeEC J hJ3 hP2 v
  have hFJ_ev : FJ ∈ J.coset ∅ := GroupExpansion.proj_factor_mem_coset_empty B o BF π
  have hbon_nn : 0 ≤ markedBonus B o BF π g := markedBonus_nonneg B o BF π g
  have hb_nn : 0 ≤ b := by dsimp only [b]; split_ifs <;> norm_num
  let L_R := R.filter fun v => J.deg Finset.univ v = 3
  let H_R := R \ L_R
  have hpart : R = L_R ∪ H_R := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
  have hdisjLH : Disjoint L_R H_R := Finset.disjoint_sdiff
  have hgrp := group_deg_sum_identities B o BF π hπcp hP2 g
  have hsum_deg : ∀ v ∈ R, ∑ c ∈ trs, J.deg (B.proj π (compEdges B BF.edges c)) v = J.deg FJ v := hgrp.1
  have hsum_t : ∑ c ∈ trs, (trailLights B π (B.proj π (compEdges B BF.edges c))).card = L_R.card := hgrp.2.1
  have hsum_s : 2 * ∑ c ∈ trs, ((B.proj π (compEdges B BF.edges c)).card -
      (trailLights B π (B.proj π (compEdges B BF.edges c))).card) = ∑ v ∈ H_R, J.deg FJ v := hgrp.2.2.1
  have ht_le : ∀ c ∈ trs, (trailLights B π (B.proj π (compEdges B BF.edges c))).card ≤
      (B.proj π (compEdges B BF.edges c)).card := hgrp.2.2.2.1
  have hexits : 5 ≤ L_R.card + ∑ v ∈ H_R, (J.deg Finset.univ v - J.deg FJ v) := hgrp.2.2.2.2 hq2
  -- Case A: some vertex `v ∈ R` has `J.deg FJ v = 0` → `R = {v}`, `5 ≤ d v`, `trs = ∅`!
  by_cases hzero : ∃ v ∈ R, J.deg FJ v = 0
  · obtain ⟨v, hvR, hv0⟩ := hzero
    have hR_sing : R = {v} := by
      ext w; simp only [R, Coset.Multigraph.compVerts, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hwg
        have hr : (J.toSimpleGraph FJ).Reachable v w :=
          SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hvR).2.trans hwg.symm)
        obtain ⟨wk⟩ := hr
        cases wk with
        | nil => rfl
        | @cons _ b _ hadj _ =>
          rcases hadj with ⟨e, heFJ, hpair⟩
          have hpos : 0 < J.deg FJ v := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heFJ, by
            rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]⟩⟩
          omega
      · rintro rfl; exact (mem_filter.mp hvR).2
    have htrs_emp : trs = ∅ := by
      ext c; simp only [trs, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      rintro ⟨e, heT⟩ hall
      have huR : J.u e ∈ R := mem_filter.mpr ⟨mem_univ _, hall e heT⟩
      rw [hR_sing, mem_singleton] at huR
      have heFJ : e ∈ FJ := mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff B BF.edges c e.1).mp (mem_filter.mp heT).2).1⟩
      have hpos : 0 < J.deg FJ v := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heFJ, Or.inl huR⟩⟩
      omega
    have hd5 : 5 ≤ J.deg Finset.univ v := by
      have hcut5 : 5 ≤ (J.edgesCut R).card :=
        GroupExpansion.single_group_cut_ge_five B o BF π hπcp (by convert hq2) g
      have hcut_eq : (J.edgesCut R).card = J.deg Finset.univ v := by
        rw [hR_sing, GroupExpansion.edgesCut_singleton]; rfl
      omega
    rw [hR_sing, Finset.sum_singleton, hv0, Nat.sub_zero, htrs_emp, Finset.sum_empty]
    linarith [betaParam_zero_factor_gt_two_a tp hd5]
  · -- All vertices in `R` have `0 < J.deg FJ v`!
    push Not at hzero
    have hL_spec : ∀ v ∈ L_R, J.deg Finset.univ v = 3 ∧ J.deg FJ v = 2 := fun v hv =>
      ⟨(mem_filter.mp hv).2, GroupExpansion.light_factor_deg_two B o BF π hπcp hP2 v (mem_filter.mp hv).2⟩
    have hH_spec : ∀ v ∈ H_R, 4 ≤ J.deg Finset.univ v ∧ 0 < J.deg FJ v ∧
        J.deg FJ v ≤ J.deg Finset.univ v ∧ Even (J.deg FJ v) := by
      intro v hv
      have hvR : v ∈ R := Finset.sdiff_subset hv
      have hne3 : J.deg Finset.univ v ≠ 3 := fun h3 => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvR, h3⟩)
      have hd3 := hdeg_ge3 v
      have hfpos : 0 < J.deg FJ v := Nat.pos_of_ne_zero (hzero v hvR)
      have hfle : J.deg FJ v ≤ J.deg Finset.univ v :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      exact ⟨by omega, hfpos, hfle, J.even_deg_of_mem_coset_empty hFJ_ev v⟩
    -- Generic local switch loss lower bound: `∑ c ∈ trs, localTrailExpGain c ≥ -lam * (∑_{H_R} f) / 2`!
    have hgain_gen : -lam * ((∑ v ∈ H_R, (J.deg FJ v : ℚ)) / 2) ≤
        ∑ c ∈ trs, localTrailExpGain B hmin hV4 o BF π c := by
      have hpt : ∀ c ∈ trs, -lam * (((B.proj π (compEdges B BF.edges c)).card -
          (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) ≤
          localTrailExpGain B hmin hV4 o BF π c := fun c hc =>
        localTrailExpGain_ge_neg_lam_all B hmin hV4 o BF π hπcp (Or.inl hP3) c (mem_filter.mp hc).2.1
      have hsum_sQ : (2 : ℚ) * ∑ c ∈ trs, (((B.proj π (compEdges B BF.edges c)).card -
          (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) =
          ∑ v ∈ H_R, (J.deg FJ v : ℚ) := by exact_mod_cast hsum_s
      calc -lam * ((∑ v ∈ H_R, (J.deg FJ v : ℚ)) / 2)
          = ∑ c ∈ trs, -lam * (((B.proj π (compEdges B BF.edges c)).card -
              (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) := by
            rw [← Finset.mul_sum, ← hsum_sQ]; ring
        _ ≤ ∑ c ∈ trs, localTrailExpGain B hmin hV4 o BF π c := Finset.sum_le_sum hpt
    -- Split on `H_R`:
    by_cases hHemp : H_R = ∅
    · -- **Case B: Pure Group (`H_R = ∅`, `R = L_R`, `k := R.card ≥ 5`)!**
      have hRL : R = L_R := by rw [hpart, hHemp, Finset.union_empty]
      have hk5 : 5 ≤ R.card := by rw [hHemp, Finset.sum_empty, add_zero] at hexits; rwa [hRL]
      have hsum_beta : ∑ v ∈ R, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v) =
          (R.card : ℚ) * gammaParam tp := by
        calc ∑ v ∈ R, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v)
            = ∑ _v ∈ R, gammaParam tp := Finset.sum_congr rfl fun v hv => by
                obtain ⟨hd3, hf2⟩ := hL_spec v (hRL ▸ hv)
                rw [hd3, hf2]; exact betaParam_three_one tp
          _ = (R.card : ℚ) * gammaParam tp := by rw [Finset.sum_const, nsmul_eq_mul]
      -- Since `H_R = ∅`, EVERY `c ∈ trs` has `s(c) = 0`, AND `trs` is a SINGLETON `{c₀}`!
      have hs0_all : ∀ c ∈ trs, (B.proj π (compEdges B BF.edges c)).card -
          (trailLights B π (B.proj π (compEdges B BF.edges c))).card = 0 := by
        rw [hHemp, Finset.sum_empty] at hsum_s
        intro c hc
        have h0 : ∑ x ∈ trs, ((B.proj π (compEdges B BF.edges x)).card -
            (trailLights B π (B.proj π (compEdges B BF.edges x))).card) = 0 := by omega
        exact (Finset.sum_eq_zero_iff.mp h0) c hc
      -- Show `trs` is a singleton `{c₀}`: pick any `v₀ ∈ R`, its unique incident circuit `c₀ ∈ trs` covers all of `R`!
      obtain ⟨v₀, hv₀R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      have hv₀_deg2 : J.deg FJ v₀ = 2 := (hL_spec v₀ (hRL ▸ hv₀R)).2
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < J.deg FJ v₀)
      obtain ⟨he₀FJ, hinc₀⟩ := mem_filter.mp he₀
      let c₀ := (B.toSimpleGraph BF.edges).connectedComponentMk (B.u e₀.1)
      have he₀T : e₀ ∈ B.proj π (compEdges B BF.edges c₀) :=
        mem_filter.mpr ⟨mem_univ _, (mem_compEdges_iff B BF.edges c₀ e₀.1).mpr ⟨(mem_filter.mp he₀FJ).2, rfl⟩⟩
      have hc₀_trs : c₀ ∈ trs := by
        refine mem_filter.mpr ⟨mem_univ _, ⟨e₀, he₀T⟩, ?_⟩
        obtain ⟨g', hg'⟩ := proj_compEdges_group_unique B BF.isTwoFactor π c₀ ⟨e₀, he₀T⟩
        have hgu : (J.toSimpleGraph FJ).connectedComponentMk (J.u e₀) = g := by
          have hv0g : (J.toSimpleGraph FJ).connectedComponentMk v₀ = g := (mem_filter.mp hv₀R).2
          rcases hinc₀ with rfl | rfl
          · exact hv0g
          · exact (SimpleGraph.ConnectedComponent.eq.mpr
              (SimpleGraph.Adj.reachable (show (J.toSimpleGraph FJ).Adj (J.u e₀) (J.v e₀) from ⟨e₀, he₀FJ, Or.inl ⟨rfl, rfl⟩⟩))).trans hv0g
        have hgg' : g' = g := (hg' e₀ he₀T).1.symm.trans hgu
        intro e he; rw [← hgg']; exact (hg' e he).1
      -- Show every vertex `v ∈ R` has `J.deg (T c₀) v = 2` (by walk from `v₀` in `FJ`), hence `trs = {c₀}`!
      have hTc0_deg2 : ∀ v ∈ R, J.deg (B.proj π (compEdges B BF.edges c₀)) v = 2 := by
        have hstep : ∀ {x y : P}, (J.toSimpleGraph FJ).Adj x y → x ∈ R →
            J.deg (B.proj π (compEdges B BF.edges c₀)) x = 2 →
            J.deg (B.proj π (compEdges B BF.edges c₀)) y = 2 := by
          intro x y ⟨e, heFJ, hpair⟩ hxR hx2
          have hyR : y ∈ R := by
            have hxk : (J.toSimpleGraph FJ).connectedComponentMk x = g := (mem_filter.mp hxR).2
            have hadj : (J.toSimpleGraph FJ).Adj x y := ⟨e, heFJ, hpair⟩
            exact mem_filter.mpr ⟨mem_univ _, (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hxk⟩
          have hx_degFJ : J.deg FJ x = 2 := (hL_spec x (hRL ▸ hxR)).2
          have hsub : ((B.proj π (compEdges B BF.edges c₀)).filter fun a => J.u a = x ∨ J.v a = x) ⊆
              (FJ.filter fun a => J.u a = x ∨ J.v a = x) :=
            Finset.filter_subset_filter _ (fun a ha => mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff B BF.edges c₀ a.1).mp (mem_filter.mp ha).2).1⟩)
          have heq := Finset.eq_of_subset_of_card_le hsub (by change J.deg FJ x ≤ J.deg (B.proj π (compEdges B BF.edges c₀)) x; omega)
          have hinc_x : J.u e = x ∨ J.v e = x := by rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
          have heT : e ∈ B.proj π (compEdges B BF.edges c₀) := (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨heFJ, hinc_x⟩)).1
          have hinc_y : J.u e = y ∨ J.v e = y := by rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]
          have hpos_y : 0 < J.deg (B.proj π (compEdges B BF.edges c₀)) y :=
            Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heT, hinc_y⟩⟩
          have hev_y : Even (J.deg (B.proj π (compEdges B BF.edges c₀)) y) :=
            J.even_deg_of_mem_coset_empty
              (B.proj_mem_coset_empty π (compEdges_mem_coset_empty B (twoFactor_mem_coset_empty B BF.isTwoFactor) c₀)) y
          have hle2_y : J.deg (B.proj π (compEdges B BF.edges c₀)) y ≤ 2 := by
            rw [← (hL_spec y (hRL ▸ hyR)).2, ← hsum_deg y hyR]
            exact Finset.single_le_sum (f := fun c => J.deg (B.proj π (compEdges B BF.edges c)) y) (fun _ _ => Nat.zero_le _) hc₀_trs
          rcases hev_y with ⟨k, hk⟩; omega
        have hv0_2 : J.deg (B.proj π (compEdges B BF.edges c₀)) v₀ = 2 := by
          have hpos : 0 < J.deg (B.proj π (compEdges B BF.edges c₀)) v₀ :=
            Finset.card_pos.mpr ⟨e₀, mem_filter.mpr ⟨he₀T, hinc₀⟩⟩
          have hev : Even (J.deg (B.proj π (compEdges B BF.edges c₀)) v₀) :=
            J.even_deg_of_mem_coset_empty
              (B.proj_mem_coset_empty π (compEdges_mem_coset_empty B (twoFactor_mem_coset_empty B BF.isTwoFactor) c₀)) v₀
          have hle2 : J.deg (B.proj π (compEdges B BF.edges c₀)) v₀ ≤ 2 := by
            rw [← hv₀_deg2, ← hsum_deg v₀ hv₀R]
            exact Finset.single_le_sum (f := fun c => J.deg (B.proj π (compEdges B BF.edges c)) v₀) (fun _ _ => Nat.zero_le _) hc₀_trs
          rcases hev with ⟨k, hk⟩; omega
        intro v hvR
        have hr : (J.toSimpleGraph FJ).Reachable v₀ v :=
          SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hv₀R).2.trans (mem_filter.mp hvR).2.symm)
        obtain ⟨wk⟩ := hr
        suffices ∀ {a b : P}, (J.toSimpleGraph FJ).Walk a b → a ∈ R →
            J.deg (B.proj π (compEdges B BF.edges c₀)) a = 2 →
            J.deg (B.proj π (compEdges B BF.edges c₀)) b = 2 from this wk hv₀R hv0_2
        intro a b wk'
        induction wk' with
        | nil => intro _ ha; exact ha
        | @cons a b d hadj _ ih =>
          intro haR ha2
          have hbR : b ∈ R := mem_filter.mpr ⟨mem_univ _,
            (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans (mem_filter.mp haR).2⟩
          exact ih hbR (hstep hadj haR ha2)
      have htrs_eq : trs = {c₀} := by
        ext c; simp only [mem_singleton]
        constructor
        · intro hc
          obtain ⟨e, he⟩ := (mem_filter.mp hc).2.1
          have huR : J.u e ∈ R := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.2 e he⟩
          have hpos : 0 < J.deg (B.proj π (compEdges B BF.edges c)) (J.u e) :=
            Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨he, Or.inl rfl⟩⟩
          by_contra hne
          have hsum := hsum_deg (J.u e) huR
          have h2 : J.deg FJ (J.u e) = 2 := (hL_spec (J.u e) (hRL ▸ huR)).2
          have hle := Finset.sum_le_sum_of_subset (f := fun x => J.deg (B.proj π (compEdges B BF.edges x)) (J.u e))
            (show ({c, c₀} : Finset _) ⊆ trs by intro x hx; rcases mem_insert.mp hx with rfl | hx; exact hc; rw [mem_singleton.mp hx]; exact hc₀_trs)
          rw [Finset.sum_pair hne, hTc0_deg2 (J.u e) huR, hsum, h2] at hle; omega
        · rintro rfl; exact hc₀_trs
      -- Also `compEdges B BF.edges c₀ ≠ BF.edges` (since `2 ≤ q`, pick `g' ≠ g`, its vertices aren't in `R`!)
      -- and `(B.compVerts BF.edges c₀).card = R.card` (every `v ∈ R` is light → singleton fiber)!
      have hV_c0_card : (B.compVerts BF.edges c₀).card = R.card := by
        -- Every `x ∈ B.compVerts BF.edges c₀` has `π x ∈ R` (since `x` has degree 2 in `D`, and `R` is singleton fibers!)
        have hfib_sing : ∀ q ∈ R, ∃ w : V, B.fiber π q = {w} := fun q hq =>
          Finset.card_eq_one.mp (GroupExpansion.light_fiber_card_one B hmin π hπcp hP3 q (hL_spec q (hRL ▸ hq)).1)
        -- Every `q ∈ R` has its unique vertex `w` in `B.compVerts BF.edges c₀` (since `J.deg T_c0 q = 2 > 0`)!
        have hR_le : R.card ≤ (B.compVerts BF.edges c₀).card := by
          refine Finset.card_le_card_of_injOn (fun q => if hq : q ∈ R then (hfib_sing q hq).choose else o) ?_ ?_
          · intro q hq
            have hq' : q ∈ R := hq
            dsimp only
            rw [dite_eq_left hq']
            set w := (hfib_sing q hq).choose
            have hwfib : B.fiber π q = {w} := (hfib_sing q hq).choose_spec
            have hpos : 0 < (compEdges B BF.edges c₀ ∩ B.edgesCut (B.fiber π q)).card := by
              rw [← B.deg_quotient_proj]; change 0 < J.deg (B.proj π (compEdges B BF.edges c₀)) q
              rw [hTc0_deg2 q hq]; omega
            obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
            obtain ⟨heD, heCut⟩ := mem_inter.mp he
            rcases (mem_filter.mp heCut).2 with ⟨hu, _⟩ | ⟨_, hv⟩
            · rw [hwfib, mem_singleton] at hu
              exact mem_filter.mpr ⟨mem_univ _, hu ▸ ((mem_compEdges_iff B BF.edges c₀ e).mp heD).2⟩
            · rw [hwfib, mem_singleton] at hv
              exact mem_filter.mpr ⟨mem_univ _, hv ▸ compEdges_v_eq B BF.edges c₀ heD⟩
          · intro q₁ hq₁ q₂ hq₂ hEq
            have hq₁' : q₁ ∈ R := hq₁
            have hq₂' : q₂ ∈ R := hq₂
            dsimp only at hEq
            rw [dite_eq_left hq₁', dite_eq_left hq₂'] at hEq
            set w₁ := (hfib_sing q₁ hq₁).choose
            set w₂ := (hfib_sing q₂ hq₂).choose
            have hm1 : w₁ ∈ B.fiber π q₁ := (hfib_sing q₁ hq₁).choose_spec.symm ▸ mem_singleton_self w₁
            have hm2 : w₂ ∈ B.fiber π q₂ := (hfib_sing q₂ hq₂).choose_spec.symm ▸ mem_singleton_self w₂
            exact ((mem_filter.mp hm1).2).symm.trans (hEq ▸ (mem_filter.mp hm2).2)
        have hV_le : (B.compVerts BF.edges c₀).card ≤ R.card := by
          -- Every edge of `compEdges B BF.edges c₀` crosses `π` (since `compVerts` starts at a vertex of `R`
          -- whose fiber is a singleton, and each step moves to a neighbor in `R` with singleton fiber)!
          have hcard_D := compEdges_card_eq_compVerts_card B BF.isTwoFactor c₀
          have hT_card : (B.proj π (compEdges B BF.edges c₀)).card = R.card := by
            have ht0 := hs0_all c₀ hc₀_trs
            have ht_eq : (trailLights B π (B.proj π (compEdges B BF.edges c₀))).card = R.card := by
              rw [htrs_eq, Finset.sum_singleton] at hsum_t; rwa [hRL]
            have hle := ht_le c₀ hc₀_trs
            omega
          -- Actually prove directly `∀ x ∈ B.compVerts BF.edges c₀, π x ∈ R`!
          have hall_R : ∀ x ∈ B.compVerts BF.edges c₀, π x ∈ R := by
            have hbase : π (B.u e₀.1) ∈ R := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc₀_trs).2.2 e₀ he₀T⟩
            have hbase_c : (B.toSimpleGraph BF.edges).connectedComponentMk (B.u e₀.1) = c₀ := rfl
            intro x hx
            obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact (hbase_c.trans (mem_filter.mp hx).2.symm)
            suffices ∀ {a b : V}, (B.toSimpleGraph BF.edges).Walk a b →
                (B.toSimpleGraph BF.edges).connectedComponentMk a = c₀ → π a ∈ R → π b ∈ R from
              this wk hbase_c hbase
            intro a b wk'
            induction wk' with
            | nil => intro _ ha; exact ha
            | @cons a b d hadj _ ih =>
              intro hac haR
              rcases hadj with ⟨e, heF, hpair⟩
              have hbc : (B.toSimpleGraph BF.edges).connectedComponentMk b = c₀ :=
                (SimpleGraph.ConnectedComponent.eq.mpr
                  (SimpleGraph.Adj.reachable (show (B.toSimpleGraph BF.edges).Adj a b from ⟨e, heF, hpair⟩)).symm).trans hac
              obtain ⟨wa, hwa⟩ := hfib_sing (π a) haR
              have ha_eq : a = wa := mem_singleton.mp (hwa ▸ mem_filter.mpr ⟨mem_univ _, rfl⟩)
              have hab_ne : a ≠ b := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact B.loopless e
                · exact (B.loopless e).symm
              have hπne : π a ≠ π b := fun h => hab_ne (ha_eq.trans (mem_singleton.mp (hwa ▸ mem_filter.mpr ⟨mem_univ _, h.symm⟩)).symm)
              have hcr : π (B.u e) ≠ π (B.v e) := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hπne; exact hπne.symm]
              have heFJ : (⟨e, hcr⟩ : B.Crossing π) ∈ FJ := mem_filter.mpr ⟨mem_univ _, heF⟩
              have hadjJ : (J.toSimpleGraph FJ).Adj (π a) (π b) := by
                refine ⟨⟨e, hcr⟩, heFJ, ?_⟩
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
              have hbR : π b ∈ R := mem_filter.mpr ⟨mem_univ _,
                (SimpleGraph.ConnectedComponent.eq.mpr hadjJ.symm.reachable).trans (mem_filter.mp haR).2⟩
              exact ih hbc hbR
          refine Finset.card_le_card_of_injOn π (fun x hx => hall_R x hx) ?_
          intro x hx y hy hπeq
          obtain ⟨w, hw⟩ := hfib_sing (π x) (hall_R x hx)
          have hx' : x = w := mem_singleton.mp (hw ▸ mem_filter.mpr ⟨mem_univ _, rfl⟩)
          have hy' : y = w := mem_singleton.mp (hw ▸ mem_filter.mpr ⟨mem_univ _, hπeq.symm⟩)
          exact hx'.trans hy'.symm
        omega
      have hnonHam : compEdges B BF.edges c₀ ≠ BF.edges := by
        intro heq
        obtain ⟨g', hg'ne⟩ : ∃ g' : (J.toSimpleGraph FJ).ConnectedComponent, g' ≠ g := by
          have : 1 < (Finset.univ : Finset (J.toSimpleGraph FJ).ConnectedComponent).card := by
            rw [Finset.card_univ]; exact lt_of_lt_of_le (by omega) hq2
          obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp this
          by_cases ha : a = g
          · exact ⟨b, ha ▸ hab.symm⟩
          · exact ⟨a, ha⟩
        have hP_lt : R.card < Fintype.card P := by
          have hss : R ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hall => by
            have hm : g'.out ∈ R := hall.symm ▸ mem_univ _
            exact hg'ne (g'.out_eq.symm.trans (mem_filter.mp hm).2)⟩
          have := Finset.card_lt_card hss; rwa [Finset.card_univ] at this
        have hP_le_V : Fintype.card P ≤ Fintype.card V :=
          Fintype.card_le_of_surjective π hπcp.surj
        have hV_eq : B.compVerts BF.edges c₀ = Finset.univ := by
          ext v; simp only [Coset.Multigraph.compVerts, mem_filter, mem_univ, true_and, iff_true]
          obtain ⟨e', he'⟩ := Finset.card_pos.mp (by rw [BF.isTwoFactor v]; omega : 0 < B.deg BF.edges v)
          obtain ⟨he'F, hinc'⟩ := mem_filter.mp he'
          have he'D : e' ∈ compEdges B BF.edges c₀ := heq.symm ▸ he'F
          rcases hinc' with rfl | rfl
          · exact ((mem_compEdges_iff B BF.edges c₀ e').mp he'D).2
          · exact compEdges_v_eq B BF.edges c₀ he'D
        have hcV : (B.compVerts BF.edges c₀).card = Fintype.card V := by rw [hV_eq, Finset.card_univ]
        omega
      -- Now split on `R.card ≤ 10` vs `11 ≤ R.card`!
      rw [hsum_beta, htrs_eq, Finset.sum_singleton]
      by_cases hk10 : R.card ≤ 10
      · have hle10 : (B.compVerts BF.edges c₀).card ≤ 10 := by omega
        obtain ⟨_, _, hpure, _⟩ := localTrailExpGain_spec_analysis B hmin hV4 o BF π hπcp (Or.inl hP3)
          c₀ hnonHam hle10 (mem_filter.mp hc₀_trs).2.1
        obtain ⟨ht_eq, hgain_ge⟩ := hpure (hs0_all c₀ hc₀_trs)
        have hspec_k : (chosenTriggerSpec B hmin hV4 o BF c₀ hnonHam hle10).row.k = R.card := by
          have htR : (trailLights B π (B.proj π (compEdges B BF.edges c₀))).card = R.card := by
            rw [htrs_eq, Finset.sum_singleton] at hsum_t; rwa [hRL]
          omega
        set spec := chosenTriggerSpec B hmin hV4 o BF c₀ hnonHam hle10
        have hprop := (prop_pure_group_credit tp).1 spec.row
        dsimp only at hprop
        rw [hspec_k] at hprop
        -- Check bonus: `bon ≤ markedBonus + b`!
        have hbon_le : (if R.card = 5 then (1 / 8 : ℚ) else if R.card = 6 then 1 / 16 else 0) ≤
            markedBonus B o BF π g + b := by
          by_cases h5 : R.card = 5
          · rw [ite_eq_left h5]
            by_cases ho : (J.toSimpleGraph FJ).connectedComponentMk (π o) = g
            · dsimp only [b]; rw [ite_eq_left ho]; linarith
            · have hp5 : GroupExpansion.IsPureGroup J FJ g 5 :=
                ⟨h5, fun v hv => (hL_spec v (hRL ▸ hv)).1⟩
              have hmb : markedBonus B o BF π g = 1 / 8 := by
                unfold markedBonus; rw [ite_eq_right ho, ite_eq_left hp5]
              rw [hmb]; linarith
          · rw [ite_eq_right h5]
            by_cases h6 : R.card = 6
            · rw [ite_eq_left h6]
              by_cases ho : (J.toSimpleGraph FJ).connectedComponentMk (π o) = g
              · dsimp only [b]; rw [ite_eq_left ho]; linarith
              · have hp6 : GroupExpansion.IsPureGroup J FJ g 6 :=
                  ⟨h6, fun v hv => (hL_spec v (hRL ▸ hv)).1⟩
                have hnp5 : ¬ GroupExpansion.IsPureGroup J FJ g 5 := fun h => by
                  have h5' : R.card = 5 := h.1; omega
                have hmb : markedBonus B o BF π g = 1 / 16 := by
                  unfold markedBonus; rw [ite_eq_right ho, ite_eq_right hnp5, ite_eq_left hp6]
                rw [hmb]; linarith
            · rw [ite_eq_right h6]; linarith
        linarith
      · -- `11 ≤ R.card`: `localTrailExpGain c₀ = 0` since `10 < (compVerts c₀).card`!
        have hgt10 : ¬ (B.compVerts BF.edges c₀).card ≤ 10 := by omega
        have hgain0 : localTrailExpGain B hmin hV4 o BF π c₀ = 0 := by
          unfold localTrailExpGain blockTrigger
          have hno : ¬ ∃ c' : (B.toSimpleGraph BF.edges).ConnectedComponent,
              compEdges B BF.edges c' = compEdges B BF.edges c₀ ∧
              compEdges B BF.edges c₀ ≠ BF.edges ∧ (B.compVerts BF.edges c').card ≤ 10 := by
            rintro ⟨c', hceq, _, hle⟩
            exact hgt10 ((compEdges_injective B BF.isTwoFactor hceq) ▸ hle)
          simp [dite_eq_right hno]
        rw [hgain0]
        linarith [(prop_pure_group_credit tp).2 R.card (by omega)]
    · -- **Heavy Group (`H_R.Nonempty`)!**
      have hH_ne : H_R.Nonempty := Finset.ne_empty_iff_nonempty.mp hHemp
      by_cases hnon44 : ∃ v₀ ∈ H_R, ¬ (J.deg Finset.univ v₀ = 4 ∧ J.deg FJ v₀ = 4)
      · -- **Case C: At least one non-`(4,4)` heavy vertex!**
        have hcr := prop_non_deg4_heavy_credit tp R L_R H_R (J.deg Finset.univ) (J.deg FJ)
          (∑ c ∈ trs, localTrailExpGain B hmin hV4 o BF π c) (markedBonus B o BF π g + b)
          hpart hdisjLH hL_spec hH_spec hexits (by linarith) hgain_gen hnon44
        linarith
      · -- **Case D: All-`(4,4)` heavy group (`∀ v ∈ H_R, d v = 4 ∧ f v = 4`)!**
        have hall44 : ∀ v ∈ H_R, J.deg Finset.univ v = 4 ∧ J.deg FJ v = 4 := by
          intro v hv; by_contra hn; exact hnon44 ⟨v, hv, hn⟩
        let ν := H_R.card
        let z := L_R.card
        have hν1 : 1 ≤ ν := Finset.card_pos.mpr hH_ne
        have hz5 : 5 ≤ z := by
          have h0 : ∑ v ∈ H_R, (J.deg Finset.univ v - J.deg FJ v) = 0 :=
            Finset.sum_eq_zero fun v hv => by obtain ⟨h1, h2⟩ := hall44 v hv; omega
          omega
        have hP4 : 4 ≤ Fintype.card P := by
          have hsub : L_R ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.card_le_card hsub; rw [Finset.card_univ] at this; omega
        have hsum_beta : ∑ v ∈ R, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v) =
            (z : ℚ) * gammaParam tp + (ν : ℚ) * beta4Param tp := by
          rw [hpart, Finset.sum_union hdisjLH]
          have hLsum : ∑ v ∈ L_R, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v) =
              (z : ℚ) * gammaParam tp := by
            calc ∑ v ∈ L_R, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v)
                = ∑ _v ∈ L_R, gammaParam tp := Finset.sum_congr rfl fun v hv => by
                    obtain ⟨hd3, hf2⟩ := hL_spec v hv; rw [hd3, hf2]; exact betaParam_three_one tp
              _ = (z : ℚ) * gammaParam tp := by rw [Finset.sum_const, nsmul_eq_mul]
          have hHsum : ∑ v ∈ H_R, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v) =
              (ν : ℚ) * beta4Param tp := by
            calc ∑ v ∈ H_R, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v)
                = ∑ _v ∈ H_R, beta4Param tp := Finset.sum_congr rfl fun v hv => by
                    obtain ⟨hd4, hf4⟩ := hall44 v hv; rw [hd4, hf4]; exact betaParam_four_zero tp
              _ = (ν : ℚ) * beta4Param tp := by rw [Finset.sum_const, nsmul_eq_mul]
          rw [hLsum, hHsum]
        have hsum_fH : ∑ v ∈ H_R, J.deg FJ v = 4 * ν := by
          calc ∑ v ∈ H_R, J.deg FJ v = ∑ _v ∈ H_R, 4 := Finset.sum_congr rfl fun v hv => (hall44 v hv).2
            _ = 4 * ν := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hsum_s_eq : ∑ c ∈ trs, ((B.proj π (compEdges B BF.edges c)).card -
            (trailLights B π (B.proj π (compEdges B BF.edges c))).card) = 2 * ν := by omega
        -- Every `c ∈ trs` has `1 ≤ s(c)` (otherwise `T c` only uses light vertices, disconnected from `H_R`!)
        have hs_pos : ∀ c ∈ trs, 1 ≤ (B.proj π (compEdges B BF.edges c)).card -
            (trailLights B π (B.proj π (compEdges B BF.edges c))).card := by
          intro c hc
          by_contra h0
          have hs0 : (B.proj π (compEdges B BF.edges c)).card -
              (trailLights B π (B.proj π (compEdges B BF.edges c))).card = 0 := by omega
          let T := B.proj π (compEdges B BF.edges c)
          -- Every edge of `T` has BOTH endpoints in `trailLights B π T`, so `trailLights B π T` is closed under `FJ`!
          have hT_eq_t : T.card = (trailLights B π T).card := by
            have hle : (trailLights B π T).card ≤ T.card := ht_le c hc
            have hs0' : T.card - (trailLights B π T).card = 0 := hs0
            omega
          have hhs_T : ∑ v : P, J.deg T v = 2 * T.card := by
            have h := J.sum_deg_eq_two_mul_in_add_cut T Finset.univ
            have h1 : (T.filter fun e => J.u e ∈ (Finset.univ : Finset P) ∧ J.v e ∈ (Finset.univ : Finset P)) = T := by ext e; simp
            have h2 : (T.filter fun e => (J.u e ∈ (Finset.univ : Finset P) ∧ J.v e ∉ (Finset.univ : Finset P)) ∨
                (J.u e ∉ (Finset.univ : Finset P) ∧ J.v e ∈ (Finset.univ : Finset P))) = ∅ := by ext e; simp
            rw [h1, h2, card_empty, add_zero] at h; exact h
          have hsum_LT : ∑ v ∈ trailLights B π T, J.deg T v = 2 * (trailLights B π T).card := by
            calc ∑ v ∈ trailLights B π T, J.deg T v = ∑ _v ∈ trailLights B π T, 2 :=
                  Finset.sum_congr rfl fun v hv => (mem_filter.mp hv).2.2
              _ = 2 * (trailLights B π T).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          have hout0 : ∀ v ∉ trailLights B π T, J.deg T v = 0 := by
            have hsp := Finset.sum_sdiff (Finset.subset_univ (trailLights B π T)) (f := fun v => J.deg T v)
            have h0s : ∑ v ∈ Finset.univ \ trailLights B π T, J.deg T v = 0 := by omega
            intro v hv; exact (Finset.sum_eq_zero_iff.mp h0s) v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
          -- Pick `e₀ ∈ T`, `u₀ = J.u e₀ ∈ trailLights B π T`, and `vH ∈ H_R` (`∉ trailLights`).
          -- Walk in `FJ` from `u₀` to `vH` must stay inside `trailLights B π T` (since every `v ∈ trailLights` has `deg T = deg FJ = 2`)!
          obtain ⟨e₀, he₀T⟩ := (mem_filter.mp hc).2.1
          have hu0_pos : 0 < J.deg T (J.u e₀) := Finset.card_pos.mpr ⟨e₀, mem_filter.mpr ⟨he₀T, Or.inl rfl⟩⟩
          have hu0_LT : J.u e₀ ∈ trailLights B π T := by by_contra hn; have := hout0 _ hn; omega
          obtain ⟨vH, hvH⟩ := hH_ne
          have hvH_not_LT : vH ∉ trailLights B π T := fun hm => by
            have h3 : J.deg Finset.univ vH = 3 := (mem_filter.mp hm).2.1
            have h4 : J.deg Finset.univ vH = 4 := (hall44 vH hvH).1
            omega
          have hr : (J.toSimpleGraph FJ).Reachable (J.u e₀) vH :=
            SimpleGraph.ConnectedComponent.exact
              (((mem_filter.mp hc).2.2 e₀ he₀T).trans (mem_filter.mp (Finset.sdiff_subset hvH)).2.symm)
          obtain ⟨wk⟩ := hr
          have hstay : ∀ {a b : P}, (J.toSimpleGraph FJ).Walk a b → a ∈ trailLights B π T → b ∈ trailLights B π T := by
            intro a b wk'
            induction wk' with
            | nil => intro ha; exact ha
            | @cons a b d hadj _ ih =>
              intro haLT
              rcases hadj with ⟨e, heFJ, hpair⟩
              have ha_degFJ : J.deg FJ a = 2 := GroupExpansion.light_factor_deg_two B o BF π hπcp hP2 a (mem_filter.mp haLT).2.1
              have ha_degT : J.deg T a = 2 := (mem_filter.mp haLT).2.2
              have hsub : (T.filter fun x => J.u x = a ∨ J.v x = a) ⊆ (FJ.filter fun x => J.u x = a ∨ J.v x = a) :=
                Finset.filter_subset_filter _ (fun x hx => mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff B BF.edges c x.1).mp (mem_filter.mp hx).2).1⟩)
              have heq := Finset.eq_of_subset_of_card_le hsub (by change J.deg FJ a ≤ J.deg T a; omega)
              have hinc_a : J.u e = a ∨ J.v e = a := by rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
              have heT : e ∈ T := (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨heFJ, hinc_a⟩)).1
              have hinc_b : J.u e = b ∨ J.v e = b := by rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]
              have hb_pos : 0 < J.deg T b := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heT, hinc_b⟩⟩
              have hbLT : b ∈ trailLights B π T := by by_contra hn; have := hout0 _ hn; omega
              exact ih hbLT
          exact hvH_not_LT (hstay wk hu0_LT)
        -- Helper: any `c ∈ trs` with `s(c) = 1` has `2 ≤ t(c)` (ruling out `t = 0` by parity and `t = 1` by `no_two_edges_deg4_light`!)
        have hs1_t2 : ∀ c ∈ trs,
            (B.proj π (compEdges B BF.edges c)).card -
              (trailLights B π (B.proj π (compEdges B BF.edges c))).card = 1 →
            2 ≤ (trailLights B π (B.proj π (compEdges B BF.edges c))).card := by
          intro c hc hs1
          let T := B.proj π (compEdges B BF.edges c)
          let LT := trailLights B π T
          have hT_ev : T ∈ J.coset ∅ :=
            B.proj_mem_coset_empty π (compEdges_mem_coset_empty B (twoFactor_mem_coset_empty B BF.isTwoFactor) c)
          have hT_ge2 : 2 ≤ T.card := by
            obtain ⟨e₀, he₀T⟩ := (mem_filter.mp hc).2.1
            have hev := J.even_deg_of_mem_coset_empty hT_ev (J.u e₀)
            have hpos : 0 < J.deg T (J.u e₀) := Finset.card_pos.mpr ⟨e₀, mem_filter.mpr ⟨he₀T, Or.inl rfl⟩⟩
            have hle : J.deg T (J.u e₀) ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
            rcases hev with ⟨k, hk⟩; omega
          have hle : LT.card ≤ T.card := ht_le c hc
          have hs1' : T.card - LT.card = 1 := hs1
          have ht1 : 1 ≤ LT.card := by omega
          by_contra hnot2
          have hnot2' : ¬ 2 ≤ LT.card := hnot2
          have ht_eq1 : LT.card = 1 := by omega
          have hT_eq2 : T.card = 2 := by omega
          obtain ⟨qL, hqL_eq⟩ := Finset.card_eq_one.mp ht_eq1
          have hqL_mem : qL ∈ LT := hqL_eq ▸ mem_singleton_self qL
          have hdL : J.deg Finset.univ qL = 3 := (mem_filter.mp hqL_mem).2.1
          have hT_qL : J.deg T qL = 2 := (mem_filter.mp hqL_mem).2.2
          obtain ⟨e₁, e₂, he12, hT_pair⟩ := Finset.card_eq_two.mp hT_eq2
          have he1T : e₁ ∈ T := hT_pair.symm ▸ mem_insert_self _ _
          have he2T : e₂ ∈ T := hT_pair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          -- Both `e₁` and `e₂` are incident to `qL`!
          have hfilt_eq : T.filter (fun e => J.u e = qL ∨ J.v e = qL) = T :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by change T.card ≤ J.deg T qL; omega)
          have he1_f : e₁ ∈ T.filter (fun e => J.u e = qL ∨ J.v e = qL) := hfilt_eq.symm ▸ he1T
          have he2_f : e₂ ∈ T.filter (fun e => J.u e = qL ∨ J.v e = qL) := hfilt_eq.symm ▸ he2T
          have hinc1 : J.u e₁ = qL ∨ J.v e₁ = qL := (mem_filter.mp he1_f).2
          have hinc2 : J.u e₂ = qL ∨ J.v e₂ = qL := (mem_filter.mp he2_f).2
          -- Let `q₁`, `q₂` be the OTHER endpoints of `e₁`, `e₂`; since `T = {e₁, e₂}` is even, `q₁ = q₂`!
          let q₁ := if J.u e₁ = qL then J.v e₁ else J.u e₁
          let q₂ := if J.u e₂ = qL then J.v e₂ else J.u e₂
          have hq1_ne : q₁ ≠ qL := by
            dsimp only [q₁]; split_ifs with h
            · intro h'; exact J.loopless e₁ (h.trans h'.symm)
            · intro h'; exact h h'
          have hq12 : q₁ = q₂ := by
            by_contra hne
            have hdeg_q1 : J.deg T q₁ = 1 := by
              have hfilt1 : T.filter (fun e => J.u e = q₁ ∨ J.v e = q₁) = {e₁} := by
                ext e; simp only [hT_pair, mem_filter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨he1 | he2, hinc⟩
                  · exact he1
                  · exfalso
                    rw [he2] at hinc
                    rcases hinc2 with hu2 | hv2
                    · have hq2_eq : q₂ = J.v e₂ := by dsimp only [q₂]; rw [ite_eq_left hu2]
                      rcases hinc with hu | hv
                      · exact hq1_ne (hu.symm.trans hu2)
                      · exact hne (hv.symm.trans hq2_eq.symm)
                    · have hq2_eq : q₂ = J.u e₂ := by
                        dsimp only [q₂]; rw [ite_eq_right (fun h => J.loopless e₂ (h.trans hv2.symm))]
                      rcases hinc with hu | hv
                      · exact hne (hu.symm.trans hq2_eq.symm)
                      · exact hq1_ne (hv.symm.trans hv2)
                · rintro rfl
                  refine ⟨Or.inl rfl, ?_⟩
                  dsimp only [q₁]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
              change (T.filter fun e => J.u e = q₁ ∨ J.v e = q₁).card = 1
              rw [hfilt1, Finset.card_singleton]
            have hev := J.even_deg_of_mem_coset_empty hT_ev q₁
            rw [hdeg_q1] at hev; rcases hev with ⟨k, hk⟩; omega
          have hq1_R : q₁ ∈ R := by
            have he1FJ : e₁ ∈ FJ := mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff B BF.edges c e₁.1).mp (mem_filter.mp he1T).2).1⟩
            have hcm : (J.toSimpleGraph FJ).connectedComponentMk (J.u e₁) = g := (mem_filter.mp hc).2.2 e₁ he1T
            have hu1R : J.u e₁ ∈ R := mem_filter.mpr ⟨mem_univ _, hcm⟩
            have hv1R : J.v e₁ ∈ R := mem_filter.mpr ⟨mem_univ _,
              (SimpleGraph.ConnectedComponent.eq.mpr
                (SimpleGraph.Adj.reachable (show (J.toSimpleGraph FJ).Adj (J.v e₁) (J.u e₁) from ⟨e₁, he1FJ, Or.inr ⟨rfl, rfl⟩⟩))).trans hcm⟩
            dsimp only [q₁]; split_ifs <;> [exact hv1R; exact hu1R]
          have hq1_H : q₁ ∈ H_R := by
            refine mem_sdiff.mpr ⟨hq1_R, fun hmL => ?_⟩
            have hd3 : J.deg Finset.univ q₁ = 3 := (mem_filter.mp hmL).2
            have hq1_degT : J.deg T q₁ = 2 := by
              have hfilt1 : T.filter (fun e => J.u e = q₁ ∨ J.v e = q₁) = T := by
                ext e; simp only [hT_pair, mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
                rintro (rfl | rfl)
                · dsimp only [q₁]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
                · rw [hq12]; dsimp only [q₂]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
              change (T.filter fun e => J.u e = q₁ ∨ J.v e = q₁).card = 2
              rw [hfilt1]; exact hT_eq2
            have hmLT : q₁ ∈ LT := mem_filter.mpr ⟨mem_univ _, hd3, hq1_degT⟩
            rw [hqL_eq, mem_singleton] at hmLT
            exact hq1_ne hmLT
          have hdH : J.deg Finset.univ q₁ = 4 := (hall44 q₁ hq1_H).1
          have hep1 : ({J.u e₁, J.v e₁} : Finset P) = {q₁, qL} := by
            dsimp only [q₁]; rcases hinc1 with hu1 | hv1
            · rw [ite_eq_left hu1, hu1, Finset.pair_comm]
            · rw [ite_eq_right (fun h => J.loopless e₁ (h.trans hv1.symm)), hv1]
          have hep2 : ({J.u e₂, J.v e₂} : Finset P) = {q₁, qL} := by
            rw [hq12]; dsimp only [q₂]; rcases hinc2 with hu2 | hv2
            · rw [ite_eq_left hu2, hu2, Finset.pair_comm]
            · rw [ite_eq_right (fun h => J.loopless e₂ (h.trans hv2.symm)), hv2]
          exact no_two_edges_deg4_light B hmin π hπcp hP4 q₁ qL hdH hdL e₁ e₂ he12 hep1 hep2
        -- Now feed directly into `prop_all_deg4_heavy_credit`!
        rw [hsum_beta]
        have hcr := prop_all_deg4_heavy_credit tp ν z (markedBonus B o BF π g + b)
          (∑ c ∈ trs, localTrailExpGain B hmin hV4 o BF π c) hν1 hz5 (by linarith) ?_
        · linarith
        · by_cases hν3 : 3 ≤ ν
          · left; refine ⟨hν3, ?_⟩
            have h4ν : (∑ v ∈ H_R, (J.deg FJ v : ℚ)) = 4 * (ν : ℚ) := by exact_mod_cast hsum_fH
            rw [h4ν] at hgain_gen; linarith
          · by_cases hν2 : ν = 2
            · by_cases hz6 : 6 ≤ z
              · right; left; refine ⟨hν2, hz6, ?_⟩
                have h4ν : (∑ v ∈ H_R, (J.deg FJ v : ℚ)) = 8 := by
                  have : ∑ v ∈ H_R, J.deg FJ v = 8 := by omega
                  exact_mod_cast this
                rw [h4ν] at hgain_gen; linarith
              · right; right; left
                have hz_eq5 : z = 5 := by omega
                refine ⟨hν2, hz_eq5, ?_⟩
                let Llist := trs.toList.map fun c =>
                  ((B.proj π (compEdges B BF.edges c)).card -
                    (trailLights B π (B.proj π (compEdges B BF.edges c))).card,
                   (trailLights B π (B.proj π (compEdges B BF.edges c))).card,
                   localTrailExpGain B hmin hV4 o BF π c)
                have hsum_L1 : (Llist.map Prod.fst).sum = 4 := by
                  dsimp only [Llist]; rw [List.map_map]
                  have : (List.map (Prod.fst ∘ fun c => ((B.proj π (compEdges B BF.edges c)).card -
                      (trailLights B π (B.proj π (compEdges B BF.edges c))).card,
                      (trailLights B π (B.proj π (compEdges B BF.edges c))).card,
                      localTrailExpGain B hmin hV4 o BF π c)) trs.toList).sum =
                    ∑ c ∈ trs, ((B.proj π (compEdges B BF.edges c)).card -
                      (trailLights B π (B.proj π (compEdges B BF.edges c))).card) := by
                    simp
                  rw [this, hsum_s_eq, hν2]
                have hsum_L2 : (Llist.map fun x => x.2.1).sum = 5 := by
                  dsimp only [Llist]; rw [List.map_map]
                  have : (List.map ((fun x : ℕ × ℕ × ℚ => x.2.1) ∘ fun c => ((B.proj π (compEdges B BF.edges c)).card -
                      (trailLights B π (B.proj π (compEdges B BF.edges c))).card,
                      (trailLights B π (B.proj π (compEdges B BF.edges c))).card,
                      localTrailExpGain B hmin hV4 o BF π c)) trs.toList).sum =
                    ∑ c ∈ trs, (trailLights B π (B.proj π (compEdges B BF.edges c))).card := by
                    simp
                  rw [this, hsum_t]; exact hz_eq5
                have hsum_L3 : (Llist.map fun x => x.2.2).sum = ∑ c ∈ trs, localTrailExpGain B hmin hV4 o BF π c := by
                  dsimp only [Llist]; rw [List.map_map]
                  simp
                have hp4 := partition_of_four_gain_bound Llist
                  (fun x hx => by
                    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
                    exact hs_pos c (Finset.mem_toList.mp hc))
                  hsum_L1 hsum_L2
                  (fun x hx => by
                    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
                    exact localTrailExpGain_ge_neg_lam_all B hmin hV4 o BF π hπcp (Or.inl hP3) c
                      (mem_filter.mp (Finset.mem_toList.mp hc)).2.1)
                  (fun x hx hs1 => by
                    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
                    have hct := Finset.mem_toList.mp hc
                    exact (localTrailExpGain_sharp_bounds B hmin hV4 o BF π hπcp (Or.inl hP3) c
                      (mem_filter.mp hct).2.1).2.2 hs1 (hs1_t2 c hct hs1))
                  (fun x hx hs4 ht5 => by
                    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
                    exact (localTrailExpGain_sharp_bounds B hmin hV4 o BF π hπcp (Or.inl hP3) c
                      (mem_filter.mp (Finset.mem_toList.mp hc)).2.1).1 hs4 ht5)
                  (fun x hx hs2 ht3 => by
                    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
                    exact (localTrailExpGain_sharp_bounds B hmin hV4 o BF π hπcp (Or.inl hP3) c
                      (mem_filter.mp (Finset.mem_toList.mp hc)).2.1).2.1 hs2 ht3)
                dsimp only at hp4; rwa [hsum_L3] at hp4
            · -- `ν = 1`: sole degree-4 heavy vertex `X`!
              right; right; right
              have hν_eq1 : ν = 1 := by omega
              obtain ⟨X, hX_eq⟩ := Finset.card_eq_one.mp hν_eq1
              have hXH : X ∈ H_R := hX_eq ▸ mem_singleton_self X
              have hXR : X ∈ R := Finset.sdiff_subset hXH
              obtain ⟨hdX4, hfX4⟩ := hall44 X hXH
              -- Prove `0 ≤ ∑ c ∈ trs, localTrailExpGain c`!
              have hgain_nn : 0 ≤ ∑ c ∈ trs, localTrailExpGain B hmin hV4 o BF π c := by
                have hsum2 : ∑ c ∈ trs, ((B.proj π (compEdges B BF.edges c)).card -
                    (trailLights B π (B.proj π (compEdges B BF.edges c))).card) = 2 := by omega
                by_cases hcard1 : trs.card = 1
                · obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard1
                  have hct : c ∈ trs := hc_eq ▸ mem_singleton_self c
                  rw [hc_eq, Finset.sum_singleton] at hsum2 hsum_t ⊢
                  refine localTrailExpGain_s2_sole_deg4_nonneg B hmin hV4 o BF π hπcp hP4 c
                    (mem_filter.mp hct).2.1 X hdX4 ?_ hsum2 (by omega)
                  intro q hq_ne0
                  obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hq_ne0)
                  obtain ⟨heT, hinc⟩ := mem_filter.mp he
                  have hqR : q ∈ R := by
                    have heFJ : e ∈ FJ := mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff B BF.edges c e.1).mp (mem_filter.mp heT).2).1⟩
                    have huR : J.u e ∈ R := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hct).2.2 e heT⟩
                    rcases hinc with rfl | rfl
                    · exact huR
                    · exact mem_filter.mpr ⟨mem_univ _,
                        (SimpleGraph.ConnectedComponent.eq.mpr
                          (SimpleGraph.Adj.reachable (show (J.toSimpleGraph FJ).Adj (J.v e) (J.u e) from ⟨e, heFJ, Or.inr ⟨rfl, rfl⟩⟩))).trans
                          (mem_filter.mp huR).2⟩
                  by_cases h3 : J.deg Finset.univ q = 3
                  · exact Or.inl h3
                  · right
                    have hqH : q ∈ H_R := mem_sdiff.mpr ⟨hqR, fun hm => h3 (mem_filter.mp hm).2⟩
                    rw [hX_eq, mem_singleton] at hqH; exact hqH
                · -- `trs.card ≥ 2`, and `∑ s(c) = 2` with each `s(c) ≥ 1`, so EVERY `c ∈ trs` has `s(c) = 1`!
                  refine Finset.sum_nonneg fun c hc => ?_
                  have hsc1 : (B.proj π (compEdges B BF.edges c)).card -
                      (trailLights B π (B.proj π (compEdges B BF.edges c))).card = 1 := by
                    have hge1 := hs_pos c hc
                    have htrs_ge2 : 2 ≤ trs.card := by
                      have hne : trs.Nonempty := by
                        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum2; omega
                      have := Finset.card_pos.mpr hne; omega
                    have hrest_ge1 : 1 ≤ ∑ c' ∈ trs.erase c, ((B.proj π (compEdges B BF.edges c')).card -
                        (trailLights B π (B.proj π (compEdges B BF.edges c'))).card) := by
                      have h1 : (trs.erase c).card ≤ ∑ c' ∈ trs.erase c, ((B.proj π (compEdges B BF.edges c')).card -
                          (trailLights B π (B.proj π (compEdges B BF.edges c'))).card) := by
                        calc (trs.erase c).card = ∑ _c' ∈ trs.erase c, 1 := by simp
                          _ ≤ _ := Finset.sum_le_sum fun c' hc' => hs_pos c' (Finset.mem_of_mem_erase hc')
                      rw [Finset.card_erase_of_mem hc] at h1; omega
                    rw [← Finset.add_sum_erase _ _ hc] at hsum2; omega
                  exact (localTrailExpGain_sharp_bounds B hmin hV4 o BF π hπcp (Or.inl hP3) c
                    (mem_filter.mp hc).2.1).2.2 hsc1 (hs1_t2 c hc hsc1)
              refine ⟨hν_eq1, hgain_nn, ?_⟩
              by_cases hz7 : 7 ≤ z
              · exact Or.inl hz7
              · right
                have hz56 : z = 5 ∨ z = 6 := by omega
                have herase_eq : R.erase X = L_R := by
                  ext v; simp only [mem_erase]
                  constructor
                  · rintro ⟨hvX, hvR⟩
                    by_contra hvNL
                    have hvH : v ∈ H_R := mem_sdiff.mpr ⟨hvR, hvNL⟩
                    rw [hX_eq, mem_singleton] at hvH; exact hvX hvH
                  · intro hvL
                    refine ⟨fun hEq => ?_, Finset.filter_subset _ _ hvL⟩
                    rw [hEq] at hvL; have := (mem_filter.mp hvL).2; omega
                have hpetal : GroupExpansion.IsPetalGroup J FJ g X z :=
                  ⟨hXR, hdX4, hfX4, hz56, by rw [herase_eq], fun v hv => by
                    have hvL : v ∈ L_R := herase_eq ▸ hv
                    exact (mem_filter.mp hvL).2⟩
                by_cases ho : (J.toSimpleGraph FJ).connectedComponentMk (π o) = g
                · dsimp only [b]; rw [ite_eq_left ho]; linarith
                · have hnot5 : ¬ GroupExpansion.IsPureGroup J FJ g 5 := fun h => by
                    have := h.2 X hXR; omega
                  have hnot6 : ¬ GroupExpansion.IsPureGroup J FJ g 6 := fun h => by
                    have := h.2 X hXR; omega
                  have hmb : markedBonus B o BF π g = 1 / 8 := by
                    unfold markedBonus
                    rw [ite_eq_right ho, ite_eq_right hnot5, ite_eq_right hnot6, ite_eq_left ⟨X, z, hpetal⟩]
                  rw [hmb]; linarith

/-- **Root Leaf Unrooted Partition Bound (`SatisfiesUnrootedBound`):**
Under `SimultaneousDeletionHypothesis`, the root leaf block `(B, o)` satisfies
`SatisfiesUnrootedBound B μ tp.val` for BOTH `tp = .base89` and `tp = .strictSlack`! -/
theorem leaf_root_satisfiesUnrootedBound.{u}
    {V₀ E₀ V E : Type u} [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E₀]
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (hDelHyp : SimultaneousDeletionHypothesis.{u}) (tp : TargetParam)
    {G₀ : Coset.Multigraph V₀ E₀} {F₀ : Finset E₀} (hF₀2 : IsTwoFactor G₀ F₀)
    {p₀ : Finset E₀ → Finset E₀ → ℚ}
    (hp₀_b : ∀ D₀ ∈ factorCircuits G₀ F₀, ∀ U₀ ∈ G₀.coset ∅, 0 ≤ p₀ D₀ U₀ ∧ p₀ D₀ U₀ ≤ 1)
    (hp₀_avg : ∀ D₀ ∈ factorCircuits G₀ F₀,
      (∑ U₀ ∈ G₀.coset ∅, p₀ D₀ U₀) / ((G₀.coset ∅).card : ℚ) ≤ 3 / 50)
    (B : Coset.Multigraph V E) (o : V) (hmin : IsMinimalCubicBlock B)
    (hreg : IsRegular B 3) (h3 : IsKEdgeConnected B 3) (hV4 : 4 ≤ Fintype.card V)
    (F : Finset E) (hF2 : IsTwoFactor B F) (hFm : MeetsThreeFourCuts B F)
    (hSpl : IsSplicedBlockFactor (RootedBlockTree.leaf B o hmin) F)
    (μ : Finset E → ℚ) (hμ : IsEvenProbDist B μ)
    (td : TreeDescentData G₀ F₀ p₀ B o (RootedBlockTree.leaf B o hmin)
      true hreg h3 hV4 F hF2 hFm hSpl μ) :
    SatisfiesUnrootedBound B μ tp.val := by
  intro P _ _ π hP2 hπicp
  have hπcp : B.ConnectedPartition π := (isConnectedPartition_iff_connectedPartition B π).mp hπicp
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  let BF : BlockFactor B o := ⟨F, hSpl.1, hSpl.2.1, hSpl.2.2⟩
  let J := B.quotient π
  let FJ := B.proj π BF.edges
  have hJ3 : IsKEdgeConnected J 3 := GroupExpansion.quotient_threeEC B π hπcp h3
  have hFJ_ev : FJ ∈ J.coset ∅ := GroupExpansion.proj_factor_mem_coset_empty B o BF π
  -- Case `|P| = 2 ∧ |B.Crossing π| = 3`: direct `root_p2_m3_bound`!
  by_cases hp2m3 : Fintype.card P = 2 ∧ Fintype.card (B.Crossing π) = 3
  · have h := root_p2_m3_bound tp J hp2m3.1 hp2m3.2 (projDist B π μ) (projDist_isEvenProbDist B π μ hμ)
    have h2 := projDist_expectation_rat B π μ (fun A' => (J.ell A' : ℚ))
    exact h2 ▸ h
  · -- Otherwise apply `global_to_leaf_linearization` + `master_ledger_ineq` + `root_block_partition_bound`!
    obtain ⟨L_U', hLA_eq, hLU'_le⟩ := global_to_leaf_linearization hF₀2 hp₀_b hp₀_avg B o hmin hreg h3 hV4
      true F hF2 hFm hSpl μ td π hπcp hP2 (Or.inl rfl)
    -- Package `groups = Finset.univ.image (J.compVerts FJ)` for `master_ledger_ineq`!
    have hcomp_inj : Function.Injective (J.compVerts FJ) := fun g₁ g₂ hEq => by
      have hm : g₁.out ∈ J.compVerts FJ g₁ := mem_filter.mpr ⟨mem_univ _, g₁.out_eq⟩
      rw [hEq] at hm
      exact g₁.out_eq.symm.trans (mem_filter.mp hm).2
    let groups : Finset (Finset P) := Finset.univ.image (J.compVerts FJ)
    have hpart_disj : (groups : Set (Finset P)).PairwiseDisjoint id := by
      intro R₁ hR₁ R₂ hR₂ hne
      rcases mem_image.mp (Finset.mem_coe.mp hR₁) with ⟨g₁, _, rfl⟩
      rcases mem_image.mp (Finset.mem_coe.mp hR₂) with ⟨g₂, _, rfl⟩
      have hgne : g₁ ≠ g₂ := fun h => hne (congrArg (J.compVerts FJ) h)
      change Disjoint (J.compVerts FJ g₁) (J.compVerts FJ g₂)
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact hgne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
    have hpart_cover : groups.biUnion id = Finset.univ := by
      ext v; simp only [groups, mem_biUnion, mem_image, mem_univ, true_and, id_eq, iff_true]
      exact ⟨J.compVerts FJ ((J.toSimpleGraph FJ).connectedComponentMk v),
        ⟨(J.toSimpleGraph FJ).connectedComponentMk v, rfl⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hkappa_eq : Fintype.card (J.toSimpleGraph FJ).ConnectedComponent = J.kappa FJ := by
      unfold Coset.Multigraph.kappa; congr 1; exact Subsingleton.elim _ _
    have hq_eq : groups.card = J.kappa FJ := by
      rw [Finset.card_image_of_injective _ hcomp_inj, Finset.card_univ, hkappa_eq]
    let trsOf (g : (J.toSimpleGraph FJ).ConnectedComponent) :=
      Finset.univ.filter fun c : (B.toSimpleGraph BF.edges).ConnectedComponent =>
        (B.proj π (compEdges B BF.edges c)).Nonempty ∧
        ∀ e ∈ B.proj π (compEdges B BF.edges c), (J.toSimpleGraph FJ).connectedComponentMk (J.u e) = g
    let gainG (g : (J.toSimpleGraph FJ).ConnectedComponent) : ℚ :=
      ∑ c ∈ trsOf g, localTrailExpGain B hmin hV4 o BF π c
    let bonusR (R : Finset P) : ℚ :=
      if h : ∃ g, J.compVerts FJ g = R then markedBonus B o BF π h.choose else 0
    let gainR (R : Finset P) : ℚ :=
      if h : ∃ g, J.compVerts FJ g = R then gainG h.choose else 0
    have hbon_eq : ∀ g, bonusR (J.compVerts FJ g) = markedBonus B o BF π g := fun g => by
      dsimp only [bonusR]; rw [dite_eq_left ⟨g, rfl⟩]
      congr 1; exact hcomp_inj (Exists.choose_spec (⟨g, rfl⟩ : ∃ g', J.compVerts FJ g' = J.compVerts FJ g))
    have hgain_eq : ∀ g, gainR (J.compVerts FJ g) = gainG g := fun g => by
      dsimp only [gainR]; rw [dite_eq_left ⟨g, rfl⟩]
      congr 1; exact hcomp_inj (Exists.choose_spec (⟨g, rfl⟩ : ∃ g', J.compVerts FJ g' = J.compVerts FJ g))
    have hsum_gain : ∑ R ∈ groups, gainR R = ∑ g : (J.toSimpleGraph FJ).ConnectedComponent, gainG g := by
      dsimp only [groups]
      rw [Finset.sum_image (fun a _ b _ h => hcomp_inj h)]
      exact Finset.sum_congr rfl fun g _ => hgain_eq g
    have hsum_bon : ∑ R ∈ groups, bonusR R = ∑ g : (J.toSimpleGraph FJ).ConnectedComponent, markedBonus B o BF π g := by
      dsimp only [groups]
      rw [Finset.sum_image (fun a _ b _ h => hcomp_inj h)]
      exact Finset.sum_congr rfl fun g _ => hbon_eq g
    have hswitch : L_U' ≤ L_uniform J - ∑ R ∈ groups, gainR R := by
      rw [hsum_gain]
      dsimp only at hLU'_le
      simp only [Bool.true_eq_false, false_and, ↓reduceIte, add_zero, true_or, and_true] at hLU'_le
      exact hLU'_le
    have hDel : C_rat J ≤ 3 / 4 +
        (2 * (Fintype.card (B.Crossing π) : ℚ) - 2 * (Fintype.card P : ℚ) +
         2 * ((Finset.univ.filter fun v : P => J.deg FJ v = 0).card : ℚ) - 2) / 16 -
        (∑ R ∈ groups, bonusR R) / 2 := by
      have hD := hDelHyp B hmin hV4 o BF π hπcp hP2
      have hbm := sum_markedBonus_div_two B o BF π
      dsimp only at hD hbm
      rw [hsum_bon, hbm]; linarith
    have hledger := master_ledger_ineq tp J hJ3 FJ groups hpart_disj hpart_cover hq_eq bonusR gainR L_U' hswitch hDel
    have hcredit_sum : ∑ R ∈ groups, (groupCredit tp J FJ bonusR gainR R - 2 * a) =
        ∑ g : (J.toSimpleGraph FJ).ConnectedComponent,
          ((∑ v ∈ J.compVerts FJ g, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v)) +
            markedBonus B o BF π g + gainG g - 2 * a) := by
      dsimp only [groups]
      rw [Finset.sum_image (fun a _ b _ h => hcomp_inj h)]
      exact Finset.sum_congr rfl fun g _ => by unfold groupCredit; rw [hbon_eq g, hgain_eq g]
    rw [hcredit_sum] at hledger
    -- Now dispatch into `root_block_partition_bound`!
    change ∑ A ∈ B.coset ∅, μ A * (J.ell (B.proj π A) : ℚ) ≤ wParam tp * (Fintype.card (B.Crossing π) : ℚ)
    rw [hLA_eq]
    refine (root_block_partition_bound tp (Fintype.card (B.Crossing π)) (Fintype.card P) (J.kappa FJ)
      L_U' (J.ell FJ : ℚ) ?_).1
    by_cases hP3 : 3 ≤ Fintype.card P
    · by_cases hq2 : 2 ≤ Fintype.card (J.toSimpleGraph FJ).ConnectedComponent
      · -- Case 1: `p ≥ 3, q ≥ 2`
        left
        refine ⟨hP3, hkappa_eq ▸ hq2, ?_⟩
        have hsum_ge : -(1 / 8 : ℚ) ≤ ∑ g : (J.toSimpleGraph FJ).ConnectedComponent,
            ((∑ v ∈ J.compVerts FJ g, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v)) +
              markedBonus B o BF π g + gainG g - 2 * a) := by
          have hpt : ∀ g : (J.toSimpleGraph FJ).ConnectedComponent,
              -(if (J.toSimpleGraph FJ).connectedComponentMk (π o) = g then (1 / 8 : ℚ) else 0) ≤
              (∑ v ∈ J.compVerts FJ g, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v)) +
                markedBonus B o BF π g + gainG g - 2 * a := fun g => by
            have := local_group_credit_ge_two_a tp B hmin hV4 o BF π hπcp hP3 hq2 g
            dsimp only at this; linarith
          have hsum_neg : ∑ g : (J.toSimpleGraph FJ).ConnectedComponent,
              -(if (J.toSimpleGraph FJ).connectedComponentMk (π o) = g then (1 / 8 : ℚ) else 0) = -(1 / 8 : ℚ) := by
            rw [Finset.sum_eq_single ((J.toSimpleGraph FJ).connectedComponentMk (π o))]
            · simp
            · intro g _ hne; simp [hne.symm]
            · intro hnot; exact absurd (mem_univ _) hnot
          rw [← hsum_neg]; exact Finset.sum_le_sum fun g _ => hpt g
        linarith
      · -- Case 2: `p ≥ 3, q = 1`
        right; left
        have hq1 : Fintype.card (J.toSimpleGraph FJ).ConnectedComponent = 1 := by
          have := J.one_le_kappa_of_nonempty FJ; omega
        refine ⟨hP3, hkappa_eq ▸ hq1, ?_⟩
        obtain ⟨g₀, hg₀_eq⟩ := Finset.card_eq_one.mp
          (show (Finset.univ : Finset (J.toSimpleGraph FJ).ConnectedComponent).card = 1 by
            rw [Finset.card_univ]; exact hq1)
        have hg₀_univ : (Finset.univ : Finset (J.toSimpleGraph FJ).ConnectedComponent) = {g₀} := hg₀_eq
        rw [hg₀_univ, Finset.sum_singleton] at hledger
        have hR_univ : J.compVerts FJ g₀ = Finset.univ := by
          ext v; simp only [Coset.Multigraph.compVerts, mem_filter, mem_univ, true_and, iff_true]
          have : (J.toSimpleGraph FJ).connectedComponentMk v ∈ ({g₀} : Finset _) := hg₀_univ.symm ▸ mem_univ _
          exact mem_singleton.mp this
        let L_R := (J.compVerts FJ g₀).filter fun v => J.deg Finset.univ v = 3
        let H_R := J.compVerts FJ g₀ \ L_R
        have hpart : J.compVerts FJ g₀ = L_R ∪ H_R := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
        obtain ⟨_, _, hsum_s, _, _⟩ := group_deg_sum_identities B o BF π hπcp hP2 g₀
        have hdeg_ge3 : ∀ v : P, 3 ≤ J.deg Finset.univ v := fun v =>
          GroupExpansion.deg_ge_three_of_threeEC J hJ3 hP2 v
        have hpos_FJ : ∀ v : P, 0 < J.deg FJ v := by
          intro v
          obtain ⟨w, hne⟩ : ∃ w : P, w ≠ v := by
            have : 1 < (Finset.univ : Finset P).card := by rw [Finset.card_univ]; omega
            obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp this
            by_cases ha : a = v; exact ⟨b, ha ▸ hab.symm⟩; exact ⟨a, ha⟩
          have hr : (J.toSimpleGraph FJ).Reachable v w :=
            SimpleGraph.ConnectedComponent.exact (by
              have h1 : (J.toSimpleGraph FJ).connectedComponentMk v = g₀ := by
                have := hg₀_univ.symm ▸ mem_univ ((J.toSimpleGraph FJ).connectedComponentMk v); exact mem_singleton.mp this
              have h2 : (J.toSimpleGraph FJ).connectedComponentMk w = g₀ := by
                have := hg₀_univ.symm ▸ mem_univ ((J.toSimpleGraph FJ).connectedComponentMk w); exact mem_singleton.mp this
              exact h1.trans h2.symm)
          obtain ⟨wk⟩ := hr
          cases wk with
          | nil => exact absurd rfl hne
          | @cons _ b _ hadj _ =>
            rcases hadj with ⟨e, heFJ, hpair⟩
            exact Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heFJ, by
              rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]⟩⟩
        have hgain_gen : -lam * ((∑ v ∈ H_R, (J.deg FJ v : ℚ)) / 2) ≤ gainG g₀ := by
          have hpt : ∀ c ∈ trsOf g₀, -lam * (((B.proj π (compEdges B BF.edges c)).card -
              (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) ≤
              localTrailExpGain B hmin hV4 o BF π c := fun c hc =>
            localTrailExpGain_ge_neg_lam_all B hmin hV4 o BF π hπcp (Or.inl hP3) c (mem_filter.mp hc).2.1
          have hsum_sQ : (2 : ℚ) * ∑ c ∈ trsOf g₀, (((B.proj π (compEdges B BF.edges c)).card -
              (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) =
              ∑ v ∈ H_R, (J.deg FJ v : ℚ) := by exact_mod_cast hsum_s
          calc -lam * ((∑ v ∈ H_R, (J.deg FJ v : ℚ)) / 2)
              = ∑ c ∈ trsOf g₀, -lam * (((B.proj π (compEdges B BF.edges c)).card -
                  (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) := by
                rw [← Finset.mul_sum, ← hsum_sQ]; ring
            _ ≤ gainG g₀ := Finset.sum_le_sum hpt
        have hcredit_nn := root_sole_group_credit_nonneg tp (J.compVerts FJ g₀) L_R H_R
          (J.deg Finset.univ) (J.deg FJ) (gainG g₀) (markedBonus B o BF π g₀) hpart Finset.disjoint_sdiff
          (fun v hv => ⟨(mem_filter.mp hv).2, GroupExpansion.light_factor_deg_two B o BF π hπcp hP2 v (mem_filter.mp hv).2⟩)
          (fun v hv => ⟨by have := hdeg_ge3 v; have hne3 : J.deg Finset.univ v ≠ 3 := fun h3 => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨Finset.sdiff_subset hv, h3⟩); omega,
            hpos_FJ v, Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
            J.even_deg_of_mem_coset_empty hFJ_ev v⟩)
          (markedBonus_nonneg B o BF π g₀) hgain_gen
        linarith
    · -- Case 4: `p = 2` and `4 ≤ m`!
      have hP_eq2 : Fintype.card P = 2 := by omega
      obtain ⟨q₀, q₁, hqne, _⟩ := Finset.card_eq_two.mp (by rw [Finset.card_univ (α := P)]; exact hP_eq2)
      have hP_all : ∀ x : P, x = q₀ ∨ x = q₁ := fun x => by
        have hu : ({q₀, q₁} : Finset P) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_pair hqne, hP_eq2])
        have hm : x ∈ ({q₀, q₁} : Finset P) := hu.symm ▸ mem_univ x; simpa using hm
      have hdeg_m : ∀ x : P, J.deg Finset.univ x = Fintype.card (B.Crossing π) := fun x => by
        unfold Coset.Multigraph.deg
        have hf : (Finset.univ.filter fun e : B.Crossing π => J.u e = x ∨ J.v e = x) = Finset.univ := by
          ext e; simp only [mem_filter, mem_univ, true_and, iff_true]
          rcases hP_all x with rfl | rfl <;> rcases hP_all (J.u e) with hu | hu <;>
            rcases hP_all (J.v e) with hv | hv
          all_goals first | exact absurd (hu.trans hv.symm) (J.loopless e) | exact Or.inl hu | exact Or.inr hv
        rw [hf, Finset.card_univ]
      have hm3 : 3 ≤ Fintype.card (B.Crossing π) := by
        rw [← hdeg_m q₀]; exact GroupExpansion.deg_ge_three_of_threeEC J hJ3 hP2 q₀
      have hm4 : 4 ≤ Fintype.card (B.Crossing π) := by omega
      have hq_le2 : Fintype.card (J.toSimpleGraph FJ).ConnectedComponent ≤ 2 := by
        calc Fintype.card (J.toSimpleGraph FJ).ConnectedComponent ≤ Fintype.card P :=
              Fintype.card_le_of_surjective _ (fun c => ⟨c.out, c.out_eq⟩)
          _ = 2 := hP_eq2
      by_cases hq1 : Fintype.card (J.toSimpleGraph FJ).ConnectedComponent = 1
      · -- Case 4a: `p = 2, m ≥ 4, q = 1`
        right; right; right; left
        refine ⟨hP_eq2, hm4, hkappa_eq ▸ hq1, ?_⟩
        obtain ⟨g₀, hg₀_eq⟩ := Finset.card_eq_one.mp
          (show (Finset.univ : Finset (J.toSimpleGraph FJ).ConnectedComponent).card = 1 by
            rw [Finset.card_univ]; exact hq1)
        have hg₀_univ : (Finset.univ : Finset (J.toSimpleGraph FJ).ConnectedComponent) = {g₀} := hg₀_eq
        rw [hg₀_univ, Finset.sum_singleton] at hledger
        have hR_univ : J.compVerts FJ g₀ = Finset.univ := by
          ext v; simp only [Coset.Multigraph.compVerts, mem_filter, mem_univ, true_and, iff_true]
          exact mem_singleton.mp (hg₀_eq.symm ▸ mem_univ _)
        let L_R := (J.compVerts FJ g₀).filter fun v => J.deg Finset.univ v = 3
        let H_R := J.compVerts FJ g₀ \ L_R
        have hL_emp : L_R = ∅ := by
          ext v; simp only [L_R, mem_filter, notMem_empty, iff_false, not_and]
          intro _; rw [hdeg_m v]; omega
        obtain ⟨_, _, hsum_s, _, _⟩ := group_deg_sum_identities B o BF π hπcp hP2 g₀
        have hpos_FJ : ∀ v : P, 0 < J.deg FJ v := by
          intro v
          have hne : ∃ w : P, w ≠ v := by rcases hP_all v with rfl | rfl; exact ⟨q₁, hqne.symm⟩; exact ⟨q₀, hqne⟩
          obtain ⟨w, hwne⟩ := hne
          have hr : (J.toSimpleGraph FJ).Reachable v w :=
            SimpleGraph.ConnectedComponent.exact
              ((mem_singleton.mp (hg₀_eq.symm ▸ mem_univ _)).trans
               (mem_singleton.mp (hg₀_eq.symm ▸ mem_univ _)).symm)
          obtain ⟨wk⟩ := hr
          cases wk with
          | nil => exact absurd rfl hwne
          | @cons _ b _ hadj _ =>
            rcases hadj with ⟨e, heFJ, hpair⟩
            exact Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heFJ, by
              rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]⟩⟩
        have hgain_gen : -lam * ((∑ v ∈ H_R, (J.deg FJ v : ℚ)) / 2) ≤ gainG g₀ := by
          have hpt : ∀ c ∈ trsOf g₀, -lam * (((B.proj π (compEdges B BF.edges c)).card -
              (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) ≤
              localTrailExpGain B hmin hV4 o BF π c := fun c hc =>
            localTrailExpGain_ge_neg_lam_all B hmin hV4 o BF π hπcp (Or.inr ⟨hP_eq2, hm4⟩) c (mem_filter.mp hc).2.1
          have hsum_sQ : (2 : ℚ) * ∑ c ∈ trsOf g₀, (((B.proj π (compEdges B BF.edges c)).card -
              (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) =
              ∑ v ∈ H_R, (J.deg FJ v : ℚ) := by exact_mod_cast hsum_s
          calc -lam * ((∑ v ∈ H_R, (J.deg FJ v : ℚ)) / 2)
              = ∑ c ∈ trsOf g₀, -lam * (((B.proj π (compEdges B BF.edges c)).card -
                  (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) := by
                rw [← Finset.mul_sum, ← hsum_sQ]; ring
            _ ≤ gainG g₀ := Finset.sum_le_sum hpt
        have hcredit_nn := root_sole_group_credit_nonneg tp (J.compVerts FJ g₀) L_R H_R
          (J.deg Finset.univ) (J.deg FJ) (gainG g₀) (markedBonus B o BF π g₀)
          (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm Finset.disjoint_sdiff
          (fun v hv => by rw [hL_emp] at hv; exact absurd hv (notMem_empty _))
          (fun v _ => ⟨by rw [hdeg_m v]; omega, hpos_FJ v,
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
            J.even_deg_of_mem_coset_empty hFJ_ev v⟩)
          (markedBonus_nonneg B o BF π g₀) hgain_gen
        linarith
      · -- Case 4b: `p = 2, m ≥ 5, q = 2` (`FJ = ∅`, two `f = 0` vertices of degree `m ≥ 5`)!
        right; right; right; right
        have hq2 : Fintype.card (J.toSimpleGraph FJ).ConnectedComponent = 2 := by
          have := J.one_le_kappa_of_nonempty FJ; omega
        have hFJ_emp : FJ = ∅ := by
          by_contra hne
          obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hne
          have hadj : (J.toSimpleGraph FJ).Adj q₀ q₁ := by
            refine ⟨e, he, ?_⟩
            rcases hP_all (J.u e) with hu | hu <;> rcases hP_all (J.v e) with hv | hv
            · exact absurd (hu.trans hv.symm) (J.loopless e)
            · exact Or.inl ⟨hu, hv⟩
            · exact Or.inr ⟨hu, hv⟩
            · exact absurd (hu.trans hv.symm) (J.loopless e)
          have hκ1 : Fintype.card (J.toSimpleGraph FJ).ConnectedComponent = 1 := Fintype.card_eq_one_iff.mpr
            ⟨(J.toSimpleGraph FJ).connectedComponentMk q₀, fun c => by
              obtain ⟨x, rfl⟩ := c.exists_rep
              apply SimpleGraph.ConnectedComponent.eq.mpr
              rcases hP_all x with rfl | rfl
              · exact SimpleGraph.Reachable.refl _
              · exact hadj.symm.reachable⟩
          omega
        have hm5 : 5 ≤ Fintype.card (B.Crossing π) := by
          have hcut5 : 5 ≤ (J.edgesCut (J.compVerts FJ ((J.toSimpleGraph FJ).connectedComponentMk q₀))).card :=
            GroupExpansion.single_group_cut_ge_five B o BF π hπcp (by convert (show 2 ≤ Fintype.card (J.toSimpleGraph FJ).ConnectedComponent by omega))
              ((J.toSimpleGraph FJ).connectedComponentMk q₀)
          have hR0 : J.compVerts FJ ((J.toSimpleGraph FJ).connectedComponentMk q₀) = {q₀} := by
            ext x; simp only [Coset.Multigraph.compVerts, mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro h; obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact h
              cases wk with
              | nil => rfl
              | @cons _ _ _ hadj _ => rcases hadj with ⟨e, he, _⟩; rw [hFJ_emp] at he; exact absurd he (notMem_empty _)
            · rintro rfl; rfl
          rw [hR0, GroupExpansion.edgesCut_singleton] at hcut5
          change 5 ≤ J.deg Finset.univ q₀ at hcut5; rw [hdeg_m q₀] at hcut5; exact hcut5
        refine ⟨hP_eq2, hm5, hkappa_eq ▸ hq2, ?_⟩
        -- Each of the 2 groups `g` is a singleton `{q}` with `deg FJ = 0`, `trsOf g = ∅`, `markedBonus ≥ 0`!
        have hsum_eq : 2 * (betaParam tp (Fintype.card (B.Crossing π)) (Fintype.card (B.Crossing π)) - 2 * a) ≤
            ∑ g : (J.toSimpleGraph FJ).ConnectedComponent,
              ((∑ v ∈ J.compVerts FJ g, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v)) +
                markedBonus B o BF π g + gainG g - 2 * a) := by
          have hpt : ∀ g : (J.toSimpleGraph FJ).ConnectedComponent,
              betaParam tp (Fintype.card (B.Crossing π)) (Fintype.card (B.Crossing π)) - 2 * a ≤
              (∑ v ∈ J.compVerts FJ g, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg FJ v)) +
                markedBonus B o BF π g + gainG g - 2 * a := by
            intro g
            have hRg : J.compVerts FJ g = {g.out} := by
              ext x; simp only [Coset.Multigraph.compVerts, mem_filter, mem_univ, true_and, mem_singleton]
              constructor
              · intro h; obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact (h.trans g.out_eq.symm)
                cases wk with
                | nil => rfl
                | @cons _ _ _ hadj _ => rcases hadj with ⟨e, he, _⟩; rw [hFJ_emp] at he; exact absurd he (notMem_empty _)
              · rintro rfl; exact g.out_eq
            have htrs0 : trsOf g = ∅ := by
              ext c; simp only [trsOf, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
              rintro ⟨e, heT⟩ _
              have : e ∈ FJ := mem_filter.mpr ⟨mem_univ _, ((mem_compEdges_iff B BF.edges c e.1).mp (mem_filter.mp heT).2).1⟩
              rw [hFJ_emp] at this; exact notMem_empty _ this
            have hd0 : J.deg FJ g.out = 0 := by
              have h : ∀ v : P, J.deg FJ v = 0 := fun v => by rw [hFJ_emp]; simp [Coset.Multigraph.deg]
              exact h g.out
            have hbon := markedBonus_nonneg B o BF π g
            dsimp only [gainG]; rw [hRg, Finset.sum_singleton, hdeg_m g.out, hd0, Nat.sub_zero, htrs0, Finset.sum_empty]
            linarith
          calc 2 * (betaParam tp (Fintype.card (B.Crossing π)) (Fintype.card (B.Crossing π)) - 2 * a)
              = ∑ _g : (J.toSimpleGraph FJ).ConnectedComponent,
                  (betaParam tp (Fintype.card (B.Crossing π)) (Fintype.card (B.Crossing π)) - 2 * a) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq2]; norm_num
            _ ≤ _ := Finset.sum_le_sum fun g _ => hpt g
        linarith

/-- **Child Leaf Rooted Partition Bound (`SatisfiesRootedBound`):**
Under `SimultaneousDeletionHypothesis`, every child leaf block `(B, o)` satisfies
`SatisfiesRootedBound B o μ tp.val` for BOTH `tp = .base89` and `tp = .strictSlack`! -/
theorem leaf_child_satisfiesRootedBound.{u}
    {V₀ E₀ V E : Type u} [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E₀]
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (hDelHyp : SimultaneousDeletionHypothesis.{u}) (tp : TargetParam)
    {G₀ : Coset.Multigraph V₀ E₀} {F₀ : Finset E₀} (hF₀2 : IsTwoFactor G₀ F₀)
    {p₀ : Finset E₀ → Finset E₀ → ℚ}
    (hp₀_b : ∀ D₀ ∈ factorCircuits G₀ F₀, ∀ U₀ ∈ G₀.coset ∅, 0 ≤ p₀ D₀ U₀ ∧ p₀ D₀ U₀ ≤ 1)
    (hp₀_avg : ∀ D₀ ∈ factorCircuits G₀ F₀,
      (∑ U₀ ∈ G₀.coset ∅, p₀ D₀ U₀) / ((G₀.coset ∅).card : ℚ) ≤ 3 / 50)
    (B : Coset.Multigraph V E) (o : V) (hmin : IsMinimalCubicBlock B)
    (hreg : IsRegular B 3) (h3 : IsKEdgeConnected B 3) (hV4 : 4 ≤ Fintype.card V)
    (F : Finset E) (hF2 : IsTwoFactor B F) (hFm : MeetsThreeFourCuts B F)
    (hSpl : IsSplicedBlockFactor (RootedBlockTree.leaf B o hmin) F)
    (μ : Finset E → ℚ)
    (td : TreeDescentData G₀ F₀ p₀ B o (RootedBlockTree.leaf B o hmin)
      false hreg h3 hV4 F hF2 hFm hSpl μ) :
    SatisfiesRootedBound B o μ tp.val := by
  intro P _ _ π hP3 hπicp ho_iff
  have hP2 : 2 ≤ Fintype.card P := by omega
  have hπcp : B.ConnectedPartition π := (isConnectedPartition_iff_connectedPartition B π).mp hπicp
  have ho_sing : ∀ x : V, π x = π o → x = o := fun x hx => (ho_iff x).mp hx
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  let BF : BlockFactor B o := ⟨F, hSpl.1, hSpl.2.1, hSpl.2.2⟩
  let J := B.quotient π
  let FJ := B.proj π BF.edges
  have hJ3 : IsKEdgeConnected J 3 := GroupExpansion.quotient_threeEC B π hπcp h3
  have hFJ_ev : FJ ∈ J.coset ∅ := GroupExpansion.proj_factor_mem_coset_empty B o BF π
  obtain ⟨L_U', hLA_eq, hLU'_le⟩ := global_to_leaf_linearization hF₀2 hp₀_b hp₀_avg B o hmin hreg h3 hV4
    false F hF2 hFm hSpl μ td π hπcp hP2 (Or.inr ⟨hP3, ho_sing⟩)
  -- Package `groups = Finset.univ.image (J.compVerts FJ)` for `master_ledger_ineq` & `child_block_rooted_partition_bound`!
  have hcomp_inj : Function.Injective (J.compVerts FJ) := fun g₁ g₂ hEq => by
    have hm : g₁.out ∈ J.compVerts FJ g₁ := mem_filter.mpr ⟨mem_univ _, g₁.out_eq⟩
    rw [hEq] at hm
    exact g₁.out_eq.symm.trans (mem_filter.mp hm).2
  let groups : Finset (Finset P) := Finset.univ.image (J.compVerts FJ)
  have hpart_disj : (groups : Set (Finset P)).PairwiseDisjoint id := by
    intro R₁ hR₁ R₂ hR₂ hne
    rcases mem_image.mp (Finset.mem_coe.mp hR₁) with ⟨g₁, _, rfl⟩
    rcases mem_image.mp (Finset.mem_coe.mp hR₂) with ⟨g₂, _, rfl⟩
    have hgne : g₁ ≠ g₂ := fun h => hne (congrArg (J.compVerts FJ) h)
    change Disjoint (J.compVerts FJ g₁) (J.compVerts FJ g₂)
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact hgne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  have hpart_cover : groups.biUnion id = Finset.univ := by
    ext v; simp only [groups, mem_biUnion, mem_image, mem_univ, true_and, id_eq, iff_true]
    exact ⟨J.compVerts FJ ((J.toSimpleGraph FJ).connectedComponentMk v),
      ⟨(J.toSimpleGraph FJ).connectedComponentMk v, rfl⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hkappa_eq : Fintype.card (J.toSimpleGraph FJ).ConnectedComponent = J.kappa FJ := by
    unfold Coset.Multigraph.kappa; congr 1; exact Subsingleton.elim _ _
  have hq_eq : groups.card = J.kappa FJ := by
    rw [Finset.card_image_of_injective _ hcomp_inj, Finset.card_univ, hkappa_eq]
  let c_o := (B.toSimpleGraph BF.edges).connectedComponentMk o
  let D_o := compEdges B BF.edges c_o
  let T_u := B.proj π D_o
  let t_u := (trailLights B π T_u).card
  let s_u := T_u.card - t_u
  let Γ := (J.toSimpleGraph FJ).connectedComponentMk (π o)
  let localTrs (g : (J.toSimpleGraph FJ).ConnectedComponent) :=
    Finset.univ.filter fun c : (B.toSimpleGraph BF.edges).ConnectedComponent =>
      ((B.proj π (compEdges B BF.edges c)).Nonempty ∧ (false = true ∨ c ≠ c_o)) ∧
      ∀ e ∈ B.proj π (compEdges B BF.edges c), (J.toSimpleGraph FJ).connectedComponentMk (J.u e) = g
  let gainG (g : (J.toSimpleGraph FJ).ConnectedComponent) : ℚ :=
    (∑ c ∈ localTrs g, localTrailExpGain B hmin hV4 o BF π c) +
    (if false = false ∧ Γ = g then -((3 / 100 : ℚ) * (t_u : ℚ) + (3 / 50 : ℚ) * (s_u : ℚ) - 3 / 100) else 0)
  let bonusR (R : Finset P) : ℚ :=
    if h : ∃ g, J.compVerts FJ g = R then markedBonus B o BF π h.choose else 0
  let gainR (R : Finset P) : ℚ :=
    if h : ∃ g, J.compVerts FJ g = R then gainG h.choose else 0
  have hbon_eq : ∀ g, bonusR (J.compVerts FJ g) = markedBonus B o BF π g := fun g => by
    dsimp only [bonusR]; rw [dite_eq_left ⟨g, rfl⟩]
    congr 1; exact hcomp_inj (Exists.choose_spec (⟨g, rfl⟩ : ∃ g', J.compVerts FJ g' = J.compVerts FJ g))
  have hgain_eq : ∀ g, gainR (J.compVerts FJ g) = gainG g := fun g => by
    dsimp only [gainR]; rw [dite_eq_left ⟨g, rfl⟩]
    congr 1; exact hcomp_inj (Exists.choose_spec (⟨g, rfl⟩ : ∃ g', J.compVerts FJ g' = J.compVerts FJ g))
  have hsum_gain : ∑ R ∈ groups, gainR R = ∑ g : (J.toSimpleGraph FJ).ConnectedComponent, gainG g := by
    dsimp only [groups]
    rw [Finset.sum_image (fun a _ b _ h => hcomp_inj h)]
    exact Finset.sum_congr rfl fun g _ => hgain_eq g
  have hsum_bon : ∑ R ∈ groups, bonusR R = ∑ g : (J.toSimpleGraph FJ).ConnectedComponent, markedBonus B o BF π g := by
    dsimp only [groups]
    rw [Finset.sum_image (fun a _ b _ h => hcomp_inj h)]
    exact Finset.sum_congr rfl fun g _ => hbon_eq g
  have hswitch : L_U' ≤ L_uniform J - ∑ R ∈ groups, gainR R := by
    rw [hsum_gain]; exact hLU'_le
  have hDel : C_rat J ≤ 3 / 4 +
      (2 * (Fintype.card (B.Crossing π) : ℚ) - 2 * (Fintype.card P : ℚ) +
       2 * ((Finset.univ.filter fun v : P => J.deg FJ v = 0).card : ℚ) - 2) / 16 -
      (∑ R ∈ groups, bonusR R) / 2 := by
    have hD := hDelHyp B hmin hV4 o BF π hπcp hP2
    have hbm := sum_markedBonus_div_two B o BF π
    dsimp only at hD hbm
    rw [hsum_bon, hbm]; linarith
  have hledger := master_ledger_ineq tp J hJ3 FJ groups hpart_disj hpart_cover hq_eq bonusR gainR L_U' hswitch hDel
  -- Key facts about `o` and `c_o`:
  have hfib_o : B.fiber π (π o) = {o} := by
    ext x; simp only [Coset.Multigraph.fiber, mem_filter, mem_univ, true_and, mem_singleton]
    exact ho_iff x
  have hdeg_J_o : J.deg Finset.univ (π o) = 3 := by
    change (B.quotient π).deg Finset.univ (π o) = 3
    rw [B.deg_quotient_univ, hfib_o, GroupExpansion.edgesCut_singleton, B.card_starAt, hreg]
  have hDo_deg_o : B.deg D_o o = 2 := by rw [deg_compEdges_eq, ite_eq_left rfl, BF.isTwoFactor]
  have hdeg_Tu_o : J.deg T_u (π o) = 2 := by
    change (B.quotient π).deg (B.proj π D_o) (π o) = 2
    rw [B.deg_quotient_proj, hfib_o, GroupExpansion.edgesCut_singleton]
    have heq : (D_o ∩ B.starAt o).card = B.deg D_o o := by
      unfold Coset.Multigraph.deg Coset.Multigraph.starAt
      congr 1; ext e; simp only [mem_inter, mem_filter, mem_univ, true_and]
    rw [heq, hDo_deg_o]
  have hTu_ne : T_u.Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < J.deg T_u (π o))
    exact ⟨e, (mem_filter.mp he).1⟩
  have hTu_in_Γ : ∀ e ∈ T_u, (J.toSimpleGraph FJ).connectedComponentMk (J.u e) = Γ := by
    obtain ⟨g', hg'⟩ := proj_compEdges_group_unique B BF.isTwoFactor π c_o hTu_ne
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < J.deg T_u (π o))
    obtain ⟨he₀T, hinc₀⟩ := mem_filter.mp he₀
    have hg'_eq : g' = Γ := by
      rcases hinc₀ with hu | hv
      · exact (hg' e₀ he₀T).1.symm.trans (by rw [hu])
      · exact (hg' e₀ he₀T).2.symm.trans (by rw [hv])
    intro e he; rw [← hg'_eq]; exact (hg' e he).1
  -- Apply `child_block_rooted_partition_bound`!
  change 3 * wParam tp - 2 ≤ wParam tp * (Fintype.card (B.Crossing π) : ℚ) -
    ∑ A ∈ B.coset ∅, μ A * (J.ell (B.proj π A) : ℚ)
  rw [hLA_eq]
  refine child_block_rooted_partition_bound tp (Fintype.card (B.Crossing π)) L_U' (J.ell FJ : ℚ)
    groups (groupCredit tp J FJ bonusR gainR) (J.compVerts FJ Γ)
    (mem_image_of_mem _ (mem_univ Γ)) hledger ?_ ?_
  · -- Non-cap groups `R ∈ groups.erase (J.compVerts FJ Γ)`: `2 * a ≤ groupCredit R`!
    intro R hR
    rcases mem_image.mp (Finset.mem_of_mem_erase hR) with ⟨g, _, rfl⟩
    have hg_ne_Γ : g ≠ Γ := fun h => (mem_erase.mp hR).1 (congrArg (J.compVerts FJ) h)
    have hq2 : 2 ≤ Fintype.card (J.toSimpleGraph FJ).ConnectedComponent := by
      have hcard : ({g, Γ} : Finset _).card ≤ (Finset.univ : Finset (J.toSimpleGraph FJ).ConnectedComponent).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_pair hg_ne_Γ, Finset.card_univ] at hcard; exact hcard
    have hloc := local_group_credit_ge_two_a tp B hmin hV4 o BF π hπcp hP3 hq2 g
    dsimp only at hloc
    rw [ite_eq_right hg_ne_Γ.symm, add_zero] at hloc
    -- Show `localTrs g = trsOf g` (since `c_o` projects into `Γ ≠ g`!) and `capGain g = 0`!
    have htrs_eq : localTrs g = Finset.univ.filter fun c : (B.toSimpleGraph BF.edges).ConnectedComponent =>
        (B.proj π (compEdges B BF.edges c)).Nonempty ∧
        ∀ e ∈ B.proj π (compEdges B BF.edges c), (J.toSimpleGraph FJ).connectedComponentMk (J.u e) = g := by
      ext c; simp only [localTrs, mem_filter, mem_univ, true_and, Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨⟨hne, _⟩, hall⟩; exact ⟨hne, hall⟩
      · rintro ⟨hne, hall⟩
        refine ⟨⟨hne, fun hEq => ?_⟩, hall⟩
        subst hEq
        obtain ⟨e, he⟩ := hTu_ne
        exact hg_ne_Γ ((hall e he).symm.trans (hTu_in_Γ e he))
    unfold groupCredit; rw [hbon_eq g, hgain_eq g]
    dsimp only [gainG]; rw [htrs_eq, ite_eq_right (fun h => hg_ne_Γ h.2.symm), add_zero]
    exact hloc
  · -- Cap group `Γ`: `2 * gammaParam tp ≤ groupCredit (J.compVerts FJ Γ)` via `cap_group_credit_gt_two_gamma`!
    unfold groupCredit; rw [hbon_eq Γ, hgain_eq Γ]
    let R_Γ := J.compVerts FJ Γ
    let L_Γ := R_Γ.filter fun v => J.deg Finset.univ v = 3
    let H_Γ := R_Γ \ L_Γ
    have hpart : R_Γ = L_Γ ∪ H_Γ := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hu_in : π o ∈ L_Γ := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, hdeg_J_o⟩
    have hdeg_ge3 : ∀ v : P, 3 ≤ J.deg Finset.univ v := fun v =>
      GroupExpansion.deg_ge_three_of_threeEC J hJ3 hP2 v
    have hH_spec : ∀ v ∈ H_Γ, 4 ≤ J.deg Finset.univ v ∧ 0 < J.deg FJ v ∧
        J.deg FJ v ≤ J.deg Finset.univ v ∧ Even (J.deg FJ v) := by
      intro v hv
      have hvR : v ∈ R_Γ := Finset.sdiff_subset hv
      have hne3 : J.deg Finset.univ v ≠ 3 := fun h3 => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvR, h3⟩)
      have hv_ne_o : v ≠ π o := fun h => hne3 (h ▸ hdeg_J_o)
      have hpos : 0 < J.deg FJ v := by
        obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hvR).2)
        cases wk with
        | nil => exact absurd rfl hv_ne_o
        | @cons _ b _ hadj _ =>
          rcases hadj with ⟨e, heFJ, hpair⟩
          exact Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heFJ, by
            rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]⟩⟩
      exact ⟨by have := hdeg_ge3 v; omega, hpos,
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
        J.even_deg_of_mem_coset_empty hFJ_ev v⟩
    obtain ⟨_, hsum_t, hsum_s, _, _⟩ := group_deg_sum_identities B o BF π hπcp hP2 Γ
    let allTrsΓ := Finset.univ.filter fun c : (B.toSimpleGraph BF.edges).ConnectedComponent =>
      (B.proj π (compEdges B BF.edges c)).Nonempty ∧
      ∀ e ∈ B.proj π (compEdges B BF.edges c), (J.toSimpleGraph FJ).connectedComponentMk (J.u e) = Γ
    have hc_o_in : c_o ∈ allTrsΓ := mem_filter.mpr ⟨mem_univ _, hTu_ne, hTu_in_Γ⟩
    have hloc_eq_erase : localTrs Γ = allTrsΓ.erase c_o := by
      ext c; simp only [localTrs, allTrsΓ, mem_filter, mem_univ, true_and, mem_erase, Bool.false_eq_true, false_or]
      tauto
    -- Check `hpure_ge4 : H_Γ = ∅ → 4 ≤ L_Γ.card`!
    have hpure_ge4 : H_Γ = ∅ → 4 ≤ L_Γ.card := by
      intro hH0
      have hRL : R_Γ = L_Γ := by rw [hpart, hH0, Finset.union_empty]
      -- Every `x ∈ B.compVerts BF.edges c_o` has `π x ∈ L_Γ`, and every vertex of `L_Γ` has singleton fiber!
      have hfib_sing : ∀ q ∈ L_Γ, ∃ w : V, B.fiber π q = {w} := fun q hq =>
        Finset.card_eq_one.mp (GroupExpansion.light_fiber_card_one B hmin π hπcp hP3 q (mem_filter.mp hq).2)
      have hall_L : ∀ x ∈ B.compVerts BF.edges c_o, π x ∈ L_Γ := by
        intro x hx
        obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hx).2).symm
        suffices ∀ {a b : V}, (B.toSimpleGraph BF.edges).Walk a b → π a ∈ L_Γ → π b ∈ L_Γ from this wk hu_in
        intro a b wk'
        induction wk' with
        | nil => intro ha; exact ha
        | @cons a b d hadj _ ih =>
          intro haL
          rcases hadj with ⟨e, heF, hpair⟩
          obtain ⟨wa, hwa⟩ := hfib_sing (π a) haL
          have ha_eq : a = wa := mem_singleton.mp (hwa ▸ mem_filter.mpr ⟨mem_univ _, rfl⟩)
          have hab_ne : a ≠ b := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact B.loopless e; exact (B.loopless e).symm]
          have hπne : π a ≠ π b := fun h => hab_ne (ha_eq.trans (mem_singleton.mp (hwa ▸ mem_filter.mpr ⟨mem_univ _, h.symm⟩)).symm)
          have hcr : π (B.u e) ≠ π (B.v e) := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hπne; exact hπne.symm]
          have hadjJ : (J.toSimpleGraph FJ).Adj (π a) (π b) := by
            refine ⟨⟨e, hcr⟩, mem_filter.mpr ⟨mem_univ _, heF⟩, ?_⟩
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
          have hbR : π b ∈ R_Γ := mem_filter.mpr ⟨mem_univ _,
            (SimpleGraph.ConnectedComponent.eq.mpr hadjJ.symm.reachable).trans (mem_filter.mp (Finset.filter_subset _ _ haL)).2⟩
          exact ih (hRL ▸ hbR)
      have hcard_le : (B.compVerts BF.edges c_o).card ≤ L_Γ.card := by
        refine Finset.card_le_card_of_injOn π (fun x hx => hall_L x hx) ?_
        intro x hx y hy hπeq
        obtain ⟨w, hw⟩ := hfib_sing (π x) (hall_L x hx)
        have hxm : x ∈ B.fiber π (π x) := mem_filter.mpr ⟨mem_univ _, rfl⟩
        have hym : y ∈ B.fiber π (π x) := mem_filter.mpr ⟨mem_univ _, hπeq.symm⟩
        rw [hw] at hxm hym
        exact (mem_singleton.mp hxm).trans (mem_singleton.mp hym).symm
      have hge4 : 4 ≤ D_o.card :=
        minimal_block_circuit_length_ge_four B hmin hV4 BF.edges BF.isTwoFactor D_o
          (fun e he => ((mem_compEdges_iff B BF.edges c_o e).mp he).1)
          (compEdges_nonempty B BF.isTwoFactor c_o)
          (fun v => by rw [deg_compEdges_eq]; split_ifs <;> [exact Or.inr (BF.isTwoFactor v); exact Or.inl rfl])
      have hDcard := compEdges_card_eq_compVerts_card B BF.isTwoFactor c_o
      dsimp only [D_o] at hge4; omega
    -- Check `hgain : -((3/100) * L_Γ.card + (3/100) * ∑_{H_Γ} f - 3/100) ≤ gainG Γ`!
    have hgain_cap : -((3 / 100 : ℚ) * (L_Γ.card : ℚ) + (3 / 100 : ℚ) * (∑ v ∈ H_Γ, (J.deg FJ v : ℚ)) - 3 / 100) ≤
        gainG Γ := by
      dsimp only [gainG]
      rw [ite_eq_left ⟨rfl, rfl⟩, hloc_eq_erase]
      have hsum_t' : ∑ c ∈ allTrsΓ, (trailLights B π (B.proj π (compEdges B BF.edges c))).card = L_Γ.card := hsum_t
      have hsum_s' : 2 * ∑ c ∈ allTrsΓ, ((B.proj π (compEdges B BF.edges c)).card -
          (trailLights B π (B.proj π (compEdges B BF.edges c))).card) = ∑ v ∈ H_Γ, J.deg FJ v := hsum_s
      have ht_le_L : (t_u : ℚ) ≤ (L_Γ.card : ℚ) := by
        have : t_u ≤ L_Γ.card := by
          rw [← hsum_t']
          exact Finset.single_le_sum (f := fun c => (trailLights B π (B.proj π (compEdges B BF.edges c))).card)
            (fun _ _ => Nat.zero_le _) hc_o_in
        exact_mod_cast this
      have hloc_le : -(3 / 50 : ℚ) * ∑ c ∈ allTrsΓ.erase c_o,
            (((B.proj π (compEdges B BF.edges c)).card -
              (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) ≤
          ∑ c ∈ allTrsΓ.erase c_o, localTrailExpGain B hmin hV4 o BF π c := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c hc => ?_
        have h1 := localTrailExpGain_ge_neg_lam_all B hmin hV4 o BF π hπcp (Or.inl hP3) c
          (mem_filter.mp (Finset.mem_of_mem_erase hc)).2.1
        have hlam_le : lam ≤ 3 / 50 := by unfold lam; norm_num
        have hnn : (0 : ℚ) ≤ (((B.proj π (compEdges B BF.edges c)).card -
            (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ) := Nat.cast_nonneg _
        nlinarith
      have hsum_sQ : (2 : ℚ) * ((s_u : ℚ) + ∑ c ∈ allTrsΓ.erase c_o,
            (((B.proj π (compEdges B BF.edges c)).card -
              (trailLights B π (B.proj π (compEdges B BF.edges c))).card : ℕ) : ℚ)) =
          ∑ v ∈ H_Γ, (J.deg FJ v : ℚ) := by
        have hnat : 2 * (s_u + ∑ c ∈ allTrsΓ.erase c_o, ((B.proj π (compEdges B BF.edges c)).card -
            (trailLights B π (B.proj π (compEdges B BF.edges c))).card)) = ∑ v ∈ H_Γ, J.deg FJ v := by
          change 2 * (((B.proj π (compEdges B BF.edges c_o)).card -
            (trailLights B π (B.proj π (compEdges B BF.edges c_o))).card) +
            ∑ c ∈ allTrsΓ.erase c_o, ((B.proj π (compEdges B BF.edges c)).card -
              (trailLights B π (B.proj π (compEdges B BF.edges c))).card)) = ∑ v ∈ H_Γ, J.deg FJ v
          rw [Finset.add_sum_erase allTrsΓ (fun c => (B.proj π (compEdges B BF.edges c)).card -
            (trailLights B π (B.proj π (compEdges B BF.edges c))).card) hc_o_in]
          exact hsum_s'
        exact_mod_cast hnat
      linarith
    exact le_of_lt (cap_group_credit_gt_two_gamma tp R_Γ L_Γ H_Γ (π o)
      (J.deg Finset.univ) (J.deg FJ) (markedBonus B o BF π Γ) (gainG Γ)
      hpart Finset.disjoint_sdiff hu_in
      (fun v hv => ⟨(mem_filter.mp hv).2, GroupExpansion.light_factor_deg_two B o BF π hπcp hP2 v (mem_filter.mp hv).2⟩)
      hH_spec (markedBonus_nonneg B o BF π Γ) hpure_ge4 hgain_cap)

/-- **Structural Tree Induction (`satisfiesTreeBounds_of_deletion_hyp`):**
Proves `SatisfiesTreeBounds T isRoot μ tp.val` for EVERY node `(G, o, T, isRoot)` along
`T : RootedBlockTree G₀ ρ` carrying `TreeDescentData`! -/
theorem satisfiesTreeBounds_of_deletion_hyp.{u}
    {V₀ E₀ : Type u} [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E₀]
    (hDelHyp : SimultaneousDeletionHypothesis.{u}) (tp : TargetParam)
    {G₀ : Coset.Multigraph V₀ E₀} {F₀ : Finset E₀} (hF₀2 : IsTwoFactor G₀ F₀)
    {p₀ : Finset E₀ → Finset E₀ → ℚ}
    (hp₀_b : ∀ D₀ ∈ factorCircuits G₀ F₀, ∀ U₀ ∈ G₀.coset ∅, 0 ≤ p₀ D₀ U₀ ∧ p₀ D₀ U₀ ≤ 1)
    (hp₀_avg : ∀ D₀ ∈ factorCircuits G₀ F₀,
      (∑ U₀ ∈ G₀.coset ∅, p₀ D₀ U₀) / ((G₀.coset ∅).card : ℚ) ≤ 3 / 50)
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Coset.Multigraph V E} {o : V} (T : RootedBlockTree G o) :
    ∀ (isRoot : Bool) (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) (hV4 : 4 ≤ Fintype.card V)
      (F : Finset E) (hF2 : IsTwoFactor G F) (hFm : MeetsThreeFourCuts G F)
      (hSpl : IsSplicedBlockFactor T F)
      (μ : Finset E → ℚ), IsEvenProbDist G μ →
      TreeDescentData G₀ F₀ p₀ G o T isRoot hreg h3 hV4 F hF2 hFm hSpl μ →
      SatisfiesTreeBounds T isRoot μ tp.val := by
  induction T with
  | leaf B o hmin =>
    intro isRoot hreg h3 hV4 F hF2 hFm hSpl μ hμ td
    cases isRoot
    · change SatisfiesRootedBound B o μ tp.val
      exact leaf_child_satisfiesRootedBound hDelHyp tp hF₀2 hp₀_b hp₀_avg B o hmin hreg h3 hV4 F hF2 hFm hSpl μ td
    · change SatisfiesUnrootedBound B μ tp.val
      exact leaf_root_satisfiesUnrootedBound hDelHyp tp hF₀2 hp₀_b hp₀_avg B o hmin hreg h3 hV4 F hF2 hFm hSpl μ hμ td
  | split G o S ho hS left right ihL ihR =>
    intro isRoot hreg h3 hV4 F hF2 hFm hSpl μ hμ td
    have hsp := split_factorCircuits_behavior G hS hF2 hFm
    exact ⟨ihL isRoot (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS)
        (leftBlock_card_ge_four G hreg hS) (G.projEdges (leftProj S) F)
        hsp.1 hsp.2.1 hSpl.1 (projDist G (leftProj S) μ) (projDist_isEvenProbDist G (leftProj S) μ hμ)
        (treeDescent_left left right td),
      ihR false (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS)
        (rightBlock_card_ge_four G hreg hS) (G.projEdges (rightProj S) F)
        hsp.2.2.1 hsp.2.2.2.1 hSpl.2 (projDist G (rightProj S) μ) (projDist_isEvenProbDist G (rightProj S) μ hμ)
        (treeDescent_right left right td)⟩

/-- **MAIN END-TO-END THEOREM 1 (`cubic_uniform_tour_cover_of_deletion_hyp`, Theorem 1.1 & Strict Slack):**
Conditional ONLY on `SimultaneousDeletionHypothesis` (Lemma 9.1), EVERY nonempty finite
loopless 3-edge-connected cubic multigraph `G` (including `|V| = 2` `Θ₃` and ALL `|V| ≥ 4`) admits
a finite-support distribution over spanning Eulerian multiplicity-`≤ 2` tours with EXACT edge
marginal `= tp.val` on every edge, for BOTH:
- `tp = .base89` (`8/9`, TSP ratio `4/3`), AND
- `tp = .strictSlack` (`8/9 - 1/23040`, TSP ratio `4/3 - 1/15360`)! -/
theorem cubic_uniform_tour_cover_of_deletion_hyp.{u}
    (hDelHyp : SimultaneousDeletionHypothesis.{u}) (tp : TargetParam)
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) [Nonempty V]
    (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (tp.val : ℝ)) := by
  by_cases hV4 : 4 ≤ Fintype.card V
  · -- General case `|V| ≥ 4`:
    obtain ⟨ρ⟩ := ‹Nonempty V›
    obtain ⟨T⟩ := exists_rootedBlockTree G ρ hreg h3
    obtain ⟨F, hF2, hFm, hSpl⟩ := exists_spliced_global_factor_on_tree T hreg h3
    let Cs := factorCircuits G F
    let p := treeTrigger T true hreg h3 hV4 F hF2 hFm hSpl
    let μ := mixtureLaw G Cs p F
    have hF_ev : F ∈ G.coset ∅ := twoFactor_mem_coset_empty G hF2
    have hCs_disj : (Cs : Set (Finset E)).PairwiseDisjoint id := factorCircuits_pairwiseDisjoint G F
    have hCs_ev : ∀ D ∈ Cs, D ∈ G.coset ∅ := fun D hD => by
      rcases mem_image.mp hD with ⟨c, _, rfl⟩
      exact compEdges_mem_coset_empty G hF_ev c
    have hp_b : ∀ D ∈ Cs, ∀ U ∈ G.coset ∅, 0 ≤ p D U ∧ p D U ≤ 1 := fun D hD =>
      (treeTrigger_bounds_and_avg T true hreg h3 hV4 F hF2 hFm hSpl D hD).1
    have hp_avg : ∀ D ∈ Cs, (∑ U ∈ G.coset ∅, p D U) / ((G.coset ∅).card : ℚ) ≤ 3 / 50 := fun D hD =>
      (treeTrigger_bounds_and_avg T true hreg h3 hV4 F hF2 hFm hSpl D hD).2
    have hμ : IsEvenProbDist G μ :=
      mixtureLaw_isEvenProbDist G Cs p hF_ev hCs_disj hCs_ev (fun U hU D hD => hp_b D hD U hU)
    have h2 : IsKEdgeConnected G 2 := fun S hne hnu => le_trans (by omega) (h3 S hne hnu)
    have hmarg : ∀ e : E, edgeMarginal G μ e ≤ tp.val := fun e => by
      have h1 := mixtureLaw_edgeMarginal_le G h2 Cs p F hCs_disj hCs_ev
        (fun U hU D hD => hp_b D hD U hU) hp_avg e
      have h21 : (21 / 32 : ℚ) ≤ tp.val := by cases tp <;> norm_num [TargetParam.val]
      exact h1.trans h21
    have hBlocks : SatisfiesAllBlockBounds T μ tp.val :=
      satisfiesTreeBounds_of_deletion_hyp hDelHyp tp hF2 hp_b hp_avg T true hreg h3 hV4 F hF2 hFm hSpl μ hμ
        (treeDescent_root G ρ T hreg h3 hV4 F hF2 hFm hSpl)
    exact global_block_gluing_exact_uniform_tour_cover
      tp.val_ge_two_thirds (tp.val_le_eight_ninths.trans (by norm_num))
      G ρ hreg h3 T μ hμ hmarg hBlocks
  · -- Base case `|V| < 4`: since `G` is nonempty, loopless, and 3-regular, `|V| = 2` (`Θ₃`)!
    have hV_ge2 : 2 ≤ Fintype.card V := by
      obtain ⟨v⟩ := ‹Nonempty V›
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [hreg v]; omega : 0 < G.deg Finset.univ v)
      have hne : G.u e ≠ G.v e := G.loopless e
      have hcard : ({G.u e, G.v e} : Finset V).card ≤ (Finset.univ : Finset V).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_pair hne, Finset.card_univ] at hcard; exact hcard
    have hV_eq2 : Fintype.card V = 2 := by
      by_contra hne2
      have h3v : 3 ≤ Fintype.card V := by omega
      exact hV4 (card_ge_four_of_regular_three_ge_three G hreg h3v)
    exact theta3_exact_uniform_tour_cover G hV_eq2 hreg tp

/-- **Native `CubicTSP.Multigraph` Exact Tour-Cover Bridge:**
Converts `cubic_uniform_tour_cover_of_deletion_hyp` via `CosetBridge.lean` into a native
`CubicTSP.Law {W : E → ℕ // G.TourBounded W}` with exact edge marginal `= tp.val` on every edge
and expected cost `= ((3/2) * tp.val) * ∑ e, c e * (2/3)` for any edge cost function `c : E → ℝ`! -/
theorem multigraph_uniform_tour_cover_of_deletion_hyp
    (hDelHyp : SimultaneousDeletionHypothesis.{0}) (tp : TargetParam)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) [Nonempty V] (hC : G.Cubic) (h3 : G.KEdgeConnected 3) :
    ∃ ν : Law {W : E → ℕ // G.TourBounded W},
      (∀ e : E, ν.avg (fun W => (W.1 e : ℝ)) = (tp.val : ℝ)) ∧
      (∀ c : E → ℝ, ν.avg (fun W => ∑ e : E, c e * (W.1 e : ℝ)) =
        ((3 / 2 : ℝ) * (tp.val : ℝ)) * ∑ e : E, c e * (2 / 3 : ℝ)) := by
  have hreg : IsRegular G.toCoset 3 := fun v => by rw [G.toCoset_deg_univ_eq]; exact hC v
  have h3c : IsKEdgeConnected G.toCoset 3 := (G.toCoset_kEdgeConnected_iff 3).mpr h3
  obtain ⟨Ω, instΩ, p, W, hp_nn, hp_sum, hTour, hle2, hmarg⟩ :=
    cubic_uniform_tour_cover_of_deletion_hyp hDelHyp tp G.toCoset hreg h3c
  let _ : Fintype Ω := instΩ
  let W' : Ω → {W : E → ℕ // G.TourBounded W} := fun ω =>
    ⟨W ω, (G.toCoset_isTour_iff (W ω)).mp (hTour ω), hle2 ω⟩
  let ν : Law {W : E → ℕ // G.TourBounded W} :=
    { support := Finset.univ.image W'
      w := fun x => ∑ ω ∈ Finset.univ.filter (fun ω => W' ω = x), p ω
      nn := fun _ => Finset.sum_nonneg fun ω _ => hp_nn ω
      total := by
        rw [Finset.sum_fiberwise_of_maps_to (g := W') (fun ω _ => mem_image_of_mem W' (mem_univ ω))]
        exact hp_sum }
  have havg_push : ∀ f : {W : E → ℕ // G.TourBounded W} → ℝ,
      ν.avg f = ∑ ω : Ω, p ω * f (W' ω) := fun f => by
    unfold Law.avg
    dsimp only [ν]
    calc ∑ x ∈ Finset.univ.image W', (∑ ω ∈ Finset.univ.filter (fun ω => W' ω = x), p ω) * f x
        = ∑ x ∈ Finset.univ.image W', ∑ ω ∈ Finset.univ.filter (fun ω => W' ω = x), p ω * f (W' ω) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun ω hω => by rw [(mem_filter.mp hω).2]
      _ = ∑ ω : Ω, p ω * f (W' ω) :=
          Finset.sum_fiberwise_of_maps_to (g := W') (fun ω _ => mem_image_of_mem W' (mem_univ ω)) _
  refine ⟨ν, fun e => ?_, fun c => ?_⟩
  · rw [havg_push]; exact hmarg e
  · rw [havg_push]
    calc ∑ ω : Ω, p ω * ∑ e : E, c e * (W ω e : ℝ)
        = ∑ ω : Ω, ∑ e : E, c e * (p ω * (W ω e : ℝ)) :=
          Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ e : E, ∑ ω : Ω, c e * (p ω * (W ω e : ℝ)) := Finset.sum_comm
      _ = ∑ e : E, c e * (tp.val : ℝ) := Finset.sum_congr rfl fun e _ => by rw [← Finset.mul_sum, hmarg e]
      _ = ((3 / 2 : ℝ) * (tp.val : ℝ)) * ∑ e : E, c e * (2 / 3 : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring

/-- **MAIN END-TO-END THEOREM 2 (`target_eight_ninths_of_deletion_hyp`):**
Bridges directly to the EXACT `Challenge.Target_CubicUniformTourCoverEightNinths` specification
(Haddadan–Newman–Ravi Conjecture 2 / Haddadan–Newman Conjecture 4, `E[W_e] ≤ 8/9` for every simple
3-edge-connected cubic graph `G` on `N ≥ 4` vertices), conditional ONLY on
`SimultaneousDeletionHypothesis`! -/
theorem target_eight_ninths_of_deletion_hyp
    (hDelHyp : SimultaneousDeletionHypothesis.{0}) :
    ∀ (N M : ℕ) (G : Multigraph (Fin N) (Fin M)),
      4 ≤ N → G.Simple → G.Cubic → G.KEdgeConnected 3 →
      ∃ ν : Law {W : Fin M → ℕ // G.TourBounded W},
        ∀ e : Fin M, ν.avg (fun W => (W.1 e : ℝ)) ≤ 8 / 9 := by
  intro N M G hN _ hC h3
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ν, hmarg, _⟩ := multigraph_uniform_tour_cover_of_deletion_hyp hDelHyp .base89 G hC h3
  refine ⟨ν, fun e => ?_⟩
  rw [hmarg e]; norm_num [TargetParam.val]

/-- **Strict-Slack & Metric TSP `4/3 - 1/15360` Corollary:**
Conditional ONLY on `SimultaneousDeletionHypothesis`, EVERY finite loopless 3-edge-connected cubic
multigraph `G` on `N ≥ 2` vertices admits a bounded tour distribution with exact edge load
`8/9 - 1/23040` and exact metric TSP cost ratio `4/3 - 1/15360` (strictly below `4/3`!) against
the `2/3`-uniform fractional point! -/
theorem target_strict_slack_metric_tsp_of_deletion_hyp
    (hDelHyp : SimultaneousDeletionHypothesis.{0})
    (N M : ℕ) (G : Multigraph (Fin N) (Fin M))
    (hN : 2 ≤ N) (hC : G.Cubic) (h3 : G.KEdgeConnected 3) :
    ∃ ν : Law {W : Fin M → ℕ // G.TourBounded W},
      (∀ e : Fin M, ν.avg (fun W => (W.1 e : ℝ)) = 8 / 9 - 1 / 23040) ∧
      (∀ c : Fin M → ℝ, ν.avg (fun W => ∑ e : Fin M, c e * (W.1 e : ℝ)) =
        (4 / 3 - 1 / 15360 : ℝ) * ∑ e : Fin M, c e * (2 / 3 : ℝ)) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ν, hmarg, hcost⟩ := multigraph_uniform_tour_cover_of_deletion_hyp hDelHyp .strictSlack G hC h3
  refine ⟨ν, fun e => ?_, fun c => ?_⟩
  · rw [hmarg e]; norm_num [TargetParam.val]
  · rw [hcost c]; norm_num [TargetParam.val]

end EndToEndMain

end CubicTSP.EightNinths
