module
public import CubicTSP.EightNinthsDefs
public import CubicTSP.PottsAndExactRationalLedger

@[expose] public section

/-!
# Module 3: Switch Product Transition Kernel, Trigger Law, Trail Toggles & Inherited Switches

This module formalizes Sections 7.3–7.4, Section 9.3, and Section 10.3 (Lemma 10.3) of
*Random Even Subgraphs and the Four-Thirds Conjecture for `2/3`-Uniform Points*:

1. **Product Transition Kernel & Trigger Law (§§7.3–7.4):**
   - Pure finite rational product kernel `switchKernel Cs p U S` on `Finset (Finset E)`
     with `sum_powerset_switchKernel` and `sum_powerset_switchKernel_mem` (zero measure theory).
   - `switchedLaw`, `mixtureLaw`, `switchedLaw_isEvenProbDist`, `mixtureLaw_isEvenProbDist`,
     and `mixtureLaw_edgeMarginal_le` (`≤ 21/32 < w_* < 8/9`).
   - All 14 rows of Table 2 (`TriggerRow`), exact pattern masses `2^(j-k)` (connected exterior)
     and `1/512` (disconnected `k = 10` exterior), and thinning feasibility `∈ [0, 1]`.
   - **`incoming_trace_uniform`** (Lemma 7.3, `lem:trace`).
2. **Trail Toggles & Local Switch Bounds (§9.3):**
   - **`trail_toggle_gain`** and **`multi_trail_toggle_gain`** (Lemma 9.2, `lem:trail`).
   - **`pure_group_expected_gain`** (`k - 2, k - 2, k - 4` on pure groups).
   - **`local_heavy_trail_loss`** (Lemma 9.3, `lem:local-loss`: `≥ -(41/1000) * s`), plus
     the sharp `s = 4, t = 5` and `s = 2, t ≥ 3` variants needed in §10.
   - **`degree_four_return_nonneg`** (Lemma 9.4, `lem:returns`).
3. **Minimal Block 2-Vertex-Connectivity & Inherited Switch Bound (§10.3):**
   - **`minimal_block_two_vertex_connected`** (`B - {u, v}` connected).
   - **`light_isolation_prob_given_cap_trace`** (exact `1/4`, `1/2`, `0` isolation probabilities).
   - **`inherited_switch_bound`** (Lemma 10.3, `lem:inherited`: expected increase `≤ t/2 + s - 1/2`).
-/

open Finset BigOperators
open scoped Classical
open CubicTSP.Coset
open CubicTSP.Reduction
open CubicTSP.BlockGluing
open CubicTSP.Ledger

namespace CubicTSP.EightNinths

/-! ## Section 1: Pure Finite Rational Product Transition Kernel & Trigger Law (§§7.3–7.4) -/

section ProductKernel

variable {E : Type*} [DecidableEq E]

/-- Pure finite rational product transition kernel over a family `Cs` of circuits:
given original even subgraph `U` and per-circuit trigger probability `p D U`,
`switchKernel Cs p U S` is the exact probability that the subset of toggled circuits is `S`. -/
def switchKernel (Cs : Finset (Finset E)) (p : Finset E → Finset E → ℚ)
    (U : Finset E) (S : Finset (Finset E)) : ℚ :=
  if S ⊆ Cs then
    ∏ D ∈ Cs, if D ∈ S then p D U else 1 - p D U
  else 0

lemma switchKernel_nonneg (Cs : Finset (Finset E)) (p : Finset E → Finset E → ℚ)
    (U : Finset E) (S : Finset (Finset E))
    (hp : ∀ D ∈ Cs, 0 ≤ p D U ∧ p D U ≤ 1) :
    0 ≤ switchKernel Cs p U S := by
  unfold switchKernel
  split_ifs with hS
  · apply Finset.prod_nonneg
    intro D hD
    split_ifs
    · exact (hp D hD).1
    · linarith [(hp D hD).2]
  · exact le_rfl

/-- Normalization of the product kernel: `∑_{S ⊆ Cs} K(U, S) = 1`. -/
theorem sum_powerset_switchKernel (Cs : Finset (Finset E))
    (p : Finset E → Finset E → ℚ) (U : Finset E) :
    ∑ S ∈ Cs.powerset, switchKernel Cs p U S = 1 := by
  induction Cs using Finset.induction_on with
  | empty =>
    simp [switchKernel]
  | @insert D₀ Cs' hD₀ ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ Cs'.powerset, switchKernel (insert D₀ Cs') p U S =
          (1 - p D₀ U) * ∑ S ∈ Cs'.powerset, switchKernel Cs' p U S := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        have hSsub : S ⊆ Cs' := Finset.mem_powerset.mp hS
        have hD₀notS : D₀ ∉ S := fun h => hD₀ (hSsub h)
        have hSsub' : S ⊆ insert D₀ Cs' := hSsub.trans (Finset.subset_insert _ _)
        simp only [switchKernel, hSsub, hSsub', ↓reduceIte, Finset.prod_insert hD₀, hD₀notS]
      have h2 : ∑ S ∈ Cs'.powerset.image (insert D₀), switchKernel (insert D₀ Cs') p U S =
          p D₀ U * ∑ S ∈ Cs'.powerset, switchKernel Cs' p U S := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S hS
          have hSsub : S ⊆ Cs' := Finset.mem_powerset.mp hS
          have hSsub' : insert D₀ S ⊆ insert D₀ Cs' := Finset.insert_subset_insert D₀ hSsub
          simp only [switchKernel, hSsub, hSsub', ↓reduceIte, Finset.prod_insert hD₀,
            Finset.mem_insert_self]
          congr 1
          apply Finset.prod_congr rfl
          intro D hD
          have hne : D ≠ D₀ := fun h => hD₀ (h ▸ hD)
          simp [hne]
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1not : D₀ ∉ S₁ := fun h => hD₀ (Finset.mem_powerset.mp hS₁ h)
          have h2not : D₀ ∉ S₂ := fun h => hD₀ (Finset.mem_powerset.mp hS₂ h)
          ext x
          have hx := Finset.ext_iff.mp heq x
          simp only [Finset.mem_insert] at hx
          by_cases hxD : x = D₀
          · subst hxD; exact ⟨fun h => absurd h h1not, fun h => absurd h h2not⟩
          · simpa [hxD] using hx
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨S', _, rfl⟩
      exact hD₀ (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self D₀ S'))

/-- Marginal of the product kernel on a single circuit `D₀ ∈ Cs`:
`∑_{S ⊆ Cs, D₀ ∈ S} K(U, S) = p D₀ U`. -/
theorem sum_powerset_switchKernel_mem (Cs : Finset (Finset E))
    (p : Finset E → Finset E → ℚ) (U : Finset E) {D₀ : Finset E} (hD₀ : D₀ ∈ Cs) :
    ∑ S ∈ Cs.powerset.filter (fun S => D₀ ∈ S), switchKernel Cs p U S = p D₀ U := by
  let Cs' := Cs.erase D₀
  have hD₀not : D₀ ∉ Cs' := Finset.notMem_erase D₀ Cs
  have hCs_eq : Cs = insert D₀ Cs' := (Finset.insert_erase hD₀).symm
  have hfilt_eq : Cs.powerset.filter (fun S => D₀ ∈ S) = Cs'.powerset.image (insert D₀) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hSsub, hD₀S⟩
      refine ⟨S.erase D₀, ?_, Finset.insert_erase hD₀S⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hSsub (Finset.mem_of_mem_erase hx)⟩
    · rintro ⟨S', hS'sub, rfl⟩
      refine ⟨?_, Finset.mem_insert_self D₀ S'⟩
      rw [hCs_eq]
      exact Finset.insert_subset_insert D₀ hS'sub
  rw [hfilt_eq, Finset.sum_image]
  · calc ∑ S ∈ Cs'.powerset, switchKernel Cs p U (insert D₀ S)
        = ∑ S ∈ Cs'.powerset, p D₀ U * switchKernel Cs' p U S := by
          apply Finset.sum_congr rfl
          intro S hS
          have hSsub : S ⊆ Cs' := Finset.mem_powerset.mp hS
          have hSsub' : insert D₀ S ⊆ Cs := by
            rw [hCs_eq]; exact Finset.insert_subset_insert D₀ hSsub
          simp only [switchKernel, hSsub, hSsub', ↓reduceIte]
          rw [hCs_eq, Finset.prod_insert hD₀not, ite_eq_left (Finset.mem_insert_self D₀ S)]
          congr 1
          apply Finset.prod_congr rfl
          intro D hD
          have hne : D ≠ D₀ := fun h => hD₀not (h ▸ hD)
          simp [hne]
      _ = p D₀ U * ∑ S ∈ Cs'.powerset, switchKernel Cs' p U S := by rw [Finset.mul_sum]
      _ = p D₀ U := by rw [sum_powerset_switchKernel, mul_one]
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1not : D₀ ∉ S₁ := fun h => hD₀not (Finset.mem_powerset.mp hS₁ h)
    have h2not : D₀ ∉ S₂ := fun h => hD₀not (Finset.mem_powerset.mp hS₂ h)
    ext x
    have hx := Finset.ext_iff.mp heq x
    simp only [Finset.mem_insert] at hx
    by_cases hxD : x = D₀
    · subst hxD; exact ⟨fun h => absurd h h1not, fun h => absurd h h2not⟩
    · simpa [hxD] using hx

end ProductKernel

section SwitchedAndMixtureLaw

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Disjoint union of even subgraphs is an even subgraph. -/
lemma biUnion_id_mem_coset_empty (G : Coset.Multigraph V E) (S : Finset (Finset E))
    (hdisj : (S : Set (Finset E)).PairwiseDisjoint id)
    (heven : ∀ D ∈ S, D ∈ G.coset ∅) :
    S.biUnion id ∈ G.coset ∅ := by
  induction S using Finset.induction_on with
  | empty =>
    simp [Coset.Multigraph.coset, Coset.Multigraph.boundary_empty]
  | @insert D₀ S' hD₀ ih =>
    rw [Finset.biUnion_insert]
    have hdisj' : (S' : Set (Finset E)).PairwiseDisjoint id :=
      hdisj.subset (Finset.subset_insert D₀ S')
    have hih : S'.biUnion id ∈ G.coset ∅ :=
      ih hdisj' (fun D hD => heven D (Finset.mem_insert_of_mem hD))
    have hD₀ev : D₀ ∈ G.coset ∅ := heven D₀ (Finset.mem_insert_self D₀ S')
    have hdisj_un : Disjoint D₀ (S'.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro D hD
      exact hdisj (Finset.mem_insert_self D₀ S') (Finset.mem_insert_of_mem hD)
        (fun h => hD₀ (h ▸ hD))
    change D₀ ∪ S'.biUnion id ∈ G.coset ∅
    rw [Coset.Multigraph.union_eq_symmDiff_of_disjoint hdisj_un]
    simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hD₀ev hih ⊢
    rw [Coset.Multigraph.boundary_symmDiff, hD₀ev, hih, symmDiff_self, Finset.bot_eq_empty]

/-- Toggling `U ∈ G.coset ∅` by a pairwise-disjoint family `S` of even circuits stays in `G.coset ∅`. -/
lemma symmDiff_biUnion_mem_coset_empty (G : Coset.Multigraph V E)
    {U : Finset E} (hU : U ∈ G.coset ∅)
    (S : Finset (Finset E))
    (hdisj : (S : Set (Finset E)).PairwiseDisjoint id)
    (heven : ∀ D ∈ S, D ∈ G.coset ∅) :
    symmDiff U (S.biUnion id) ∈ G.coset ∅ := by
  have hS := biUnion_id_mem_coset_empty G S hdisj heven
  simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hU hS ⊢
  rw [Coset.Multigraph.boundary_symmDiff, hU, hS, symmDiff_self, Finset.bot_eq_empty]

/-- The switched even-subgraph distribution `U'` induced by toggling circuits in `Cs`
with independent per-circuit trigger probabilities `p D U`. -/
noncomputable def switchedLaw (G : Coset.Multigraph V E)
    (Cs : Finset (Finset E)) (p : Finset E → Finset E → ℚ) (A : Finset E) : ℚ :=
  (∑ U ∈ G.coset ∅, ∑ S ∈ Cs.powerset,
    if symmDiff U (S.biUnion id) = A then switchKernel Cs p U S else 0) /
  ((G.coset ∅).card : ℚ)

/-- The `25/32` switched + `7/32` fixed-factor mixture law `A = (25/32) U' + (7/32) δ_F` (§7.3). -/
noncomputable def mixtureLaw (G : Coset.Multigraph V E)
    (Cs : Finset (Finset E)) (p : Finset E → Finset E → ℚ) (F : Finset E) (A : Finset E) : ℚ :=
  (25 / 32 : ℚ) * switchedLaw G Cs p A + (7 / 32 : ℚ) * (if A = F then 1 else 0)

omit [DecidableEq E] in
lemma coset_empty_card_pos (G : Coset.Multigraph V E) : 0 < (G.coset ∅).card :=
  Finset.card_pos.mpr ⟨∅, by simp [Coset.Multigraph.coset, Coset.Multigraph.boundary_empty]⟩

/-- Expectation formula for `switchedLaw`: pushforward through the product transition kernel. -/
theorem switchedLaw_expectation (G : Coset.Multigraph V E)
    (Cs : Finset (Finset E)) (p : Finset E → Finset E → ℚ)
    (hdisj : (Cs : Set (Finset E)).PairwiseDisjoint id)
    (heven : ∀ D ∈ Cs, D ∈ G.coset ∅)
    (f : Finset E → ℚ) :
    ∑ A ∈ G.coset ∅, switchedLaw G Cs p A * f A =
      (∑ U ∈ G.coset ∅, ∑ S ∈ Cs.powerset,
        switchKernel Cs p U S * f (symmDiff U (S.biUnion id))) /
      ((G.coset ∅).card : ℚ) := by
  unfold switchedLaw
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  have hmem : symmDiff U (S.biUnion id) ∈ G.coset ∅ :=
    symmDiff_biUnion_mem_coset_empty G hU S
      (hdisj.subset (Finset.mem_powerset.mp hS))
      (fun D hD => heven D (Finset.mem_powerset.mp hS hD))
  simp [hmem]

/-- `switchedLaw` is a valid rational probability distribution on `G.coset ∅`. -/
theorem switchedLaw_isEvenProbDist (G : Coset.Multigraph V E)
    (Cs : Finset (Finset E)) (p : Finset E → Finset E → ℚ)
    (hdisj : (Cs : Set (Finset E)).PairwiseDisjoint id)
    (heven : ∀ D ∈ Cs, D ∈ G.coset ∅)
    (hp : ∀ U ∈ G.coset ∅, ∀ D ∈ Cs, 0 ≤ p D U ∧ p D U ≤ 1) :
    IsEvenProbDist G (switchedLaw G Cs p) := by
  constructor
  · intro A _
    unfold switchedLaw
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro U hU
      apply Finset.sum_nonneg
      intro S _
      split_ifs
      · exact switchKernel_nonneg Cs p U S (hp U hU)
      · exact le_rfl
    · exact Nat.cast_nonneg _
  · have h := switchedLaw_expectation G Cs p hdisj heven (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    have hsum : ∑ U ∈ G.coset ∅, ∑ S ∈ Cs.powerset, switchKernel Cs p U S =
        ((G.coset ∅).card : ℚ) := by
      calc ∑ U ∈ G.coset ∅, ∑ S ∈ Cs.powerset, switchKernel Cs p U S
          = ∑ _U ∈ G.coset ∅, (1 : ℚ) :=
            Finset.sum_congr rfl fun U _ => sum_powerset_switchKernel Cs p U
        _ = ((G.coset ∅).card : ℚ) := by simp
    rw [hsum]
    have hpos : ((G.coset ∅).card : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (coset_empty_card_pos G))
    exact div_self hpos

/-- `mixtureLaw` is a valid rational probability distribution on `G.coset ∅`. -/
theorem mixtureLaw_isEvenProbDist (G : Coset.Multigraph V E)
    (Cs : Finset (Finset E)) (p : Finset E → Finset E → ℚ)
    {F : Finset E} (hF : F ∈ G.coset ∅)
    (hdisj : (Cs : Set (Finset E)).PairwiseDisjoint id)
    (heven : ∀ D ∈ Cs, D ∈ G.coset ∅)
    (hp : ∀ U ∈ G.coset ∅, ∀ D ∈ Cs, 0 ≤ p D U ∧ p D U ≤ 1) :
    IsEvenProbDist G (mixtureLaw G Cs p F) := by
  have hsw := switchedLaw_isEvenProbDist G Cs p hdisj heven hp
  constructor
  · intro A hA
    unfold mixtureLaw
    have h1 := hsw.1 A hA
    split_ifs <;> linarith
  · unfold mixtureLaw
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsw.2]
    have hdelta : ∑ A ∈ G.coset ∅, (if A = F then (1 : ℚ) else 0) = 1 := by
      simp [hF]
    rw [hdelta]
    norm_num

/-- In a 2-edge-connected multigraph, every edge `e` belongs to some even subgraph `C ∈ G.coset ∅`. -/
lemma exists_even_mem_of_isKEdgeConnected_two (G : Coset.Multigraph V E)
    (h2 : IsKEdgeConnected G 2) (e : E) :
    ∃ C ∈ G.coset ∅, e ∈ C := by
  -- `G` minus `e` is connected, so `G.u e` and `G.v e` are reachable in `univ.erase e`.
  have hreach : (G.toSimpleGraph (Finset.univ.erase e)).Reachable (G.u e) (G.v e) := by
    let K : Finset V :=
      Finset.univ.filter fun z => (G.toSimpleGraph (Finset.univ.erase e)).Reachable (G.u e) z
    have huK : G.u e ∈ K := by
      simp [K]
    by_contra hnot
    have hvnotK : G.v e ∉ K := by
      simp [K, hnot]
    have hKne : K ≠ Finset.univ := fun h => hvnotK (h ▸ Finset.mem_univ _)
    have hcut2 := h2 K ⟨G.u e, huK⟩ hKne
    have hsub : G.edgesCut K ⊆ {e} := by
      intro e' he'
      by_contra hne
      have hne' : e' ≠ e := by simpa using hne
      have he'er : e' ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩
      have hadj : (G.toSimpleGraph (Finset.univ.erase e)).Adj (G.u e') (G.v e') :=
        ⟨e', he'er, Or.inl ⟨rfl, rfl⟩⟩
      simp only [Coset.Multigraph.edgesCut, Finset.mem_filter, Finset.mem_univ, true_and] at he'
      rcases he' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hu' hv'
        exact hv' (hu'.trans hadj.reachable)
      · simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hu' hv'
        exact hu' (hv'.trans hadj.symm.reachable)
    have hle1 : (G.edgesCut K).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨P, hPsub, hPbd⟩ := G.exists_boundary_symmDiff_pair hreach
  have henotP : e ∉ P := fun h => (Finset.mem_erase.mp (hPsub h)).1 rfl
  refine ⟨symmDiff P {e}, ?_, ?_⟩
  · simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Coset.Multigraph.boundary_symmDiff, hPbd, Coset.Multigraph.boundary_singleton]
    have hne : G.u e ≠ G.v e := G.loopless e
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert,
      Finset.notMem_empty, iff_false]
    by_cases h1 : x = G.u e <;> by_cases h2 : x = G.v e <;> simp_all
  · exact Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_singleton_self e, henotP⟩)

/-- Uniform edge marginal in any 2-edge-connected multigraph is exactly `1/2`:
`2 * |{U ∈ G.coset ∅ : e ∈ U}| = |G.coset ∅|`. -/
theorem two_mul_card_coset_mem_eq (G : Coset.Multigraph V E)
    (h2 : IsKEdgeConnected G 2) (e : E) :
    2 * ((G.coset ∅).filter fun U => e ∈ U).card = (G.coset ∅).card := by
  obtain ⟨C, hC, heC⟩ := exists_even_mem_of_isKEdgeConnected_two G h2 e
  have hbij : ((G.coset ∅).filter fun U => e ∈ U).card =
      ((G.coset ∅).filter fun U => e ∉ U).card := by
    apply Finset.card_bij (fun U _ => symmDiff U C)
    · intro U hU
      obtain ⟨hUev, heU⟩ := Finset.mem_filter.mp hU
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hUev hC ⊢
        rw [Coset.Multigraph.boundary_symmDiff, hUev, hC, symmDiff_self, Finset.bot_eq_empty]
      · simp [Finset.mem_symmDiff, heU, heC]
    · intro U₁ _ U₂ _ h
      have := congrArg (fun X => symmDiff X C) h
      simpa [symmDiff_symmDiff_cancel_right] using this
    · intro U hU
      obtain ⟨hUev, hnotU⟩ := Finset.mem_filter.mp hU
      refine ⟨symmDiff U C, Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp [symmDiff_symmDiff_cancel_right]⟩
      · simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hUev hC ⊢
        rw [Coset.Multigraph.boundary_symmDiff, hUev, hC, symmDiff_self, Finset.bot_eq_empty]
      · simp [Finset.mem_symmDiff, hnotU, heC]
  have hsum := Finset.card_filter_add_card_filter_not (s := G.coset ∅) (p := fun U => e ∈ U)
  omega

/-- Edge marginal bound for `switchedLaw`: if every circuit in `Cs` triggers with
expected probability at most `3/50`, then every edge has marginal at most `1/2 + 3/50`. -/
theorem switchedLaw_edgeMarginal_le (G : Coset.Multigraph V E)
    (h2 : IsKEdgeConnected G 2)
    (Cs : Finset (Finset E)) (p : Finset E → Finset E → ℚ)
    (hdisj : (Cs : Set (Finset E)).PairwiseDisjoint id)
    (heven : ∀ D ∈ Cs, D ∈ G.coset ∅)
    (hp : ∀ U ∈ G.coset ∅, ∀ D ∈ Cs, 0 ≤ p D U ∧ p D U ≤ 1)
    (hprob : ∀ D ∈ Cs, (∑ U ∈ G.coset ∅, p D U) / ((G.coset ∅).card : ℚ) ≤ 3 / 50)
    (e : E) :
    edgeMarginal G (switchedLaw G Cs p) e ≤ 1 / 2 + 3 / 50 := by
  have hexp := switchedLaw_expectation G Cs p hdisj heven (fun A => if e ∈ A then 1 else 0)
  have hmarg_eq : edgeMarginal G (switchedLaw G Cs p) e =
      ∑ A ∈ G.coset ∅, switchedLaw G Cs p A * (if e ∈ A then 1 else 0) := by
    unfold edgeMarginal
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro A _; split_ifs <;> ring
  rw [hmarg_eq, hexp]
  have hcard_pos : (0 : ℚ) < ((G.coset ∅).card : ℚ) :=
    Nat.cast_pos.mpr (coset_empty_card_pos G)
  -- Case split on whether `e` belongs to some circuit `D₀ ∈ Cs` (unique by disjointness).
  by_cases hex : ∃ D₀ ∈ Cs, e ∈ D₀
  · obtain ⟨D₀, hD₀Cs, heD₀⟩ := hex
    have hpt : ∀ U ∈ G.coset ∅,
        ∑ S ∈ Cs.powerset,
          switchKernel Cs p U S * (if e ∈ symmDiff U (S.biUnion id) then (1 : ℚ) else 0) ≤
        (if e ∈ U then 1 else 0) + p D₀ U := by
      intro U hU
      have hterm : ∀ S ∈ Cs.powerset,
          switchKernel Cs p U S * (if e ∈ symmDiff U (S.biUnion id) then (1 : ℚ) else 0) ≤
          switchKernel Cs p U S * (if e ∈ U then 1 else 0) +
          switchKernel Cs p U S * (if D₀ ∈ S then 1 else 0) := by
        intro S hS
        have hKnn : 0 ≤ switchKernel Cs p U S := switchKernel_nonneg Cs p U S (hp U hU)
        have hSsub : S ⊆ Cs := Finset.mem_powerset.mp hS
        have himp : e ∈ symmDiff U (S.biUnion id) → e ∈ U ∨ D₀ ∈ S := by
          intro hmem
          rcases Finset.mem_symmDiff.mp hmem with ⟨heU, _⟩ | ⟨heBi, _⟩
          · exact Or.inl heU
          · right
            rcases Finset.mem_biUnion.mp heBi with ⟨D, hDS, heD⟩
            have hDeq : D = D₀ := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj (hSsub hDS) hD₀Cs hne) heD heD₀
            exact hDeq ▸ hDS
        by_cases h1 : e ∈ symmDiff U (S.biUnion id)
        · rcases himp h1 with h2 | h2
          · simp only [h1, h2, ↓reduceIte, mul_one]
            split_ifs <;> linarith
          · simp only [h1, h2, ↓reduceIte, mul_one]
            split_ifs <;> linarith
        · simp only [h1, ↓reduceIte, mul_zero]
          split_ifs <;> linarith
      calc ∑ S ∈ Cs.powerset,
            switchKernel Cs p U S * (if e ∈ symmDiff U (S.biUnion id) then (1 : ℚ) else 0)
          ≤ ∑ S ∈ Cs.powerset,
            (switchKernel Cs p U S * (if e ∈ U then 1 else 0) +
             switchKernel Cs p U S * (if D₀ ∈ S then 1 else 0)) :=
            Finset.sum_le_sum hterm
        _ = (∑ S ∈ Cs.powerset, switchKernel Cs p U S) * (if e ∈ U then 1 else 0) +
            ∑ S ∈ Cs.powerset.filter (fun S => D₀ ∈ S), switchKernel Cs p U S := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_filter]
            congr 1
            apply Finset.sum_congr rfl
            intro S _; split_ifs <;> ring
        _ = (if e ∈ U then 1 else 0) + p D₀ U := by
            rw [sum_powerset_switchKernel, one_mul, sum_powerset_switchKernel_mem Cs p U hD₀Cs]
    have hsum_le : ∑ U ∈ G.coset ∅, ∑ S ∈ Cs.powerset,
          switchKernel Cs p U S * (if e ∈ symmDiff U (S.biUnion id) then (1 : ℚ) else 0) ≤
        (∑ U ∈ G.coset ∅, if e ∈ U then (1 : ℚ) else 0) + ∑ U ∈ G.coset ∅, p D₀ U := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hpt
    have hhalf : (∑ U ∈ G.coset ∅, if e ∈ U then (1 : ℚ) else 0) / ((G.coset ∅).card : ℚ) = 1 / 2 := by
      have hcard : (∑ U ∈ G.coset ∅, if e ∈ U then (1 : ℚ) else 0) =
          (((G.coset ∅).filter fun U => e ∈ U).card : ℚ) := by
        rw [Finset.sum_boole]
      rw [hcard]
      have h2m : (2 : ℚ) * (((G.coset ∅).filter fun U => e ∈ U).card : ℚ) =
          ((G.coset ∅).card : ℚ) := by
        exact_mod_cast two_mul_card_coset_mem_eq G h2 e
      field_simp [hcard_pos.ne']
      linarith
    have hdiv : (∑ U ∈ G.coset ∅, ∑ S ∈ Cs.powerset,
          switchKernel Cs p U S * (if e ∈ symmDiff U (S.biUnion id) then (1 : ℚ) else 0)) /
        ((G.coset ∅).card : ℚ) ≤
        (∑ U ∈ G.coset ∅, if e ∈ U then (1 : ℚ) else 0) / ((G.coset ∅).card : ℚ) +
        (∑ U ∈ G.coset ∅, p D₀ U) / ((G.coset ∅).card : ℚ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hsum_le hcard_pos.le
    linarith [hprob D₀ hD₀Cs]
  · -- `e` belongs to NO circuit in `Cs`, so `e ∈ symmDiff U (S.biUnion id) ↔ e ∈ U`!
    push Not at hex
    have hpt : ∀ U ∈ G.coset ∅,
        ∑ S ∈ Cs.powerset,
          switchKernel Cs p U S * (if e ∈ symmDiff U (S.biUnion id) then (1 : ℚ) else 0) =
        if e ∈ U then 1 else 0 := by
      intro U _
      have hiff : ∀ S ∈ Cs.powerset, (e ∈ symmDiff U (S.biUnion id) ↔ e ∈ U) := by
        intro S hS
        have henot : e ∉ S.biUnion id := by
          intro h
          rcases Finset.mem_biUnion.mp h with ⟨D, hDS, heD⟩
          exact hex D (Finset.mem_powerset.mp hS hDS) heD
        simp [Finset.mem_symmDiff, henot]
      calc ∑ S ∈ Cs.powerset,
            switchKernel Cs p U S * (if e ∈ symmDiff U (S.biUnion id) then (1 : ℚ) else 0)
          = ∑ S ∈ Cs.powerset, switchKernel Cs p U S * (if e ∈ U then 1 else 0) :=
            Finset.sum_congr rfl fun S hS => by simp only [hiff S hS]
        _ = (∑ S ∈ Cs.powerset, switchKernel Cs p U S) * (if e ∈ U then 1 else 0) := by
            rw [Finset.sum_mul]
        _ = if e ∈ U then 1 else 0 := by rw [sum_powerset_switchKernel, one_mul]
    have hsum_eq : ∑ U ∈ G.coset ∅, ∑ S ∈ Cs.powerset,
          switchKernel Cs p U S * (if e ∈ symmDiff U (S.biUnion id) then (1 : ℚ) else 0) =
        ∑ U ∈ G.coset ∅, if e ∈ U then (1 : ℚ) else 0 :=
      Finset.sum_congr rfl hpt
    rw [hsum_eq]
    have hcard : (∑ U ∈ G.coset ∅, if e ∈ U then (1 : ℚ) else 0) =
        (((G.coset ∅).filter fun U => e ∈ U).card : ℚ) := by
      rw [Finset.sum_boole]
    rw [hcard]
    have h2m : (2 : ℚ) * (((G.coset ∅).filter fun U => e ∈ U).card : ℚ) =
        ((G.coset ∅).card : ℚ) := by
      exact_mod_cast two_mul_card_coset_mem_eq G h2 e
    have hhalf : (((G.coset ∅).filter fun U => e ∈ U).card : ℚ) / ((G.coset ∅).card : ℚ) = 1 / 2 := by
      field_simp [hcard_pos.ne']
      linarith
    linarith

/-- **Mixture Edge Marginal Bound (`eq:base-marginal`):**
Every edge has marginal at most `21 / 32` (`< w_* < 8/9`) under `mixtureLaw`. -/
theorem mixtureLaw_edgeMarginal_le (G : Coset.Multigraph V E)
    (h2 : IsKEdgeConnected G 2)
    (Cs : Finset (Finset E)) (p : Finset E → Finset E → ℚ)
    (F : Finset E)
    (hdisj : (Cs : Set (Finset E)).PairwiseDisjoint id)
    (heven : ∀ D ∈ Cs, D ∈ G.coset ∅)
    (hp : ∀ U ∈ G.coset ∅, ∀ D ∈ Cs, 0 ≤ p D U ∧ p D U ≤ 1)
    (hprob : ∀ D ∈ Cs, (∑ U ∈ G.coset ∅, p D U) / ((G.coset ∅).card : ℚ) ≤ 3 / 50)
    (e : E) :
    edgeMarginal G (mixtureLaw G Cs p F) e ≤ 21 / 32 := by
  unfold edgeMarginal mixtureLaw
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsw : edgeMarginal G (switchedLaw G Cs p) e ≤ 1 / 2 + 3 / 50 :=
    switchedLaw_edgeMarginal_le G h2 Cs p hdisj heven hp hprob e
  have hdelta : ∑ A ∈ (G.coset ∅).filter (fun A => e ∈ A), (if A = F then (1 : ℚ) else 0) ≤ 1 := by
    by_cases hmem : F ∈ (G.coset ∅).filter (fun A => e ∈ A)
    · simp [hmem]
    · simp [hmem]
  have hsw' : ∑ A ∈ (G.coset ∅).filter (fun A => e ∈ A), switchedLaw G Cs p A ≤ 1 / 2 + 3 / 50 := hsw
  linarith

end SwitchedAndMixtureLaw

/-! ### All 14 Rows of Table 2 (`tab:triggers`) & Exact Cycle-Space Pattern Masses (§7.4) -/

section TriggerTable

/-- The 14 active rows of Table 2 (`tab:triggers`) for a non-Hamiltonian top circuit `D^0`. -/
inductive TriggerRow
  | r5_0        -- k = 5,  j = 0, Δ = 5
  | r6_0        -- k = 6,  j = 0, Δ = 6
  | r7_0        -- k = 7,  j = 0, Δ = 7
  | r7_1        -- k = 7,  j = 1, Δ = 3
  | r8_0        -- k = 8,  j = 0, Δ = 8
  | r8_1        -- k = 8,  j = 1, Δ = 4
  | r9_0        -- k = 9,  j = 0, Δ = 9
  | r9_1        -- k = 9,  j = 1, Δ = 5
  | r9_2        -- k = 9,  j = 2, Δ = 1
  | r10_0_conn  -- k = 10, j = 0, connected exterior, Δ = 10
  | r10_1       -- k = 10, j = 1, Δ = 6
  | r10_2       -- k = 10, j = 2, Δ = 2
  | r10_0_eqNbr -- k = 10, j = 0, disconnected exterior (equal neighbors), Δ = 2
  | r10_0_alt   -- k = 10, j = 0, disconnected exterior (alternating), Δ = 0
  deriving DecidableEq, Repr

/-- Circuit length `k = |D^0|`. -/
def TriggerRow.k : TriggerRow → ℕ
  | .r5_0 => 5
  | .r6_0 => 6
  | .r7_0 => 7
  | .r7_1 => 7
  | .r8_0 => 8
  | .r8_1 => 8
  | .r9_0 => 9
  | .r9_1 => 9
  | .r9_2 => 9
  | .r10_0_conn => 10
  | .r10_1 => 10
  | .r10_2 => 10
  | .r10_0_eqNbr => 10
  | .r10_0_alt => 10

/-- Number of chords `j` of `D^0` in its top block. -/
def TriggerRow.j : TriggerRow → ℕ
  | .r5_0 => 0
  | .r6_0 => 0
  | .r7_0 => 0
  | .r7_1 => 1
  | .r8_0 => 0
  | .r8_1 => 1
  | .r9_0 => 0
  | .r9_1 => 1
  | .r9_2 => 2
  | .r10_0_conn => 0
  | .r10_1 => 1
  | .r10_2 => 2
  | .r10_0_eqNbr => 0
  | .r10_0_alt => 0

/-- Number of active singleton positions `Δ`. -/
def TriggerRow.delta : TriggerRow → ℕ
  | .r5_0 => 5
  | .r6_0 => 6
  | .r7_0 => 7
  | .r7_1 => 3
  | .r8_0 => 8
  | .r8_1 => 4
  | .r9_0 => 9
  | .r9_1 => 5
  | .r9_2 => 1
  | .r10_0_conn => 10
  | .r10_1 => 6
  | .r10_2 => 2
  | .r10_0_eqNbr => 2
  | .r10_0_alt => 0

/-- Total unconditional trigger mass `P_1` on singletons. -/
def TriggerRow.P1 : TriggerRow → ℚ
  | .r5_0 => 3 / 50
  | .r6_0 => 47 / 1000
  | .r7_0 => 1 / 25
  | .r7_1 => 1 / 40
  | .r8_0 => 1 / 40
  | .r8_1 => 1 / 40
  | .r9_0 => 7 / 500
  | .r9_1 => 7 / 500
  | .r9_2 => 7 / 1000
  | .r10_0_conn => 3 / 500
  | .r10_1 => 3 / 500
  | .r10_2 => 3 / 500
  | .r10_0_eqNbr => 2 / 512
  | .r10_0_alt => 0

/-- Total unconditional trigger mass `P_0` on the empty pattern. -/
def TriggerRow.P0 : TriggerRow → ℚ
  | .r7_1 => 1 / 64
  | .r9_2 => 7 / 1000
  | .r10_0_eqNbr => 1 / 512
  | _ => 0

/-- Total unconditional trigger mass `P_2` on consecutive-edge pairs. -/
def TriggerRow.P2 : TriggerRow → ℚ
  | .r10_0_alt => 4 / 512
  | _ => 0

/-- Available cycle-space probability mass of each feasible pattern (`2^(j-k)` connected, `1/512` disconnected). -/
def TriggerRow.availMass : TriggerRow → ℚ
  | .r5_0 => 1 / 32
  | .r6_0 => 1 / 64
  | .r7_0 => 1 / 128
  | .r7_1 => 1 / 64
  | .r8_0 => 1 / 256
  | .r8_1 => 1 / 128
  | .r9_0 => 1 / 512
  | .r9_1 => 1 / 256
  | .r9_2 => 1 / 128
  | .r10_0_conn => 1 / 1024
  | .r10_1 => 1 / 512
  | .r10_2 => 1 / 256
  | .r10_0_eqNbr => 1 / 512
  | .r10_0_alt => 1 / 512

/-- Conditional thinning acceptance probability on a permitted singleton pattern. -/
def TriggerRow.accept1 (r : TriggerRow) : ℚ :=
  if r.delta = 0 then 0 else (r.P1 / (r.delta : ℚ)) / r.availMass

/-- Conditional thinning acceptance probability on the empty pattern. -/
def TriggerRow.accept0 (r : TriggerRow) : ℚ :=
  r.P0 / r.availMass

/-- Conditional thinning acceptance probability on each of the 4 permitted consecutive-pair patterns. -/
def TriggerRow.accept2 (r : TriggerRow) : ℚ :=
  (r.P2 / 4) / r.availMass

/-- Every row of Table 2 has thinning acceptance probabilities in `[0, 1]` and total trigger
probability `P_1 + P_0 + P_2 ≤ 3/50`. -/
theorem triggerRow_feasible (r : TriggerRow) :
    0 ≤ r.accept1 ∧ r.accept1 ≤ 1 ∧
    0 ≤ r.accept0 ∧ r.accept0 ≤ 1 ∧
    0 ≤ r.accept2 ∧ r.accept2 ≤ 1 ∧
    r.P1 + r.P0 + r.P2 ≤ 3 / 50 := by
  cases r <;>
    simp only [TriggerRow.accept1, TriggerRow.accept0, TriggerRow.accept2,
      TriggerRow.delta, TriggerRow.P1, TriggerRow.P0, TriggerRow.P2, TriggerRow.availMass] <;>
    norm_num

/-- **Exact Cycle-Space Pattern Mass on a Circuit `D` in a Connected Cubic Multigraph (§7.4):**
Let `D` be a `k`-edge simple circuit with vertex set `V_D` (`|V_D| = k`) in a connected cubic
multigraph `B`, with `j` chords inside `V_D` (`|B.edgesIn V_D| = k + j`), and exterior edges
`E_ext = B.edgesOut V_D` leaving `c_ext` connected components in `B - V_D`
(so `B.kappa E_ext = k + c_ext`). Then for ANY pattern `P ⊆ D` that admits at least one
even-subgraph completion `U₀ ∈ B.coset ∅` with `U₀ ∩ D = P`:
`((B.coset ∅).filter (fun U => U ∩ D = P)).card * 2 ^ (k - j + 1 - c_ext) = (B.coset ∅).card`.
- When `c_ext = 1` (connected exterior): pattern mass is `2^(j - k)`.
- When `k = 10, j = 0, c_ext = 2` (disconnected exterior): pattern mass is `2^(-9) = 1/512`. -/
theorem circuit_pattern_mass_exact
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty V]
    (B : Coset.Multigraph V E) (hreg : IsRegular B 3) (hconn : B.Connected)
    (V_D : Finset V) (D : Finset E) (k j c_ext : ℕ)
    (hk : V_D.card = k) (hDcard : D.card = k)
    (hDsub : D ⊆ B.edgesIn V_D)
    (hDdeg : ∀ v ∈ V_D, B.deg D v = 2)
    (hchords : (B.edgesIn V_D \ D).card = j)
    (hkappa_ext : B.kappa (B.edgesOut V_D) = k + c_ext)
    (hc_le : c_ext ≤ k - j + 1) (hj_le : 2 * j ≤ k)
    (P : Finset E) (hPsub : P ⊆ D)
    (hfeas : ∃ U₀ ∈ B.coset ∅, U₀ ∩ D = P) :
    ((B.coset ∅).filter fun U => U ∩ D = P).card * 2 ^ (k - j + 1 - c_ext) =
      (B.coset ∅).card := by
  obtain ⟨U₀, hU₀ev, hU₀P⟩ := hfeas
  -- Step 1: Any `U ∈ B.coset ∅` with `U ∩ D = P` satisfies `symmDiff U₀ U ⊆ B.edgesOut V_D`,
  -- because at every `v ∈ V_D`, `B.deg D v = 2` and `B.deg univ v = 3`, so the unique edge
  -- incident to `v` outside `D` has its bit uniquely forced by `P`!
  have huniq_out : ∀ v ∈ V_D,
      ((Finset.univ.filter fun e : E => (B.u e = v ∨ B.v e = v)) \ D).card = 1 := by
    intro v hv
    have hDinc : D.filter (fun e => B.u e = v ∨ B.v e = v) ⊆
        Finset.univ.filter (fun e => B.u e = v ∨ B.v e = v) := by
      intro e he; simp [(Finset.mem_filter.mp he).2]
    have hdiff_eq : (Finset.univ.filter fun e : E => B.u e = v ∨ B.v e = v) \ D =
        (Finset.univ.filter fun e : E => B.u e = v ∨ B.v e = v) \
          (D.filter fun e => B.u e = v ∨ B.v e = v) := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hdiff_eq, Finset.card_sdiff_of_subset hDinc]
    have h3 : (Finset.univ.filter fun e : E => B.u e = v ∨ B.v e = v).card = 3 := hreg v
    have h2 : (D.filter fun e => B.u e = v ∨ B.v e = v).card = 2 := hDdeg v hv
    omega
  have hsd_sub : ∀ U ∈ B.coset ∅, U ∩ D = P → symmDiff U₀ U ⊆ B.edgesOut V_D := by
    intro U hUev hUP e he
    have hΔev : symmDiff U₀ U ∈ B.coset ∅ := by
      simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hU₀ev hUev ⊢
      rw [Coset.Multigraph.boundary_symmDiff, hU₀ev, hUev, symmDiff_self, Finset.bot_eq_empty]
    have henotD : e ∉ D := by
      intro heD
      have h1 : e ∈ U₀ ↔ e ∈ P := by rw [← hU₀P]; simp [heD]
      have h2 : e ∈ U ↔ e ∈ P := by rw [← hUP]; simp [heD]
      rcases Finset.mem_symmDiff.mp he with ⟨h, hn⟩ | ⟨h, hn⟩
      · exact hn (h2.mpr (h1.mp h))
      · exact hn (h1.mpr (h2.mp h))
    simp only [Coset.Multigraph.edgesOut, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro hv
    · -- `B.u e ∈ V_D` gives odd degree `1` in `symmDiff U₀ U`, contradiction!
      have hdeg1 : B.deg (symmDiff U₀ U) (B.u e) = 1 := by
        have hsub1 : (symmDiff U₀ U).filter (fun e' => B.u e' = B.u e ∨ B.v e' = B.u e) ⊆
            (Finset.univ.filter fun e' => B.u e' = B.u e ∨ B.v e' = B.u e) \ D := by
          intro e' he'
          obtain ⟨he'Δ, hinc⟩ := Finset.mem_filter.mp he'
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, fun he'D => ?_⟩
          have h1 : e' ∈ U₀ ↔ e' ∈ P := by rw [← hU₀P]; simp [he'D]
          have h2 : e' ∈ U ↔ e' ∈ P := by rw [← hUP]; simp [he'D]
          rcases Finset.mem_symmDiff.mp he'Δ with ⟨h, hn⟩ | ⟨h, hn⟩
          · exact hn (h2.mpr (h1.mp h))
          · exact hn (h1.mpr (h2.mp h))
        have hmem_e : e ∈ (symmDiff U₀ U).filter (fun e' => B.u e' = B.u e ∨ B.v e' = B.u e) :=
          Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩
        have hle := (Finset.card_le_card hsub1).trans (le_of_eq (huniq_out (B.u e) hv))
        have hpos : 1 ≤ B.deg (symmDiff U₀ U) (B.u e) := Finset.card_pos.mpr ⟨e, hmem_e⟩
        unfold Coset.Multigraph.deg at hpos ⊢
        omega
      have hbd := (Finset.mem_filter.mp hΔev).2
      have hnotodd : ¬ Odd (B.deg (symmDiff U₀ U) (B.u e)) := by
        intro hodd
        have : B.u e ∈ B.boundary (symmDiff U₀ U) :=
          (B.mem_boundary (symmDiff U₀ U) (B.u e)).mpr hodd
        rw [hbd] at this
        exact Finset.notMem_empty _ this
      rw [hdeg1] at hnotodd
      exact hnotodd ⟨0, by norm_num⟩
    · have hdeg1 : B.deg (symmDiff U₀ U) (B.v e) = 1 := by
        have hsub1 : (symmDiff U₀ U).filter (fun e' => B.u e' = B.v e ∨ B.v e' = B.v e) ⊆
            (Finset.univ.filter fun e' => B.u e' = B.v e ∨ B.v e' = B.v e) \ D := by
          intro e' he'
          obtain ⟨he'Δ, hinc⟩ := Finset.mem_filter.mp he'
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, fun he'D => ?_⟩
          have h1 : e' ∈ U₀ ↔ e' ∈ P := by rw [← hU₀P]; simp [he'D]
          have h2 : e' ∈ U ↔ e' ∈ P := by rw [← hUP]; simp [he'D]
          rcases Finset.mem_symmDiff.mp he'Δ with ⟨h, hn⟩ | ⟨h, hn⟩
          · exact hn (h2.mpr (h1.mp h))
          · exact hn (h1.mpr (h2.mp h))
        have hmem_e : e ∈ (symmDiff U₀ U).filter (fun e' => B.u e' = B.v e ∨ B.v e' = B.v e) :=
          Finset.mem_filter.mpr ⟨he, Or.inr rfl⟩
        have hle := (Finset.card_le_card hsub1).trans (le_of_eq (huniq_out (B.v e) hv))
        have hpos : 1 ≤ B.deg (symmDiff U₀ U) (B.v e) := Finset.card_pos.mpr ⟨e, hmem_e⟩
        unfold Coset.Multigraph.deg at hpos ⊢
        omega
      have hbd := (Finset.mem_filter.mp hΔev).2
      have hnotodd : ¬ Odd (B.deg (symmDiff U₀ U) (B.v e)) := by
        intro hodd
        have : B.v e ∈ B.boundary (symmDiff U₀ U) :=
          (B.mem_boundary (symmDiff U₀ U) (B.v e)).mpr hodd
        rw [hbd] at this
        exact Finset.notMem_empty _ this
      rw [hdeg1] at hnotodd
      exact hnotodd ⟨0, by norm_num⟩
  -- Step 2: Bijection between `{U ∈ B.coset ∅ : U ∩ D = P}` and `B.cosetIn (B.edgesOut V_D) ∅`!
  have hbij : ((B.coset ∅).filter fun U => U ∩ D = P).card =
      (B.cosetIn (B.edgesOut V_D) ∅).card := by
    apply Finset.card_bij (fun U _ => symmDiff U₀ U)
    · intro U hU
      obtain ⟨hUev, hUP⟩ := Finset.mem_filter.mp hU
      refine Finset.mem_filter.mpr ⟨?_, hsd_sub U hUev hUP⟩
      simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hU₀ev hUev ⊢
      rw [Coset.Multigraph.boundary_symmDiff, hU₀ev, hUev, symmDiff_self, Finset.bot_eq_empty]
    · intro U₁ _ U₂ _ h
      have := congrArg (symmDiff U₀) h
      simpa [symmDiff_symmDiff_cancel_left] using this
    · intro Δ hΔ
      obtain ⟨hΔev, hΔout⟩ := Finset.mem_filter.mp hΔ
      refine ⟨symmDiff U₀ Δ, Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp [symmDiff_symmDiff_cancel_left]⟩
      · simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hU₀ev hΔev ⊢
        rw [Coset.Multigraph.boundary_symmDiff, hU₀ev, hΔev, symmDiff_self, Finset.bot_eq_empty]
      · ext e
        simp only [Finset.mem_inter, Finset.mem_symmDiff]
        constructor
        · rintro ⟨⟨heU₀, _⟩ | ⟨heΔ, _⟩, heD⟩
          · rw [← hU₀P]; exact Finset.mem_inter.mpr ⟨heU₀, heD⟩
          · have h1 := hDsub heD
            have h2 := hΔout heΔ
            exact absurd h2 (Finset.disjoint_left.mp (B.disjoint_edgesIn_edgesOut V_D) h1)
        · intro heP
          have heD : e ∈ D := hPsub heP
          have heU₀ : e ∈ U₀ := (Finset.mem_inter.mp (hU₀P.symm ▸ heP)).1
          have henotΔ : e ∉ Δ := fun h =>
            Finset.disjoint_left.mp (B.disjoint_edgesIn_edgesOut V_D) (hDsub heD) (hΔout h)
          exact ⟨Or.inl ⟨heU₀, henotΔ⟩, heD⟩
  rw [hbij]
  -- Step 3: Count edges: `|E| = |edgesOut V_D| + |edgesIn V_D| + |edgesCut V_D|`.
  have hpart_card : Fintype.card E =
      (B.edgesIn V_D).card + (B.edgesCut V_D).card + (B.edgesOut V_D).card := by
    have hun : (Finset.univ : Finset E) = B.edgesIn V_D ∪ B.edgesCut V_D ∪ B.edgesOut V_D := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_union, true_iff]
      rcases B.edges_partition V_D e with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← Finset.card_univ, hun, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact B.disjoint_edgesIn_edgesCut V_D
    · exact Finset.disjoint_union_left.mpr ⟨B.disjoint_edgesIn_edgesOut V_D,
        (B.disjoint_edgesOut_edgesCut V_D).symm⟩
  -- Handshaking on `V_D`: `3k = 2 |edgesIn V_D| + |edgesCut V_D|`.
  have hhs := B.sum_deg_eq_two_mul_in_add_cut Finset.univ V_D
  have hsum3 : ∑ v ∈ V_D, B.deg Finset.univ v = 3 * k := by
    calc ∑ v ∈ V_D, B.deg Finset.univ v
        = ∑ _v ∈ V_D, 3 := Finset.sum_congr rfl fun v _ => hreg v
      _ = 3 * k := by rw [Finset.sum_const, smul_eq_mul, hk, mul_comm]
  have hin_eq : (B.edgesIn V_D).card = k + j := by
    have h1 := Finset.card_sdiff_of_subset hDsub
    have h2 := Finset.card_le_card hDsub
    omega
  have hcut_eq : (B.edgesCut V_D).card = k - 2 * j := by
    have heqIn : (Finset.univ.filter fun e : E => B.u e ∈ V_D ∧ B.v e ∈ V_D).card =
        (B.edgesIn V_D).card := by congr 1
    have heqCut : (Finset.univ.filter fun e : E =>
        (B.u e ∈ V_D ∧ B.v e ∉ V_D) ∨ (B.u e ∉ V_D ∧ B.v e ∈ V_D)).card =
        (B.edgesCut V_D).card := by congr 1
    rw [hsum3, heqIn, heqCut, hin_eq] at hhs
    omega
  have hE_eq : Fintype.card E = (B.edgesOut V_D).card + (2 * k - j) := by
    omega
  -- Step 4: Combine `card_cosetIn_mul_pow` and `card_coset_mul_pow`!
  have h1 := B.card_cosetIn_mul_pow (B.edgesOut V_D)
  have h2 := B.card_coset_mul_pow hconn
  rw [hkappa_ext] at h1
  have hV_ge : k + c_ext ≤ Fintype.card V := by
    rw [← hkappa_ext]
    unfold Coset.Multigraph.kappa
    exact Fintype.card_le_of_surjective _ fun c => c.exists_rep
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hexp : (Fintype.card V - (k + c_ext)) + (2 * k - j) =
      (k - j + 1 - c_ext) + (Fintype.card V - 1) := by
    omega
  have hmul : (B.cosetIn (B.edgesOut V_D) ∅).card * 2 ^ (k - j + 1 - c_ext) *
      2 ^ (Fintype.card V - 1) = (B.coset ∅).card * 2 ^ (Fintype.card V - 1) := by
    calc (B.cosetIn (B.edgesOut V_D) ∅).card * 2 ^ (k - j + 1 - c_ext) * 2 ^ (Fintype.card V - 1)
        = (B.cosetIn (B.edgesOut V_D) ∅).card *
          2 ^ ((k - j + 1 - c_ext) + (Fintype.card V - 1)) := by rw [mul_assoc, pow_add]
      _ = (B.cosetIn (B.edgesOut V_D) ∅).card *
          2 ^ ((Fintype.card V - (k + c_ext)) + (2 * k - j)) := by rw [hexp]
      _ = ((B.cosetIn (B.edgesOut V_D) ∅).card * 2 ^ (Fintype.card V - (k + c_ext))) *
          2 ^ (2 * k - j) := by rw [pow_add, mul_assoc]
      _ = 2 ^ (B.edgesOut V_D).card * 2 ^ (2 * k - j) := by rw [h1]
      _ = 2 ^ ((B.edgesOut V_D).card + (2 * k - j)) := by rw [← pow_add]
      _ = 2 ^ Fintype.card E := by rw [hE_eq]
      _ = (B.coset ∅).card * 2 ^ (Fintype.card V - 1) := h2.symm
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (Fintype.card V - 1)) hmul

/-- Connected-exterior corollary of `circuit_pattern_mass_exact`:
pattern mass is exact `2^(j - k)`. -/
theorem circuit_pattern_mass_connected
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty V]
    (B : Coset.Multigraph V E) (hreg : IsRegular B 3) (hconn : B.Connected)
    (V_D : Finset V) (D : Finset E) (k j : ℕ)
    (hk : V_D.card = k) (hDcard : D.card = k)
    (hDsub : D ⊆ B.edgesIn V_D)
    (hDdeg : ∀ v ∈ V_D, B.deg D v = 2)
    (hchords : (B.edgesIn V_D \ D).card = j)
    (hkappa_ext : B.kappa (B.edgesOut V_D) = k + 1)
    (hj_le : 2 * j ≤ k)
    (P : Finset E) (hPsub : P ⊆ D)
    (hfeas : ∃ U₀ ∈ B.coset ∅, U₀ ∩ D = P) :
    ((B.coset ∅).filter fun U => U ∩ D = P).card * 2 ^ (k - j) =
      (B.coset ∅).card := by
  have h := circuit_pattern_mass_exact B hreg hconn V_D D k j 1 hk hDcard hDsub hDdeg
    hchords hkappa_ext (by omega) hj_le P hPsub hfeas
  simpa using h

/-- Disconnected `k = 10, j = 0` corollary of `circuit_pattern_mass_exact`:
pattern mass is exact `1/512`. -/
theorem circuit_pattern_mass_disconnected10
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty V]
    (B : Coset.Multigraph V E) (hreg : IsRegular B 3) (hconn : B.Connected)
    (V_D : Finset V) (D : Finset E)
    (hk : V_D.card = 10) (hDcard : D.card = 10)
    (hDsub : D ⊆ B.edgesIn V_D)
    (hDdeg : ∀ v ∈ V_D, B.deg D v = 2)
    (hchords : (B.edgesIn V_D \ D).card = 0)
    (hkappa_ext : B.kappa (B.edgesOut V_D) = 12)
    (P : Finset E) (hPsub : P ⊆ D)
    (hfeas : ∃ U₀ ∈ B.coset ∅, U₀ ∩ D = P) :
    ((B.coset ∅).filter fun U => U ∩ D = P).card * 512 =
      (B.coset ∅).card := by
  have h := circuit_pattern_mass_exact B hreg hconn V_D D 10 0 2 hk hDcard hDsub hDdeg
    hchords hkappa_ext (by omega) (by omega) P hPsub hfeas
  norm_num at h
  exact h

end TriggerTable

/-! ### Lemma 7.3 (`lem:trace`): Incoming Trace Uniformity -/

section IncomingTrace

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
  [DecidableEq V] [DecidableEq E] [DecidableEq I]

/-- **Lemma 7.3 (Incoming Trace Uniformity, `lem:trace`):**
Let `G` be a multigraph, `S ⊆ V` be the full shore of a child block `B = G / π`
where `π : V → I` has connected parts (`G.ConnectedParts π`) and maps the entire complement
`V \ S` to the cap vertex `u : I` (`∀ v, π v = u ↔ v ∉ S`).
Suppose an ancestor trigger probability `p_trig : Finset E → ℚ` reads NO edge strictly inside `S`
(i.e. `U₁ \ G.edgesIn S = U₂ \ G.edgesIn S → p_trig U₁ = p_trig U₂`).
Then for ANY two even sets `A₁, A₂ ∈ (G.quotientGraph π).coset ∅` having the SAME trace at the
cap `u` (meaning `A₁ ∩ incidentEdges (G.quotientGraph π) u = A₂ ∩ incidentEdges (G.quotientGraph π) u`),
the total conditional weights of `A₁` and `A₂` are EQUAL:
`∑_{U ∈ G.coset ∅, projEdges π U = A₁} p_trig U = ∑_{U ∈ G.coset ∅, projEdges π U = A₂} p_trig U`.
In particular, conditioned on `D` triggering and the 3 original bits at `u`, the projection `U_B`
is exact uniform over all even sets of `B` with that trace at `u`! -/
theorem incoming_trace_uniform (G : Coset.Multigraph V E)
    (S : Finset V) (π : V → I) (u : I)
    (hparts : G.ConnectedParts π)
    (hcap : ∀ v : V, π v = u ↔ v ∉ S)
    (p_trig : Finset E → ℚ)
    (hp_ext : ∀ U₁ U₂ : Finset E, U₁ \ G.edgesIn S = U₂ \ G.edgesIn S → p_trig U₁ = p_trig U₂)
    {A₁ A₂ : Finset (G.crossEdge π)}
    (hA₁ : A₁ ∈ (G.quotientGraph π).coset ∅)
    (hA₂ : A₂ ∈ (G.quotientGraph π).coset ∅)
    (htrace : A₁ ∩ incidentEdges (G.quotientGraph π) u =
              A₂ ∩ incidentEdges (G.quotientGraph π) u) :
    ∑ U ∈ (G.coset ∅).filter (fun U => G.projEdges π U = A₁), p_trig U =
      ∑ U ∈ (G.coset ∅).filter (fun U => G.projEdges π U = A₂), p_trig U := by
  -- Step 1: Let `ΔB = symmDiff A₁ A₂ ∈ (G.quotientGraph π).coset ∅`.
  -- Since `A₁` and `A₂` agree on `incidentEdges B u`, `ΔB` avoids `u`, hence every edge of `ΔB`
  -- has both endpoints inside `S` (i.e. lies in `G.edgesIn S`)!
  let ΔB : Finset (G.crossEdge π) := symmDiff A₁ A₂
  have hΔB_ev : ΔB ∈ (G.quotientGraph π).coset ∅ := by
    simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂ ⊢
    rw [Coset.Multigraph.boundary_symmDiff, hA₁, hA₂, symmDiff_self, Finset.bot_eq_empty]
  have hΔB_inS : ∀ e ∈ ΔB, e.1 ∈ G.edgesIn S := by
    intro e he
    have hnotu : e ∉ incidentEdges (G.quotientGraph π) u := by
      intro hinc
      have h1 : e ∈ A₁ ↔ e ∈ A₂ := by
        have hmem := Finset.ext_iff.mp htrace e
        simp only [Finset.mem_inter, hinc, and_true] at hmem
        exact hmem
      rcases Finset.mem_symmDiff.mp he with ⟨h, hn⟩ | ⟨h, hn⟩
      · exact hn (h1.mp h)
      · exact hn (h1.mpr h)
    have hu_ne : π (G.u e.1) ≠ u := fun hu =>
      hnotu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hu⟩)
    have hv_ne : π (G.v e.1) ≠ u := fun hv =>
      hnotu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hv⟩)
    simp only [Coset.Multigraph.edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by by_contra hu; exact hu_ne ((hcap _).mpr hu),
           by by_contra hv; exact hv_ne ((hcap _).mpr hv)⟩
  -- Step 2: Construct a lift `Δ ∈ G.coset ∅` with `G.projEdges π Δ = ΔB` AND `Δ ⊆ G.edgesIn S`!
  -- Take `ΔB_E = ΔB.image Subtype.val ⊆ G.edgesIn S`. Its boundary `T = G.boundary ΔB_E` is
  -- supported inside `S`, and has even intersection with every fiber `π⁻¹(i)` (`i ≠ u`, and empty at `u`).
  -- By `exists_mem_cosetIn_iff` on `G.internalEdges π ∩ G.edgesIn S`, complete `ΔB_E` inside `S`!
  let ΔB_E : Finset E := ΔB.image Subtype.val
  have hΔBE_sub : ΔB_E ⊆ G.edgesIn S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    exact hΔB_inS e' he'
  let E_intS : Finset E := G.internalEdges π ∩ G.edgesIn S
  have hΔ_exists : (G.cosetIn E_intS (G.boundary ΔB_E)).Nonempty := by
    rw [G.exists_mem_cosetIn_iff]
    intro c
    by_cases hmeet : ∃ v ∈ G.boundary ΔB_E,
        (G.toSimpleGraph E_intS).connectedComponentMk v = c
    · obtain ⟨v₀, hv₀bd, rfl⟩ := hmeet
      have hv₀S : v₀ ∈ S := G.boundary_subset_of_subset_edgesIn hΔBE_sub hv₀bd
      have hπu_ne : π v₀ ≠ u := fun h => ((hcap v₀).mp h) hv₀S
      have hwalk_in : ∀ (a b : V) (p : (G.toSimpleGraph (G.internalEdges π)).Walk a b),
          π a = π v₀ → (G.toSimpleGraph E_intS).Reachable a b := by
        intro a b p
        induction p with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons x y z hadj q ih =>
          intro hπx
          rcases hadj with ⟨e, heint, hab⟩
          have hπe : π (G.u e) = π (G.v e) := by
            simp only [Coset.Multigraph.internalEdges, Finset.mem_filter, Finset.mem_univ,
              true_and] at heint
            exact heint
          have hπy : π y = π v₀ := by
            rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← h2, ← hπe, h1, hπx]
            · rw [← h1, hπe, h2, hπx]
          have heS : e ∈ G.edgesIn S := by
            simp only [Coset.Multigraph.edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
            have hu_eq : π (G.u e) = π v₀ := by
              rcases hab with ⟨h1, _⟩ | ⟨_, h2⟩
              · rw [h1, hπx]
              · rw [hπe, h2, hπx]
            have hv_eq : π (G.v e) = π v₀ := hπe.symm.trans hu_eq
            exact ⟨by by_contra h; exact hπu_ne (hu_eq.symm.trans ((hcap _).mpr h)),
                   by by_contra h; exact hπu_ne (hv_eq.symm.trans ((hcap _).mpr h))⟩
          have hadjS : (G.toSimpleGraph E_intS).Adj x y :=
            ⟨e, Finset.mem_inter.mpr ⟨heint, heS⟩, hab⟩
          exact hadjS.reachable.trans (ih hπy)
      have hwalk_pi : ∀ {a b : V}, (G.toSimpleGraph E_intS).Reachable a b → π a = π b := by
        intro a b ⟨w⟩
        induction w with
        | nil => rfl
        | @cons x y z hadj _ ih =>
          rcases hadj with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have heint := (Finset.mem_inter.mp he).1
            simp only [Coset.Multigraph.internalEdges, Finset.mem_filter, Finset.mem_univ,
              true_and] at heint
            rw [← h1, heint, h2, ih]
          · have heint := (Finset.mem_inter.mp he).1
            simp only [Coset.Multigraph.internalEdges, Finset.mem_filter, Finset.mem_univ,
              true_and] at heint
            rw [← h2, ← heint, h1, ih]
      have hcomp_eq : (G.boundary ΔB_E).filter (fun v =>
          (G.toSimpleGraph E_intS).connectedComponentMk v =
          (G.toSimpleGraph E_intS).connectedComponentMk v₀) =
          (G.boundary ΔB_E).filter (fun v => π v = π v₀) := by
        ext v
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        rw [SimpleGraph.ConnectedComponent.eq]
        exact ⟨hwalk_pi, fun hπeq => by
          obtain ⟨w⟩ := hparts v v₀ hπeq
          exact hwalk_in v v₀ w hπeq⟩
      rw [hcomp_eq]
      -- Show `((G.boundary ΔB_E).filter (fun v => π v = π v₀)).card` is even using handshaking on the fiber `K`!
      let K : Finset V := Finset.univ.filter fun v => π v = π v₀
      have hhs := G.sum_deg_eq_two_mul_in_add_cut ΔB_E K
      have hcut_card : (ΔB_E.filter fun e =>
          (G.u e ∈ K ∧ G.v e ∉ K) ∨ (G.u e ∉ K ∧ G.v e ∈ K)).card =
          (G.quotientGraph π).deg ΔB (π v₀) := by
        unfold Coset.Multigraph.deg
        apply Finset.card_bij (fun e _ => ⟨e, by
          have he := (Finset.mem_filter.mp ‹_›).1
          rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
          exact e'.2⟩)
        · intro e he
          obtain ⟨heIm, hcross⟩ := Finset.mem_filter.mp he
          rcases Finset.mem_image.mp heIm with ⟨e', he'Δ, rfl⟩
          refine Finset.mem_filter.mpr ⟨he'Δ, ?_⟩
          simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hcross
          rcases hcross with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact Or.inl hu
          · exact Or.inr hv
        · intro e₁ _ e₂ _ h
          exact congrArg Subtype.val h
        · intro e' he'
          obtain ⟨he'Δ, hinc⟩ := Finset.mem_filter.mp he'
          refine ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e', he'Δ, rfl⟩, ?_⟩, rfl⟩
          simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hinc with hu | hv
          · exact Or.inl ⟨hu, fun hv => e'.2 (hu.trans hv.symm)⟩
          · exact Or.inr ⟨fun hu => e'.2 (hu.trans hv.symm), hv⟩
      have hdeg_even : Even ((G.quotientGraph π).deg ΔB (π v₀)) := by
        by_contra hnot
        have hodd : Odd ((G.quotientGraph π).deg ΔB (π v₀)) := Nat.not_even_iff_odd.mp hnot
        have hmem : π v₀ ∈ (G.quotientGraph π).boundary ΔB :=
          ((G.quotientGraph π).mem_boundary ΔB (π v₀)).mpr hodd
        have hbd0 := (Finset.mem_filter.mp hΔB_ev).2
        rw [hbd0] at hmem
        exact Finset.notMem_empty _ hmem
      have hsum_even : Even (∑ v ∈ K, G.deg ΔB_E v) := by
        rw [hhs, hcut_card]
        exact (even_two_mul _).add hdeg_even
      have hfilt_eq : (G.boundary ΔB_E).filter (fun v => π v = π v₀) =
          K.filter (fun v => Odd (G.deg ΔB_E v)) := by
        ext v
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, G.mem_boundary]
        tauto
      rw [hfilt_eq]
      -- Sum of `deg` mod 2 equals count of odd-degree vertices mod 2
      have hpar : ∀ (s : Finset V) (f : V → ℕ),
          Even (∑ v ∈ s, f v) ↔ Even (s.filter fun v => Odd (f v)).card := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.filter_insert]
          by_cases hodd : Odd (f a)
          · simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem
              (fun h => ha (Finset.mem_filter.mp h).1)]
            rw [Nat.even_add, Nat.even_add_one, ← ih]
            have hne : ¬ Even (f a) := Nat.not_even_iff_odd.mpr hodd
            tauto
          · simp only [hodd, ↓reduceIte]
            rw [Nat.even_add, ← ih]
            have hev : Even (f a) := Nat.not_odd_iff_even.mp hodd
            tauto
      exact (hpar K (fun v => G.deg ΔB_E v)).mp hsum_even
    · have hemp : (G.boundary ΔB_E).filter (fun v =>
          (G.toSimpleGraph E_intS).connectedComponentMk v = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hEq
        exact hmeet ⟨v, hv, hEq⟩
      rw [hemp, Finset.card_empty]
      exact ⟨0, rfl⟩
  obtain ⟨R, hR⟩ := hΔ_exists
  obtain ⟨hRev, hRsub⟩ := Finset.mem_filter.mp hR
  let Δ : Finset E := symmDiff ΔB_E R
  have hΔ_ev : Δ ∈ G.coset ∅ := by
    simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hRev ⊢
    rw [Coset.Multigraph.boundary_symmDiff, hRev, symmDiff_self, Finset.bot_eq_empty]
  have hΔ_inS : Δ ⊆ G.edgesIn S := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hΔBE_sub h1
    · exact (Finset.mem_inter.mp (hRsub h2)).2
  have hΔ_proj : G.projEdges π Δ = ΔB := by
    ext e
    simp only [Coset.Multigraph.projEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    have henotR : e.1 ∉ R := fun h => by
      have hint := (Finset.mem_inter.mp (hRsub h)).1
      simp only [Coset.Multigraph.internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hint
      exact e.2 hint
    have heΔB : e.1 ∈ ΔB_E ↔ e ∈ ΔB := by
      simp only [ΔB_E, Finset.mem_image]
      exact ⟨fun ⟨e', he', h⟩ => Subtype.ext h ▸ he', fun he => ⟨e, he, rfl⟩⟩
    simp [Δ, Finset.mem_symmDiff, henotR, heΔB]
  -- Step 3: Bijection `U ↦ symmDiff U Δ` preserving `p_trig U`!
  apply Finset.sum_bij (fun U _ => symmDiff U Δ)
  · intro U hU
    obtain ⟨hUev, hUproj⟩ := Finset.mem_filter.mp hU
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hUev hΔ_ev ⊢
      rw [Coset.Multigraph.boundary_symmDiff, hUev, hΔ_ev, symmDiff_self, Finset.bot_eq_empty]
    · ext e
      have h1 : e ∈ G.projEdges π (symmDiff U Δ) ↔
          e ∈ symmDiff (G.projEdges π U) (G.projEdges π Δ) := by
        simp [Coset.Multigraph.projEdges, Finset.mem_symmDiff]
      rw [h1, hUproj, hΔ_proj]
      simp [ΔB, symmDiff_symmDiff_cancel_left]
  · intro U₁ _ U₂ _ h
    have := congrArg (fun X => symmDiff X Δ) h
    simpa [symmDiff_symmDiff_cancel_right] using this
  · intro U hU
    obtain ⟨hUev, hUproj⟩ := Finset.mem_filter.mp hU
    refine ⟨symmDiff U Δ, Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp [symmDiff_symmDiff_cancel_right]⟩
    · simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hUev hΔ_ev ⊢
      rw [Coset.Multigraph.boundary_symmDiff, hUev, hΔ_ev, symmDiff_self, Finset.bot_eq_empty]
    · ext e
      have h1 : e ∈ G.projEdges π (symmDiff U Δ) ↔
          e ∈ symmDiff (G.projEdges π U) (G.projEdges π Δ) := by
        simp [Coset.Multigraph.projEdges, Finset.mem_symmDiff]
      rw [h1, hUproj, hΔ_proj]
      simp [ΔB, symmDiff_comm A₁ A₂, symmDiff_symmDiff_cancel_left]
  · intro U _
    apply hp_ext
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
    constructor
    · rintro ⟨heU, henotS⟩
      exact ⟨Or.inl ⟨heU, fun hΔ => henotS (hΔ_inS hΔ)⟩, henotS⟩
    · rintro ⟨⟨heU, _⟩ | ⟨heΔ, _⟩, henotS⟩
      · exact ⟨heU, henotS⟩
      · exact absurd (hΔ_inS heΔ) henotS

end IncomingTrace

/-! ## Section 2: Trail Toggles & Local Switch Bounds (§9.3) -/

section TrailToggles

variable {P E_J : Type*} [Fintype P] [Fintype E_J] [DecidableEq P] [DecidableEq E_J]

omit [Fintype E_J] [DecidableEq P] in
/-- Removing one edge from ANY edge set increases `kappa` by at most `1`. -/
lemma kappa_erase_le_add_one (J : Coset.Multigraph P E_J) (A : Finset E_J) (e : E_J) :
    J.kappa (A.erase e) ≤ J.kappa A + 1 := by
  by_cases he : e ∈ A
  · have hins : insert e (A.erase e) = A := Finset.insert_erase he
    by_cases hr : (J.toSimpleGraph (A.erase e)).Reachable (J.u e) (J.v e)
    · have hreach := reachable_insert_of_reachable J (A.erase e) e hr
      have hkeq : J.kappa A = J.kappa (A.erase e) := by
        have hAeq : A = insert e (A.erase e) := hins.symm
        conv_lhs => rw [hAeq]
        unfold Coset.Multigraph.kappa
        apply Fintype.card_congr
        refine
          { toFun := Quot.lift (fun x => (J.toSimpleGraph (A.erase e)).connectedComponentMk x)
              (fun x y hxy => SimpleGraph.ConnectedComponent.eq.mpr ((hreach x y).mp hxy))
            invFun := Quot.lift (fun x => (J.toSimpleGraph (insert e (A.erase e))).connectedComponentMk x)
              (fun x y hxy => SimpleGraph.ConnectedComponent.eq.mpr ((hreach x y).mpr hxy))
            left_inv := fun c => by obtain ⟨x, rfl⟩ := c.exists_rep; rfl
            right_inv := fun c => by obtain ⟨x, rfl⟩ := c.exists_rep; rfl }
      omega
    · have h := kappa_insert_of_not_reachable J (A.erase e) e hr
      rw [hins] at h
      omega
  · rw [Finset.erase_eq_of_notMem he]
    omega

/-- In any even subgraph `A ∈ J.coset ∅`, no edge `e ∈ A` is a bridge: erasing `e`
leaves `J.u e` and `J.v e` reachable in `A.erase e`, hence `J.kappa (A.erase e) = J.kappa A`. -/
lemma kappa_erase_eq_of_mem_coset_empty (J : Coset.Multigraph P E_J)
    {A : Finset E_J} (hA : A ∈ J.coset ∅) {e : E_J} (he : e ∈ A) :
    J.kappa (A.erase e) = J.kappa A := by
  have hr : (J.toSimpleGraph (A.erase e)).Reachable (J.u e) (J.v e) := by
    by_contra hnot
    let K : Finset P :=
      Finset.univ.filter fun x => (J.toSimpleGraph (A.erase e)).Reachable (J.u e) x
    have huK : J.u e ∈ K := by simp [K]
    have hvnotK : J.v e ∉ K := by simp [K, hnot]
    -- Every edge of `A.erase e` has both endpoints in `K` or both outside `K`.
    have hnocut : Disjoint (A.erase e) (J.edgesCut K) := by
      rw [Finset.disjoint_left]
      intro e' he' hcut
      have hadj : (J.toSimpleGraph (A.erase e)).Adj (J.u e') (J.v e') :=
        ⟨e', he', Or.inl ⟨rfl, rfl⟩⟩
      simp only [Coset.Multigraph.edgesCut, Finset.mem_filter, Finset.mem_univ, true_and] at hcut
      rcases hcut with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hu' hv'
        exact hv' (hu'.trans hadj.reachable)
      · simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hu' hv'
        exact hu' (hv'.trans hadj.symm.reachable)
    have hev := J.even_card_boundary_inter_of_no_cut (A.erase e) K hnocut
    -- Compute `J.boundary (A.erase e) = {J.u e, J.v e}` since `A ∈ J.coset ∅`!
    have hbd : J.boundary (A.erase e) = {J.u e, J.v e} := by
      have hsd : A.erase e = symmDiff A {e} := by
        ext e'
        simp only [Finset.mem_erase, Finset.mem_symmDiff, Finset.mem_singleton]
        by_cases h : e' = e
        · subst h; simp [he]
        · simp [h]
      have hA0 : J.boundary A = ∅ := (Finset.mem_filter.mp hA).2
      rw [hsd, Coset.Multigraph.boundary_symmDiff, hA0, Coset.Multigraph.boundary_singleton,
        ← Finset.bot_eq_empty, bot_symmDiff]
    have hinter : J.boundary (A.erase e) ∩ K = {J.u e} := by
      rw [hbd]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hxK⟩
        · rfl
        · exact absurd hxK hvnotK
      · rintro rfl
        exact ⟨Or.inl rfl, huK⟩
    rw [hinter, Finset.card_singleton] at hev
    exact Nat.not_even_one hev
  have hreach := reachable_insert_of_reachable J (A.erase e) e hr
  have hAeq : A = insert e (A.erase e) := (Finset.insert_erase he).symm
  conv_rhs => rw [hAeq]
  unfold Coset.Multigraph.kappa
  apply Fintype.card_congr
  refine
    { toFun := Quot.lift (fun x => (J.toSimpleGraph (insert e (A.erase e))).connectedComponentMk x)
        (fun x y hxy => SimpleGraph.ConnectedComponent.eq.mpr ((hreach x y).mpr hxy))
      invFun := Quot.lift (fun x => (J.toSimpleGraph (A.erase e)).connectedComponentMk x)
        (fun x y hxy => SimpleGraph.ConnectedComponent.eq.mpr ((hreach x y).mp hxy))
      left_inv := fun c => by obtain ⟨x, rfl⟩ := c.exists_rep; rfl
      right_inv := fun c => by obtain ⟨x, rfl⟩ := c.exists_rep; rfl }

/-- Deleting any subset `R ⊆ A` from an even subgraph `A ∈ J.coset ∅` increases `kappa` by
at most `R.card - 1` when `R.Nonempty` (and `0` when `R = ∅`). -/
lemma kappa_sdiff_le_of_mem_coset_empty (J : Coset.Multigraph P E_J)
    {A R : Finset E_J} (hA : A ∈ J.coset ∅) (hRA : R ⊆ A) :
    J.kappa (A \ R) ≤ J.kappa A + (if R.Nonempty then R.card - 1 else 0) := by
  by_cases hR : R.Nonempty
  · obtain ⟨e₁, he₁R⟩ := hR
    have hfirst : J.kappa (A.erase e₁) = J.kappa A :=
      kappa_erase_eq_of_mem_coset_empty J hA (hRA he₁R)
    -- Remove the remaining `R.erase e₁` one by one.
    have hstep : ∀ (B S : Finset E_J), J.kappa (B \ S) ≤ J.kappa B + S.card := by
      intro B S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert e S' heS' ih =>
        have hsd : B \ insert e S' = (B \ S').erase e := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hsd, Finset.card_insert_of_notMem heS']
        have h1 := kappa_erase_le_add_one J (B \ S') e
        omega
    have hsd_eq : A \ R = (A.erase e₁) \ (R.erase e₁) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      by_cases h : x = e₁
      · subst h; simp [he₁R]
      · simp [h]
    rw [hsd_eq, ite_eq_left ⟨e₁, he₁R⟩]
    have h1 := hstep (A.erase e₁) (R.erase e₁)
    rw [hfirst, Finset.card_erase_of_mem he₁R] at h1
    exact h1
  · have hRemp : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    subst hRemp
    simp

/-- A nonempty closed trail `T` in `J`: nonempty even subgraph whose active vertices form
one connected component in `(P, T)`. -/
def IsClosedTrail (J : Coset.Multigraph P E_J) (T : Finset E_J) : Prop :=
  T.Nonempty ∧ T ∈ J.coset ∅ ∧
  ∀ x y : P, 0 < J.deg T x → 0 < J.deg T y → (J.toSimpleGraph T).Reachable x y

/-- **Lemma 9.2 (Single-Trail Toggle Gain, `lem:trail`):**
Given `A₀ ∈ J.coset ∅`, a nonempty closed trail `T` of length `ℓ = T.card > 0`,
and a finset `L_T` of once-visited light vertices on `T` isolated in `A₀`
(`∀ v ∈ L_T, J.deg T v = 2 ∧ J.deg A₀ v = 0`), with `Z = L_T.card` and `i = (A₀ ∩ T).card`:
`(J.ell A₀ : ℤ) - (J.ell (symmDiff A₀ T) : ℤ) ≥ 2 * Z - ℓ + 2 * 1_{i > 0} - 2 * 1_{Z = ℓ}`. -/
theorem trail_toggle_gain (J : Coset.Multigraph P E_J)
    {A₀ T : Finset E_J} (hA₀ : A₀ ∈ J.coset ∅) (hT : IsClosedTrail J T)
    (L_T : Finset P) (hL : ∀ v ∈ L_T, J.deg T v = 2 ∧ J.deg A₀ v = 0) :
    (J.ell A₀ : ℤ) - (J.ell (symmDiff A₀ T) : ℤ) ≥
      2 * (L_T.card : ℤ) - (T.card : ℤ) +
      (if (A₀ ∩ T).Nonempty then 2 else 0) -
      (if L_T.card = T.card then 2 else 0) := by
  obtain ⟨⟨e₀, he₀T⟩, hTev, hTconn⟩ := hT
  have hPne : Nonempty P := ⟨J.u e₀⟩
  -- Step 1: Handshaking gives `∑ v, J.deg T v = 2 * T.card`, hence `L_T.card ≤ T.card`.
  have hhs_T : ∑ v : P, J.deg T v = 2 * T.card := by
    have h := J.sum_deg_eq_two_mul_in_add_cut T Finset.univ
    have h1 : (T.filter fun e => J.u e ∈ (Finset.univ : Finset P) ∧
        J.v e ∈ (Finset.univ : Finset P)) = T := by
      ext e; simp
    have h2 : (T.filter fun e =>
        (J.u e ∈ (Finset.univ : Finset P) ∧ J.v e ∉ (Finset.univ : Finset P)) ∨
        (J.u e ∉ (Finset.univ : Finset P) ∧ J.v e ∈ (Finset.univ : Finset P))) = ∅ := by
      ext e; simp
    rw [h1, h2, Finset.card_empty, add_zero] at h
    exact h
  have hsum_L : ∑ v ∈ L_T, J.deg T v = 2 * L_T.card := by
    calc ∑ v ∈ L_T, J.deg T v = ∑ _v ∈ L_T, 2 := Finset.sum_congr rfl fun v hv => (hL v hv).1
      _ = 2 * L_T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsplit_sum : ∑ v : P, J.deg T v = (∑ v ∈ L_T, J.deg T v) + ∑ v ∈ Finset.univ \ L_T, J.deg T v := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1; ext v; simp
  have hZ_le_l : L_T.card ≤ T.card := by omega
  -- Step 2: Remove `R = A₀ ∩ T` from `A₀` to get `A₁ = A₀ \ T`.
  let A₁ : Finset E_J := A₀ \ T
  let A₂ : Finset E_J := symmDiff A₀ T
  have hA₁_eq : A₁ = A₀ \ (A₀ ∩ T) := by
    ext e; simp only [A₁, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hkappa_del : J.kappa A₁ ≤ J.kappa A₀ +
      (if (A₀ ∩ T).Nonempty then (A₀ ∩ T).card - 1 else 0) := by
    rw [hA₁_eq]
    exact kappa_sdiff_le_of_mem_coset_empty J hA₀ Finset.inter_subset_left
  -- Step 3: Insert `T \ A₀` into `A₁` to get `A₂ = A₁ ∪ (T \ A₀)`.
  have hA₁_sub_A₂ : A₁ ⊆ A₂ := by
    intro e he
    exact Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp he))
  have hTA_sub_A₂ : T \ A₀ ⊆ A₂ := by
    intro e he
    exact Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp he))
  -- Every `v ∈ L_T` is isolated in `A₁`, so its `A₁`-component is `{v}`!
  have hiso_A₁ : ∀ v ∈ L_T, ∀ x : P, (J.toSimpleGraph A₁).Reachable v x → x = v := by
    intro v hv x ⟨w⟩
    cases w with
    | nil => rfl
    | @cons _ b _ hadj _ =>
      rcases hadj with ⟨e, heA₁, hinc⟩
      have heA₀ : e ∈ A₀ := (Finset.mem_sdiff.mp heA₁).1
      have hincv : J.u e = v ∨ J.v e = v := by
        rcases hinc with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      have hpos : 0 < J.deg A₀ v :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heA₀, hincv⟩⟩
      have h0 := (hL v hv).2
      omega
  -- Map `φ : Comp(A₁) → Comp(A₂)` induced by `A₁ ⊆ A₂`.
  let φ : (J.toSimpleGraph A₁).ConnectedComponent → (J.toSimpleGraph A₂).ConnectedComponent :=
    Quot.lift (fun x => (J.toSimpleGraph A₂).connectedComponentMk x)
      (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr (J.reachable_mono hA₁_sub_A₂ hr))
  have hφ_mk : ∀ x : P, φ ((J.toSimpleGraph A₁).connectedComponentMk x) =
      (J.toSimpleGraph A₂).connectedComponentMk x := fun _ => rfl
  have hφ_surj : Function.Surjective φ := by
    intro c
    obtain ⟨x, rfl⟩ := c.exists_rep
    exact ⟨(J.toSimpleGraph A₁).connectedComponentMk x, rfl⟩
  -- Fiber decomposition: `κ(A₁) = ∑ c : Comp(A₂), (fiber c).card`.
  have hfib_sum : J.kappa A₁ =
      ∑ c : (J.toSimpleGraph A₂).ConnectedComponent,
        (Finset.univ.filter fun c₁ => φ c₁ = c).card := by
    unfold Coset.Multigraph.kappa
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  -- Every `T`-edge incident to `v ∈ L_T` belongs to `T \ A₀ ⊆ A₂`!
  have hT_edge_in_A₂ : ∀ v ∈ L_T, ∀ e ∈ T, J.u e = v ∨ J.v e = v → e ∈ A₂ := by
    intro v hv e heT hinc
    apply hTA_sub_A₂
    refine Finset.mem_sdiff.mpr ⟨heT, fun heA₀ => ?_⟩
    have hpos : 0 < J.deg A₀ v :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heA₀, hinc⟩⟩
    have h0 := (hL v hv).2
    omega
  -- Prove `J.kappa A₂ + L_T.card ≤ J.kappa A₁ + (if L_T.card = T.card then 1 else 0)`!
  have hkappa_ins : J.kappa A₂ + L_T.card ≤
      J.kappa A₁ + (if L_T.card = T.card then 1 else 0) := by
    by_cases hZeq : L_T.card = T.card
    · -- Case B: `L_T.card = T.card`. Every active vertex of `T` lies in `L_T`, so `T ⊆ A₂`,
      -- and ALL vertices of `L_T` lie in ONE component `c₀` of `A₂`!
      rw [ite_eq_left hZeq]
      have hrest0 : ∑ v ∈ Finset.univ \ L_T, J.deg T v = 0 := by omega
      have hT_sub_A₂ : T ⊆ A₂ := by
        intro e heT
        have hu_pos : 0 < J.deg T (J.u e) :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heT, Or.inl rfl⟩⟩
        have huL : J.u e ∈ L_T := by
          by_contra hnot
          have hmem : J.u e ∈ Finset.univ \ L_T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          have h0 : J.deg T (J.u e) = 0 :=
            (Finset.sum_eq_zero_iff.mp hrest0) (J.u e) hmem
          omega
        exact hT_edge_in_A₂ (J.u e) huL e heT (Or.inl rfl)
      have hL_ne : L_T.Nonempty := Finset.card_pos.mp (by
        have : 0 < T.card := Finset.card_pos.mpr ⟨e₀, he₀T⟩
        omega)
      obtain ⟨v₀, hv₀L⟩ := hL_ne
      let c₀ : (J.toSimpleGraph A₂).ConnectedComponent :=
        (J.toSimpleGraph A₂).connectedComponentMk v₀
      have hL_in_c₀ : ∀ v ∈ L_T, (J.toSimpleGraph A₂).connectedComponentMk v = c₀ := by
        intro v hv
        apply SimpleGraph.ConnectedComponent.eq.mpr
        have hrT := hTconn v v₀ (by have := (hL v hv).1; omega) (by have := (hL v₀ hv₀L).1; omega)
        exact J.reachable_mono hT_sub_A₂ hrT
      have hc₀_ge : L_T.card ≤ (Finset.univ.filter fun c₁ => φ c₁ = c₀).card := by
        have hinj : (L_T.image fun v => (J.toSimpleGraph A₁).connectedComponentMk v).card =
            L_T.card := by
          rw [Finset.card_image_of_injOn]
          intro x hx y hy heq
          have hr := SimpleGraph.ConnectedComponent.exact heq
          exact (hiso_A₁ x hx y hr).symm
        rw [← hinj]
        apply Finset.card_le_card
        intro c₁ hc₁
        rcases Finset.mem_image.mp hc₁ with ⟨v, hvL, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_in_c₀ v hvL⟩
      have hother_ge : ∀ c : (J.toSimpleGraph A₂).ConnectedComponent,
          1 ≤ (Finset.univ.filter fun c₁ => φ c₁ = c).card := by
        intro c
        obtain ⟨c₁, hc₁⟩ := hφ_surj c
        exact Finset.card_pos.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁⟩⟩
      rw [hfib_sum]
      have hsplit_c₀ := Finset.add_sum_erase (Finset.univ : Finset (J.toSimpleGraph A₂).ConnectedComponent)
        (fun c => (Finset.univ.filter fun c₁ => φ c₁ = c).card) (Finset.mem_univ c₀)
      have hsum_er : (Finset.univ.erase c₀).card ≤
          ∑ c ∈ Finset.univ.erase c₀, (Finset.univ.filter fun c₁ => φ c₁ = c).card := by
        calc (Finset.univ.erase c₀).card = ∑ _c ∈ Finset.univ.erase c₀, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun c _ => hother_ge c
      have her_card : (Finset.univ.erase c₀).card + 1 = J.kappa A₂ := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]
        unfold Coset.Multigraph.kappa
        have hpos : 1 ≤ Fintype.card (J.toSimpleGraph A₂).ConnectedComponent :=
          Fintype.card_pos_iff.mpr ⟨c₀⟩
        omega
      omega
    · -- Case A: `L_T.card < T.card`. There exists `w ∉ L_T` with `0 < J.deg T w`.
      -- Every `A₂`-component `c` meeting `L_T` MUST also contain some vertex `u_c ∉ L_T`!
      rw [ite_eq_right hZeq]
      have hrest_pos : 0 < ∑ v ∈ Finset.univ \ L_T, J.deg T v := by omega
      obtain ⟨w, hw_mem, hw_pos⟩ : ∃ w ∈ Finset.univ \ L_T, 0 < J.deg T w := by
        by_contra hall
        push Not at hall
        have h0 : ∑ v ∈ Finset.univ \ L_T, J.deg T v = 0 :=
          Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (hall v hv)
        omega
      have hwnotL : w ∉ L_T := (Finset.mem_sdiff.mp hw_mem).2
      -- For every `c`, `(fiber c).card ≥ (L_T.filter (mk_A₂ · = c)).card + 1`!
      have hper_c : ∀ c : (J.toSimpleGraph A₂).ConnectedComponent,
          (L_T.filter fun v => (J.toSimpleGraph A₂).connectedComponentMk v = c).card + 1 ≤
          (Finset.univ.filter fun c₁ => φ c₁ = c).card := by
        intro c
        let Lc := L_T.filter fun v => (J.toSimpleGraph A₂).connectedComponentMk v = c
        by_cases hLc : Lc.Nonempty
        · -- Show `∃ u_c ∉ L_T, mk_A₂ u_c = c`.
          have hex_out : ∃ u_c : P, u_c ∉ L_T ∧ (J.toSimpleGraph A₂).connectedComponentMk u_c = c := by
            by_contra hall
            push Not at hall
            obtain ⟨v₁, hv₁⟩ := hLc
            have hv₁L : v₁ ∈ L_T := (Finset.mem_filter.mp hv₁).1
            have hv₁c : (J.toSimpleGraph A₂).connectedComponentMk v₁ = c := (Finset.mem_filter.mp hv₁).2
            -- Walk along `T` from `v₁` to `w`; every step from a vertex in `c` stays in `L_T`
            -- and hence uses an edge of `T \ A₀ ⊆ A₂`, so `w` lands in `c` and thus `w ∈ L_T`, contradiction!
            obtain ⟨p⟩ := hTconn v₁ w (by have := (hL v₁ hv₁L).1; omega) hw_pos
            have hwalk_c : ∀ {a b : P} (q : (J.toSimpleGraph T).Walk a b),
                (J.toSimpleGraph A₂).connectedComponentMk a = c →
                (J.toSimpleGraph A₂).connectedComponentMk b = c := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons x y z hadj _ ih =>
                intro hxc
                have hxL : x ∈ L_T := by
                  by_contra hxnot
                  exact hall x hxnot hxc
                rcases hadj with ⟨e, heT, hab⟩
                have hincx : J.u e = x ∨ J.v e = x := by
                  rcases hab with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact Or.inl h1
                  · exact Or.inr h2
                have heA₂ : e ∈ A₂ := hT_edge_in_A₂ x hxL e heT hincx
                have hadj₂ : (J.toSimpleGraph A₂).Adj x y := ⟨e, heA₂, hab⟩
                have hyc : (J.toSimpleGraph A₂).connectedComponentMk y = c :=
                  (SimpleGraph.ConnectedComponent.eq.mpr hadj₂.symm.reachable).trans hxc
                exact ih hyc
            have hwc : (J.toSimpleGraph A₂).connectedComponentMk w = c := hwalk_c p hv₁c
            exact hall w hwnotL hwc
          obtain ⟨u_c, hu_notL, hu_c⟩ := hex_out
          let imgL := Lc.image fun v => (J.toSimpleGraph A₁).connectedComponentMk v
          have himgL_card : imgL.card = Lc.card := by
            rw [Finset.card_image_of_injOn]
            intro x hx y hy heq
            exact (hiso_A₁ x (Finset.mem_filter.mp hx).1 y (SimpleGraph.ConnectedComponent.exact heq)).symm
          let cu := (J.toSimpleGraph A₁).connectedComponentMk u_c
          have hcu_not : cu ∉ imgL := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨v, hvLc, hveq⟩
            have hvL := (Finset.mem_filter.mp hvLc).1
            have hu_eq_v : u_c = v := hiso_A₁ v hvL u_c (SimpleGraph.ConnectedComponent.exact hveq)
            exact hu_notL (hu_eq_v ▸ hvL)
          have hsub : insert cu imgL ⊆ Finset.univ.filter fun c₁ => φ c₁ = c := by
            intro c₁ hc₁
            rcases Finset.mem_insert.mp hc₁ with rfl | hmem
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_c⟩
            · rcases Finset.mem_image.mp hmem with ⟨v, hvLc, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvLc).2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hcu_not, himgL_card] at hle
          omega
        · have hLc0 : (L_T.filter fun v => (J.toSimpleGraph A₂).connectedComponentMk v = c).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hLc)
          obtain ⟨c₁, hc₁⟩ := hφ_surj c
          have hpos : 1 ≤ (Finset.univ.filter fun c₁ => φ c₁ = c).card :=
            Finset.card_pos.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁⟩⟩
          omega
      have hsum_per := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset (J.toSimpleGraph A₂).ConnectedComponent)) => hper_c c
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum_per
      have hL_fib : ∑ c : (J.toSimpleGraph A₂).ConnectedComponent,
          (L_T.filter fun v => (J.toSimpleGraph A₂).connectedComponentMk v = c).card = L_T.card :=
        (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
      rw [hL_fib, ← hfib_sum] at hsum_per
      unfold Coset.Multigraph.kappa at hsum_per ⊢
      omega
  -- Step 4: Exact edge count identity `A₂.card + 2 * (A₀ ∩ T).card = A₀.card + T.card`.
  have hedge_card : A₂.card + 2 * (A₀ ∩ T).card = A₀.card + T.card := by
    have hsd : A₂ = (A₀ \ T) ∪ (T \ A₀) := by
      ext e; simp only [A₂, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    have hdisj : Disjoint (A₀ \ T) (T \ A₀) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have h1 := Finset.card_sdiff_add_card_inter A₀ T
    have h2 := Finset.card_sdiff_add_card_inter T A₀
    rw [Finset.inter_comm] at h2
    rw [hsd, Finset.card_union_of_disjoint hdisj]
    omega
  -- Step 5: Combine edge count and `kappa` inequalities into `ell`!
  unfold Coset.Multigraph.ell
  have hk0_pos : 1 ≤ J.kappa A₀ := J.one_le_kappa_of_nonempty A₀
  have hk2_pos : 1 ≤ J.kappa A₂ := J.one_le_kappa_of_nonempty A₂
  dsimp only [A₂] at hedge_card hkappa_ins hk2_pos
  by_cases hi : (A₀ ∩ T).Nonempty <;> by_cases hZ : L_T.card = T.card
  · simp only [hi, hZ, ↓reduceIte] at hkappa_del hkappa_ins ⊢
    have hi_pos : 1 ≤ (A₀ ∩ T).card := Finset.card_pos.mpr hi
    omega
  · simp only [hi, hZ, ↓reduceIte] at hkappa_del hkappa_ins ⊢
    have hi_pos : 1 ≤ (A₀ ∩ T).card := Finset.card_pos.mpr hi
    omega
  · simp only [hi, hZ, ↓reduceIte] at hkappa_del hkappa_ins ⊢
    have hi0 : (A₀ ∩ T).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hi)
    omega
  · simp only [hi, hZ, ↓reduceIte] at hkappa_del hkappa_ins ⊢
    have hi0 : (A₀ ∩ T).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hi)
    omega

/-- **Lemma 9.2 (Multi-Trail Additivity, `lem:trail`):**
Toggling a pairwise edge-disjoint family `trails` of closed trails inside `F_J` telescopes
with every trail's `(i, Z)` evaluated in the ORIGINAL even set `A₀` (because each counted
light vertex `v ∈ L_T` has `deg_{F_J} v = 2`, so no other trail in `F_J` touches `v`!). -/
theorem multi_trail_toggle_gain (J : Coset.Multigraph P E_J)
    (F_J : Finset E_J)
    {A₀ : Finset E_J} (hA₀ : A₀ ∈ J.coset ∅)
    (trails : Finset (Finset E_J))
    (hdisj : (trails : Set (Finset E_J)).PairwiseDisjoint id)
    (hsubF : ∀ T ∈ trails, T ⊆ F_J)
    (hclosed : ∀ T ∈ trails, IsClosedTrail J T)
    (L_of : Finset E_J → Finset P)
    (hL_light : ∀ T ∈ trails, ∀ v ∈ L_of T, J.deg F_J v = 2 ∧ J.deg T v = 2 ∧ J.deg A₀ v = 0) :
    (J.ell A₀ : ℤ) - (J.ell (symmDiff A₀ (trails.biUnion id)) : ℤ) ≥
      ∑ T ∈ trails,
        (2 * ((L_of T).card : ℤ) - (T.card : ℤ) +
         (if (A₀ ∩ T).Nonempty then 2 else 0) -
         (if (L_of T).card = T.card then 2 else 0)) := by
  induction trails using Finset.induction_on generalizing A₀ with
  | empty =>
    rw [Finset.biUnion_empty, Finset.sum_empty, ← Finset.bot_eq_empty, symmDiff_bot]
    omega
  | @insert T₀ ts hT₀ ih =>
    have hdisj_ts : (ts : Set (Finset E_J)).PairwiseDisjoint id :=
      hdisj.subset (Finset.subset_insert T₀ ts)
    have hT₀_disj_ts : Disjoint T₀ (ts.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro T hT
      exact hdisj (Finset.mem_insert_self T₀ ts) (Finset.mem_insert_of_mem hT) (fun h => hT₀ (h ▸ hT))
    have hT₀_closed : IsClosedTrail J T₀ := hclosed T₀ (Finset.mem_insert_self T₀ ts)
    -- Step 1: Toggle `T₀` first to get `A₁ = symmDiff A₀ T₀`.
    let A₁ : Finset E_J := symmDiff A₀ T₀
    have hA₁_ev : A₁ ∈ J.coset ∅ := by
      have hT₀ev := hT₀_closed.2.1
      simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hA₀ hT₀ev ⊢
      rw [Coset.Multigraph.boundary_symmDiff, hA₀, hT₀ev, symmDiff_self, Finset.bot_eq_empty]
    have hgain₀ := trail_toggle_gain J hA₀ hT₀_closed (L_of T₀)
      (fun v hv => ⟨(hL_light T₀ (Finset.mem_insert_self T₀ ts) v hv).2.1,
                    (hL_light T₀ (Finset.mem_insert_self T₀ ts) v hv).2.2⟩)
    -- Step 2: For every `T ∈ ts`, `A₁ ∩ T = A₀ ∩ T` and every `v ∈ L_of T` stays isolated in `A₁`!
    have hinter_eq : ∀ T ∈ ts, A₁ ∩ T = A₀ ∩ T := by
      intro T hT
      have hdisj_T₀T : Disjoint T₀ T :=
        hdisj (Finset.mem_insert_self T₀ ts) (Finset.mem_insert_of_mem hT) (fun h => hT₀ (h ▸ hT))
      ext e
      simp only [A₁, Finset.mem_inter, Finset.mem_symmDiff]
      have hnotT₀ : e ∈ T → e ∉ T₀ := fun heT heT₀ => Finset.disjoint_left.mp hdisj_T₀T heT₀ heT
      tauto
    have hdeg_A₁ : ∀ T ∈ ts, ∀ v ∈ L_of T, J.deg A₁ v = 0 := by
      intro T hT v hv
      have hlight := hL_light T (Finset.mem_insert_of_mem hT) v hv
      have hdisj_T₀T : Disjoint T₀ T :=
        hdisj (Finset.mem_insert_self T₀ ts) (Finset.mem_insert_of_mem hT) (fun h => hT₀ (h ▸ hT))
      -- Every edge of `F_J` incident to `v` lies in `T`, so NO edge of `T₀` is incident to `v`!
      have hT_inc_eq : T.filter (fun e => J.u e = v ∨ J.v e = v) =
          F_J.filter (fun e => J.u e = v ∨ J.v e = v) := by
        apply Finset.eq_of_subset_of_card_le
        · intro e he
          exact Finset.mem_filter.mpr ⟨hsubF T (Finset.mem_insert_of_mem hT) (Finset.mem_filter.mp he).1,
            (Finset.mem_filter.mp he).2⟩
        · change J.deg F_J v ≤ J.deg T v
          omega
      have hT₀_deg0 : J.deg T₀ v = 0 := by
        apply Finset.card_eq_zero.mpr
        ext e
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro heT₀ hinc
        have heF : e ∈ F_J.filter (fun e => J.u e = v ∨ J.v e = v) :=
          Finset.mem_filter.mpr ⟨hsubF T₀ (Finset.mem_insert_self T₀ ts) heT₀, hinc⟩
        rw [← hT_inc_eq] at heF
        exact Finset.disjoint_left.mp hdisj_T₀T heT₀ (Finset.mem_filter.mp heF).1
      apply Finset.card_eq_zero.mpr
      ext e
      simp only [A₁, Finset.mem_filter, Finset.mem_symmDiff, Finset.notMem_empty, iff_false, not_and]
      rintro (⟨heA₀, _⟩ | ⟨heT₀, _⟩) hinc
      · have hpos : 0 < J.deg A₀ v :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heA₀, hinc⟩⟩
        omega
      · have hpos : 0 < J.deg T₀ v :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heT₀, hinc⟩⟩
        omega
    -- Step 3: Apply IH to `ts` on `A₁` and telescope!
    have hih := ih hA₁_ev hdisj_ts
      (fun T hT => hsubF T (Finset.mem_insert_of_mem hT))
      (fun T hT => hclosed T (Finset.mem_insert_of_mem hT))
      (fun T hT v hv => ⟨(hL_light T (Finset.mem_insert_of_mem hT) v hv).1,
                         (hL_light T (Finset.mem_insert_of_mem hT) v hv).2.1,
                         hdeg_A₁ T hT v hv⟩)
    have hbi_eq : symmDiff A₀ ((insert T₀ ts).biUnion id) = symmDiff A₁ (ts.biUnion id) := by
      rw [Finset.biUnion_insert]
      change symmDiff A₀ (T₀ ∪ ts.biUnion id) = symmDiff (symmDiff A₀ T₀) (ts.biUnion id)
      rw [Coset.Multigraph.union_eq_symmDiff_of_disjoint hT₀_disj_ts, symmDiff_assoc]
    have hsum_congr : ∑ T ∈ ts,
        (2 * ((L_of T).card : ℤ) - (T.card : ℤ) +
         (if (A₁ ∩ T).Nonempty then 2 else 0) -
         (if (L_of T).card = T.card then 2 else 0)) =
      ∑ T ∈ ts,
        (2 * ((L_of T).card : ℤ) - (T.card : ℤ) +
         (if (A₀ ∩ T).Nonempty then 2 else 0) -
         (if (L_of T).card = T.card then 2 else 0)) :=
      Finset.sum_congr rfl fun T hT => by rw [hinter_eq T hT]
    rw [hbi_eq, Finset.sum_insert hT₀]
    rw [hsum_congr] at hih
    linarith

end TrailToggles

/-! ### Pure-Group Expected Gains & Lemmas 9.3–9.4 (`lem:local-loss`, `lem:returns`) -/

section LocalSwitchBounds

/-- Pure-group lower bound on expected switch gain (`§9.3`, preceding Lemma 9.3):
on a visible pure `k`-circuit (`Z = k, i = 0` for empty; `Z = k-2, i = 1` for singleton;
`Z = k-3, i = 2` for consecutive pair), gains are `k - 2`, `k - 2`, `k - 4` respectively. -/
def pureGroupExpectedGain (r : TriggerRow) : ℚ :=
  ((r.k : ℚ) - 2) * (r.P0 + r.P1) + ((r.k : ℚ) - 4) * r.P2

/-- Exact values of `pureGroupExpectedGain` matching Table `eq:pure-table` of Section 10. -/
theorem pure_group_expected_gain_table :
    pureGroupExpectedGain .r5_0 = 3 * (3 / 50) ∧
    pureGroupExpectedGain .r6_0 = 4 * (47 / 1000) ∧
    pureGroupExpectedGain .r7_0 = 5 * (1 / 25) ∧
    pureGroupExpectedGain .r7_1 = 5 * (1 / 40 + 1 / 64) ∧
    pureGroupExpectedGain .r8_0 = 6 * (1 / 40) ∧
    pureGroupExpectedGain .r8_1 = 6 * (1 / 40) ∧
    pureGroupExpectedGain .r9_0 = 7 * (7 / 500) ∧
    pureGroupExpectedGain .r9_1 = 7 * (7 / 500) ∧
    pureGroupExpectedGain .r9_2 = 7 * (7 / 500) ∧
    pureGroupExpectedGain .r10_0_conn = 8 * (3 / 500) ∧
    pureGroupExpectedGain .r10_1 = 8 * (3 / 500) ∧
    pureGroupExpectedGain .r10_2 = 8 * (3 / 500) ∧
    pureGroupExpectedGain .r10_0_eqNbr = 8 * (3 / 512) ∧
    pureGroupExpectedGain .r10_0_alt = 6 * (4 / 512) := by
  simp only [pureGroupExpectedGain, TriggerRow.k, TriggerRow.P0, TriggerRow.P1, TriggerRow.P2]
  norm_num

instance (r : TriggerRow) : NeZero r.k := ⟨by cases r <;> decide⟩

/-- Data of a local heavy trail (`s > 0` heavy visits, `t` light visits, `ℓ = t + s ≤ k`)
projected from a top `k`-circuit `D^0` indexed by `Fin r.k`.
- `isLight : Fin r.k → Bool` marks the `t` vertices that are visible light vertices of the trail;
- `isVisEdge : Fin r.k → Bool` marks the `t + s` edges `{v, v+1}` visible on the trail
  (every light vertex has both its incident edges visible);
- `singletons : Finset (Fin r.k)` is the set of `Δ = r.delta` permitted singleton positions;
- `pairs : Finset (Fin r.k)` is the set of `4` permitted consecutive-pair start vertices
  (used only when `r = .r10_0_alt`). -/
structure LocalHeavyTrailData (r : TriggerRow) where
  t : ℕ
  s : ℕ
  hs : 1 ≤ s
  hle : t + s ≤ r.k
  isLight : Fin r.k → Bool
  isVisEdge : Fin r.k → Bool
  card_light : (Finset.univ.filter fun x : Fin r.k => isLight x = true).card = t
  card_vis : (Finset.univ.filter fun e : Fin r.k => isVisEdge e = true).card = t + s
  light_vis_right : ∀ x : Fin r.k, isLight x = true → isVisEdge x = true
  light_vis_left : ∀ x : Fin r.k, isLight x = true → isVisEdge (x - 1) = true
  singletons : Finset (Fin r.k)
  card_singletons : singletons.card = r.delta
  pairs : Finset (Fin r.k)
  card_pairs : pairs.card = 4

/-- Number of light vertices touched by singleton edge `e = (e, e + 1)` on `Fin r.k`. -/
def LocalHeavyTrailData.touched1 {r : TriggerRow} (d : LocalHeavyTrailData r) (e : Fin r.k) : ℕ :=
  (if d.isLight e = true then 1 else 0) + (if d.isLight (e + 1) = true then 1 else 0)

/-- Number of light vertices touched by consecutive pair `(e, e+1, e+2)` on `Fin r.k`. -/
def LocalHeavyTrailData.touched2 {r : TriggerRow} (d : LocalHeavyTrailData r) (e : Fin r.k) : ℕ :=
  (if d.isLight e = true then 1 else 0) +
  (if d.isLight (e + 1) = true then 1 else 0) +
  (if d.isLight (e + 2) = true then 1 else 0)

/-- Pointwise Lemma 9.2 gain lower bound (`eq:touched`) on a singleton edge `e`:
`t - s - 2 * j'(e) + 2 * 1_{isVisEdge e}`. -/
def LocalHeavyTrailData.gain1 {r : TriggerRow} (d : LocalHeavyTrailData r) (e : Fin r.k) : ℚ :=
  (d.t : ℚ) - (d.s : ℚ) - 2 * (d.touched1 e : ℚ) +
    if d.isVisEdge e = true then 2 else 0

/-- Pointwise Lemma 9.2 gain lower bound (`eq:touched`) on a consecutive pair starting at `e`:
`t - s - 2 * j'(e, e+1) + 2 * 1_{isVisEdge e ∨ isVisEdge (e+1)}`. -/
def LocalHeavyTrailData.gain2 {r : TriggerRow} (d : LocalHeavyTrailData r) (e : Fin r.k) : ℚ :=
  (d.t : ℚ) - (d.s : ℚ) - 2 * (d.touched2 e : ℚ) +
    if d.isVisEdge e = true ∨ d.isVisEdge (e + 1) = true then 2 else 0

/-- Expected Lemma 9.2 gain lower bound over the trigger distribution of row `r`. -/
def LocalHeavyTrailData.expectedGain {r : TriggerRow} (d : LocalHeavyTrailData r) : ℚ :=
  r.P0 * ((d.t : ℚ) - (d.s : ℚ)) +
  (if r.delta = 0 then 0 else (r.P1 / (r.delta : ℚ)) * ∑ e ∈ d.singletons, d.gain1 e) +
  (r.P2 / 4) * ∑ e ∈ d.pairs, d.gain2 e

lemma LocalHeavyTrailData.sum_touched1_univ {r : TriggerRow} (d : LocalHeavyTrailData r) :
    ∑ e : Fin r.k, d.touched1 e = 2 * d.t := by
  unfold LocalHeavyTrailData.touched1
  rw [Finset.sum_add_distrib]
  have h1 : ∑ e : Fin r.k, (if d.isLight e = true then 1 else 0) = d.t := by
    rw [← Finset.card_filter, d.card_light]
  have h2 : ∑ e : Fin r.k, (if d.isLight (e + 1) = true then 1 else 0) = d.t := by
    have hbij : ∑ e : Fin r.k, (if d.isLight (e + 1) = true then 1 else 0) =
        ∑ e : Fin r.k, (if d.isLight e = true then 1 else 0) :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin r.k)) _ _ (fun _ => rfl)
    rw [hbij, h1]
  omega

lemma LocalHeavyTrailData.sum_touched1_le {r : TriggerRow} (d : LocalHeavyTrailData r) :
    ∑ e ∈ d.singletons, d.touched1 e ≤ 2 * d.t := by
  rw [← d.sum_touched1_univ]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

lemma LocalHeavyTrailData.touched1_le_t {r : TriggerRow} (d : LocalHeavyTrailData r) (e : Fin r.k) :
    d.touched1 e ≤ d.t := by
  have hk2 : 2 ≤ r.k := by cases r <;> decide
  have h1v : (1 : Fin r.k).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hne : e ≠ e + 1 := by
    intro h
    have h01 : (0 : Fin r.k) = 1 := add_left_cancel (by simpa using h : e + 0 = e + 1)
    have hv := congrArg Fin.val h01
    rw [Fin.val_zero, h1v] at hv
    omega
  unfold LocalHeavyTrailData.touched1
  have hsub : ({e, e + 1} : Finset (Fin r.k)).filter (fun x => d.isLight x = true) ⊆
      Finset.univ.filter (fun x => d.isLight x = true) :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hle := Finset.card_le_card hsub
  rw [d.card_light] at hle
  have hpair : (({e, e + 1} : Finset (Fin r.k)).filter (fun x => d.isLight x = true)).card =
      (if d.isLight e = true then 1 else 0) + (if d.isLight (e + 1) = true then 1 else 0) := by
    rw [Finset.filter_insert, Finset.filter_singleton]
    by_cases h1 : d.isLight e = true <;> by_cases h2 : d.isLight (e + 1) = true <;>
      simp [h1, h2, hne]
  omega

lemma LocalHeavyTrailData.touched2_le_t {r : TriggerRow} (d : LocalHeavyTrailData r) (e : Fin r.k) :
    d.touched2 e ≤ d.t := by
  have hk3 : 3 ≤ r.k := by cases r <;> decide
  have h1v : (1 : Fin r.k).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h2v : (2 : Fin r.k).val = 2 := by
    change 2 % r.k = 2; exact Nat.mod_eq_of_lt (by omega)
  have h01 : e ≠ e + 1 := by
    intro h
    have hc : (0 : Fin r.k) = 1 := add_left_cancel (by simpa using h : e + 0 = e + 1)
    have hv := congrArg Fin.val hc; rw [Fin.val_zero, h1v] at hv; omega
  have h12 : e + 1 ≠ e + 2 := by
    intro h
    have hc : (1 : Fin r.k) = 2 := add_left_cancel h
    have hv := congrArg Fin.val hc; rw [h1v, h2v] at hv; omega
  have h02 : e ≠ e + 2 := by
    intro h
    have hc : (0 : Fin r.k) = 2 := add_left_cancel (by simpa using h : e + 0 = e + 2)
    have hv := congrArg Fin.val hc; rw [Fin.val_zero, h2v] at hv; omega
  unfold LocalHeavyTrailData.touched2
  have hsub : ({e, e + 1, e + 2} : Finset (Fin r.k)).filter (fun x => d.isLight x = true) ⊆
      Finset.univ.filter (fun x => d.isLight x = true) :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hle := Finset.card_le_card hsub
  rw [d.card_light] at hle
  have htri : (({e, e + 1, e + 2} : Finset (Fin r.k)).filter (fun x => d.isLight x = true)).card =
      (if d.isLight e = true then 1 else 0) +
      (if d.isLight (e + 1) = true then 1 else 0) +
      (if d.isLight (e + 2) = true then 1 else 0) := by
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    by_cases h1 : d.isLight e = true <;>
    by_cases h2 : d.isLight (e + 1) = true <;>
    by_cases h3 : d.isLight (e + 2) = true <;>
      simp [h1, h2, h3, h01, h02, h12]
  omega

/-- Pointwise lower bound on `gain1`: `gain1 e ≥ t - s - 2` (and also `≥ -3 * s`). -/
lemma LocalHeavyTrailData.gain1_ge {r : TriggerRow} (d : LocalHeavyTrailData r) (e : Fin r.k) :
    (d.t : ℚ) - (d.s : ℚ) - 2 ≤ d.gain1 e ∧ -3 * (d.s : ℚ) ≤ d.gain1 e := by
  have ht1_le2 : d.touched1 e ≤ 2 := by
    unfold LocalHeavyTrailData.touched1; split_ifs <;> omega
  have ht1_let : d.touched1 e ≤ d.t := d.touched1_le_t e
  have hs1 : (1 : ℚ) ≤ (d.s : ℚ) := by exact_mod_cast d.hs
  unfold LocalHeavyTrailData.gain1
  constructor
  · by_cases hvis : d.isVisEdge e = true
    · simp only [hvis, ↓reduceIte]
      have : (d.touched1 e : ℚ) ≤ 2 := by exact_mod_cast ht1_le2
      linarith
    · -- Hidden edge cannot touch any light vertex (`light_vis_right`, `light_vis_left`)!
      have h0 : d.touched1 e = 0 := by
        unfold LocalHeavyTrailData.touched1
        have h1 : d.isLight e ≠ true := fun h => hvis (d.light_vis_right e h)
        have h2 : d.isLight (e + 1) ≠ true := fun h => by
          have := d.light_vis_left (e + 1) h
          simp only [add_sub_cancel_right] at this
          exact hvis this
        simp [h1, h2]
      simp [hvis, h0]
  · have hq1 : (d.touched1 e : ℚ) ≤ 2 := by exact_mod_cast ht1_le2
    have hq2 : (d.touched1 e : ℚ) ≤ (d.t : ℚ) := by exact_mod_cast ht1_let
    have hvis_nn : (0 : ℚ) ≤ if d.isVisEdge e = true then 2 else 0 := by split_ifs <;> norm_num
    -- `t - 2 * touched1 ≥ -2`: if `t ≤ 2` then `touched1 ≤ t` so `t - 2*touched1 ≥ -t ≥ -2`;
    -- if `t ≥ 2` then `touched1 ≤ 2` so `t - 2*touched1 ≥ t - 4 ≥ -2`.
    have hcore : (-2 : ℚ) ≤ (d.t : ℚ) - 2 * (d.touched1 e : ℚ) := by
      by_cases ht2 : d.t ≤ 2
      · have : (d.t : ℚ) ≤ 2 := by exact_mod_cast ht2
        linarith
      · have : (2 : ℚ) ≤ (d.t : ℚ) := by exact_mod_cast (by omega : 2 ≤ d.t)
        linarith
    linarith

/-- Pointwise lower bound on `gain2`: `gain2 e ≥ t - s - 4` (and also `≥ -4 * s`). -/
lemma LocalHeavyTrailData.gain2_ge {r : TriggerRow} (d : LocalHeavyTrailData r) (e : Fin r.k) :
    (d.t : ℚ) - (d.s : ℚ) - 4 ≤ d.gain2 e ∧ -4 * (d.s : ℚ) ≤ d.gain2 e := by
  have ht2_le3 : d.touched2 e ≤ 3 := by
    unfold LocalHeavyTrailData.touched2; split_ifs <;> omega
  have ht2_let : d.touched2 e ≤ d.t := d.touched2_le_t e
  have hs1 : (1 : ℚ) ≤ (d.s : ℚ) := by exact_mod_cast d.hs
  unfold LocalHeavyTrailData.gain2
  constructor
  · by_cases hvis : d.isVisEdge e = true ∨ d.isVisEdge (e + 1) = true
    · simp only [hvis, ↓reduceIte]
      have : (d.touched2 e : ℚ) ≤ 3 := by exact_mod_cast ht2_le3
      linarith
    · push Not at hvis
      have h0 : d.touched2 e = 0 := by
        unfold LocalHeavyTrailData.touched2
        have h1 : d.isLight e ≠ true := fun h => hvis.1 (d.light_vis_right e h)
        have h2 : d.isLight (e + 1) ≠ true := fun h => hvis.2 (d.light_vis_right (e + 1) h)
        have h3 : d.isLight (e + 2) ≠ true := fun h => by
          have := d.light_vis_left (e + 2) h
          have heq : e + 2 - 1 = e + 1 := by
            rw [show (2 : Fin r.k) = 1 + 1 by cases r <;> decide, ← add_assoc, add_sub_cancel_right]
          rw [heq] at this
          exact hvis.2 this
        simp [h1, h2, h3]
      simp only [show ¬(d.isVisEdge e = true ∨ d.isVisEdge (e + 1) = true) by tauto,
        ↓reduceIte, h0, Nat.cast_zero]
      linarith
  · have hq1 : (d.touched2 e : ℚ) ≤ 3 := by exact_mod_cast ht2_le3
    have hq2 : (d.touched2 e : ℚ) ≤ (d.t : ℚ) := by exact_mod_cast ht2_let
    have hvis_nn : (0 : ℚ) ≤ if d.isVisEdge e = true ∨ d.isVisEdge (e + 1) = true then 2 else 0 := by
      split_ifs <;> norm_num
    have hcore : (-3 : ℚ) ≤ (d.t : ℚ) - 2 * (d.touched2 e : ℚ) := by
      by_cases ht3 : d.t ≤ 3
      · have : (d.t : ℚ) ≤ 3 := by exact_mod_cast ht3
        linarith
      · have : (3 : ℚ) ≤ (d.t : ℚ) := by exact_mod_cast (by omega : 3 ≤ d.t)
        linarith
    linarith

/-- Uniform-singleton identity (`eq:uniform-gain`): when `r.delta = r.k` (all `k` edges are
permitted singletons) and `r.P2 = 0`,
`d.expectedGain = (r.P1 * (1 - 2 / k) + r.P0) * (t - s)`. -/
lemma LocalHeavyTrailData.expectedGain_uniform {r : TriggerRow} (d : LocalHeavyTrailData r)
    (hfull : r.delta = r.k) (hP2 : r.P2 = 0) :
    d.expectedGain = (r.P1 * (1 - 2 / (r.k : ℚ)) + r.P0) * ((d.t : ℚ) - (d.s : ℚ)) := by
  have hk_pos : 0 < r.k := by cases r <;> decide
  have hk_ne : (r.k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
  have hsing_univ : d.singletons = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [d.card_singletons, hfull, Fintype.card_fin])
  unfold LocalHeavyTrailData.expectedGain
  rw [hP2, zero_div, zero_mul, add_zero, hfull, ite_eq_right (Nat.ne_of_gt hk_pos), hsing_univ]
  have hsum : ∑ e : Fin r.k, d.gain1 e =
      ((r.k : ℚ) - 2) * ((d.t : ℚ) - (d.s : ℚ)) := by
    unfold LocalHeavyTrailData.gain1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum_t1 : (∑ e : Fin r.k, (d.touched1 e : ℚ)) = 2 * (d.t : ℚ) := by
      exact_mod_cast d.sum_touched1_univ
    have hsum_vis : (∑ e : Fin r.k, (if d.isVisEdge e = true then (2 : ℚ) else 0)) =
        2 * ((d.t : ℚ) + (d.s : ℚ)) := by
      have hnat : (∑ e : Fin r.k, (if d.isVisEdge e = true then (2 : ℚ) else 0)) =
          2 * ((Finset.univ.filter fun e : Fin r.k => d.isVisEdge e = true).card : ℚ) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _; split_ifs <;> norm_num
      rw [hnat, d.card_vis]
      push_cast; ring
    rw [hsum_t1, hsum_vis]
    ring
  rw [hsum]
  field_simp [hk_ne]
  ring

/-- Restricted-singleton lower bound (§9.3): when `r.delta > 0` and `r.P2 = 0`,
`d.expectedGain ≥ (r.P1 * (1 - 4 / Δ) + r.P0) * t - (r.P1 + r.P0) * s`. -/
lemma LocalHeavyTrailData.expectedGain_restricted {r : TriggerRow} (d : LocalHeavyTrailData r)
    (hd_pos : 0 < r.delta) (hP1_nn : 0 ≤ r.P1) (hP2 : r.P2 = 0) :
    (r.P1 * (1 - 4 / (r.delta : ℚ)) + r.P0) * (d.t : ℚ) - (r.P1 + r.P0) * (d.s : ℚ) ≤
      d.expectedGain := by
  have hd_ne : (r.delta : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  have hd_posQ : (0 : ℚ) < (r.delta : ℚ) := Nat.cast_pos.mpr hd_pos
  unfold LocalHeavyTrailData.expectedGain
  rw [hP2, zero_div, zero_mul, add_zero, ite_eq_right (Nat.ne_of_gt hd_pos)]
  have hsum_ge : ((r.delta : ℚ) * ((d.t : ℚ) - (d.s : ℚ)) - 4 * (d.t : ℚ)) ≤
      ∑ e ∈ d.singletons, d.gain1 e := by
    have hdrop : ∑ e ∈ d.singletons, ((d.t : ℚ) - (d.s : ℚ) - 2 * (d.touched1 e : ℚ)) ≤
        ∑ e ∈ d.singletons, d.gain1 e := by
      apply Finset.sum_le_sum
      intro e _
      unfold LocalHeavyTrailData.gain1
      split_ifs <;> linarith
    have hcalc : ∑ e ∈ d.singletons, ((d.t : ℚ) - (d.s : ℚ) - 2 * (d.touched1 e : ℚ)) =
        (r.delta : ℚ) * ((d.t : ℚ) - (d.s : ℚ)) - 2 * ∑ e ∈ d.singletons, (d.touched1 e : ℚ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, d.card_singletons, nsmul_eq_mul, ← Finset.mul_sum]
    have hle_2t : (∑ e ∈ d.singletons, (d.touched1 e : ℚ)) ≤ 2 * (d.t : ℚ) := by
      exact_mod_cast d.sum_touched1_le
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (div_nonneg hP1_nn hd_posQ.le)
  have hident : r.P0 * ((d.t : ℚ) - (d.s : ℚ)) +
      r.P1 / (r.delta : ℚ) * ((r.delta : ℚ) * ((d.t : ℚ) - (d.s : ℚ)) - 4 * (d.t : ℚ)) =
      (r.P1 * (1 - 4 / (r.delta : ℚ)) + r.P0) * (d.t : ℚ) - (r.P1 + r.P0) * (d.s : ℚ) := by
    field_simp [hd_ne]
    ring
  linarith

/-- **Lemma 9.3 (Loss per Heavy Visit, `lem:local-loss`):**
For EVERY trigger row `r : TriggerRow` and EVERY local heavy trail `d` (`s ≥ 1`),
the expected gain is at least `-lam * s = -(41/1000) * s`! -/
theorem local_heavy_trail_loss {r : TriggerRow} (d : LocalHeavyTrailData r) :
    -lam * (d.s : ℚ) ≤ d.expectedGain := by
  have ht0 : (0 : ℚ) ≤ (d.t : ℚ) := Nat.cast_nonneg d.t
  have hs0 : (0 : ℚ) ≤ (d.s : ℚ) := Nat.cast_nonneg d.s
  have htab := Ledger.heavy_visit_loss_table
  cases r with
  | r5_0 =>
    have h := d.expectedGain_uniform rfl rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.k, Nat.cast_ofNat] at h
    nlinarith [htab.1]
  | r6_0 =>
    have h := d.expectedGain_uniform rfl rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.k, Nat.cast_ofNat] at h
    nlinarith [htab.2.1]
  | r7_0 =>
    have h := d.expectedGain_uniform rfl rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.k, Nat.cast_ofNat] at h
    nlinarith [htab.2.2.1]
  | r7_1 =>
    have h := d.expectedGain_restricted (by decide) (by norm_num [TriggerRow.P1]) rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.delta, Nat.cast_ofNat] at h
    nlinarith [htab.2.2.2.1]
  | r8_0 =>
    have h := d.expectedGain_uniform rfl rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.k, Nat.cast_ofNat] at h
    nlinarith [htab.2.2.2.2.1]
  | r8_1 =>
    have h := d.expectedGain_restricted (by decide) (by norm_num [TriggerRow.P1]) rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.delta, Nat.cast_ofNat] at h
    nlinarith [htab.2.2.2.2.1]
  | r9_0 =>
    have h := d.expectedGain_uniform rfl rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.k, Nat.cast_ofNat] at h
    nlinarith [htab.2.2.2.2.2.1]
  | r9_1 =>
    have h := d.expectedGain_restricted (by decide) (by norm_num [TriggerRow.P1]) rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.delta, Nat.cast_ofNat] at h
    nlinarith [htab.2.2.2.2.2.1]
  | r9_2 =>
    unfold LocalHeavyTrailData.expectedGain
    simp only [TriggerRow.P0, TriggerRow.P1, TriggerRow.P2, TriggerRow.delta,
      Nat.one_ne_zero, ↓reduceIte, zero_div, zero_mul, add_zero]
    have hsum : ∑ e ∈ d.singletons, d.gain1 e ≥ -3 * (d.s : ℚ) := by
      calc ∑ e ∈ d.singletons, d.gain1 e
          ≥ ∑ _e ∈ d.singletons, (-3 * (d.s : ℚ)) := Finset.sum_le_sum fun e _ => (d.gain1_ge e).2
        _ = -3 * (d.s : ℚ) := by rw [Finset.sum_const, d.card_singletons]; simp [TriggerRow.delta]
    nlinarith [htab.2.2.2.2.2.2.1]
  | r10_0_conn =>
    have h := d.expectedGain_uniform rfl rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.k, Nat.cast_ofNat] at h
    nlinarith [htab.2.2.2.2.2.2.2.1]
  | r10_1 =>
    have h := d.expectedGain_restricted (by decide) (by norm_num [TriggerRow.P1]) rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.delta, Nat.cast_ofNat] at h
    nlinarith [htab.2.2.2.2.2.2.2.1]
  | r10_2 =>
    unfold LocalHeavyTrailData.expectedGain
    simp only [TriggerRow.P0, TriggerRow.P1, TriggerRow.P2, TriggerRow.delta,
      Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte, zero_div, zero_mul, add_zero, zero_add]
    have hsum : ∑ e ∈ d.singletons, d.gain1 e ≥ 2 * (-3 * (d.s : ℚ)) := by
      calc ∑ e ∈ d.singletons, d.gain1 e
          ≥ ∑ _e ∈ d.singletons, (-3 * (d.s : ℚ)) := Finset.sum_le_sum fun e _ => (d.gain1_ge e).2
        _ = 2 * (-3 * (d.s : ℚ)) := by
            rw [Finset.sum_const, d.card_singletons, TriggerRow.delta]; norm_num
    nlinarith [htab.2.2.2.2.2.2.2.2.1]
  | r10_0_eqNbr =>
    unfold LocalHeavyTrailData.expectedGain
    simp only [TriggerRow.P0, TriggerRow.P1, TriggerRow.P2, TriggerRow.delta,
      Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte, zero_div, zero_mul, add_zero]
    have hsum : ∑ e ∈ d.singletons, d.gain1 e ≥ 2 * (-3 * (d.s : ℚ)) := by
      calc ∑ e ∈ d.singletons, d.gain1 e
          ≥ ∑ _e ∈ d.singletons, (-3 * (d.s : ℚ)) := Finset.sum_le_sum fun e _ => (d.gain1_ge e).2
        _ = 2 * (-3 * (d.s : ℚ)) := by
            rw [Finset.sum_const, d.card_singletons, TriggerRow.delta]; norm_num
    nlinarith [htab.2.2.2.2.2.2.2.2.2.1]
  | r10_0_alt =>
    unfold LocalHeavyTrailData.expectedGain
    simp only [TriggerRow.P0, TriggerRow.P2, TriggerRow.delta,
      ↓reduceIte, zero_mul, add_zero]
    have hsum : ∑ e ∈ d.pairs, d.gain2 e ≥ 4 * (-4 * (d.s : ℚ)) := by
      calc ∑ e ∈ d.pairs, d.gain2 e
          ≥ ∑ _e ∈ d.pairs, (-4 * (d.s : ℚ)) := Finset.sum_le_sum fun e _ => (d.gain2_ge e).2
        _ = 4 * (-4 * (d.s : ℚ)) := by
            rw [Finset.sum_const, d.card_pairs]; norm_num
    nlinarith [htab.2.2.2.2.2.2.2.2.2.2]

/-- Sharp Section 10 bound for a single trail with `s = 4` heavy visits and `t = 5` light visits
(so `k ≥ 9`): expected gain is at least `-12 / 512` (Proposition 10.1, `ν = 2, z = 5`, partition `4`). -/
theorem local_heavy_trail_loss_s4_t5 {r : TriggerRow} (d : LocalHeavyTrailData r)
    (hs4 : d.s = 4) (ht5 : d.t = 5) :
    -(12 / 512 : ℚ) ≤ d.expectedGain := by
  have hk9 : 9 ≤ r.k := by have := d.hle; omega
  have hg1 : ∀ e, (-1 : ℚ) ≤ d.gain1 e := fun e => by
    have := (d.gain1_ge e).1; rw [hs4, ht5] at this; norm_num at this; exact this
  have hg2 : ∀ e, (-3 : ℚ) ≤ d.gain2 e := fun e => by
    have := (d.gain2_ge e).1; rw [hs4, ht5] at this; norm_num at this; exact this
  unfold LocalHeavyTrailData.expectedGain
  rw [hs4, ht5]
  have hsum1 : -((r.delta : ℚ)) ≤ ∑ e ∈ d.singletons, d.gain1 e := by
    calc -((r.delta : ℚ)) = ∑ _e ∈ d.singletons, (-1 : ℚ) := by
          rw [Finset.sum_const, d.card_singletons, nsmul_eq_mul]; ring
      _ ≤ ∑ e ∈ d.singletons, d.gain1 e := Finset.sum_le_sum fun e _ => hg1 e
  have hsum2 : (-12 : ℚ) ≤ ∑ e ∈ d.pairs, d.gain2 e := by
    calc (-12 : ℚ) = ∑ _e ∈ d.pairs, (-3 : ℚ) := by
          rw [Finset.sum_const, d.card_pairs, nsmul_eq_mul]; norm_num
      _ ≤ ∑ e ∈ d.pairs, d.gain2 e := Finset.sum_le_sum fun e _ => hg2 e
  cases r with
  | r5_0 | r6_0 | r7_0 | r7_1 | r8_0 | r8_1 =>
    simp [TriggerRow.k] at hk9
  | r9_0 | r9_1 | r9_2 | r10_0_conn | r10_1 | r10_2 | r10_0_eqNbr | r10_0_alt =>
    simp only [TriggerRow.P0, TriggerRow.P1, TriggerRow.P2, TriggerRow.delta] at hsum1 ⊢
    norm_num at hsum1 ⊢
    nlinarith

/-- Sharp Section 10 bound for a trail with `s = 2` heavy visits and `t ≥ 3` light visits:
expected gain is at least `-1 / 40` (Proposition 10.1, `ν = 2, z = 5`, partition `2 + 2`). -/
theorem local_heavy_trail_loss_s2_t_ge3 {r : TriggerRow} (d : LocalHeavyTrailData r)
    (hs2 : d.s = 2) (ht3 : 3 ≤ d.t) :
    -(1 / 40 : ℚ) ≤ d.expectedGain := by
  have hts : (1 : ℚ) ≤ (d.t : ℚ) - (d.s : ℚ) := by
    have : (3 : ℚ) ≤ (d.t : ℚ) := by exact_mod_cast ht3
    rw [hs2]; norm_num; linarith
  have hg1 : ∀ e, (-1 : ℚ) ≤ d.gain1 e := fun e => by
    have := (d.gain1_ge e).1; linarith
  have hg2 : ∀ e, (-3 : ℚ) ≤ d.gain2 e := fun e => by
    have := (d.gain2_ge e).1; linarith
  have hsum1 : -((r.delta : ℚ)) ≤ ∑ e ∈ d.singletons, d.gain1 e := by
    calc -((r.delta : ℚ)) = ∑ _e ∈ d.singletons, (-1 : ℚ) := by
          rw [Finset.sum_const, d.card_singletons, nsmul_eq_mul]; ring
      _ ≤ ∑ e ∈ d.singletons, d.gain1 e := Finset.sum_le_sum fun e _ => hg1 e
  have hsum2 : (-12 : ℚ) ≤ ∑ e ∈ d.pairs, d.gain2 e := by
    calc (-12 : ℚ) = ∑ _e ∈ d.pairs, (-3 : ℚ) := by
          rw [Finset.sum_const, d.card_pairs, nsmul_eq_mul]; norm_num
      _ ≤ ∑ e ∈ d.pairs, d.gain2 e := Finset.sum_le_sum fun e _ => hg2 e
  cases r with
  | r5_0 =>
    have h := d.expectedGain_uniform rfl rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.k, Nat.cast_ofNat] at h
    nlinarith
  | r6_0 =>
    have h := d.expectedGain_uniform rfl rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.k, Nat.cast_ofNat] at h
    nlinarith
  | r7_0 =>
    have h := d.expectedGain_uniform rfl rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.k, Nat.cast_ofNat] at h
    nlinarith
  | r8_0 =>
    have h := d.expectedGain_uniform rfl rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.k, Nat.cast_ofNat] at h
    nlinarith
  | r9_0 =>
    have h := d.expectedGain_uniform rfl rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.k, Nat.cast_ofNat] at h
    nlinarith
  | r10_0_conn =>
    have h := d.expectedGain_uniform rfl rfl
    simp only [TriggerRow.P1, TriggerRow.P0, TriggerRow.k, Nat.cast_ofNat] at h
    nlinarith
  | r7_1 | r8_1 | r9_1 | r9_2 | r10_1 | r10_2 | r10_0_eqNbr | r10_0_alt =>
    unfold LocalHeavyTrailData.expectedGain
    simp only [TriggerRow.P0, TriggerRow.P1, TriggerRow.P2, TriggerRow.delta] at hsum1 ⊢
    norm_num at hsum1 ⊢
    nlinarith

/-- Contiguous-run helper for Lemma 9.4 (Part 1): a local trail making `s = 1` heavy visit
at a degree-4 vertex has `t ≥ 2` consecutive light vertices on `Fin r.k`.
Without loss of generality (by cyclic relabeling), the `t` lights are `{0, 1, ..., t - 1}`
(i.e. `x.val < t`). -/
def isContigRun {k : ℕ} (t : ℕ) (isLight : Fin k → Bool) : Prop :=
  ∀ x : Fin k, isLight x = true ↔ x.val < t

/-- Helper on `Fin 10`: for any `t ∈ {2, 3, 4}` and any 4 distinct 3-vertex windows `S ⊆ Fin 10`,
the sum of `gain2` over `S` for a contiguous `t`-light run with `s = 1` is nonnegative! -/
private lemma fin10_four_windows_nonneg (t : ℕ) (ht2 : 2 ≤ t) (ht4 : t ≤ 4)
    (isLight : Fin 10 → Bool) (hrun : isContigRun t isLight)
    (S : Finset (Fin 10)) (hS : S.card = 4) :
    (0 : ℚ) ≤ ∑ e ∈ S,
      let j' := (if isLight e = true then 1 else 0) +
                (if isLight (e + 1) = true then 1 else 0) +
                (if isLight (e + 2) = true then 1 else 0)
      if j' = 3 then ((t : ℚ) - 5)
      else if j' = 2 then ((t : ℚ) - 3)
      else ((t : ℚ) - 1) := by
  let jOf : Fin 10 → ℕ := fun e =>
    (if isLight e = true then 1 else 0) +
    (if isLight (e + 1) = true then 1 else 0) +
    (if isLight (e + 2) = true then 1 else 0)
  let gOf : Fin 10 → ℚ := fun e =>
    if jOf e = 3 then (t : ℚ) - 5
    else if jOf e = 2 then (t : ℚ) - 3
    else (t : ℚ) - 1
  change (0 : ℚ) ≤ ∑ e ∈ S, gOf e
  have hj_eq : ∀ e : Fin 10, jOf e =
      (if e.val < t then 1 else 0) +
      (if (e + 1).val < t then 1 else 0) +
      (if (e + 2).val < t then 1 else 0) := by
    intro e
    dsimp only [jOf]
    simp only [hrun e, hrun (e + 1), hrun (e + 2)]
  -- Case split on `t = 2, 3, 4`!
  have ht_cases : t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases ht_cases with rfl | rfl | rfl
  · -- `t = 2`: `jOf e ≥ 2` ONLY for `e ∈ {9, 0}` (`-1`); all other `e` give `+1`.
    -- Since `|S ∩ {9, 0}| ≤ 2` and `|S| = 4`, `∑_{e ∈ S} gOf e ≥ 2*(-1) + 2*(+1) = 0`!
    let bad : Finset (Fin 10) := {9, 0}
    have hbad_val : ∀ e : Fin 10, e ∉ bad → gOf e = 1 := by
      intro e he
      have hne9 : e ≠ 9 := fun h => he (h ▸ by simp [bad])
      have hne0 : e ≠ 0 := fun h => he (h ▸ by simp [bad])
      have hj : jOf e ≤ 1 := by
        rw [hj_eq]
        fin_cases e <;> simp_all [bad]
      simp only [gOf, show jOf e ≠ 3 by omega, show jOf e ≠ 2 by omega, ↓reduceIte]
      norm_num
    have hall_ge : ∀ e : Fin 10, (-1 : ℚ) ≤ gOf e := by
      intro e
      have hj : jOf e ≤ 2 := by rw [hj_eq]; fin_cases e <;> decide
      simp only [gOf, show jOf e ≠ 3 by omega, ↓reduceIte]
      split_ifs <;> norm_num
    have hsplit : ∑ e ∈ S, gOf e = (∑ e ∈ S ∩ bad, gOf e) + ∑ e ∈ S \ bad, gOf e := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h1 : (S ∩ bad).card * (-1 : ℚ) ≤ ∑ e ∈ S ∩ bad, gOf e := by
      calc (S ∩ bad).card * (-1 : ℚ) = ∑ _e ∈ S ∩ bad, (-1 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ S ∩ bad, gOf e := Finset.sum_le_sum fun e _ => hall_ge e
    have h2 : ∑ e ∈ S \ bad, gOf e = ((S \ bad).card : ℚ) := by
      calc ∑ e ∈ S \ bad, gOf e = ∑ _e ∈ S \ bad, (1 : ℚ) :=
            Finset.sum_congr rfl fun e he => hbad_val e (Finset.mem_sdiff.mp he).2
        _ = ((S \ bad).card : ℚ) := by simp
    have hcard_sum : (S ∩ bad).card + (S \ bad).card = 4 := by
      rw [add_comm, Finset.card_sdiff_add_card_inter, hS]
    have hcard_bad : (S ∩ bad).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
    have h1' : ((S ∩ bad).card : ℚ) ≤ 2 := by exact_mod_cast hcard_bad
    have h2' : ((S ∩ bad).card : ℚ) + ((S \ bad).card : ℚ) = 4 := by exact_mod_cast hcard_sum
    linarith
  · -- `t = 3`: `e = 0` gives `-2`, `e ∈ {9, 1}` give `0`, all others give `+2`.
    -- `∑_{e ∈ S} gOf e ≥ (-2) + 0 + 0 + 2 = 0`!
    let bad3 : Finset (Fin 10) := {0}
    let bad2 : Finset (Fin 10) := {9, 1}
    let bad : Finset (Fin 10) := {0, 9, 1}
    have hg_good : ∀ e : Fin 10, e ∉ bad → gOf e = 2 := by
      intro e he
      have hj : jOf e ≤ 1 := by
        rw [hj_eq]
        fin_cases e <;> simp_all [bad]
      simp only [gOf, show jOf e ≠ 3 by omega, show jOf e ≠ 2 by omega, ↓reduceIte]
      norm_num
    have hg_bad2 : ∀ e : Fin 10, e ∈ bad2 → gOf e = 0 := by
      intro e he
      have hj : jOf e = 2 := by
        rw [hj_eq]
        fin_cases e <;> simp_all [bad2]
      simp only [gOf, hj, ↓reduceIte]
      norm_num
    have hg_0 : gOf 0 = -2 := by
      have hj : jOf 0 = 3 := by rw [hj_eq]; decide
      simp only [gOf, hj, ↓reduceIte]
      norm_num
    have hge : ∀ e : Fin 10, (if e = 0 then (-2 : ℚ) else if e ∈ bad2 then 0 else 2) ≤ gOf e := by
      intro e
      by_cases h0 : e = 0
      · subst h0; simp [hg_0]
      · by_cases h2 : e ∈ bad2
        · simp [h0, h2, hg_bad2 e h2]
        · have hnot : e ∉ bad := by simp [bad, bad2] at h2 ⊢; tauto
          simp [h0, h2, hg_good e hnot]
    have hsum_ge : ∑ e ∈ S, (if e = 0 then (-2 : ℚ) else if e ∈ bad2 then 0 else 2) ≤ ∑ e ∈ S, gOf e :=
      Finset.sum_le_sum fun e _ => hge e
    -- `|{e ∈ S : e = 0}| ≤ 1`, `|{e ∈ S : e ∈ bad2}| ≤ 2`, so `|{e ∈ S : e ∉ bad}| ≥ 1`!
    have hcard_bad : (S ∩ bad).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
    have hcard_good : 1 ≤ (S \ bad).card := by
      have := Finset.card_sdiff_add_card_inter S bad
      omega
    have hsplit_s : ∑ e ∈ S, (if e = 0 then (-2 : ℚ) else if e ∈ bad2 then 0 else 2) =
        (∑ e ∈ S ∩ bad, if e = 0 then (-2 : ℚ) else if e ∈ bad2 then 0 else 2) +
        (∑ e ∈ S \ bad, if e = 0 then (-2 : ℚ) else if e ∈ bad2 then 0 else 2) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hpart_good : ∑ e ∈ S \ bad, (if e = 0 then (-2 : ℚ) else if e ∈ bad2 then 0 else 2) =
        2 * ((S \ bad).card : ℚ) := by
      calc ∑ e ∈ S \ bad, (if e = 0 then (-2 : ℚ) else if e ∈ bad2 then 0 else 2)
          = ∑ _e ∈ S \ bad, (2 : ℚ) := Finset.sum_congr rfl fun e he => by
              have hnot := (Finset.mem_sdiff.mp he).2
              have h0 : e ≠ 0 := fun h => hnot (h ▸ by simp [bad])
              have h2 : e ∉ bad2 := fun h => hnot (by simp [bad, bad2] at h ⊢; tauto)
              simp [h0, h2]
        _ = 2 * ((S \ bad).card : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hpart_bad : (-2 : ℚ) ≤
        ∑ e ∈ S ∩ bad, (if e = 0 then (-2 : ℚ) else if e ∈ bad2 then 0 else 2) := by
      by_cases h0 : (0 : Fin 10) ∈ S ∩ bad
      · rw [← Finset.add_sum_erase _ _ h0]
        simp only [↓reduceIte]
        have hrest : 0 ≤ ∑ e ∈ (S ∩ bad).erase 0,
            (if e = 0 then (-2 : ℚ) else if e ∈ bad2 then 0 else 2) := by
          apply Finset.sum_nonneg
          intro e he
          have hne0 : e ≠ 0 := (Finset.mem_erase.mp he).1
          simp only [hne0, ↓reduceIte]
          split_ifs <;> norm_num
        linarith
      · have hnn : 0 ≤ ∑ e ∈ S ∩ bad,
            (if e = 0 then (-2 : ℚ) else if e ∈ bad2 then 0 else 2) := by
          apply Finset.sum_nonneg
          intro e he
          have hne0 : e ≠ 0 := fun h => h0 (h ▸ he)
          simp only [hne0, ↓reduceIte]
          split_ifs <;> norm_num
        linarith
    have hcg : (1 : ℚ) ≤ ((S \ bad).card : ℚ) := by exact_mod_cast hcard_good
    linarith
  · -- `t = 4`: ONLY `e ∈ {0, 1}` have `jOf e = 3` (`-1`); all others have `jOf e ≤ 2` (`≥ +1`).
    -- Since `|S ∩ {0, 1}| ≤ 2` and `|S| = 4`, `∑_{e ∈ S} gOf e ≥ 2*(-1) + 2*(+1) = 0`!
    let bad : Finset (Fin 10) := {0, 1}
    have hgood : ∀ e : Fin 10, e ∉ bad → (1 : ℚ) ≤ gOf e := by
      intro e he
      have hj : jOf e ≤ 2 := by
        rw [hj_eq]
        fin_cases e <;> simp_all [bad]
      simp only [gOf, show jOf e ≠ 3 by omega, ↓reduceIte]
      split_ifs <;> norm_num
    have hall : ∀ e : Fin 10, (-1 : ℚ) ≤ gOf e := by
      intro e
      simp only [gOf]; split_ifs <;> norm_num
    have hsplit : ∑ e ∈ S, gOf e = (∑ e ∈ S ∩ bad, gOf e) + ∑ e ∈ S \ bad, gOf e := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h1 : (S ∩ bad).card * (-1 : ℚ) ≤ ∑ e ∈ S ∩ bad, gOf e := by
      calc (S ∩ bad).card * (-1 : ℚ) = ∑ _e ∈ S ∩ bad, (-1 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ S ∩ bad, gOf e := Finset.sum_le_sum fun e _ => hall e
    have h2 : ((S \ bad).card : ℚ) ≤ ∑ e ∈ S \ bad, gOf e := by
      calc ((S \ bad).card : ℚ) = ∑ _e ∈ S \ bad, (1 : ℚ) := by simp
        _ ≤ ∑ e ∈ S \ bad, gOf e := Finset.sum_le_sum fun e he => hgood e (Finset.mem_sdiff.mp he).2
    have hcard_sum : (S ∩ bad).card + (S \ bad).card = 4 := by
      rw [add_comm, Finset.card_sdiff_add_card_inter, hS]
    have hcard_bad : (S ∩ bad).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
    have h1' : ((S ∩ bad).card : ℚ) ≤ 2 := by exact_mod_cast hcard_bad
    have h2' : ((S ∩ bad).card : ℚ) + ((S \ bad).card : ℚ) = 4 := by exact_mod_cast hcard_sum
    linarith

/-- **Lemma 9.4, Part 1 (Returns through Degree Four, `lem:returns`):**
A local trail making `s = 1` heavy visit (at a vertex of degree 4) with `t ≥ 2` consecutive
light vertices has nonnegative expected gain (`0 ≤ d.expectedGain`). -/
theorem degree_four_return_nonneg {r : TriggerRow} (d : LocalHeavyTrailData r)
    (hs1 : d.s = 1) (ht2 : 2 ≤ d.t) (hrun : isContigRun d.t d.isLight) :
    0 ≤ d.expectedGain := by
  -- Helper: `gain1 e ≥ t - 3` if `touched1 e = 2`, and `≥ t - 1` otherwise!
  have hg1_bound : ∀ e : Fin r.k,
      (if d.touched1 e = 2 then (d.t : ℚ) - 3 else (d.t : ℚ) - 1) ≤ d.gain1 e := by
    intro e
    unfold LocalHeavyTrailData.gain1
    rw [hs1, Nat.cast_one]
    have ht1_le2 : d.touched1 e ≤ 2 := by unfold LocalHeavyTrailData.touched1; split_ifs <;> omega
    by_cases h2 : d.touched1 e = 2
    · -- Both `e` and `e + 1` are light, so `e` is visible!
      have heL : d.isLight e = true := by
        unfold LocalHeavyTrailData.touched1 at h2
        by_contra h; simp [h] at h2
        split_ifs at h2; omega
      have hvis : d.isVisEdge e = true := d.light_vis_right e heL
      simp only [h2, hvis, ↓reduceIte, Nat.cast_ofNat]
      linarith
    · simp only [h2, ↓reduceIte]
      by_cases h1 : d.touched1 e = 1
      · -- At least one endpoint is light, so `e` is visible!
        have hvis : d.isVisEdge e = true := by
          unfold LocalHeavyTrailData.touched1 at h1
          by_cases ha : d.isLight e = true
          · exact d.light_vis_right e ha
          · by_cases hb : d.isLight (e + 1) = true
            · have := d.light_vis_left (e + 1) hb
              simpa [add_sub_cancel_right] using this
            · simp [ha, hb] at h1
        simp only [h1, hvis, ↓reduceIte, Nat.cast_one]
        linarith
      · have h0 : d.touched1 e = 0 := by omega
        simp only [h0, Nat.cast_zero]
        split_ifs <;> linarith
  -- Helper: `gain2 e ≥ t - 5` (`j'=3`), `t - 3` (`j'=2`), `t - 1` (`j'≤1`)!
  have hg2_bound : ∀ e : Fin r.k,
      (if d.touched2 e = 3 then (d.t : ℚ) - 5
       else if d.touched2 e = 2 then (d.t : ℚ) - 3
       else (d.t : ℚ) - 1) ≤ d.gain2 e := by
    intro e
    unfold LocalHeavyTrailData.gain2
    rw [hs1, Nat.cast_one]
    have ht2_le3 : d.touched2 e ≤ 3 := by unfold LocalHeavyTrailData.touched2; split_ifs <;> omega
    have hvis_of_pos : 0 < d.touched2 e → d.isVisEdge e = true ∨ d.isVisEdge (e + 1) = true := by
      intro hpos
      unfold LocalHeavyTrailData.touched2 at hpos
      by_cases h0 : d.isLight e = true
      · exact Or.inl (d.light_vis_right e h0)
      · by_cases h1 : d.isLight (e + 1) = true
        · exact Or.inr (d.light_vis_right (e + 1) h1)
        · by_cases h2 : d.isLight (e + 2) = true
          · have := d.light_vis_left (e + 2) h2
            have heq : e + 2 - 1 = e + 1 := by
              rw [show (2 : Fin r.k) = 1 + 1 by cases r <;> decide, ← add_assoc, add_sub_cancel_right]
            rw [heq] at this
            exact Or.inr this
          · simp [h0, h1, h2] at hpos
    by_cases h3 : d.touched2 e = 3
    · have hvis := hvis_of_pos (by omega)
      rw [h3]; simp [hvis]; linarith
    · by_cases h2 : d.touched2 e = 2
      · have hvis := hvis_of_pos (by omega)
        rw [h2]; simp [hvis]; linarith
      · by_cases h1 : d.touched2 e = 1
        · have hvis := hvis_of_pos (by omega)
          rw [h1]; simp [hvis]
        · have h0 : d.touched2 e = 0 := by omega
          rw [h0]; simp; split_ifs <;> norm_num
  -- Now handle `r = .r10_0_alt` separately from the 13 singleton/empty rows!
  by_cases halt : r = .r10_0_alt
  · subst halt
    unfold LocalHeavyTrailData.expectedGain
    simp only [TriggerRow.P0, TriggerRow.P2, TriggerRow.delta,
      ↓reduceIte, zero_mul, add_zero]
    have hsum_ge : 0 ≤ ∑ e ∈ d.pairs, d.gain2 e := by
      by_cases ht5 : 5 ≤ d.t
      · apply Finset.sum_nonneg
        intro e _
        have h := hg2_bound e
        have ht5Q : (5 : ℚ) ≤ (d.t : ℚ) := by exact_mod_cast ht5
        split_ifs at h <;> linarith
      · have ht4 : d.t ≤ 4 := by omega
        have h10 := fin10_four_windows_nonneg d.t ht2 ht4 d.isLight hrun d.pairs d.card_pairs
        have hle := Finset.sum_le_sum fun e (_ : e ∈ d.pairs) => hg2_bound e
        exact h10.trans hle
    nlinarith
  · -- All 13 non-alternating rows: `r.P2 = 0`, `r.delta ≥ 1`, `r.k ≥ 5`!
    have hP2_0 : r.P2 = 0 := by cases r <;> first | exact absurd rfl halt | rfl
    have hk5 : 5 ≤ r.k := by cases r <;> decide
    have hts_ge1 : (1 : ℚ) ≤ (d.t : ℚ) - (d.s : ℚ) := by
      have : (2 : ℚ) ≤ (d.t : ℚ) := by exact_mod_cast ht2
      rw [hs1]; norm_num; linarith
    unfold LocalHeavyTrailData.expectedGain
    rw [hP2_0, zero_div, zero_mul, add_zero]
    by_cases ht3 : 3 ≤ d.t
    · -- Every singleton gives `≥ t - 3 ≥ 0`!
      have ht3Q : (3 : ℚ) ≤ (d.t : ℚ) := by exact_mod_cast ht3
      have hsum_nn : 0 ≤ ∑ e ∈ d.singletons, d.gain1 e := by
        apply Finset.sum_nonneg
        intro e _
        have h := hg1_bound e
        split_ifs at h <;> linarith
      have hP0_nn : 0 ≤ r.P0 := by cases r <;> norm_num [TriggerRow.P0]
      have hP1_nn : 0 ≤ r.P1 := by cases r <;> norm_num [TriggerRow.P1]
      have hd_pos : 0 < r.delta := by cases r <;> first | exact absurd rfl halt | decide
      rw [ite_eq_right (Nat.ne_of_gt hd_pos)]
      have h1 : 0 ≤ r.P0 * ((d.t : ℚ) - (d.s : ℚ)) := mul_nonneg hP0_nn (by linarith)
      have h2 : 0 ≤ r.P1 / (r.delta : ℚ) * ∑ e ∈ d.singletons, d.gain1 e :=
        mul_nonneg (div_nonneg hP1_nn (Nat.cast_nonneg _)) hsum_nn
      linarith
    · -- `t = 2`: ONLY `e = 0` has `touched1 e = 2` (since `k ≥ 5` and lights are `{0, 1}`)!
      have ht_eq2 : d.t = 2 := by omega
      have huniq0 : ∀ e : Fin r.k, d.touched1 e = 2 → e.val = 0 := by
        intro e h2
        unfold LocalHeavyTrailData.touched1 at h2
        have ha : d.isLight e = true := by by_contra h; simp [h] at h2; split_ifs at h2; omega
        have hb : d.isLight (e + 1) = true := by by_contra h; simp [h] at h2; split_ifs at h2; omega
        have hva : e.val < 2 := ht_eq2 ▸ (hrun e).mp ha
        have hvb : (e + 1).val < 2 := ht_eq2 ▸ (hrun (e + 1)).mp hb
        have hadd : (e + 1).val = (e.val + 1) % r.k := by
          simp [Fin.val_add]
        rw [hadd, Nat.mod_eq_of_lt (by omega : e.val + 1 < r.k)] at hvb
        omega
      -- Every `e` with `e.val ≠ 0` has `gain1 e ≥ 1`, and `e.val = 0` has `gain1 e ≥ -1`!
      have hsum_ge : (d.singletons.card : ℚ) - 2 ≤ ∑ e ∈ d.singletons, d.gain1 e := by
        have hge : ∀ e : Fin r.k, (if e.val = 0 then (-1 : ℚ) else 1) ≤ d.gain1 e := by
          intro e
          have h := hg1_bound e
          rw [ht_eq2] at h; norm_num at h
          by_cases h0 : e.val = 0
          · simp only [h0, ↓reduceIte]; split_ifs at h <;> linarith
          · have hne2 : d.touched1 e ≠ 2 := fun h2 => h0 (huniq0 e h2)
            simp only [h0, hne2, ↓reduceIte] at h ⊢; linarith
        have h1 := Finset.sum_le_sum fun e (_ : e ∈ d.singletons) => hge e
        have h2 : (d.singletons.card : ℚ) - 2 ≤
            ∑ e ∈ d.singletons, (if e.val = 0 then (-1 : ℚ) else 1) := by
          let zeroFin : Fin r.k := ⟨0, by omega⟩
          by_cases hz : zeroFin ∈ d.singletons
          · rw [← Finset.add_sum_erase _ _ hz]
            have hrest : ∑ e ∈ d.singletons.erase zeroFin, (if e.val = 0 then (-1 : ℚ) else 1) =
                ((d.singletons.erase zeroFin).card : ℚ) := by
              calc ∑ e ∈ d.singletons.erase zeroFin, (if e.val = 0 then (-1 : ℚ) else 1)
                  = ∑ _e ∈ d.singletons.erase zeroFin, (1 : ℚ) :=
                    Finset.sum_congr rfl fun e he => by
                      have hne : e ≠ zeroFin := (Finset.mem_erase.mp he).1
                      have hne0 : e.val ≠ 0 := fun h => hne (Fin.ext h)
                      simp [hne0]
                _ = _ := by simp
            rw [hrest, Finset.card_erase_of_mem hz]
            have hpos : 1 ≤ d.singletons.card := Finset.card_pos.mpr ⟨zeroFin, hz⟩
            have hcast : ((d.singletons.card - 1 : ℕ) : ℚ) = (d.singletons.card : ℚ) - 1 := by
              rw [Nat.cast_sub hpos]; norm_num
            simp only [zeroFin, ↓reduceIte]
            linarith
          · have hall1 : ∑ e ∈ d.singletons, (if e.val = 0 then (-1 : ℚ) else 1) =
                (d.singletons.card : ℚ) := by
              calc ∑ e ∈ d.singletons, (if e.val = 0 then (-1 : ℚ) else 1)
                  = ∑ _e ∈ d.singletons, (1 : ℚ) :=
                    Finset.sum_congr rfl fun e he => by
                      have hne0 : e.val ≠ 0 := fun h => hz (by convert he; exact Fin.ext h.symm)
                      simp [hne0]
                _ = _ := by simp
            linarith
        linarith
      rw [d.card_singletons] at hsum_ge
      cases r <;> try exact absurd rfl halt
      all_goals
        simp only [TriggerRow.P0, TriggerRow.P1, TriggerRow.delta] at hsum_ge ⊢
        norm_num at hsum_ge ⊢
        nlinarith

/-- **Lemma 9.4, Part 2 (Single Trail of a Sole-`(4,4)` Heavy Group, `lem:returns`):**
When the sole heavy vertex `X` (`d = f = 4`) is visited twice (`s = 2`) by a SINGLE local trail
with `z ≥ 5` lights (so `t = z ≥ 5`, and when `z = 5` the two runs have sizes `2` and `3`,
meaning at most ONE 3-vertex window on `Fin 10` contains 3 lights), the expected gain is nonnegative! -/
theorem sole_deg4_single_trail_nonneg {r : TriggerRow} (d : LocalHeavyTrailData r)
    (hs2 : d.s = 2) (hz5 : 5 ≤ d.t)
    (hwin5 : d.t = 5 → (Finset.univ.filter fun e : Fin r.k => d.touched2 e = 3).card ≤ 1) :
    0 ≤ d.expectedGain := by
  have hz5Q : (5 : ℚ) ≤ (d.t : ℚ) := by exact_mod_cast hz5
  -- Empty gives `z - 2 ≥ 3`, singleton gives `≥ z - 4 ≥ 1`!
  have hg1 : ∀ e, (1 : ℚ) ≤ d.gain1 e := fun e => by
    have := (d.gain1_ge e).1; rw [hs2] at this; norm_num at this; linarith
  cases r with
  | r10_0_alt =>
    unfold LocalHeavyTrailData.expectedGain
    simp only [TriggerRow.P0, TriggerRow.P2, TriggerRow.delta,
      ↓reduceIte, zero_mul, add_zero]
    have hsum_nn : 0 ≤ ∑ e ∈ d.pairs, d.gain2 e := by
      by_cases hz6 : 6 ≤ d.t
      · have hz6Q : (6 : ℚ) ≤ (d.t : ℚ) := by exact_mod_cast hz6
        apply Finset.sum_nonneg
        intro e _
        have := (d.gain2_ge e).1; rw [hs2] at this; norm_num at this; linarith
      · have hz_eq5 : d.t = 5 := by omega
        -- At most ONE `e ∈ d.pairs` has `touched2 e = 3` (giving `≥ -1`); the other `≥ 3` give `≥ +1`!
        let bad : Finset (Fin TriggerRow.r10_0_alt.k) :=
          Finset.univ.filter fun e => d.touched2 e = 3
        have hbad1 : bad.card ≤ 1 := hwin5 hz_eq5
        have hge_notbad : ∀ e : Fin TriggerRow.r10_0_alt.k, e ∉ bad → (1 : ℚ) ≤ d.gain2 e := by
          intro e he
          have hne3 : d.touched2 e ≠ 3 := fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hle3 : d.touched2 e ≤ 3 := by unfold LocalHeavyTrailData.touched2; split_ifs <;> omega
          unfold LocalHeavyTrailData.gain2
          rw [hs2, hz_eq5]
          have hle2 : d.touched2 e ≤ 2 := by omega
          by_cases hpos : 0 < d.touched2 e
          · have hvis : d.isVisEdge e = true ∨ d.isVisEdge (e + 1) = true := by
              unfold LocalHeavyTrailData.touched2 at hpos
              by_cases h0 : d.isLight e = true
              · exact Or.inl (d.light_vis_right e h0)
              · by_cases h1 : d.isLight (e + 1) = true
                · exact Or.inr (d.light_vis_right (e + 1) h1)
                · by_cases h2 : d.isLight (e + 2) = true
                  · have := d.light_vis_left (e + 2) h2
                    have heq : e + 2 - 1 = e + 1 := by
                      rw [show (2 : Fin TriggerRow.r10_0_alt.k) = 1 + 1 from rfl, ← add_assoc,
                        add_sub_cancel_right]
                    rw [heq] at this
                    exact Or.inr this
                  · simp [h0, h1, h2] at hpos
            have : (d.touched2 e : ℚ) ≤ 2 := by exact_mod_cast hle2
            rw [ite_eq_left hvis]
            norm_num; linarith
          · have h0 : d.touched2 e = 0 := by omega
            rw [h0]
            split_ifs <;> norm_num
        have hge_all : ∀ e : Fin TriggerRow.r10_0_alt.k, (-1 : ℚ) ≤ d.gain2 e := fun e => by
          have := (d.gain2_ge e).1; rw [hs2, hz_eq5] at this; norm_num at this; exact this
        have hsplit : ∑ e ∈ d.pairs, d.gain2 e =
            (∑ e ∈ d.pairs ∩ bad, d.gain2 e) + ∑ e ∈ d.pairs \ bad, d.gain2 e := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)]
          congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have h1 : ((d.pairs ∩ bad).card : ℚ) * (-1) ≤ ∑ e ∈ d.pairs ∩ bad, d.gain2 e := by
          calc ((d.pairs ∩ bad).card : ℚ) * (-1) = ∑ _e ∈ d.pairs ∩ bad, (-1 : ℚ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum fun e _ => hge_all e
        have h2 : ((d.pairs \ bad).card : ℚ) ≤ ∑ e ∈ d.pairs \ bad, d.gain2 e := by
          calc ((d.pairs \ bad).card : ℚ) = ∑ _e ∈ d.pairs \ bad, (1 : ℚ) := by simp
            _ ≤ _ := Finset.sum_le_sum fun e he => hge_notbad e (Finset.mem_sdiff.mp he).2
        have hcsum : (d.pairs ∩ bad).card + (d.pairs \ bad).card = 4 := by
          rw [add_comm, Finset.card_sdiff_add_card_inter, d.card_pairs]
        have hcbad : (d.pairs ∩ bad).card ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans hbad1
        have hc1 : ((d.pairs ∩ bad).card : ℚ) ≤ 1 := by exact_mod_cast hcbad
        have hc2 : ((d.pairs ∩ bad).card : ℚ) + ((d.pairs \ bad).card : ℚ) = 4 := by
          exact_mod_cast hcsum
        linarith
    nlinarith
  | r5_0 | r6_0 | r7_0 | r7_1 | r8_0 | r8_1 | r9_0 | r9_1 | r9_2 | r10_0_conn | r10_1 | r10_2 | r10_0_eqNbr =>
    unfold LocalHeavyTrailData.expectedGain
    have hsum_nn : 0 ≤ ∑ e ∈ d.singletons, d.gain1 e :=
      Finset.sum_nonneg fun e _ => by linarith [hg1 e]
    rw [hs2]
    simp only [TriggerRow.P0, TriggerRow.P1, TriggerRow.P2, TriggerRow.delta, Nat.cast_ofNat]
    split_ifs <;> nlinarith

end LocalSwitchBounds

/-! ## Section 3: Minimal Block 2-Vertex-Connectivity & Inherited Switch Bound (§10.3) -/

section InheritedSwitch

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **2-Vertex-Connectivity of 3-EC Cubic Multigraphs (§7.1):**
Deleting any two vertices `u, v` from a 3-edge-connected cubic multigraph `B` leaves
`B - {u, v}` connected: any two vertices `x, y ∉ {u, v}` are reachable in `B.edgesOut {u, v}`. -/
theorem minimal_block_two_vertex_connected (B : Coset.Multigraph V E)
    (hreg : IsRegular B 3) (h3 : IsKEdgeConnected B 3)
    (u v : V) :
    ∀ x y : V, x ∉ ({u, v} : Finset V) → y ∉ ({u, v} : Finset V) →
      (B.toSimpleGraph (B.edgesOut {u, v})).Reachable x y := by
  intro x y hx hy
  let S₀ : Finset V := {u, v}
  let K : Finset V :=
    (Finset.univ \ S₀).filter fun z => (B.toSimpleGraph (B.edgesOut S₀)).Reachable x z
  have hxK : x ∈ K :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, SimpleGraph.Reachable.refl x⟩
  by_contra hnot
  have hynotK : y ∉ K := fun h => hnot (Finset.mem_filter.mp h).2
  let L : Finset V := (Finset.univ \ S₀) \ K
  have hyL : y ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, hynotK⟩
  -- Every edge in `B.edgesCut K` has one end in `K` and the other in `S₀` (no `K-L` edge!).
  have hcutK_to_S₀ : ∀ e ∈ B.edgesCut K,
      (B.u e ∈ K ∧ B.v e ∈ S₀) ∨ (B.v e ∈ K ∧ B.u e ∈ S₀) := by
    intro e he
    simp only [Coset.Multigraph.edgesCut, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨huK, hvnotK⟩ | ⟨hunotK, hvK⟩
    · refine Or.inl ⟨huK, ?_⟩
      by_contra hvnotS₀
      have hu_notS₀ : B.u e ∉ S₀ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp huK).1).2
      have heOut : e ∈ B.edgesOut S₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_notS₀, hvnotS₀⟩
      have hadj : (B.toSimpleGraph (B.edgesOut S₀)).Adj (B.u e) (B.v e) :=
        ⟨e, heOut, Or.inl ⟨rfl, rfl⟩⟩
      exact hvnotK (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnotS₀⟩,
         (Finset.mem_filter.mp huK).2.trans hadj.reachable⟩)
    · refine Or.inr ⟨hvK, ?_⟩
      by_contra hunotS₀
      have hv_notS₀ : B.v e ∉ S₀ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvK).1).2
      have heOut : e ∈ B.edgesOut S₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunotS₀, hv_notS₀⟩
      have hadj : (B.toSimpleGraph (B.edgesOut S₀)).Adj (B.u e) (B.v e) :=
        ⟨e, heOut, Or.inl ⟨rfl, rfl⟩⟩
      exact hunotK (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hunotS₀⟩,
         (Finset.mem_filter.mp hvK).2.trans hadj.symm.reachable⟩)
  have hcutL_to_S₀ : ∀ e ∈ B.edgesCut L,
      (B.u e ∈ L ∧ B.v e ∈ S₀) ∨ (B.v e ∈ L ∧ B.u e ∈ S₀) := by
    intro e he
    simp only [Coset.Multigraph.edgesCut, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨huL, hvnotL⟩ | ⟨hunotL, hvL⟩
    · refine Or.inl ⟨huL, ?_⟩
      by_contra hvnotS₀
      have hu_notS₀ : B.u e ∉ S₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huL).1).2
      have hu_notK : B.u e ∉ K := (Finset.mem_sdiff.mp huL).2
      have hvK : B.v e ∈ K := by
        by_contra hvnotK
        exact hvnotL (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnotS₀⟩, hvnotK⟩)
      have heOut : e ∈ B.edgesOut S₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_notS₀, hvnotS₀⟩
      have hadj : (B.toSimpleGraph (B.edgesOut S₀)).Adj (B.u e) (B.v e) :=
        ⟨e, heOut, Or.inl ⟨rfl, rfl⟩⟩
      exact hu_notK (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notS₀⟩,
         (Finset.mem_filter.mp hvK).2.trans hadj.symm.reachable⟩)
    · refine Or.inr ⟨hvL, ?_⟩
      by_contra hunotS₀
      have hv_notS₀ : B.v e ∉ S₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvL).1).2
      have hv_notK : B.v e ∉ K := (Finset.mem_sdiff.mp hvL).2
      have huK : B.u e ∈ K := by
        by_contra hunotK
        exact hunotL (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hunotS₀⟩, hunotK⟩)
      have heOut : e ∈ B.edgesOut S₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunotS₀, hv_notS₀⟩
      have hadj : (B.toSimpleGraph (B.edgesOut S₀)).Adj (B.u e) (B.v e) :=
        ⟨e, heOut, Or.inl ⟨rfl, rfl⟩⟩
      exact hv_notK (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_notS₀⟩,
         (Finset.mem_filter.mp huK).2.trans hadj.reachable⟩)
  -- `B.edgesCut K` and `B.edgesCut L` are disjoint subsets of `incidentEdges B u ∪ incidentEdges B v`!
  have hdisj_KL : Disjoint (B.edgesCut K) (B.edgesCut L) := by
    rw [Finset.disjoint_left]
    intro e heK heL
    have hK := hcutK_to_S₀ e heK
    have hL := hcutL_to_S₀ e heL
    rcases hK with ⟨huK, hvS⟩ | ⟨hvK, huS⟩ <;> rcases hL with ⟨huL, _⟩ | ⟨hvL, _⟩
    · exact (Finset.mem_sdiff.mp huL).2 huK
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvL).1).2 hvS
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huL).1).2 huS
    · exact (Finset.mem_sdiff.mp hvL).2 hvK
  have hsub_inc : B.edgesCut K ∪ B.edgesCut L ⊆ incidentEdges B u ∪ incidentEdges B v := by
    intro e he
    have hS₀ : B.u e ∈ S₀ ∨ B.v e ∈ S₀ := by
      rcases Finset.mem_union.mp he with h | h
      · rcases hcutK_to_S₀ e h with ⟨_, hvS⟩ | ⟨_, huS⟩
        · exact Or.inr hvS
        · exact Or.inl huS
      · rcases hcutL_to_S₀ e h with ⟨_, hvS⟩ | ⟨_, huS⟩
        · exact Or.inr hvS
        · exact Or.inl huS
    rcases hS₀ with h | h <;> simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at h
    · rcases h with hu | hv
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv⟩)
    · rcases h with hu | hv
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hv⟩)
  -- `|δ(K)| ≥ 3`, `|δ(L)| ≥ 3`, and `|δ(K) ∪ δ(L)| ≤ 3 + 3 = 6`, so `|δ(K)| = 3` and `u ≠ v`!
  have hK3 : 3 ≤ (B.edgesCut K).card :=
    h3 K ⟨x, hxK⟩ (fun h => hynotK (h ▸ Finset.mem_univ y))
  have hL3 : 3 ≤ (B.edgesCut L).card :=
    h3 L ⟨y, hyL⟩ (fun h => (Finset.mem_sdiff.mp (h ▸ Finset.mem_univ x)).2 hxK)
  have hsum_le6 : (B.edgesCut K).card + (B.edgesCut L).card ≤ 6 := by
    rw [← Finset.card_union_of_disjoint hdisj_KL]
    calc (B.edgesCut K ∪ B.edgesCut L).card
        ≤ (incidentEdges B u ∪ incidentEdges B v).card := Finset.card_le_card hsub_inc
      _ ≤ (incidentEdges B u).card + (incidentEdges B v).card := Finset.card_union_le _ _
      _ = 6 := by have h1 : (incidentEdges B u).card = 3 := hreg u
                  have h2 : (incidentEdges B v).card = 3 := hreg v; omega
  have hK_eq3 : (B.edgesCut K).card = 3 := by omega
  -- Split `B.edgesCut K` by whether the `S₀`-endpoint is `u` or `v`!
  let Ku := B.edgesCut K ∩ incidentEdges B u
  let Kv := B.edgesCut K ∩ incidentEdges B v
  have hK_cover : B.edgesCut K ⊆ Ku ∪ Kv := by
    intro e he
    rcases hcutK_to_S₀ e he with ⟨_, hvS⟩ | ⟨_, huS⟩
    · rcases Finset.mem_insert.mp hvS with hv | hv
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hv⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_singleton.mp hv)⟩⟩)
    · rcases Finset.mem_insert.mp huS with hu | hu
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hu⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_singleton.mp hu)⟩⟩)
  have hsum_uv : 3 ≤ Ku.card + Kv.card := by
    calc 3 = (B.edgesCut K).card := hK_eq3.symm
      _ ≤ (Ku ∪ Kv).card := Finset.card_le_card hK_cover
      _ ≤ Ku.card + Kv.card := Finset.card_union_le _ _
  -- One of `u, v` receives at least 2 edges from `K`; adding it to `K` gives cut size `≤ 2`!
  have hbad_add : ∀ w ∈ S₀, 2 ≤ (B.edgesCut K ∩ incidentEdges B w).card → False := by
    intro w hwS hge2
    have hwnotK : w ∉ K := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hwS
    -- `K ∪ {w}` avoids `y ∈ L` (`y ≠ w` since `y ∉ S₀`), so `|δ(insert w K)| ≥ 3`!
    have hynotKw : y ∉ insert w K := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hy (h ▸ hwS), hynotK⟩
    have hcutKw : 3 ≤ (B.edgesCut (insert w K)).card :=
      h3 (insert w K) ⟨x, Finset.mem_insert_of_mem hxK⟩ (fun h => hynotKw (h ▸ Finset.mem_univ y))
    -- Every edge in `B.edgesCut (insert w K)` is either in `B.edgesCut K \ incidentEdges B w`
    -- or in `incidentEdges B w \ B.edgesCut K`!
    have hsub_Kw : B.edgesCut (insert w K) ⊆
        (B.edgesCut K \ incidentEdges B w) ∪ (incidentEdges B w \ B.edgesCut K) := by
      intro e he
      simp only [Coset.Multigraph.edgesCut, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert] at he
      rcases he with ⟨hu_in, hv_out⟩ | ⟨hu_out, hv_in⟩
      · rcases hu_in with rfl | huK
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, fun hcut => ?_⟩)
          simp only [Coset.Multigraph.edgesCut, Finset.mem_filter, Finset.mem_univ, true_and] at hcut
          rcases hcut with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hwnotK h1
          · exact hv_out (Or.inr h2)
        · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huK, fun hvK => hv_out (Or.inr hvK)⟩⟩,
             fun hinc => ?_⟩)
          simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
          rcases hinc with rfl | rfl
          · exact hwnotK huK
          · exact hv_out (Or.inl rfl)
      · rcases hv_in with rfl | hvK
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, fun hcut => ?_⟩)
          simp only [Coset.Multigraph.edgesCut, Finset.mem_filter, Finset.mem_univ, true_and] at hcut
          rcases hcut with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hu_out (Or.inr h1)
          · exact hwnotK h2
        · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨fun huK => hu_out (Or.inr huK), hvK⟩⟩,
             fun hinc => ?_⟩)
          simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
          rcases hinc with rfl | rfl
          · exact hu_out (Or.inl rfl)
          · exact hwnotK hvK
    have hle_sum : (B.edgesCut (insert w K)).card ≤
        (B.edgesCut K \ incidentEdges B w).card + (incidentEdges B w \ B.edgesCut K).card :=
      (Finset.card_le_card hsub_Kw).trans (Finset.card_union_le _ _)
    have h1 := Finset.card_sdiff_add_card_inter (B.edgesCut K) (incidentEdges B w)
    have h2 := Finset.card_sdiff_add_card_inter (incidentEdges B w) (B.edgesCut K)
    rw [Finset.inter_comm] at h2
    have hdegw : (incidentEdges B w).card = 3 := hreg w
    omega
  by_cases hu2 : 2 ≤ Ku.card
  · exact hbad_add u (Finset.mem_insert_self u {v}) hu2
  · have hv2 : 2 ≤ (B.edgesCut K ∩ incidentEdges B v).card := by
      change 2 ≤ Kv.card; omega
    exact hbad_add v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) hv2

/-- A minimal cubic block on at least `4` vertices has no parallel edges (is simple). -/
lemma minimal_block_simple (B : Coset.Multigraph V E)
    (hmin : IsMinimalCubicBlock B) (hV4 : 4 ≤ Fintype.card V)
    {e₁ e₂ : E} (hpar : (B.u e₁ = B.u e₂ ∧ B.v e₁ = B.v e₂) ∨ (B.u e₁ = B.v e₂ ∧ B.v e₁ = B.u e₂)) :
    e₁ = e₂ := by
  by_contra hne
  let P2 : Finset V := {B.u e₁, B.v e₁}
  have hP2_card : P2.card = 2 := Finset.card_pair (B.loopless e₁)
  have hP2_ne : P2 ≠ Finset.univ := fun h => by
    have := congrArg Finset.card h; rw [hP2_card, Finset.card_univ] at this; omega
  have hcut3 : 3 ≤ (B.edgesCut P2).card := hmin.2.2.1 P2 ⟨B.u e₁, by simp [P2]⟩ hP2_ne
  have hhs := B.sum_deg_eq_two_mul_in_add_cut Finset.univ P2
  have hsum6 : ∑ x ∈ P2, B.deg Finset.univ x = 6 := by
    calc ∑ x ∈ P2, B.deg Finset.univ x = ∑ _x ∈ P2, 3 := Finset.sum_congr rfl fun x _ => hmin.2.1 x
      _ = 6 := by rw [Finset.sum_const, smul_eq_mul, hP2_card]
  have hin_ge2 : 2 ≤ (Finset.univ.filter fun e : E => B.u e ∈ P2 ∧ B.v e ∈ P2).card := by
    have hsub : ({e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun e : E => B.u e ∈ P2 ∧ B.v e ∈ P2 := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he2
      · simp [P2]
      · rw [Finset.mem_singleton.mp he2]
        rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [P2, h1, h2]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this
    exact this
  have hcut_eq : (Finset.univ.filter fun e : E =>
      (B.u e ∈ P2 ∧ B.v e ∉ P2) ∨ (B.u e ∉ P2 ∧ B.v e ∈ P2)).card = (B.edgesCut P2).card := by
    congr 1
  omega

/-- Every 2-factor circuit in a minimal cubic block with `|V| ≥ 4` has length at least `4`. -/
lemma minimal_block_circuit_length_ge_four (B : Coset.Multigraph V E)
    (hmin : IsMinimalCubicBlock B) (hV4 : 4 ≤ Fintype.card V)
    (F : Finset E) (hF : IsTwoFactor B F)
    (D : Finset E) (hDsub : D ⊆ F) (hDne : D.Nonempty)
    (hDcomp : ∀ v : V, B.deg D v = 0 ∨ B.deg D v = 2) :
    4 ≤ D.card := by
  let V_D : Finset V := Finset.univ.filter fun v => B.deg D v = 2
  have hhs_D : ∑ v : V, B.deg D v = 2 * D.card := by
    have h := B.sum_deg_eq_two_mul_in_add_cut D Finset.univ
    have h1 : (D.filter fun e => B.u e ∈ (Finset.univ : Finset V) ∧
        B.v e ∈ (Finset.univ : Finset V)) = D := by ext e; simp
    have h2 : (D.filter fun e =>
        (B.u e ∈ (Finset.univ : Finset V) ∧ B.v e ∉ (Finset.univ : Finset V)) ∨
        (B.u e ∉ (Finset.univ : Finset V) ∧ B.v e ∈ (Finset.univ : Finset V))) = ∅ := by ext e; simp
    rw [h1, h2, Finset.card_empty, add_zero] at h
    exact h
  have hsum_VD : ∑ v : V, B.deg D v = 2 * V_D.card := by
    have hsplit : ∑ v : V, B.deg D v =
        (∑ v ∈ V_D, B.deg D v) + ∑ v ∈ Finset.univ \ V_D, B.deg D v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext v; simp
    have h1 : ∑ v ∈ V_D, B.deg D v = 2 * V_D.card := by
      calc ∑ v ∈ V_D, B.deg D v = ∑ _v ∈ V_D, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = 2 * V_D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ v ∈ Finset.univ \ V_D, B.deg D v = 0 :=
      Finset.sum_eq_zero fun v hv => by
        have hnot : B.deg D v ≠ 2 := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rcases hDcomp v with h0 | h2; exact h0; exact absurd h2 hnot
    omega
  have hVD_eq_D : V_D.card = D.card := by omega
  -- `D.card ≥ 3` since `B` is loopless and simple (no 1-cycles or 2-cycles).
  obtain ⟨e₀, he₀D⟩ := hDne
  have huVD : B.u e₀ ∈ V_D := by
    have hpos : 0 < B.deg D (B.u e₀) := Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀D, Or.inl rfl⟩⟩
    rcases hDcomp (B.u e₀) with h0 | h2
    · omega
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  have hvVD : B.v e₀ ∈ V_D := by
    have hpos : 0 < B.deg D (B.v e₀) := Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀D, Or.inr rfl⟩⟩
    rcases hDcomp (B.v e₀) with h0 | h2
    · omega
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  have hD_ge3 : 3 ≤ D.card := by
    have h2 : (D.filter fun e => B.u e = B.u e₀ ∨ B.v e = B.u e₀).card = 2 :=
      (Finset.mem_filter.mp huVD).2
    have hne_er : ((D.filter fun e => B.u e = B.u e₀ ∨ B.v e = B.u e₀).erase e₀).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he₀D, Or.inl rfl⟩)]; omega)
    obtain ⟨e₁, he₁⟩ := hne_er
    have he₁ne : e₁ ≠ e₀ := (Finset.mem_erase.mp he₁).1
    obtain ⟨he₁D, he₁inc⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase he₁)
    -- The other endpoint `w` of `e₁` is distinct from `B.u e₀` and `B.v e₀` (by simplicity)!
    let w := if B.u e₁ = B.u e₀ then B.v e₁ else B.u e₁
    have hw_ne_u : w ≠ B.u e₀ := by
      dsimp only [w]; split_ifs with h
      · exact fun h2 => B.loopless e₁ (h.trans h2.symm)
      · exact h
    have hw_ne_v : w ≠ B.v e₀ := by
      intro hwv
      apply he₁ne
      apply minimal_block_simple B hmin hV4
      dsimp only [w] at hwv
      split_ifs at hwv with h
      · exact Or.inl ⟨h, hwv⟩
      · have hv1 : B.v e₁ = B.u e₀ := he₁inc.resolve_left h
        exact Or.inr ⟨hwv, hv1⟩
    have hwVD : w ∈ V_D := by
      have hincw : B.u e₁ = w ∨ B.v e₁ = w := by dsimp only [w]; split_ifs <;> simp
      have hpos : 0 < B.deg D w := Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁D, hincw⟩⟩
      rcases hDcomp w with h0 | h2
      · omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have hsub3 : ({B.u e₀, B.v e₀, w} : Finset V) ⊆ V_D := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact huVD
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact hvVD
        · rw [Finset.mem_singleton.mp hx'']; exact hwVD
    have hcard3 : ({B.u e₀, B.v e₀, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hw_ne_v.symm]
      simp [B.loopless e₀, hw_ne_u.symm]
    have := Finset.card_le_card hsub3
    omega
  -- Rule out `D.card = 3` (triangle): `|δ(V_D)| ≤ 3`, so `|V \ V_D| = 1` gives `deg_F = 0`,
  -- and `|V \ V_D| ≥ 2` gives a proper 3-edge cut!
  by_contra hlt4
  have hD3 : D.card = 3 := by omega
  have hVD3 : V_D.card = 3 := by omega
  have hD_in : D ⊆ B.edgesIn V_D := by
    intro e heD
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hpos : 0 < B.deg D (B.u e) := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heD, Or.inl rfl⟩⟩
      rcases hDcomp (B.u e) with h0 | h2
      · omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    · have hpos : 0 < B.deg D (B.v e) := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heD, Or.inr rfl⟩⟩
      rcases hDcomp (B.v e) with h0 | h2
      · omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  have hhs := B.sum_deg_eq_two_mul_in_add_cut Finset.univ V_D
  have hsum9 : ∑ v ∈ V_D, B.deg Finset.univ v = 9 := by
    calc ∑ v ∈ V_D, B.deg Finset.univ v = ∑ _v ∈ V_D, 3 := Finset.sum_congr rfl fun v _ => hmin.2.1 v
      _ = 9 := by rw [Finset.sum_const, smul_eq_mul, hVD3]
  have hin3 : 3 ≤ (Finset.univ.filter fun e : E => B.u e ∈ V_D ∧ B.v e ∈ V_D).card := by
    have : D ⊆ Finset.univ.filter fun e : E => B.u e ∈ V_D ∧ B.v e ∈ V_D := hD_in
    have := Finset.card_le_card this; omega
  have hcut_eq : (Finset.univ.filter fun e : E =>
      (B.u e ∈ V_D ∧ B.v e ∉ V_D) ∨ (B.u e ∉ V_D ∧ B.v e ∈ V_D)).card = (B.edgesCut V_D).card := by
    congr 1
  have hcut_le3 : (B.edgesCut V_D).card ≤ 3 := by omega
  have hcompl_card : (Finset.univ \ V_D).card = Fintype.card V - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hVD3]
  by_cases hV4eq : Fintype.card V = 4
  · -- Remaining single vertex `z` has `deg_F z = 2`, impossible since all 2-factor edges at `V_D` are in `D`!
    obtain ⟨z, hz⟩ : (Finset.univ \ V_D).Nonempty := Finset.card_pos.mp (by omega)
    have hF_in_D : ∀ e ∈ F, B.u e ∈ V_D ∨ B.v e ∈ V_D → e ∈ D := by
      intro e heF hinc
      rcases hinc with hu | hv
      · have hsub : D.filter (fun e' => B.u e' = B.u e ∨ B.v e' = B.u e) =
            F.filter (fun e' => B.u e' = B.u e ∨ B.v e' = B.u e) := by
          apply Finset.eq_of_subset_of_card_le
          · exact Finset.filter_subset_filter _ hDsub
          · change B.deg F (B.u e) ≤ B.deg D (B.u e)
            rw [hF (B.u e), (Finset.mem_filter.mp hu).2]
        have hmem : e ∈ F.filter (fun e' => B.u e' = B.u e ∨ B.v e' = B.u e) :=
          Finset.mem_filter.mpr ⟨heF, Or.inl rfl⟩
        rw [← hsub] at hmem
        exact (Finset.mem_filter.mp hmem).1
      · have hsub : D.filter (fun e' => B.u e' = B.v e ∨ B.v e' = B.v e) =
            F.filter (fun e' => B.u e' = B.v e ∨ B.v e' = B.v e) := by
          apply Finset.eq_of_subset_of_card_le
          · exact Finset.filter_subset_filter _ hDsub
          · change B.deg F (B.v e) ≤ B.deg D (B.v e)
            rw [hF (B.v e), (Finset.mem_filter.mp hv).2]
        have hmem : e ∈ F.filter (fun e' => B.u e' = B.v e ∨ B.v e' = B.v e) :=
          Finset.mem_filter.mpr ⟨heF, Or.inr rfl⟩
        rw [← hsub] at hmem
        exact (Finset.mem_filter.mp hmem).1
    have hFz : 0 < B.deg F z := by rw [hF z]; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hFz
    obtain ⟨heF, hincz⟩ := Finset.mem_filter.mp he
    have hznotVD : z ∉ V_D := (Finset.mem_sdiff.mp hz).2
    -- Since `|V \ V_D| = 1`, the other endpoint of `e` must lie in `V_D`!
    have hother_VD : B.u e ∈ V_D ∨ B.v e ∈ V_D := by
      have huniq : ∀ y : V, y ∉ V_D → y = z := by
        intro y hy
        have hcard1 : (Finset.univ \ V_D).card = 1 := by omega
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
        have hz_w : z = w := Finset.mem_singleton.mp (hw ▸ hz)
        have hy_w : y = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩)
        exact hy_w.trans hz_w.symm
      rcases hincz with hu | hv
      · right; by_contra h; exact B.loopless e (hu.trans (huniq (B.v e) h).symm)
      · left; by_contra h; exact B.loopless e ((huniq (B.u e) h).trans hv.symm)
    have heD := hF_in_D e heF hother_VD
    have h1 := hD_in heD
    simp only [Coset.Multigraph.edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rcases hincz with rfl | rfl
    · exact hznotVD h1.1
    · exact hznotVD h1.2
  · -- `|V| ≥ 5`, so `|V \ V_D| ≥ 2` and `|δ(V_D)| = 3` gives a proper 3-edge cut!
    have hcut3 : 3 ≤ (B.edgesCut V_D).card :=
      hmin.2.2.1 V_D ⟨B.u e₀, huVD⟩ (fun h => by
        have := congrArg Finset.card h; rw [hVD3, Finset.card_univ] at this; omega)
    exact hmin.2.2.2 V_D ⟨by omega, by omega, by omega⟩

/-- **Exact Light-Vertex Isolation Probabilities Given Cap Trace (§10.3):**
In a minimal cubic block `B` with `|V| ≥ 4`, fix distinct vertices `u ≠ v` and an even trace
`τ ⊆ incidentEdges B u` (`Even τ.card`). Let `Ω_τ = {U ∈ B.coset ∅ : U ∩ incidentEdges B u = τ}`.
1. If no edge joins `u` and `v`, then `4 * |{U ∈ Ω_τ : B.deg U v = 0}| = |Ω_τ|` (`1/4`).
2. If an edge `e_uv` joins `u` and `v` and `e_uv ∉ τ`, then `2 * |{U ∈ Ω_τ : B.deg U v = 0}| = |Ω_τ|` (`1/2`).
3. If an edge `e_uv` joins `u` and `v` and `e_uv ∈ τ`, then `|{U ∈ Ω_τ : B.deg U v = 0}| = 0`.
4. Always `Ω_τ.Nonempty`. -/
theorem light_isolation_prob_given_cap_trace (B : Coset.Multigraph V E)
    (hmin : IsMinimalCubicBlock B) (hV4 : 4 ≤ Fintype.card V)
    {u v : V} (huv : u ≠ v)
    (τ : Finset E) (hτ_sub : τ ⊆ incidentEdges B u) (hτ_even : Even τ.card) :
    let Ω := (B.coset ∅).filter fun U => U ∩ incidentEdges B u = τ
    Ω.Nonempty ∧
    ((∀ e : E, ¬ ((B.u e = u ∧ B.v e = v) ∨ (B.u e = v ∧ B.v e = u))) →
      4 * (Ω.filter fun U => B.deg U v = 0).card = Ω.card) ∧
    (∀ e_uv : E, ((B.u e_uv = u ∧ B.v e_uv = v) ∨ (B.u e_uv = v ∧ B.v e_uv = u)) →
      e_uv ∉ τ → 2 * (Ω.filter fun U => B.deg U v = 0).card = Ω.card) ∧
    (∀ e_uv : E, ((B.u e_uv = u ∧ B.v e_uv = v) ∨ (B.u e_uv = v ∧ B.v e_uv = u)) →
      e_uv ∈ τ → (Ω.filter fun U => B.deg U v = 0).card = 0) := by
  intro Ω
  let S₀ : Finset V := {u, v}
  let E_rest : Finset E := B.edgesOut S₀
  let E_v : Finset E := incidentEdges B v \ incidentEdges B u
  -- Partition `E = incidentEdges B u ∪ E_v ∪ E_rest` (pairwise disjoint)!
  have hdisj_u_v : Disjoint (incidentEdges B u) E_v := Finset.disjoint_sdiff
  have hdisj_u_r : Disjoint (incidentEdges B u) E_rest := by
    rw [Finset.disjoint_left]
    intro e heu her
    simp only [incidentEdges, E_rest, Coset.Multigraph.edgesOut, S₀, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at heu her
    rcases heu with rfl | rfl
    · exact her.1 (Or.inl rfl)
    · exact her.2 (Or.inl rfl)
  have hdisj_v_r : Disjoint E_v E_rest := by
    rw [Finset.disjoint_left]
    intro e hev her
    have hv := (Finset.mem_sdiff.mp hev).1
    simp only [incidentEdges, E_rest, Coset.Multigraph.edgesOut, S₀, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hv her
    rcases hv with rfl | rfl
    · exact her.1 (Or.inr rfl)
    · exact her.2 (Or.inr rfl)
  have hcover : ∀ e : E, e ∈ incidentEdges B u ∨ e ∈ E_v ∨ e ∈ E_rest := by
    intro e
    by_cases hu : e ∈ incidentEdges B u
    · exact Or.inl hu
    · by_cases hv : e ∈ incidentEdges B v
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hv, hu⟩))
      · refine Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩))
        · intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩)
          · exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_singleton.mp h2)⟩)
        · intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩)
          · exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_singleton.mp h2)⟩)
  -- Key counting lemma: for ANY choice `σ ⊆ E_v` making `v` have even degree in `τ ∪ σ`,
  -- the number of `U ∈ Ω` with `U ∩ E_v = σ` is EXACTLY `(B.cosetIn E_rest ∅).card`!
  have hfiber_card : ∀ σ : Finset E, σ ⊆ E_v → Even (B.deg (τ ∪ σ) v) →
      (Ω.filter fun U => U ∩ E_v = σ).card = (B.cosetIn E_rest ∅).card := by
    intro σ hσ_sub hσ_even
    have hdisj_τσ : Disjoint τ σ := hdisj_u_v.mono hτ_sub hσ_sub
    have hbij : (Ω.filter fun U => U ∩ E_v = σ).card =
        (B.cosetIn E_rest (B.boundary (τ ∪ σ))).card := by
      apply Finset.card_bij (fun U _ => U ∩ E_rest)
      · intro U hU
        obtain ⟨hUΩ, hUσ⟩ := Finset.mem_filter.mp hU
        obtain ⟨hUev, hUτ⟩ := Finset.mem_filter.mp hUΩ
        refine Finset.mem_filter.mpr ⟨?_, Finset.inter_subset_right⟩
        simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hUev ⊢
        have hU_split : U = symmDiff (τ ∪ σ) (U ∩ E_rest) := by
          have hdisj_all : Disjoint (τ ∪ σ) (U ∩ E_rest) :=
            Finset.disjoint_union_left.mpr
              ⟨hdisj_u_r.mono hτ_sub Finset.inter_subset_right,
               hdisj_v_r.mono hσ_sub Finset.inter_subset_right⟩
          rw [← Coset.Multigraph.union_eq_symmDiff_of_disjoint hdisj_all]
          ext e
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · intro heU
            rcases hcover e with hu | hv | hr
            · exact Or.inl (Or.inl (hUτ ▸ Finset.mem_inter.mpr ⟨heU, hu⟩))
            · exact Or.inl (Or.inr (hUσ ▸ Finset.mem_inter.mpr ⟨heU, hv⟩))
            · exact Or.inr ⟨heU, hr⟩
          · rintro ((heτ | heσ) | ⟨heU, _⟩)
            · exact (Finset.mem_inter.mp (hUτ.symm ▸ heτ)).1
            · exact (Finset.mem_inter.mp (hUσ.symm ▸ heσ)).1
            · exact heU
        have hbd := congrArg B.boundary hU_split
        rw [hUev, Coset.Multigraph.boundary_symmDiff] at hbd
        exact (symmDiff_eq_bot.mp hbd.symm).symm
      · intro U₁ hU₁ U₂ hU₂ heq
        obtain ⟨hU₁Ω, hU₁σ⟩ := Finset.mem_filter.mp hU₁
        obtain ⟨hU₂Ω, hU₂σ⟩ := Finset.mem_filter.mp hU₂
        have hU₁τ := (Finset.mem_filter.mp hU₁Ω).2
        have hU₂τ := (Finset.mem_filter.mp hU₂Ω).2
        ext e
        rcases hcover e with hu | hv | hr
        · have h1 : e ∈ U₁ ↔ e ∈ τ := by rw [← hU₁τ]; simp [hu]
          have h2 : e ∈ U₂ ↔ e ∈ τ := by rw [← hU₂τ]; simp [hu]
          exact h1.trans h2.symm
        · have h1 : e ∈ U₁ ↔ e ∈ σ := by rw [← hU₁σ]; simp [hv]
          have h2 : e ∈ U₂ ↔ e ∈ σ := by rw [← hU₂σ]; simp [hv]
          exact h1.trans h2.symm
        · have h1 : e ∈ U₁ ↔ e ∈ U₁ ∩ E_rest := by simp [hr]
          have h2 : e ∈ U₂ ↔ e ∈ U₂ ∩ E_rest := by simp [hr]
          rw [h1, h2, heq]
      · intro R hR
        obtain ⟨hRbd, hRsub⟩ := Finset.mem_filter.mp hR
        have hdisj_all : Disjoint (τ ∪ σ) R :=
          Finset.disjoint_union_left.mpr ⟨hdisj_u_r.mono hτ_sub hRsub, hdisj_v_r.mono hσ_sub hRsub⟩
        refine ⟨(τ ∪ σ) ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · simp only [Coset.Multigraph.coset, Finset.mem_filter, Finset.mem_univ, true_and] at hRbd ⊢
          rw [Coset.Multigraph.union_eq_symmDiff_of_disjoint hdisj_all,
            Coset.Multigraph.boundary_symmDiff, hRbd, symmDiff_self, Finset.bot_eq_empty]
        · ext e
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨(heτ | heσ) | heR, heu⟩
            · exact heτ
            · exact absurd heu (Finset.disjoint_right.mp hdisj_u_v (hσ_sub heσ))
            · exact absurd heu (Finset.disjoint_right.mp hdisj_u_r (hRsub heR))
          · intro heτ
            exact ⟨Or.inl (Or.inl heτ), hτ_sub heτ⟩
        · ext e
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨(heτ | heσ) | heR, hev⟩
            · exact absurd hev (Finset.disjoint_left.mp hdisj_u_v (hτ_sub heτ))
            · exact heσ
            · exact absurd hev (Finset.disjoint_right.mp hdisj_v_r (hRsub heR))
          · intro heσ
            exact ⟨Or.inl (Or.inr heσ), hσ_sub heσ⟩
        · ext e
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨(heτ | heσ) | heR, her⟩
            · exact absurd her (Finset.disjoint_left.mp hdisj_u_r (hτ_sub heτ))
            · exact absurd her (Finset.disjoint_left.mp hdisj_v_r (hσ_sub heσ))
            · exact heR
          · intro heR
            exact ⟨Or.inr heR, hRsub heR⟩
    rw [hbij]
    -- Show `B.cosetIn E_rest (B.boundary (τ ∪ σ))` is nonempty using 2-vertex-connectivity of `B - {u, v}`!
    have hne : (B.cosetIn E_rest (B.boundary (τ ∪ σ))).Nonempty := by
      rw [B.exists_mem_cosetIn_iff]
      -- `B.boundary (τ ∪ σ)` avoids `u` and `v`!
      have hunot : u ∉ B.boundary (τ ∪ σ) := by
        rw [B.mem_boundary]
        have hdegu : B.deg (τ ∪ σ) u = τ.card := by
          unfold Coset.Multigraph.deg
          have : (τ ∪ σ).filter (fun e => B.u e = u ∨ B.v e = u) = τ := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨heτ | heσ, hinc⟩
              · exact heτ
              · have heu : e ∈ incidentEdges B u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
                exact absurd heu (Finset.mem_sdiff.mp (hσ_sub heσ)).2
            · intro heτ
              exact ⟨Or.inl heτ, (Finset.mem_filter.mp (hτ_sub heτ)).2⟩
          rw [this]
        rw [hdegu]; exact Nat.not_odd_iff_even.mpr hτ_even
      have hvnot : v ∉ B.boundary (τ ∪ σ) := by
        rw [B.mem_boundary]
        exact Nat.not_odd_iff_even.mpr hσ_even
      -- All vertices in `B.boundary (τ ∪ σ)` lie in `V \ S₀`, which is ONE connected component of `E_rest`!
      intro c
      by_cases hmeet : ∃ x ∈ B.boundary (τ ∪ σ), (B.toSimpleGraph E_rest).connectedComponentMk x = c
      · obtain ⟨x₀, hx₀bd, rfl⟩ := hmeet
        have hx₀_out : x₀ ∉ S₀ := by
          simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hunot (h ▸ hx₀bd), fun h => hvnot (h ▸ hx₀bd)⟩
        have hall_in : (B.boundary (τ ∪ σ)).filter (fun x =>
            (B.toSimpleGraph E_rest).connectedComponentMk x =
            (B.toSimpleGraph E_rest).connectedComponentMk x₀) = B.boundary (τ ∪ σ) := by
          ext x
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hxbd
          have hx_out : x ∉ S₀ := by
            simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hunot (h ▸ hxbd), fun h => hvnot (h ▸ hxbd)⟩
          exact SimpleGraph.ConnectedComponent.eq.mpr
            (minimal_block_two_vertex_connected B hmin.2.1 hmin.2.2.1 u v x x₀ hx_out hx₀_out)
        rw [hall_in]
        exact B.boundary_even_card (τ ∪ σ)
      · have hemp : (B.boundary (τ ∪ σ)).filter (fun x =>
            (B.toSimpleGraph E_rest).connectedComponentMk x = c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hEq; exact hmeet ⟨x, hx, hEq⟩
        rw [hemp, Finset.card_empty]
        exact ⟨0, rfl⟩
    obtain ⟨R₀, hR₀⟩ := hne
    exact B.cosetIn_card_eq_of_mem hR₀
  -- Now count `|Ω|` and `|{U ∈ Ω : deg U v = 0}|` by partitioning `Ω` over `σ = U ∩ E_v`!
  let validSig : Finset (Finset E) := E_v.powerset.filter fun σ => Even (B.deg (τ ∪ σ) v)
  have hΩ_card : Ω.card = validSig.card * (B.cosetIn E_rest ∅).card := by
    have hmaps : ∀ U ∈ Ω, U ∩ E_v ∈ validSig := by
      intro U hU
      obtain ⟨hUev, hUτ⟩ := Finset.mem_filter.mp hU
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
      -- `B.deg (τ ∪ (U ∩ E_v)) v = B.deg U v`, which is even since `U ∈ B.coset ∅`!
      have hdeg_eq : B.deg (τ ∪ (U ∩ E_v)) v = B.deg U v := by
        unfold Coset.Multigraph.deg
        congr 1
        ext e
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ⟨heτ | ⟨heU, _⟩, hinc⟩
          · exact ⟨(Finset.mem_inter.mp (hUτ.symm ▸ heτ)).1, hinc⟩
          · exact ⟨heU, hinc⟩
        · rintro ⟨heU, hinc⟩
          have hev : e ∈ incidentEdges B v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
          by_cases heu : e ∈ incidentEdges B u
          · exact ⟨Or.inl (hUτ ▸ Finset.mem_inter.mpr ⟨heU, heu⟩), hinc⟩
          · exact ⟨Or.inr ⟨heU, Finset.mem_sdiff.mpr ⟨hev, heu⟩⟩, hinc⟩
      rw [hdeg_eq]
      by_contra hnot
      have hmem : v ∈ B.boundary U := (B.mem_boundary U v).mpr (Nat.not_even_iff_odd.mp hnot)
      rw [(Finset.mem_filter.mp hUev).2] at hmem
      exact Finset.notMem_empty _ hmem
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ σ ∈ validSig, (Ω.filter fun U => U ∩ E_v = σ).card
        = ∑ _σ ∈ validSig, (B.cosetIn E_rest ∅).card :=
          Finset.sum_congr rfl fun σ hσ =>
            hfiber_card σ (Finset.mem_powerset.mp (Finset.mem_filter.mp hσ).1) (Finset.mem_filter.mp hσ).2
      _ = validSig.card * (B.cosetIn E_rest ∅).card := by rw [Finset.sum_const, smul_eq_mul]
  have hcoset_pos : 0 < (B.cosetIn E_rest ∅).card :=
    Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨by simp [Coset.Multigraph.coset, Coset.Multigraph.boundary_empty], Finset.empty_subset _⟩⟩
  -- Number of edges between `u` and `v` is either `0` or `1` (by `minimal_block_simple`).
  have huv_inter_le1 : (incidentEdges B v ∩ incidentEdges B u).card ≤ 1 := by
    by_contra hgt1
    have hge2 : 2 ≤ (incidentEdges B v ∩ incidentEdges B u).card := by omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (incidentEdges B v ∩ incidentEdges B u).card)
    have hconn : ∀ e ∈ incidentEdges B v ∩ incidentEdges B u,
        (B.u e = u ∧ B.v e = v) ∨ (B.u e = v ∧ B.v e = u) := by
      intro e he
      obtain ⟨hv, hu⟩ := Finset.mem_inter.mp he
      have h1 := (Finset.mem_filter.mp hv).2
      have h2 := (Finset.mem_filter.mp hu).2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h2.symm.trans h1) huv
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact absurd (h2.symm.trans h1) huv
    rcases hconn e₁ he₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hconn e₂ he₂ with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact hne (minimal_block_simple B hmin hV4 (Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩))
    · exact hne (minimal_block_simple B hmin hV4 (Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩))
    · exact hne (minimal_block_simple B hmin hV4 (Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩))
    · exact hne (minimal_block_simple B hmin hV4 (Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩))
  -- Also `deg (τ ∪ σ) v = (τ ∩ incidentEdges B v).card + σ.card` for `σ ⊆ E_v`!
  have hdeg_τσ : ∀ σ, σ ⊆ E_v → B.deg (τ ∪ σ) v = (τ ∩ incidentEdges B v).card + σ.card := by
    intro σ hσ
    unfold Coset.Multigraph.deg
    have hfilt : (τ ∪ σ).filter (fun e => B.u e = v ∨ B.v e = v) = (τ ∩ incidentEdges B v) ∪ σ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, incidentEdges, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨heτ | heσ, hinc⟩
        · exact Or.inl ⟨heτ, hinc⟩
        · exact Or.inr heσ
      · rintro (⟨heτ, hinc⟩ | heσ)
        · exact ⟨Or.inl heτ, hinc⟩
        · exact ⟨Or.inr heσ, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hσ heσ)).1).2⟩
    rw [hfilt, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun e he1 he2 =>
      Finset.disjoint_left.mp hdisj_u_v (hτ_sub (Finset.mem_inter.mp he1).1) (hσ he2)
  -- Helper: number of subsets of `S` of even (or odd) size when `S.card = 2` is `2`, when `S.card = 3` is `4`!
  have hcard_even_3 : ∀ (S : Finset E), S.card = 3 →
      (S.powerset.filter fun σ => Even σ.card).card = 4 := by
    intro S hS3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS3
    have heq : ({a, b, c} : Finset E).powerset.filter (fun σ => Even σ.card) =
        {∅, {a, b}, {a, c}, {b, c}} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hev⟩
        have hle : σ.card ≤ 3 := (Finset.card_le_card hsub).trans (by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc])
        rcases hev with ⟨k, hk⟩
        have hcases : σ.card = 0 ∨ σ.card = 2 := by omega
        rcases hcases with h0 | h2
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
          have hx := hsub (Finset.mem_insert_self x {y})
          have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl (Finset.pair_comm _ _))
          · exact absurd rfl hxy
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))
          · exact Or.inr (Or.inr (Or.inr (Finset.pair_comm _ _)))
          · exact absurd rfl hxy
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨Finset.empty_subset _, ⟨0, rfl⟩⟩
        · exact ⟨by intro x hx; simp at hx ⊢; tauto, by rw [Finset.card_pair hab]; exact ⟨1, rfl⟩⟩
        · exact ⟨by intro x hx; simp at hx ⊢; tauto, by rw [Finset.card_pair hac]; exact ⟨1, rfl⟩⟩
        · exact ⟨by intro x hx; simp at hx ⊢; tauto, by rw [Finset.card_pair hbc]; exact ⟨1, rfl⟩⟩
    rw [heq]
    have h1 : (∅ : Finset E) ∉ ({({a, b} : Finset E), {a, c}, {b, c}} : Finset (Finset E)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro h
      · exact Finset.notMem_empty a (h ▸ Finset.mem_insert_self a {b})
      · exact Finset.notMem_empty a (h ▸ Finset.mem_insert_self a {c})
      · exact Finset.notMem_empty b (h ▸ Finset.mem_insert_self b {c})
    have h2 : ({a, b} : Finset E) ∉ ({({a, c} : Finset E), {b, c}} : Finset (Finset E)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · intro h; have := Finset.ext_iff.mp h b; simp [hab.symm, hbc] at this
      · intro h; have := Finset.ext_iff.mp h a; simp [hab, hac] at this
    have h3 : ({a, c} : Finset E) ≠ ({b, c} : Finset E) := by
      intro h; have := Finset.ext_iff.mp h a; simp [hab, hac] at this
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]
  have hcard_even_2 : ∀ (S : Finset E), S.card = 2 →
      (S.powerset.filter fun σ => Even σ.card).card = 2 := by
    intro S hS2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS2
    have heq : ({a, b} : Finset E).powerset.filter (fun σ => Even σ.card) = {∅, {a, b}} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, ⟨k, hk⟩⟩
        have hle : σ.card ≤ 2 := (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hab])
        have hcases : σ.card = 0 ∨ σ.card = 2 := by omega
        rcases hcases with h0 | h2
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · exact Or.inr (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, h2]))
      · rintro (rfl | rfl)
        · exact ⟨Finset.empty_subset _, ⟨0, rfl⟩⟩
        · exact ⟨Finset.Subset.rfl, by rw [Finset.card_pair hab]; exact ⟨1, rfl⟩⟩
    rw [heq, Finset.card_pair]
    intro h; exact Finset.notMem_empty a (h ▸ Finset.mem_insert_self a {b})
  have hcard_odd_2 : ∀ (S : Finset E), S.card = 2 →
      (S.powerset.filter fun σ => Odd σ.card).card = 2 := by
    intro S hS2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS2
    have heq : ({a, b} : Finset E).powerset.filter (fun σ => Odd σ.card) = {{a}, {b}} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, ⟨k, hk⟩⟩
        have hle : σ.card ≤ 2 := (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hab])
        have h1 : σ.card = 1 := by omega
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        have hx := hsub (Finset.mem_singleton_self x)
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rw [Finset.mem_singleton.mp hx']; exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨by intro x hx; simp at hx ⊢; left; exact hx, ⟨0, by simp⟩⟩
        · exact ⟨by intro x hx; simp at hx ⊢; right; exact hx, ⟨0, by simp⟩⟩
    rw [heq, Finset.card_pair]
    intro h; exact hab (Finset.singleton_injective h)
  -- Establish all 4 parts of the theorem!
  have hEv_card : E_v.card + (incidentEdges B v ∩ incidentEdges B u).card = 3 := by
    have h := Finset.card_sdiff_add_card_inter (incidentEdges B v) (incidentEdges B u)
    have h3 : (incidentEdges B v).card = 3 := hmin.2.1 v
    dsimp only [E_v]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 4: `Ω.Nonempty` (always `validΣ.card ∈ {2, 4}` so `validΣ.card > 0`).
    apply Finset.card_pos.mp
    rw [hΩ_card]
    apply Nat.mul_pos _ hcoset_pos
    have hpar_cases : (τ ∩ incidentEdges B v).card = 0 ∨ (τ ∩ incidentEdges B v).card = 1 := by
      have hsub : τ ∩ incidentEdges B v ⊆ incidentEdges B v ∩ incidentEdges B u :=
        fun e he => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).2, hτ_sub (Finset.mem_inter.mp he).1⟩
      have := (Finset.card_le_card hsub).trans huv_inter_le1
      omega
    have hEv_cases : E_v.card = 2 ∨ E_v.card = 3 := by omega
    rcases hpar_cases with h0 | h1
    · have hv_eq : validSig = E_v.powerset.filter fun σ => Even σ.card := by
        ext σ; simp only [validSig, Finset.mem_filter]
        refine and_congr_right fun hσ => ?_
        rw [hdeg_τσ σ (Finset.mem_powerset.mp hσ), h0, zero_add]
      rw [hv_eq]
      rcases hEv_cases with h2 | h3
      · rw [hcard_even_2 E_v h2]; omega
      · rw [hcard_even_3 E_v h3]; omega
    · have hEv2 : E_v.card = 2 := by
        have hsub : τ ∩ incidentEdges B v ⊆ incidentEdges B v ∩ incidentEdges B u :=
          fun e he => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).2, hτ_sub (Finset.mem_inter.mp he).1⟩
        have := Finset.card_le_card hsub
        omega
      have hv_eq : validSig = E_v.powerset.filter fun σ => Odd σ.card := by
        ext σ; simp only [validSig, Finset.mem_filter]
        refine and_congr_right fun hσ => ?_
        rw [hdeg_τσ σ (Finset.mem_powerset.mp hσ), h1, add_comm, Nat.even_add_one, Nat.not_even_iff_odd]
      rw [hv_eq, hcard_odd_2 E_v hEv2]; omega
  · -- Part 1: No edge between `u` and `v` → `4 * |iso| = |Ω|`.
    intro hnoedge
    have hinter0 : incidentEdges B v ∩ incidentEdges B u = ∅ := by
      ext e; simp only [Finset.mem_inter, incidentEdges, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false, not_and]
      intro hv hu
      rcases hv with rfl | rfl <;> rcases hu with h | h
      · exact huv h.symm
      · exact hnoedge e (Or.inr ⟨rfl, h⟩)
      · exact hnoedge e (Or.inl ⟨h, rfl⟩)
      · exact huv h.symm
    have hτv0 : τ ∩ incidentEdges B v = ∅ := by
      ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro heτ hev
      exact Finset.notMem_empty e (hinter0 ▸ Finset.mem_inter.mpr ⟨hev, hτ_sub heτ⟩)
    have hEv3 : E_v.card = 3 := by rw [hinter0, Finset.card_empty] at hEv_card; omega
    have hvalid4 : validSig.card = 4 := by
      have hv_eq : validSig = E_v.powerset.filter fun σ => Even σ.card := by
        ext σ; simp only [validSig, Finset.mem_filter]
        refine and_congr_right fun hσ => ?_
        rw [hdeg_τσ σ (Finset.mem_powerset.mp hσ), hτv0, Finset.card_empty, zero_add]
      rw [hv_eq, hcard_even_3 E_v hEv3]
    have hiso_eq : (Ω.filter fun U => B.deg U v = 0) = Ω.filter fun U => U ∩ E_v = ∅ := by
      ext U
      simp only [Finset.mem_filter]
      refine and_congr_right fun hUΩ => ?_
      have hUτ := (Finset.mem_filter.mp hUΩ).2
      constructor
      · intro h0
        ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro heU heEv
        have hpos : 0 < B.deg U v :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heU, (Finset.mem_filter.mp (Finset.mem_sdiff.mp heEv).1).2⟩⟩
        omega
      · intro hemp
        apply Finset.card_eq_zero.mpr
        ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro heU hinc
        have hev : e ∈ incidentEdges B v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
        have henotu : e ∉ incidentEdges B u := fun heu =>
          Finset.notMem_empty e (hinter0 ▸ Finset.mem_inter.mpr ⟨hev, heu⟩)
        exact Finset.notMem_empty e (hemp ▸ Finset.mem_inter.mpr ⟨heU, Finset.mem_sdiff.mpr ⟨hev, henotu⟩⟩)
    rw [hiso_eq, hΩ_card, hvalid4, hfiber_card ∅ (Finset.empty_subset _) (by
      rw [hdeg_τσ ∅ (Finset.empty_subset _), hτv0]; exact ⟨0, by simp⟩)]
  · -- Part 2: Edge `e_uv` exists with `e_uv ∉ τ` → `2 * |iso| = |Ω|`.
    intro e_uv he_uv hnotτ
    have he_in : e_uv ∈ incidentEdges B v ∩ incidentEdges B u := by
      rcases he_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩⟩
    have hinter_eq : incidentEdges B v ∩ incidentEdges B u = {e_uv} := by
      have hsub : {e_uv} ⊆ incidentEdges B v ∩ incidentEdges B u := Finset.singleton_subset_iff.mpr he_in
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; exact huv_inter_le1)).symm
    have hτv0 : τ ∩ incidentEdges B v = ∅ := by
      ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro heτ hev
      have hmem : e ∈ ({e_uv} : Finset E) := hinter_eq ▸ Finset.mem_inter.mpr ⟨hev, hτ_sub heτ⟩
      exact hnotτ (Finset.mem_singleton.mp hmem ▸ heτ)
    have hEv2 : E_v.card = 2 := by rw [hinter_eq, Finset.card_singleton] at hEv_card; omega
    have hvalid2 : validSig.card = 2 := by
      have hv_eq : validSig = E_v.powerset.filter fun σ => Even σ.card := by
        ext σ; simp only [validSig, Finset.mem_filter]
        refine and_congr_right fun hσ => ?_
        rw [hdeg_τσ σ (Finset.mem_powerset.mp hσ), hτv0, Finset.card_empty, zero_add]
      rw [hv_eq, hcard_even_2 E_v hEv2]
    have hiso_eq : (Ω.filter fun U => B.deg U v = 0) = Ω.filter fun U => U ∩ E_v = ∅ := by
      ext U
      simp only [Finset.mem_filter]
      refine and_congr_right fun hUΩ => ?_
      have hUτ := (Finset.mem_filter.mp hUΩ).2
      constructor
      · intro h0
        ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro heU heEv
        have hpos : 0 < B.deg U v :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heU, (Finset.mem_filter.mp (Finset.mem_sdiff.mp heEv).1).2⟩⟩
        omega
      · intro hemp
        apply Finset.card_eq_zero.mpr
        ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro heU hinc
        have hev : e ∈ incidentEdges B v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
        by_cases heu : e ∈ incidentEdges B u
        · have heτ : e ∈ τ := hUτ ▸ Finset.mem_inter.mpr ⟨heU, heu⟩
          exact Finset.notMem_empty e (hτv0 ▸ Finset.mem_inter.mpr ⟨heτ, hev⟩)
        · exact Finset.notMem_empty e (hemp ▸ Finset.mem_inter.mpr ⟨heU, Finset.mem_sdiff.mpr ⟨hev, heu⟩⟩)
    rw [hiso_eq, hΩ_card, hvalid2, hfiber_card ∅ (Finset.empty_subset _) (by
      rw [hdeg_τσ ∅ (Finset.empty_subset _), hτv0]; exact ⟨0, by simp⟩)]
  · -- Part 3: Edge `e_uv` exists with `e_uv ∈ τ` → `|iso| = 0`.
    intro e_uv he_uv hinτ
    apply Finset.card_eq_zero.mpr
    ext U
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hUΩ h0
    have hUτ := (Finset.mem_filter.mp hUΩ).2
    have heU : e_uv ∈ U := (Finset.mem_inter.mp (hUτ.symm ▸ hinτ)).1
    have hincv : B.u e_uv = v ∨ B.v e_uv = v := by
      rcases he_uv with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
    have hpos : 0 < B.deg U v := Finset.card_pos.mpr ⟨e_uv, Finset.mem_filter.mpr ⟨heU, hincv⟩⟩
    omega

/-- **Lemma 10.3 (Inherited Switch Bound, `lem:inherited`):**
In a minimal cubic block `B` (`|V| ≥ 4`) with cap `u : V`, let `π : V → P` be a connected
partition where `{u}` is a singleton part (`∀ x, π x = π u → x = u`).
Let `D_u` be the factor circuit through `u`, and let `T_u = B.projEdges π D_u` be its projected
closed trail in `J = B.quotientGraph π` with `t` light vertices `L_u` (including `π u`, each
light vertex being a singleton part in `B`) and `s` heavy visits (`T_u.card = t + s`, `t ≥ 1`,
`t + s ≥ 2`, and `s = 0 → t ≥ 4`).
For EVERY even trace `τ ⊆ incidentEdges B u` (`Even τ.card`), letting
`Ω_τ = (B.coset ∅).filter (fun U => U ∩ incidentEdges B u = τ)`, the conditional expected
increase in `J.ell` from toggling `T_u` is at most `(t : ℚ)/2 + (s : ℚ) - 1/2`:
`(∑ U ∈ Ω_τ, ((J.ell (symmDiff (B.projEdges π U) T_u) : ℚ) - (J.ell (B.projEdges π U) : ℚ))) / Ω_τ.card ≤ t/2 + s - 1/2`. -/
theorem inherited_switch_bound {P : Type*} [Fintype P] [DecidableEq P]
    (B : Coset.Multigraph V E)
    (hmin : IsMinimalCubicBlock B) (hV4 : 4 ≤ Fintype.card V)
    (u : V) (π : V → P) (hu_sing : ∀ x : V, π x = π u → x = u)
    (D_u : Finset E) (hDu_deg_u : B.deg D_u u = 2)
    (hTu_closed : IsClosedTrail (B.quotientGraph π) (B.projEdges π D_u))
    (L_u : Finset P) (t s : ℕ)
    (hLu_u : π u ∈ L_u) (hLu_card : L_u.card = t) (hTu_card : (B.projEdges π D_u).card = t + s)
    (hLu_sing : ∀ q ∈ L_u, ∃ v : V, π v = q ∧ (∀ x : V, π x = q → x = v) ∧
      (B.quotientGraph π).deg (B.projEdges π D_u) q = 2)
    (hs0_t4 : s = 0 → 4 ≤ t)
    (τ : Finset E) (hτ_sub : τ ⊆ incidentEdges B u) (hτ_even : Even τ.card) :
    let J := B.quotientGraph π
    let T_u := B.projEdges π D_u
    let Ω := (B.coset ∅).filter fun U => U ∩ incidentEdges B u = τ
    (∑ U ∈ Ω, ((J.ell (symmDiff (B.projEdges π U) T_u) : ℚ) - (J.ell (B.projEdges π U) : ℚ))) /
      (Ω.card : ℚ) ≤ (t : ℚ) / 2 + (s : ℚ) - 1 / 2 := by
  intro J T_u Ω
  -- Choose another vertex `v₀ ≠ u` to establish `Ω.Nonempty` (exists since `|V| ≥ 4`).
  obtain ⟨v₀, hv₀ne⟩ := exists_ne_of_regular_three hmin.2.1 u
  have hΩ_ne : Ω.Nonempty := (light_isolation_prob_given_cap_trace B hmin hV4 hv₀ne.symm τ hτ_sub hτ_even).1
  have hΩ_pos : (0 : ℚ) < (Ω.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ_ne)
  -- For every `U ∈ Ω`, `B.projEdges π U ∈ J.coset ∅`, and for any singleton part `q = π v`,
  -- `J.deg (B.projEdges π U) q = 0 ↔ B.deg U v = 0`!
  have hdeg_sing : ∀ (U : Finset E) (q : P) (v : V), π v = q → (∀ x : V, π x = q → x = v) →
      (J.deg (B.projEdges π U) q = 0 ↔ B.deg U v = 0) := by
    intro U q v hπv hsing
    constructor
    · intro h0
      apply Finset.card_eq_zero.mpr
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heU hinc
      have hcross : π (B.u e) ≠ π (B.v e) := by
        intro heq
        rcases hinc with rfl | rfl
        · have hv_eq : B.v e = B.u e := hsing (B.v e) (heq.symm.trans hπv)
          exact B.loopless e hv_eq.symm
        · have hu_eq : B.u e = B.v e := hsing (B.u e) (heq.trans hπv)
          exact B.loopless e hu_eq
      have hincJ : J.u ⟨e, hcross⟩ = q ∨ J.v ⟨e, hcross⟩ = q := by
        rcases hinc with h1 | h2
        · exact Or.inl (by change π (B.u e) = q; rw [h1, hπv])
        · exact Or.inr (by change π (B.v e) = q; rw [h2, hπv])
      have hpos : 0 < J.deg (B.projEdges π U) q :=
        Finset.card_pos.mpr ⟨⟨e, hcross⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heU⟩, hincJ⟩⟩
      omega
    · intro h0
      apply Finset.card_eq_zero.mpr
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heproj hincJ
      have heU : e.1 ∈ U := (Finset.mem_filter.mp heproj).2
      have hincB : B.u e.1 = v ∨ B.v e.1 = v := by
        rcases hincJ with h1 | h2
        · exact Or.inl (hsing (B.u e.1) h1)
        · exact Or.inr (hsing (B.v e.1) h2)
      have hpos : 0 < B.deg U v := Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨heU, hincB⟩⟩
      omega
  -- Pointwise Lemma 9.2 upper bound on increase `ell(A') - ell(A)` for each `U ∈ Ω`:
  let isoL : Finset E → Finset P := fun U =>
    L_u.filter fun q => J.deg (B.projEdges π U) q = 0
  have hpt : ∀ U ∈ Ω,
      (J.ell (symmDiff (B.projEdges π U) T_u) : ℚ) - (J.ell (B.projEdges π U) : ℚ) ≤
      (t : ℚ) + (s : ℚ) - 2 * ((isoL U).card : ℚ) -
      (if (B.projEdges π U ∩ T_u).Nonempty then 2 else 0) +
      (if (isoL U).card = t + s then 2 else 0) := by
    intro U hUΩ
    have hUev : U ∈ B.coset ∅ := (Finset.mem_filter.mp hUΩ).1
    have hA₀ev : B.projEdges π U ∈ J.coset ∅ := B.projEdges_mem_coset_empty π hUev
    have hg := trail_toggle_gain J hA₀ev hTu_closed (isoL U) (fun q hq => by
      obtain ⟨hqL, hqiso⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, _, _, hdeg2⟩ := hLu_sing q hqL
      exact ⟨hdeg2, hqiso⟩)
    rw [hTu_card] at hg
    have hgQ : ((J.ell (B.projEdges π U) : ℚ) - (J.ell (symmDiff (B.projEdges π U) T_u) : ℚ)) ≥
        2 * ((isoL U).card : ℚ) - ((t : ℚ) + (s : ℚ)) +
        (if (B.projEdges π U ∩ T_u).Nonempty then (2 : ℚ) else 0) -
        (if (isoL U).card = t + s then (2 : ℚ) else 0) := by
      have hcast : ((2 * ((isoL U).card : ℤ) - ((t + s : ℕ) : ℤ) +
          (if (B.projEdges π U ∩ T_u).Nonempty then (2 : ℤ) else 0) -
          (if (isoL U).card = t + s then (2 : ℤ) else 0)) : ℚ) ≤
          (((J.ell (B.projEdges π U) : ℤ) - (J.ell (symmDiff (B.projEdges π U) T_u) : ℤ)) : ℚ) := by
        exact_mod_cast hg
      push_cast at hcast
      split_ifs at hcast ⊢ <;> linarith
    linarith
  -- Helper: sum of `|isoL U|` over `Ω` = `∑ q ∈ L_u, |{U ∈ Ω : deg (proj U) q = 0}|`!
  have hsum_iso : (∑ U ∈ Ω, ((isoL U).card : ℚ)) =
      ∑ q ∈ L_u, ((Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card : ℚ) := by
    have hnat : ∑ U ∈ Ω, (isoL U).card =
        ∑ q ∈ L_u, (Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card := by
      calc ∑ U ∈ Ω, (isoL U).card
          = ∑ U ∈ Ω, ∑ q ∈ L_u, if J.deg (B.projEdges π U) q = 0 then 1 else 0 :=
            Finset.sum_congr rfl fun U _ => Finset.card_filter _ _
        _ = ∑ q ∈ L_u, ∑ U ∈ Ω, if J.deg (B.projEdges π U) q = 0 then 1 else 0 := Finset.sum_comm
        _ = ∑ q ∈ L_u, (Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card :=
            Finset.sum_congr rfl fun q _ => (Finset.card_filter _ _).symm
    exact_mod_cast hnat
  -- Helper: every `q ∈ L_u` with `q ≠ π u` and no `τ`-edge to `u` has isolation count `≥ Ω.card / 4`!
  have hq_iso_ge : ∀ q ∈ L_u, q ≠ π u →
      (∀ e ∈ τ, ¬ (π (B.u e) = q ∨ π (B.v e) = q)) →
      (Ω.card : ℚ) / 4 ≤ ((Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card : ℚ) := by
    intro q hqL hqne hnoτ
    obtain ⟨v, hπv, hsing, _⟩ := hLu_sing q hqL
    have huv : u ≠ v := fun h => hqne (hπv ▸ congrArg π h.symm)
    have hfilt_eq : (Ω.filter fun U => J.deg (B.projEdges π U) q = 0) =
        Ω.filter fun U => B.deg U v = 0 := by
      ext U; simp only [Finset.mem_filter]; exact and_congr_right fun _ => hdeg_sing U q v hπv hsing
    rw [hfilt_eq]
    have hprob := light_isolation_prob_given_cap_trace B hmin hV4 huv τ hτ_sub hτ_even
    by_cases hex : ∃ e_uv : E, (B.u e_uv = u ∧ B.v e_uv = v) ∨ (B.u e_uv = v ∧ B.v e_uv = u)
    · obtain ⟨e_uv, he_uv⟩ := hex
      have hnotτ : e_uv ∉ τ := fun h => by
        apply hnoτ e_uv h
        rcases he_uv with ⟨_, hv⟩ | ⟨hu, _⟩
        · exact Or.inr (hv.symm ▸ hπv)
        · exact Or.inl (hu.symm ▸ hπv)
      have h2 : (2 : ℚ) * ((Ω.filter fun U => B.deg U v = 0).card : ℚ) = (Ω.card : ℚ) := by
        exact_mod_cast hprob.2.2.1 e_uv he_uv hnotτ
      linarith
    · have hnoedge : ∀ e : E, ¬ ((B.u e = u ∧ B.v e = v) ∨ (B.u e = v ∧ B.v e = u)) :=
        fun e h => hex ⟨e, h⟩
      have h4 : (4 : ℚ) * ((Ω.filter fun U => B.deg U v = 0).card : ℚ) = (Ω.card : ℚ) := by
        exact_mod_cast hprob.2.1 hnoedge
      linarith
  -- Now split into the 3 cases of Lemma 10.3!
  by_cases hτ0 : τ = ∅
  · -- `τ = ∅`: `π u` is isolated in EVERY `U ∈ Ω`, and NO `q ∈ L_u` has a `τ`-edge to `u`!
    have hu_iso : ∀ U ∈ Ω, J.deg (B.projEdges π U) (π u) = 0 := by
      intro U hUΩ
      rw [hdeg_sing U (π u) u rfl hu_sing]
      have hUτ := (Finset.mem_filter.mp hUΩ).2
      rw [hτ0] at hUτ
      apply Finset.card_eq_zero.mpr
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heU hinc
      exact Finset.notMem_empty e
        (hUτ ▸ Finset.mem_inter.mpr ⟨heU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩⟩)
    by_cases hs0 : s = 0
    · -- **Case 3: `τ = ∅` and `s = 0`** (`t ≥ 4`, whole circuit `D_u` is visible!).
      have ht4 : 4 ≤ t := hs0_t4 hs0
      -- `u` has TWO distinct `D_u`-incident edges `e₁, e₂`, giving two distinct neighbors `q₁, q₂ ∈ L_u \ {π u}`
      -- each with isolation probability EXACT `1/2`!
      have hDu_u_card : (D_u.filter fun e => B.u e = u ∨ B.v e = u).card = 2 := hDu_deg_u
      obtain ⟨e₁, e₂, he12, hDu_u_eq⟩ := Finset.card_eq_two.mp hDu_u_card
      have he₁_mem : e₁ ∈ D_u.filter fun e => B.u e = u ∨ B.v e = u := by rw [hDu_u_eq]; simp
      have he₂_mem : e₂ ∈ D_u.filter fun e => B.u e = u ∨ B.v e = u := by rw [hDu_u_eq]; simp
      let v₁ : V := if B.u e₁ = u then B.v e₁ else B.u e₁
      let v₂ : V := if B.u e₂ = u then B.v e₂ else B.u e₂
      have he₁_conn : (B.u e₁ = u ∧ B.v e₁ = v₁) ∨ (B.u e₁ = v₁ ∧ B.v e₁ = u) := by
        dsimp only [v₁]; rcases (Finset.mem_filter.mp he₁_mem).2 with h | h
        · simp [h]
        · by_cases hu : B.u e₁ = u
          · exact absurd (hu.trans h.symm) (B.loopless e₁)
          · simp [hu, h]
      have he₂_conn : (B.u e₂ = u ∧ B.v e₂ = v₂) ∨ (B.u e₂ = v₂ ∧ B.v e₂ = u) := by
        dsimp only [v₂]; rcases (Finset.mem_filter.mp he₂_mem).2 with h | h
        · simp [h]
        · by_cases hu : B.u e₂ = u
          · exact absurd (hu.trans h.symm) (B.loopless e₂)
          · simp [hu, h]
      have hv₁_ne_u : u ≠ v₁ := by
        rcases he₁_conn with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun h => B.loopless e₁ (h1.trans (h.trans h2.symm))
        · exact fun h => B.loopless e₁ (h1.trans (h.symm.trans h2.symm))
      have hv₂_ne_u : u ≠ v₂ := by
        rcases he₂_conn with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun h => B.loopless e₂ (h1.trans (h.trans h2.symm))
        · exact fun h => B.loopless e₂ (h1.trans (h.symm.trans h2.symm))
      have hv₁_ne_v₂ : v₁ ≠ v₂ := by
        intro h
        apply he12
        apply minimal_block_simple B hmin hV4
        rw [h] at he₁_conn
        rcases he₁_conn with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases he₂_conn with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩
        · exact Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩
        · exact Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩
        · exact Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩
      -- Since `s = 0`, EVERY vertex incident to `T_u` lies in `L_u` (by handshaking on `T_u`)!
      have hhs_Tu : ∑ q : P, J.deg T_u q = 2 * T_u.card := by
        have h := J.sum_deg_eq_two_mul_in_add_cut T_u Finset.univ
        have h1 : (T_u.filter fun e => J.u e ∈ (Finset.univ : Finset P) ∧
            J.v e ∈ (Finset.univ : Finset P)) = T_u := by ext e; simp
        have h2 : (T_u.filter fun e =>
            (J.u e ∈ (Finset.univ : Finset P) ∧ J.v e ∉ (Finset.univ : Finset P)) ∨
            (J.u e ∉ (Finset.univ : Finset P) ∧ J.v e ∈ (Finset.univ : Finset P))) = ∅ := by ext e; simp
        rw [h1, h2, Finset.card_empty, add_zero] at h
        exact h
      have hsum_Lu : ∑ q ∈ L_u, J.deg T_u q = 2 * t := by
        calc ∑ q ∈ L_u, J.deg T_u q = ∑ _q ∈ L_u, 2 := Finset.sum_congr rfl fun q hq => (hLu_sing q hq).choose_spec.2.2
          _ = 2 * t := by rw [Finset.sum_const, smul_eq_mul, hLu_card, mul_comm]
      have hT_all_Lu : ∀ q : P, 0 < J.deg T_u q → q ∈ L_u := by
        intro q hpos
        by_contra hnot
        have hsplit : ∑ x : P, J.deg T_u x =
            (∑ x ∈ L_u, J.deg T_u x) + ∑ x ∈ Finset.univ \ L_u, J.deg T_u x := by
          rw [← Finset.sum_union Finset.disjoint_sdiff]; congr 1; ext x; simp
        have hTu_t : T_u.card = t := by dsimp only [T_u]; omega
        have hrest0 : ∑ x ∈ Finset.univ \ L_u, J.deg T_u x = 0 := by omega
        have hq0 := (Finset.sum_eq_zero_iff.mp hrest0) q (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        omega
      -- Both `π v₁` and `π v₂` lie in `L_u`, are distinct from `π u` and from each other!
      have hcross1 : π (B.u e₁) ≠ π (B.v e₁) := by
        intro h; rcases he₁_conn with ⟨a1, b1⟩ | ⟨a1, b1⟩
        · exact hv₁_ne_u (hu_sing v₁ (b1 ▸ a1 ▸ h.symm)).symm
        · exact hv₁_ne_u (hu_sing v₁ (a1 ▸ b1 ▸ h)).symm
      have hcross2 : π (B.u e₂) ≠ π (B.v e₂) := by
        intro h; rcases he₂_conn with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact hv₂_ne_u (hu_sing v₂ (b2 ▸ a2 ▸ h.symm)).symm
        · exact hv₂_ne_u (hu_sing v₂ (a2 ▸ b2 ▸ h)).symm
      have hq₁_Lu : π v₁ ∈ L_u := hT_all_Lu (π v₁) (Finset.card_pos.mpr ⟨⟨e₁, hcross1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he₁_mem).1⟩,
          by rcases he₁_conn with ⟨_, b1⟩ | ⟨a1, _⟩
             · exact Or.inr (congrArg π b1)
             · exact Or.inl (congrArg π a1)⟩⟩)
      have hq₂_Lu : π v₂ ∈ L_u := hT_all_Lu (π v₂) (Finset.card_pos.mpr ⟨⟨e₂, hcross2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he₂_mem).1⟩,
          by rcases he₂_conn with ⟨_, b2⟩ | ⟨a2, _⟩
             · exact Or.inr (congrArg π b2)
             · exact Or.inl (congrArg π a2)⟩⟩)
      have hq₁_sing : ∀ x, π x = π v₁ → x = v₁ := by
        obtain ⟨v', hπv', hsing', _⟩ := hLu_sing (π v₁) hq₁_Lu
        have hv1eq : v₁ = v' := hsing' v₁ rfl
        exact hv1eq ▸ hsing'
      have hq₂_sing : ∀ x, π x = π v₂ → x = v₂ := by
        obtain ⟨v', hπv', hsing', _⟩ := hLu_sing (π v₂) hq₂_Lu
        have hv2eq : v₂ = v' := hsing' v₂ rfl
        exact hv2eq ▸ hsing'
      have hq₁_ne_u : π v₁ ≠ π u := fun h => hv₁_ne_u (hu_sing v₁ h).symm
      have hq₂_ne_u : π v₂ ≠ π u := fun h => hv₂_ne_u (hu_sing v₂ h).symm
      have hq₁_ne_q₂ : π v₁ ≠ π v₂ := fun h => hv₁_ne_v₂ (hq₂_sing v₁ h)
      -- Exact isolation probabilities `1/2` for `π v₁` and `π v₂`!
      have hiso1 : (2 : ℚ) * ((Ω.filter fun U => J.deg (B.projEdges π U) (π v₁) = 0).card : ℚ) =
          (Ω.card : ℚ) := by
        have hfeq : (Ω.filter fun U => J.deg (B.projEdges π U) (π v₁) = 0) =
            Ω.filter fun U => B.deg U v₁ = 0 := by
          ext U; simp only [Finset.mem_filter]; exact and_congr_right fun _ => hdeg_sing U (π v₁) v₁ rfl hq₁_sing
        rw [hfeq]
        exact_mod_cast (light_isolation_prob_given_cap_trace B hmin hV4 hv₁_ne_u τ hτ_sub hτ_even).2.2.1
          e₁ he₁_conn (by simp [hτ0])
      have hiso2 : (2 : ℚ) * ((Ω.filter fun U => J.deg (B.projEdges π U) (π v₂) = 0).card : ℚ) =
          (Ω.card : ℚ) := by
        have hfeq : (Ω.filter fun U => J.deg (B.projEdges π U) (π v₂) = 0) =
            Ω.filter fun U => B.deg U v₂ = 0 := by
          ext U; simp only [Finset.mem_filter]; exact and_congr_right fun _ => hdeg_sing U (π v₂) v₂ rfl hq₂_sing
        rw [hfeq]
        exact_mod_cast (light_isolation_prob_given_cap_trace B hmin hV4 hv₂_ne_u τ hτ_sub hτ_even).2.2.1
          e₂ he₂_conn (by simp [hτ0])
      -- Sum of isolation counts `≥ (2 + (t - 3)/4) * |Ω|`!
      let S3 : Finset P := {π u, π v₁, π v₂}
      have hS3_sub : S3 ⊆ L_u := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hLu_u
        · rcases Finset.mem_insert.mp hq' with rfl | hq''
          · exact hq₁_Lu
          · rw [Finset.mem_singleton.mp hq'']; exact hq₂_Lu
      have hS3_card : S3.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hq₁_ne_q₂]
        simp [hq₁_ne_u.symm, hq₂_ne_u.symm]
      have hsum_iso_ge : (2 + ((t : ℚ) - 3) / 4) * (Ω.card : ℚ) ≤
          ∑ U ∈ Ω, ((isoL U).card : ℚ) := by
        rw [hsum_iso]
        have hsplit : ∑ q ∈ L_u, ((Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card : ℚ) =
            (∑ q ∈ S3, ((Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card : ℚ)) +
            (∑ q ∈ L_u \ S3, ((Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card : ℚ)) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS3_sub]
        rw [hsplit]
        have hS3_sum : ∑ q ∈ S3, ((Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card : ℚ) =
            2 * (Ω.card : ℚ) := by
          rw [Finset.sum_insert (by simp [hq₁_ne_u.symm, hq₂_ne_u.symm]),
              Finset.sum_pair hq₁_ne_q₂]
          have hu_all : (Ω.filter fun U => J.deg (B.projEdges π U) (π u) = 0) = Ω :=
            Finset.filter_true_of_mem hu_iso
          rw [hu_all]
          linarith
        have hrest_ge : ((t : ℚ) - 3) / 4 * (Ω.card : ℚ) ≤
            ∑ q ∈ L_u \ S3, ((Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card : ℚ) := by
          have hcard_rest : (L_u \ S3).card = t - 3 := by
            rw [Finset.card_sdiff_of_subset hS3_sub, hLu_card, hS3_card]
          calc ((t : ℚ) - 3) / 4 * (Ω.card : ℚ)
              = ((L_u \ S3).card : ℚ) * ((Ω.card : ℚ) / 4) := by
                rw [hcard_rest, Nat.cast_sub (by omega : 3 ≤ t)]; push_cast; ring
            _ = ∑ _q ∈ L_u \ S3, ((Ω.card : ℚ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum fun q hq => by
                have hqL := (Finset.mem_sdiff.mp hq).1
                have hqnotS := (Finset.mem_sdiff.mp hq).2
                have hqneu : q ≠ π u := fun h => hqnotS (h ▸ by simp [S3])
                exact hq_iso_ge q hqL hqneu (by simp [hτ0])
        linarith
      -- Indicator terms: `-2*1_{i>0} + 2*1_{Z=t} ≤ 4*1_{i=0} - 2`, and `i = 0 → v₁ isolated`,
      -- so `E[4*1_{i=0} - 2] ≤ 4*(1/2) - 2 = 0`!
      have hind_pt : ∀ U ∈ Ω,
          -(if (B.projEdges π U ∩ T_u).Nonempty then (2 : ℚ) else 0) +
           (if (isoL U).card = t + s then (2 : ℚ) else 0) ≤
          (if J.deg (B.projEdges π U) (π v₁) = 0 then (4 : ℚ) else 0) - 2 := by
        intro U hUΩ
        by_cases hi : (B.projEdges π U ∩ T_u).Nonempty
        · -- If `i > 0`, then some edge of `T_u` is in `proj U`, so its endpoint in `L_u` is NOT isolated,
          -- hence `(isoL U).card < t = t + s`!
          obtain ⟨e, he⟩ := hi
          obtain ⟨heU, heT⟩ := Finset.mem_inter.mp he
          have hu_Lu : J.u e ∈ L_u := hT_all_Lu (J.u e)
            (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heT, Or.inl rfl⟩⟩)
          have hu_notiso : J.u e ∉ isoL U := by
            intro h
            have h0 := (Finset.mem_filter.mp h).2
            have hpos : 0 < J.deg (B.projEdges π U) (J.u e) :=
              Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heU, Or.inl rfl⟩⟩
            omega
          have hlt : (isoL U).card < t + s := by
            have hss : isoL U ⊂ L_u := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.filter_subset _ _, fun h => hu_notiso (h ▸ hu_Lu)⟩
            have := Finset.card_lt_card hss
            omega
          simp only [show (B.projEdges π U ∩ T_u).Nonempty from ⟨e, he⟩,
            show (isoL U).card ≠ t + s by omega, ↓reduceIte]
          split_ifs <;> norm_num
        · -- If `i = 0`, then `U` has NO edge in `T_u`, and since `π v₁` has degree 3 in `B`
          -- with 2 edges in `D_u` (which are in `T_u`!), `B.deg U v₁` is even and `≤ 1`, so `= 0`!
          have hv₁_iso : J.deg (B.projEdges π U) (π v₁) = 0 := by
            rw [hdeg_sing U (π v₁) v₁ rfl hq₁_sing]
            -- All edges of `D_u` incident to `v₁` cross `π`, so none is in `U`!
            have hUev := (Finset.mem_filter.mp hUΩ).1
            have hD_v1_card : (D_u.filter fun e => B.u e = v₁ ∨ B.v e = v₁).card = 2 := by
              have hdegJ : J.deg T_u (π v₁) = 2 := (hLu_sing (π v₁) hq₁_Lu).choose_spec.2.2
              dsimp only [J, T_u] at hdegJ
              unfold Coset.Multigraph.deg at hdegJ
              rw [← hdegJ]
              apply Finset.card_bij (fun e he => ⟨e, by
                have hinc := (Finset.mem_filter.mp he).2
                intro heq
                rcases hinc with h1 | h2
                · rw [h1] at heq; exact B.loopless e (h1.trans (hq₁_sing (B.v e) heq.symm).symm)
                · rw [h2] at heq; exact B.loopless e ((hq₁_sing (B.u e) heq).trans h2.symm)⟩)
              · intro e he
                obtain ⟨heD, hinc⟩ := Finset.mem_filter.mp he
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heD⟩, ?_⟩
                rcases hinc with h1 | h2
                · exact Or.inl (congrArg π h1)
                · exact Or.inr (congrArg π h2)
              · intro _ _ _ _ h; exact congrArg Subtype.val h
              · intro e he
                obtain ⟨heT, hincJ⟩ := Finset.mem_filter.mp he
                refine ⟨e.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heT).2, ?_⟩, rfl⟩
                rcases hincJ with h1 | h2
                · exact Or.inl (hq₁_sing (B.u e.1) h1)
                · exact Or.inr (hq₁_sing (B.v e.1) h2)
            have hdisj_U_Dv1 : Disjoint (U.filter fun e => B.u e = v₁ ∨ B.v e = v₁)
                (D_u.filter fun e => B.u e = v₁ ∨ B.v e = v₁) := by
              rw [Finset.disjoint_left]
              intro e heU heD
              have hinc := (Finset.mem_filter.mp heU).2
              have hcross : π (B.u e) ≠ π (B.v e) := by
                intro heq
                rcases hinc with h1 | h2
                · rw [h1] at heq; exact B.loopless e (h1.trans (hq₁_sing (B.v e) heq.symm).symm)
                · rw [h2] at heq; exact B.loopless e ((hq₁_sing (B.u e) heq).trans h2.symm)
              exact hi ⟨⟨e, hcross⟩, Finset.mem_inter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heU).1⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heD).1⟩⟩⟩
            have hsub3 : (U.filter fun e => B.u e = v₁ ∨ B.v e = v₁) ∪
                (D_u.filter fun e => B.u e = v₁ ∨ B.v e = v₁) ⊆ incidentEdges B v₁ := by
              intro e he
              rcases Finset.mem_union.mp he with h | h <;>
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
            have hle3 : B.deg U v₁ + 2 ≤ 3 := by
              have h1 := Finset.card_le_card hsub3
              rw [Finset.card_union_of_disjoint hdisj_U_Dv1, hD_v1_card] at h1
              have hdeg3 : (incidentEdges B v₁).card = 3 := hmin.2.1 v₁
              unfold Coset.Multigraph.deg; omega
            have hev_U : Even (B.deg U v₁) := by
              by_contra hnot
              have hmem := (B.mem_boundary U v₁).mpr (Nat.not_even_iff_odd.mp hnot)
              rw [(Finset.mem_filter.mp hUev).2] at hmem
              exact Finset.notMem_empty _ hmem
            rcases hev_U with ⟨k, hk⟩
            omega
          simp only [hi, hv₁_iso, ↓reduceIte]
          split_ifs <;> norm_num
      have hsum_le : ∑ U ∈ Ω, ((J.ell (symmDiff (B.projEdges π U) T_u) : ℚ) - (J.ell (B.projEdges π U) : ℚ)) ≤
          ((t : ℚ) + (s : ℚ)) * (Ω.card : ℚ) - 2 * ∑ U ∈ Ω, ((isoL U).card : ℚ) +
          (4 * ((Ω.filter fun U => J.deg (B.projEdges π U) (π v₁) = 0).card : ℚ) - 2 * (Ω.card : ℚ)) := by
        have hcomb : ∀ U ∈ Ω,
            (J.ell (symmDiff (B.projEdges π U) T_u) : ℚ) - (J.ell (B.projEdges π U) : ℚ) ≤
            ((t : ℚ) + (s : ℚ) - 2 * ((isoL U).card : ℚ)) +
            ((if J.deg (B.projEdges π U) (π v₁) = 0 then (4 : ℚ) else 0) - 2) :=
          fun U hU => by linarith [hpt U hU, hind_pt U hU]
        calc ∑ U ∈ Ω, ((J.ell (symmDiff (B.projEdges π U) T_u) : ℚ) - (J.ell (B.projEdges π U) : ℚ))
            ≤ ∑ U ∈ Ω, (((t : ℚ) + (s : ℚ) - 2 * ((isoL U).card : ℚ)) +
                ((if J.deg (B.projEdges π U) (π v₁) = 0 then (4 : ℚ) else 0) - 2)) :=
              Finset.sum_le_sum hcomb
          _ = ((t : ℚ) + (s : ℚ)) * (Ω.card : ℚ) - 2 * (∑ U ∈ Ω, ((isoL U).card : ℚ)) +
              (4 * ((Ω.filter fun U => J.deg (B.projEdges π U) (π v₁) = 0).card : ℚ) - 2 * (Ω.card : ℚ)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                nsmul_eq_mul, ← Finset.mul_sum]
              have h4 : ∑ U ∈ Ω, (if J.deg (B.projEdges π U) (π v₁) = 0 then (4 : ℚ) else 0) =
                  4 * ((Ω.filter fun U => J.deg (B.projEdges π U) (π v₁) = 0).card : ℚ) := by
                rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro U _; split_ifs <;> norm_num
              rw [h4]; ring
      rw [div_le_iff₀ hΩ_pos]
      rw [hs0, Nat.cast_zero] at hsum_le ⊢
      nlinarith
    · -- **Case 2: `τ = ∅` and `s > 0`**: `u` isolated (`1`), every other light `≥ 1/4`, `Z < t + s`!
      have hs_pos : 1 ≤ s := by omega
      have hsum_iso_ge : (1 + ((t : ℚ) - 1) / 4) * (Ω.card : ℚ) ≤
          ∑ U ∈ Ω, ((isoL U).card : ℚ) := by
        rw [hsum_iso, ← Finset.add_sum_erase _ _ hLu_u]
        have hu_all : (Ω.filter fun U => J.deg (B.projEdges π U) (π u) = 0) = Ω :=
          Finset.filter_true_of_mem hu_iso
        rw [hu_all]
        have hrest_ge : ((t : ℚ) - 1) / 4 * (Ω.card : ℚ) ≤
            ∑ q ∈ L_u.erase (π u), ((Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card : ℚ) := by
          have ht1 : 1 ≤ t := by
            rw [← hLu_card]; exact Finset.card_pos.mpr ⟨π u, hLu_u⟩
          have hcard_er : (L_u.erase (π u)).card = t - 1 := by
            rw [Finset.card_erase_of_mem hLu_u, hLu_card]
          calc ((t : ℚ) - 1) / 4 * (Ω.card : ℚ)
              = ((L_u.erase (π u)).card : ℚ) * ((Ω.card : ℚ) / 4) := by
                rw [hcard_er, Nat.cast_sub ht1]; push_cast; ring
            _ = ∑ _q ∈ L_u.erase (π u), ((Ω.card : ℚ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum fun q hq =>
                hq_iso_ge q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1 (by simp [hτ0])
        linarith
      have hsum_le : ∑ U ∈ Ω, ((J.ell (symmDiff (B.projEdges π U) T_u) : ℚ) - (J.ell (B.projEdges π U) : ℚ)) ≤
          ((t : ℚ) + (s : ℚ)) * (Ω.card : ℚ) - 2 * ∑ U ∈ Ω, ((isoL U).card : ℚ) := by
        have hpt' : ∀ U ∈ Ω,
            (J.ell (symmDiff (B.projEdges π U) T_u) : ℚ) - (J.ell (B.projEdges π U) : ℚ) ≤
            (t : ℚ) + (s : ℚ) - 2 * ((isoL U).card : ℚ) := by
          intro U hU
          have h := hpt U hU
          have hlt : (isoL U).card ≠ t + s := by
            have hle : (isoL U).card ≤ t := (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hLu_card)
            omega
          rw [ite_eq_right hlt] at h
          split_ifs at h <;> linarith
        calc ∑ U ∈ Ω, ((J.ell (symmDiff (B.projEdges π U) T_u) : ℚ) - (J.ell (B.projEdges π U) : ℚ))
            ≤ ∑ U ∈ Ω, ((t : ℚ) + (s : ℚ) - 2 * ((isoL U).card : ℚ)) := Finset.sum_le_sum hpt'
          _ = ((t : ℚ) + (s : ℚ)) * (Ω.card : ℚ) - 2 * ∑ U ∈ Ω, ((isoL U).card : ℚ) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
      rw [div_le_iff₀ hΩ_pos]
      nlinarith
  · -- **Case 1: `τ ≠ ∅`** (`τ.card = 2`):
    -- For every `U ∈ Ω`, at least 1 edge of `τ` lies in `D_u` (so `i > 0`), and `π u` is NOT isolated (`Z < t + s`).
    have hτ_card2 : τ.card = 2 := by
      have hle3 : τ.card ≤ 3 := (Finset.card_le_card hτ_sub).trans (le_of_eq (hmin.2.1 u))
      have hpos : 0 < τ.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hτ0)
      rcases hτ_even with ⟨k, hk⟩; omega
    have hi_pos : ∀ U ∈ Ω, (B.projEdges π U ∩ T_u).Nonempty := by
      intro U hUΩ
      have hUτ := (Finset.mem_filter.mp hUΩ).2
      -- `τ ⊆ incidentEdges B u` (`card 2`) and `D_u ∩ incidentEdges B u` (`card 2`) inside size-3 `incidentEdges B u` intersect!
      let Du_u := D_u.filter fun e => B.u e = u ∨ B.v e = u
      have hDu_sub : Du_u ⊆ incidentEdges B u :=
        fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      have hinter_ne : (τ ∩ Du_u).Nonempty := by
        apply Finset.card_pos.mp
        have h1 := Finset.card_union_add_card_inter τ Du_u
        have h2 : (τ ∪ Du_u).card ≤ 3 :=
          (Finset.card_le_card (Finset.union_subset hτ_sub hDu_sub)).trans (le_of_eq (hmin.2.1 u))
        have h3 : Du_u.card = 2 := hDu_deg_u
        omega
      obtain ⟨e, he⟩ := hinter_ne
      obtain ⟨heτ, heDu⟩ := Finset.mem_inter.mp he
      have heU : e ∈ U := (Finset.mem_inter.mp (hUτ.symm ▸ heτ)).1
      have heD : e ∈ D_u := (Finset.mem_filter.mp heDu).1
      have hincu : B.u e = u ∨ B.v e = u := (Finset.mem_filter.mp heDu).2
      have hcross : π (B.u e) ≠ π (B.v e) := by
        intro heq
        rcases hincu with h1 | h2
        · exact B.loopless e (h1.trans (hu_sing (B.v e) (heq.symm.trans (congrArg π h1))).symm)
        · exact B.loopless e ((hu_sing (B.u e) (heq.trans (congrArg π h2))).trans h2.symm)
      exact ⟨⟨e, hcross⟩, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heU⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, heD⟩⟩⟩
    have hu_notiso : ∀ U ∈ Ω, π u ∉ isoL U := by
      intro U hUΩ hmem
      have h0 := (Finset.mem_filter.mp hmem).2
      rw [hdeg_sing U (π u) u rfl hu_sing] at h0
      obtain ⟨e, heτ⟩ := Finset.ne_empty_iff_nonempty.mp hτ0
      have hUτ := (Finset.mem_filter.mp hUΩ).2
      have heU : e ∈ U := (Finset.mem_inter.mp (hUτ.symm ▸ heτ)).1
      have hincu : B.u e = u ∨ B.v e = u := (Finset.mem_filter.mp (hτ_sub heτ)).2
      have hpos : 0 < B.deg U u := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heU, hincu⟩⟩
      omega
    -- At most 2 vertices `q ∈ L_u \ {π u}` are endpoints of edges in `τ`!
    let badNbr : Finset P := τ.image (fun e => if B.u e = u then π (B.v e) else π (B.u e))
    have hbad_le2 : badNbr.card ≤ 2 :=
      Finset.card_image_le.trans (le_of_eq hτ_card2)
    let goodL : Finset P := (L_u.erase (π u)) \ badNbr
    have hgood_ge : t - 3 ≤ goodL.card := by
      have ht1 : 1 ≤ t := by rw [← hLu_card]; exact Finset.card_pos.mpr ⟨π u, hLu_u⟩
      have h1 : (L_u.erase (π u)).card = t - 1 := by rw [Finset.card_erase_of_mem hLu_u, hLu_card]
      have h2 := Finset.card_sdiff_add_card_inter (L_u.erase (π u)) badNbr
      have h3 : ((L_u.erase (π u)) ∩ badNbr).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hbad_le2
      dsimp only [goodL]
      omega
    have hsum_iso_ge : ((t - 3 : ℕ) : ℚ) / 4 * (Ω.card : ℚ) ≤
        ∑ U ∈ Ω, ((isoL U).card : ℚ) := by
      rw [hsum_iso]
      have hsub_good : goodL ⊆ L_u :=
        Finset.sdiff_subset.trans (Finset.erase_subset _ _)
      have h1 : ∑ q ∈ goodL, ((Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card : ℚ) ≤
          ∑ q ∈ L_u, ((Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_good (fun _ _ _ => Nat.cast_nonneg _)
      have h2 : (goodL.card : ℚ) * ((Ω.card : ℚ) / 4) ≤
          ∑ q ∈ goodL, ((Ω.filter fun U => J.deg (B.projEdges π U) q = 0).card : ℚ) := by
        calc (goodL.card : ℚ) * ((Ω.card : ℚ) / 4)
            = ∑ _q ∈ goodL, ((Ω.card : ℚ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun q hq => by
              have hqer := (Finset.mem_sdiff.mp hq).1
              have hqnotb := (Finset.mem_sdiff.mp hq).2
              have hqneu : q ≠ π u := (Finset.mem_erase.mp hqer).1
              have hqL : q ∈ L_u := Finset.mem_of_mem_erase hqer
              refine hq_iso_ge q hqL hqneu fun e heτ hincq => ?_
              have hincu : B.u e = u ∨ B.v e = u := (Finset.mem_filter.mp (hτ_sub heτ)).2
              apply hqnotb
              refine Finset.mem_image.mpr ⟨e, heτ, ?_⟩
              rcases hincu with hu | hv
              · simp only [hu, ↓reduceIte]
                rcases hincq with h | h
                · exact absurd (hu ▸ h) hqneu.symm
                · exact h
              · have hne : B.u e ≠ u := fun h => B.loopless e (h.trans hv.symm)
                simp only [hne, ↓reduceIte]
                rcases hincq with h | h
                · exact h
                · exact absurd (hv ▸ h) hqneu.symm
      have hgoodQ : ((t - 3 : ℕ) : ℚ) ≤ (goodL.card : ℚ) := by exact_mod_cast hgood_ge
      nlinarith
    have hsum_le : ∑ U ∈ Ω, ((J.ell (symmDiff (B.projEdges π U) T_u) : ℚ) - (J.ell (B.projEdges π U) : ℚ)) ≤
        ((t : ℚ) + (s : ℚ) - 2) * (Ω.card : ℚ) - 2 * ∑ U ∈ Ω, ((isoL U).card : ℚ) := by
      have hpt' : ∀ U ∈ Ω,
          (J.ell (symmDiff (B.projEdges π U) T_u) : ℚ) - (J.ell (B.projEdges π U) : ℚ) ≤
          (t : ℚ) + (s : ℚ) - 2 - 2 * ((isoL U).card : ℚ) := by
        intro U hU
        have h := hpt U hU
        have hlt : (isoL U).card < t := by
          have hss : isoL U ⊂ L_u := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun heq => hu_notiso U hU (heq ▸ hLu_u)⟩
          have := Finset.card_lt_card hss
          omega
        rw [ite_eq_left (hi_pos U hU), ite_eq_right (by omega : (isoL U).card ≠ t + s)] at h
        linarith
      calc ∑ U ∈ Ω, ((J.ell (symmDiff (B.projEdges π U) T_u) : ℚ) - (J.ell (B.projEdges π U) : ℚ))
          ≤ ∑ U ∈ Ω, ((t : ℚ) + (s : ℚ) - 2 - 2 * ((isoL U).card : ℚ)) := Finset.sum_le_sum hpt'
        _ = ((t : ℚ) + (s : ℚ) - 2) * (Ω.card : ℚ) - 2 * ∑ U ∈ Ω, ((isoL U).card : ℚ) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
    rw [div_le_iff₀ hΩ_pos]
    -- `(t + s - 2) - (t - 3)/2 ≤ t/2 + s - 1/2` for all `t ≥ 1`!
    by_cases ht3 : 3 ≤ t
    · have hsub : ((t - 3 : ℕ) : ℚ) = (t : ℚ) - 3 := by rw [Nat.cast_sub ht3]; norm_num
      rw [hsub] at hsum_iso_ge
      nlinarith
    · have ht2 : (t : ℚ) ≤ 3 := by exact_mod_cast (by omega : t ≤ 3)
      have hsub0 : (0 : ℚ) ≤ ((t - 3 : ℕ) : ℚ) := Nat.cast_nonneg _
      nlinarith

/-- **Expected Inherited-Switch Charge (`eq:cap-charge`):**
Since `(t : ℚ)/2 + s - 1/2 ≥ 0` (for `t ≥ 1`) and the trigger probability is at most `3/50`,
the unconditional expected increase of `ℓ_P` from an inherited toggle is at most
`(3/100) * t + (3/50) * s - 3/100`. -/
theorem inherited_switch_expected_charge_le (t s : ℕ) (ht : 1 ≤ t) (p_trig : ℚ)
    (_hp0 : 0 ≤ p_trig) (hp : p_trig ≤ 3 / 50) :
    p_trig * ((t : ℚ) / 2 + (s : ℚ) - 1 / 2) ≤
      (3 / 100 : ℚ) * (t : ℚ) + (3 / 50 : ℚ) * (s : ℚ) - 3 / 100 := by
  have ht1 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have hs0 : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
  have hnn : (0 : ℚ) ≤ (t : ℚ) / 2 + (s : ℚ) - 1 / 2 := by linarith
  nlinarith

end InheritedSwitch

end CubicTSP.EightNinths
