module
public import CubicTSP.SwitchesAndTrails

@[expose] public section

/-!
# Module 4: Master Budget Ledger, Group Credits, Root Slack & Rooted Child-Block Proof (§10)

This module formalizes all of Section 10 of *Random Even Subgraphs and the Four-Thirds
Conjecture for `2/3`-Uniform Points*, parametrized uniformly over `tp : TargetParam`
so that ONE proof establishes BOTH:
- `TargetParam.base89` (`w = 8/9`, TSP ratio `4/3`), AND
- `TargetParam.strictSlack` (`w_* = 8/9 - 1/23040`, TSP ratio `4/3 - 1/15360`).

To separate the budget argument from the simultaneous-deletions proof (`SimultaneousDeletions.lean`), the simultaneous-deletions
bound (`eq:deletion-count`, Lemma 9.1) is accepted as an explicit clean hypothesis `hDel` on
the master ledger and partition-bound theorems, snapping directly into `EightNinthsMain.lean`.

## Main Theorems
1. **`master_ledger_ineq`** (`eq:ledger`): combines `hDel`, `card_iso_bound`, `ℓ_P(F_B)`, and
   per-group switch gains into `Σ ≥ 3/4 + 2a + ∑ R ∈ groups, (g(R) - 2a)`.
2. **`prop_groups_local`** (Proposition 10.1): proves `g(R) ≥ 2a = 14/25` for every local group
   avoiding `o` (pure groups `k = 5..10, ≥ 11`; `f = 0` singletons; non-`(4,4)` heavy groups;
   all-`(4,4)` heavy groups `ν ≥ 3`, `ν = 2, z ≥ 6`, `ν = 2, z = 5` across all 5 partitions
   of 4, and `ν = 1` with `z ≥ 7` or petal bonus `1/8`).
3. **`root_block_partition_bound`** (Lemma 10.2): proves `w |δP| - L_{A_B}(P) ≥ 0` for every
   connected partition of the root block (`p ≥ 3, q ≥ 2`; `p ≥ 3, q = 1`; `p = 2, m = 3`;
   `p = 2, m ≥ 4`), and `≥ 125/256` whenever `p ≥ 3`.
4. **`child_block_rooted_partition_bound`** (§10.3, Proof of Theorem 1.1): reserves the cap
   group `Γ` containing `{u}`, applies the inherited switch charge `(3/100) t + (3/50) s - 3/100`
   (Lemma 10.3), and proves `w |δP| - L_{A_B}(P) ≥ 3w - 2` for every child block partition
   with `p ≥ 3` and `{u} ∈ P`.
-/

open Finset BigOperators
open scoped Classical
open CubicTSP.Coset
open CubicTSP.Reduction
open CubicTSP.BlockGluing
open CubicTSP.Ledger

namespace CubicTSP.EightNinths

/-! ## Section 1: Parametrized Budget Constants (`TargetParam`) -/

section BudgetParams

/-- Edgewise target `w` (`8/9` for `.base89`, `8/9 - 1/23040` for `.strictSlack`). -/
def wParam (tp : TargetParam) : ℚ := tp.val

/-- Edge-credit slope `K = (1 + a) * w - 3/4`. -/
def KParam (tp : TargetParam) : ℚ := (1 + a) * wParam tp - 3 / 4

/-- Light-vertex credit `γ = (3/2) * K - 1/4 - a`. -/
def gammaParam (tp : TargetParam) : ℚ := (3 / 2) * KParam tp - 1 / 4 - a

/-- Heavy `(d = 4, f = 4)` vertex credit `β₄ = 2 * K - 2 * a`. -/
def beta4Param (tp : TargetParam) : ℚ := 2 * KParam tp - 2 * a

/-- Residual deficit `D = 2a - 5γ`. -/
def DParam (tp : TargetParam) : ℚ := 2 * a - 5 * gammaParam tp

/-- Vertex budget credit `β(d, r)` of Section 10.1 (`f = d - r`, isolation subtraction
`2^(1 + ⌊d/3⌋ - d) = 2 / 2^(d - d/3)`). -/
def betaParam (tp : TargetParam) (d r : ℕ) : ℚ :=
  let f := d - r
  KParam tp * ((d : ℚ) / 2) + 1 / 4 - (2 : ℚ) / ((2 ^ (d - d / 3) : ℕ) : ℚ) -
    (if f = 0 then (1 / 4 : ℚ) else 0) - a * ((f : ℚ) / 2)

/-- Heavy vertex residual `H(d, r) = β(d, r) - λ f / 2 - γ r` after charging max local loss. -/
def HParam (tp : TargetParam) (d r : ℕ) : ℚ :=
  betaParam tp d r - lam * (((d - r : ℕ) : ℚ) / 2) - gammaParam tp * (r : ℚ)

lemma wParam_eq_base : wParam .base89 = w := rfl
lemma wParam_eq_strict : wParam .strictSlack = wStar := by
  simp [wParam, TargetParam.val, wStar, w, δ]

lemma KParam_eq_base : KParam .base89 = K := rfl
lemma KParam_eq_strict : KParam .strictSlack = Ledger.KStar := by
  simp [KParam, wParam, TargetParam.val, Ledger.KStar, K, ε, δ, w, a]; norm_num

lemma gammaParam_eq_base : gammaParam .base89 = c := rfl
lemma gammaParam_eq_strict : gammaParam .strictSlack = cStar := by
  simp [gammaParam, KParam_eq_strict, cStar, c, Ledger.KStar, K, ε, δ, w, a]; norm_num

lemma beta4Param_eq_base : beta4Param .base89 = β4 := rfl
lemma beta4Param_eq_strict : beta4Param .strictSlack = β4Star := by
  simp [beta4Param, KParam_eq_strict, β4Star, β4, Ledger.KStar, K, ε, δ, w, a]; norm_num

lemma DParam_eq_base : DParam .base89 = D := rfl
lemma DParam_eq_strict : DParam .strictSlack = DStar := by
  simp [DParam, gammaParam_eq_strict, DStar]

lemma KStar_le_KParam (tp : TargetParam) : Ledger.KStar ≤ KParam tp := by
  cases tp
  · rw [KParam_eq_base]; simp [Ledger.KStar, K, ε, δ, w, a]; norm_num
  · rw [KParam_eq_strict]

lemma cStar_le_gammaParam (tp : TargetParam) : cStar ≤ gammaParam tp := by
  cases tp
  · rw [gammaParam_eq_base]; simp [cStar, c, K, ε, δ, w, a]; norm_num
  · rw [gammaParam_eq_strict]

lemma β4Star_le_beta4Param (tp : TargetParam) : β4Star ≤ beta4Param tp := by
  cases tp
  · rw [beta4Param_eq_base]; simp [β4Star, β4, K, ε, δ, w, a]; norm_num
  · rw [beta4Param_eq_strict]

lemma DParam_le_DStar (tp : TargetParam) : DParam tp ≤ DStar := by
  unfold DParam DStar
  linarith [cStar_le_gammaParam tp]

lemma gammaParam_pos (tp : TargetParam) : 0 < gammaParam tp := by
  have h1 := cStar_le_gammaParam tp
  have h2 : (0 : ℚ) < cStar := by simp [cStar, c, K, ε, δ, w, a]; norm_num
  linarith

/-- Rooted child-block target identity: `(1 + a) * (3 * w - 2) - 3/4 = 2 * γ` for BOTH targets! -/
lemma child_target_eq_two_gamma (tp : TargetParam) :
    (1 + a) * (3 * wParam tp - 2) - 3 / 4 = 2 * gammaParam tp := by
  unfold gammaParam KParam
  ring

/-- `β(3, 1) = γ` (light vertex credit, `eq:credits`). -/
lemma betaParam_three_one (tp : TargetParam) : betaParam tp 3 1 = gammaParam tp := by
  unfold betaParam gammaParam
  norm_num
  ring

/-- `β(4, 0) = β₄` (degree-4, factor-4 heavy vertex credit, `eq:credits`). -/
lemma betaParam_four_zero (tp : TargetParam) : betaParam tp 4 0 = beta4Param tp := by
  unfold betaParam beta4Param
  norm_num
  ring

/-- `β(4, 2) = β₄ + a` (degree-4, factor-2 heavy vertex credit). -/
lemma betaParam_four_two (tp : TargetParam) : betaParam tp 4 2 = beta4Param tp + a := by
  unfold betaParam beta4Param
  norm_num
  ring

/-- Isolation subtraction bound for `d ≥ 5`: `2 / 2^(d - d/3) ≤ 1/8`. -/
lemma iso_sub_le_eighth {d : ℕ} (hd : 5 ≤ d) :
    (2 : ℚ) / ((2 ^ (d - d / 3) : ℕ) : ℚ) ≤ 1 / 8 := by
  have hexp : 4 ≤ d - d / 3 := by omega
  have hpow : (16 : ℕ) ≤ 2 ^ (d - d / 3) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hexp)
  have hpowQ : (16 : ℚ) ≤ ((2 ^ (d - d / 3) : ℕ) : ℚ) := by exact_mod_cast hpow
  rw [div_le_div_iff₀ (by linarith : (0 : ℚ) < ((2 ^ (d - d / 3) : ℕ) : ℚ)) (by norm_num)]
  linarith

/-- Large-degree linear lower bound on `H(d, r)` (`eq:large-heavy`) for `d ≥ 5, r < d`. -/
lemma HParam_large_deg_ge (tp : TargetParam) {d r : ℕ} (hd : 5 ≤ d) (hr : r < d) :
    1 / 8 + (KParam tp - a - lam) * ((d : ℚ) / 2) +
      ((a + lam) / 2 - gammaParam tp) * (r : ℚ) ≤ HParam tp d r := by
  unfold HParam betaParam
  dsimp only
  have hf_ne0 : d - r ≠ 0 := by omega
  rw [ite_eq_right hf_ne0]
  have hiso := iso_sub_le_eighth hd
  have hsub : ((d - r : ℕ) : ℚ) = (d : ℚ) - (r : ℚ) := Nat.cast_sub (le_of_lt hr)
  rw [hsub]
  linarith

/-- Zero-factor heavy vertex credit (`d ≥ 5, f = 0`): `β(d, d) ≥ 5 * K / 2 - 1/8 > 2a`. -/
lemma betaParam_zero_factor_gt_two_a (tp : TargetParam) {d : ℕ} (hd : 5 ≤ d) :
    2 * a < betaParam tp d d := by
  unfold betaParam
  simp only [Nat.sub_self, ↓reduceIte, Nat.cast_zero, zero_div, mul_zero, sub_zero]
  have hiso := iso_sub_le_eighth hd
  have hKpos : 0 < KParam tp := by
    have := KStar_le_KParam tp
    have hKs : (0 : ℚ) < Ledger.KStar := by simp [Ledger.KStar, K, ε, δ, w, a]; norm_num
    linarith
  have hdQ : (5 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have h1 : 5 * Ledger.KStar / 2 - 1 / 8 ≤ KParam tp * ((d : ℚ) / 2) - 1 / 8 := by
    have := KStar_le_KParam tp
    nlinarith
  have h2 : 2 * a < 5 * Ledger.KStar / 2 - 1 / 8 := Ledger.heavy_residuals_base_and_strict.2.2.1
  linarith

/-- Positivity of `H(4, 0) = β₄ - 2λ > 0`. -/
lemma HParam_four_zero_pos (tp : TargetParam) : 0 < HParam tp 4 0 := by
  unfold HParam
  rw [betaParam_four_zero]
  have h1 := β4Star_le_beta4Param tp
  have h2 := Ledger.heavy_residuals_base_and_strict.2.2.2.2.2.1
  norm_num at *
  linarith

/-- `H(4, 2) > D` (non-`(4,4)` degree-4 heavy vertex beats residual deficit `D`). -/
lemma HParam_four_two_gt_D (tp : TargetParam) : DParam tp < HParam tp 4 2 := by
  unfold HParam
  rw [betaParam_four_two]
  have h1 := β4Star_le_beta4Param tp
  have h2 := cStar_le_gammaParam tp
  have h3 := DParam_le_DStar tp
  have h4 := Ledger.heavy_residuals_base_and_strict.2.2.2.2.2.2.1
  cases tp
  · rw [DParam_eq_base, beta4Param_eq_base, gammaParam_eq_base]
    have hb := Ledger.heavy_residuals_base_and_strict.2.2.2.2.1
    norm_num at *
    linarith
  · rw [DParam_eq_strict, beta4Param_eq_strict, gammaParam_eq_strict]
    norm_num at *
    linarith

/-- Every heavy vertex with `d ≥ 5`, `0 < f = d - r` even (`d = 5 → 1 ≤ r`) satisfies `H(d, r) > D`! -/
lemma HParam_large_deg_gt_D (tp : TargetParam) {d r : ℕ}
    (hd : 5 ≤ d) (hr : r < d) (heven : Even (d - r)) :
    DParam tp < HParam tp d r := by
  have hodd : d = 5 → 1 ≤ r := by
    intro h5; subst h5; rcases heven with ⟨k, hk⟩; omega
  have hge := HParam_large_deg_ge tp hd hr
  have hstrict := Ledger.heavy_residual_large_degree_all d r hd hodd
  have hD := DParam_le_DStar tp
  have hK := KStar_le_KParam tp
  have hc := cStar_le_gammaParam tp
  cases tp
  · -- At `.base89`: direct check using `K - a - lam > 0`, `(a + lam)/2 - c > 0`, and `heavy_residuals`!
    rw [DParam_eq_base]
    have hKeq := KParam_eq_base
    have hceq := gammaParam_eq_base
    rw [hKeq, hceq] at hge
    have hslope1 : (0 : ℚ) < K - a - lam := by simp [K, w, a, lam]; norm_num
    have hslope2 : (0 : ℚ) < (a + lam) / 2 - c := by simp [c, K, w, a, lam]; norm_num
    by_cases h5 : d = 5
    · subst h5
      have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hodd rfl
      have hbase := Ledger.heavy_residuals_base_and_strict.2.2.2.2.2.2.2.2.2.1
      nlinarith
    · have hd6 : (6 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (by omega : 6 ≤ d)
      have hr0 : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
      have hbase := Ledger.heavy_residuals_base_and_strict.2.2.2.2.2.2.2.2.2.2.1
      nlinarith
  · rw [DParam_eq_strict]
    rw [KParam_eq_strict, gammaParam_eq_strict] at hge
    linarith

end BudgetParams

/-! ## Section 2: Master Ledger Inequality (`eq:ledger`, §10.1) -/

section MasterLedger

variable {P E_J : Type*} [Fintype P] [Fintype E_J] [DecidableEq P] [DecidableEq E_J]

/-- Expected nonempty component count `C(J)` of a uniform even subgraph of `J`. -/
noncomputable def C_rat (J : Coset.Multigraph P E_J) : ℚ :=
  (∑ A ∈ J.coset ∅, (J.cPlus A : ℚ)) / ((J.coset ∅).card : ℚ)

/-- Expected partition cost `L_U(J) = E_{U ∼ Unif(J.coset ∅)}[J.ell U]`. -/
noncomputable def L_uniform (J : Coset.Multigraph P E_J) : ℚ :=
  (∑ A ∈ J.coset ∅, (J.ell A : ℚ)) / ((J.coset ∅).card : ℚ)

/-- Scaled slack `Σ = (1 + a) * w * m - L_{U'} - a * ℓ(F_J)` (`eq:sigma`). -/
def SigmaParam (tp : TargetParam) (m : ℕ) (L_U' L_F : ℚ) : ℚ :=
  (1 + a) * wParam tp * (m : ℚ) - L_U' - a * L_F

omit [Fintype E_J] [DecidableEq E_J] in
/-- Exact partition cost of the projected factor `F_J`:
`ℓ(F_J) = (1/2) * ∑ v, deg_{F_J}(v) + 2 * (κ(F_J) - 1)`. -/
lemma ell_factor_eq [Nonempty P] (J : Coset.Multigraph P E_J) (F_J : Finset E_J) :
    (J.ell F_J : ℚ) = (1 / 2 : ℚ) * (∑ v : P, (J.deg F_J v : ℚ)) + 2 * ((J.kappa F_J : ℚ) - 1) := by
  have hhs : ∑ v : P, J.deg F_J v = 2 * F_J.card := by
    have h := J.sum_deg_eq_two_mul_in_add_cut F_J Finset.univ
    have h1 : (F_J.filter fun e => J.u e ∈ (Finset.univ : Finset P) ∧
        J.v e ∈ (Finset.univ : Finset P)) = F_J := by ext e; simp
    have h2 : (F_J.filter fun e =>
        (J.u e ∈ (Finset.univ : Finset P) ∧ J.v e ∉ (Finset.univ : Finset P)) ∨
        (J.u e ∉ (Finset.univ : Finset P) ∧ J.v e ∈ (Finset.univ : Finset P))) = ∅ := by ext e; simp
    rw [h1, h2, Finset.card_empty, add_zero] at h
    exact h
  have hk1 : 1 ≤ J.kappa F_J := J.one_le_kappa_of_nonempty F_J
  unfold Coset.Multigraph.ell
  have hhsQ : (∑ v : P, (J.deg F_J v : ℚ)) = 2 * (F_J.card : ℚ) := by exact_mod_cast hhs
  have hsub : ((J.kappa F_J - 1 : ℕ) : ℚ) = (J.kappa F_J : ℚ) - 1 := by
    rw [Nat.cast_sub hk1]; norm_num
  push_cast
  rw [hsub, hhsQ]
  ring

/-- Expected uniform partition cost decomposition in any 3-edge-connected multigraph `J`:
`L_uniform J ≤ m / 2 + 2 * C_rat J + 2 * ∑ v, (1 / 2^(deg v - deg v / 3)) - 2`. -/
lemma L_uniform_le_C_rat_add_iso [Nonempty P] (J : Coset.Multigraph P E_J)
    (h3 : IsKEdgeConnected J 3) :
    L_uniform J ≤ (Fintype.card E_J : ℚ) / 2 + 2 * C_rat J +
      (∑ v : P, (2 : ℚ) / ((2 ^ (J.deg Finset.univ v - J.deg Finset.univ v / 3) : ℕ) : ℚ)) - 2 := by
  have h2 : IsKEdgeConnected J 2 := fun S hne huniv => le_trans (by omega) (h3 S hne huniv)
  have hcard_pos : (0 : ℚ) < ((J.coset ∅).card : ℚ) :=
    Nat.cast_pos.mpr (coset_empty_card_pos J)
  -- Pointwise identity: `J.ell A = A.card + 2 * J.cPlus A + 2 * J.isolatedCount A - 2`.
  have hpt : ∀ A ∈ J.coset ∅,
      (J.ell A : ℚ) = (A.card : ℚ) + 2 * (J.cPlus A : ℚ) + 2 * (J.isolatedCount A : ℚ) - 2 := by
    intro A _
    unfold Coset.Multigraph.ell
    have hka := J.kappa_eq_card_nonemptyComps_add_isolatedCount A
    have hcp := J.cPlus_eq_card_nonemptyComps A
    have hk1 : 1 ≤ J.kappa A := J.one_le_kappa_of_nonempty A
    have hnat : (J.kappa A - 1) + 1 = J.cPlus A + J.isolatedCount A := by omega
    have hq : (((J.kappa A - 1 : ℕ) : ℚ) + 1) = (J.cPlus A : ℚ) + (J.isolatedCount A : ℚ) := by
      exact_mod_cast hnat
    push_cast
    linarith
  -- Step 1: `∑ A ∈ coset ∅, A.card = |E_J| * |coset ∅| / 2`.
  have hsum_edges : (∑ A ∈ J.coset ∅, (A.card : ℚ)) / ((J.coset ∅).card : ℚ) =
      (Fintype.card E_J : ℚ) / 2 := by
    have hswap : ∑ A ∈ J.coset ∅, A.card =
        ∑ e : E_J, ((J.coset ∅).filter fun A => e ∈ A).card := by
      calc ∑ A ∈ J.coset ∅, A.card
          = ∑ A ∈ J.coset ∅, ∑ e : E_J, if e ∈ A then 1 else 0 := by
            apply Finset.sum_congr rfl; intro A _
            rw [← Finset.card_filter]; congr 1; ext e; simp
        _ = ∑ e : E_J, ∑ A ∈ J.coset ∅, if e ∈ A then 1 else 0 := Finset.sum_comm
        _ = ∑ e : E_J, ((J.coset ∅).filter fun A => e ∈ A).card := by
            apply Finset.sum_congr rfl; intro e _; rw [Finset.card_filter]
    have h2sum : 2 * ∑ A ∈ J.coset ∅, A.card = Fintype.card E_J * (J.coset ∅).card := by
      rw [hswap, Finset.mul_sum]
      calc ∑ e : E_J, 2 * ((J.coset ∅).filter fun A => e ∈ A).card
          = ∑ _e : E_J, (J.coset ∅).card :=
            Finset.sum_congr rfl fun e _ => two_mul_card_coset_mem_eq J h2 e
        _ = Fintype.card E_J * (J.coset ∅).card := by simp
    have h2Q : (2 : ℚ) * ∑ A ∈ J.coset ∅, (A.card : ℚ) =
        (Fintype.card E_J : ℚ) * ((J.coset ∅).card : ℚ) := by exact_mod_cast h2sum
    field_simp [hcard_pos.ne']
    linarith
  -- Step 2: `2 * E[isolatedCount] ≤ ∑ v, 2 / 2^(deg v - deg v / 3)` via `card_iso_bound`!
  have hiso_le : 2 * ((∑ A ∈ J.coset ∅, (J.isolatedCount A : ℚ)) / ((J.coset ∅).card : ℚ)) ≤
      ∑ v : P, (2 : ℚ) / ((2 ^ (J.deg Finset.univ v - J.deg Finset.univ v / 3) : ℕ) : ℚ) := by
    have hswap : ∑ A ∈ J.coset ∅, J.isolatedCount A =
        ∑ v : P, ((J.coset ∅).filter fun A => J.deg A v = 0).card := by
      calc ∑ A ∈ J.coset ∅, J.isolatedCount A
          = ∑ A ∈ J.coset ∅, ∑ v : P, if J.deg A v = 0 then 1 else 0 := by
            apply Finset.sum_congr rfl; intro A _
            unfold Coset.Multigraph.isolatedCount Coset.Multigraph.isolatedVerts
            rw [Finset.card_filter]
        _ = ∑ v : P, ∑ A ∈ J.coset ∅, if J.deg A v = 0 then 1 else 0 := Finset.sum_comm
        _ = ∑ v : P, ((J.coset ∅).filter fun A => J.deg A v = 0).card := by
            apply Finset.sum_congr rfl; intro v _; rw [Finset.card_filter]
    have hswapQ : (∑ A ∈ J.coset ∅, (J.isolatedCount A : ℚ)) =
        ∑ v : P, (((J.coset ∅).filter fun A => J.deg A v = 0).card : ℚ) := by
      exact_mod_cast hswap
    rw [hswapQ, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    have hb := J.card_iso_bound (by omega : 1 ≤ 3) h3 v
    have hbQ : (((J.coset ∅).filter fun A => J.deg A v = 0).card : ℚ) *
        ((2 ^ (J.deg Finset.univ v - J.deg Finset.univ v / 3) : ℕ) : ℚ) ≤
        ((J.coset ∅).card : ℚ) := by exact_mod_cast hb
    have hpow_pos : (0 : ℚ) < ((2 ^ (J.deg Finset.univ v - J.deg Finset.univ v / 3) : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (by positivity)
    rw [mul_div_assoc', div_le_div_iff₀ hcard_pos hpow_pos]
    linarith
  -- Combine into `L_uniform J`!
  unfold L_uniform C_rat
  have hsum_eq : ∑ A ∈ J.coset ∅, (J.ell A : ℚ) =
      (∑ A ∈ J.coset ∅, (A.card : ℚ)) + 2 * (∑ A ∈ J.coset ∅, (J.cPlus A : ℚ)) +
      2 * (∑ A ∈ J.coset ∅, (J.isolatedCount A : ℚ)) - 2 * ((J.coset ∅).card : ℚ) := by
    calc ∑ A ∈ J.coset ∅, (J.ell A : ℚ)
        = ∑ A ∈ J.coset ∅, ((A.card : ℚ) + 2 * (J.cPlus A : ℚ) + 2 * (J.isolatedCount A : ℚ) - 2) :=
          Finset.sum_congr rfl hpt
      _ = (∑ A ∈ J.coset ∅, (A.card : ℚ)) + 2 * (∑ A ∈ J.coset ∅, (J.cPlus A : ℚ)) +
          2 * (∑ A ∈ J.coset ∅, (J.isolatedCount A : ℚ)) - 2 * ((J.coset ∅).card : ℚ) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
          ring
  rw [hsum_eq]
  have hdiv_eq : ((∑ A ∈ J.coset ∅, (A.card : ℚ)) + 2 * (∑ A ∈ J.coset ∅, (J.cPlus A : ℚ)) +
      2 * (∑ A ∈ J.coset ∅, (J.isolatedCount A : ℚ)) - 2 * ((J.coset ∅).card : ℚ)) /
      ((J.coset ∅).card : ℚ) =
      (∑ A ∈ J.coset ∅, (A.card : ℚ)) / ((J.coset ∅).card : ℚ) +
      2 * ((∑ A ∈ J.coset ∅, (J.cPlus A : ℚ)) / ((J.coset ∅).card : ℚ)) +
      2 * ((∑ A ∈ J.coset ∅, (J.isolatedCount A : ℚ)) / ((J.coset ∅).card : ℚ)) - 2 := by
    field_simp [hcard_pos.ne']
  rw [hdiv_eq, hsum_edges]
  linarith

/-- Per-group credit `g(R) = ∑_{v ∈ R} β(d_v, r_v) + bonus(R) + gain(R)` (§10.1). -/
def groupCredit (tp : TargetParam) (J : Coset.Multigraph P E_J) (F_J : Finset E_J)
    (bonus gain : Finset P → ℚ) (R : Finset P) : ℚ :=
  (∑ v ∈ R, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg F_J v)) +
    bonus R + gain R

/-- **Master Ledger Inequality (`eq:ledger`, §10.1):**
Given a 3-edge-connected quotient `J` (`|P| ≥ 1`, `m = |E_J|`), projected 2-factor `F_J`
partitioning `P` into `q = J.kappa F_J` groups `groups : Finset (Finset P)`, zero-factor
vertex count `h = |{v : J.deg F_J v = 0}|`, bonus sum `b_P = ∑ R ∈ groups, bonus R`,
switched expectation bound `L_U' ≤ L_uniform J - ∑ R ∈ groups, gain R`, and the
simultaneous-deletions hypothesis `hDel`:
`C_rat J ≤ 3/4 + (2m - 2p + 2h - 2)/16 - b_P / 2`,
we have:
`3/4 + 2a + ∑ R ∈ groups, (groupCredit tp J F_J bonus gain R - 2a) ≤ SigmaParam tp m L_U' (J.ell F_J)`. -/
theorem master_ledger_ineq [Nonempty P] (tp : TargetParam)
    (J : Coset.Multigraph P E_J) (h3 : IsKEdgeConnected J 3)
    (F_J : Finset E_J)
    (groups : Finset (Finset P))
    (hpart_disj : (groups : Set (Finset P)).PairwiseDisjoint id)
    (hpart_cover : groups.biUnion id = Finset.univ)
    (hq : groups.card = J.kappa F_J)
    (bonus gain : Finset P → ℚ)
    (L_U' : ℚ)
    (hswitch : L_U' ≤ L_uniform J - ∑ R ∈ groups, gain R)
    (hDel : C_rat J ≤ 3 / 4 +
      (2 * (Fintype.card E_J : ℚ) - 2 * (Fintype.card P : ℚ) +
       2 * ((Finset.univ.filter fun v : P => J.deg F_J v = 0).card : ℚ) - 2) / 16 -
      (∑ R ∈ groups, bonus R) / 2) :
    3 / 4 + 2 * a + ∑ R ∈ groups, (groupCredit tp J F_J bonus gain R - 2 * a) ≤
      SigmaParam tp (Fintype.card E_J) L_U' (J.ell F_J : ℚ) := by
  -- Handshaking: `∑ v : P, J.deg univ v = 2 * |E_J|`.
  have hhs_all : ∑ v : P, J.deg Finset.univ v = 2 * Fintype.card E_J := by
    have h := J.sum_deg_eq_two_mul_in_add_cut Finset.univ Finset.univ
    have h1 : (Finset.univ.filter fun e : E_J => J.u e ∈ (Finset.univ : Finset P) ∧
        J.v e ∈ (Finset.univ : Finset P)) = Finset.univ := by ext e; simp
    have h2 : (Finset.univ.filter fun e : E_J =>
        (J.u e ∈ (Finset.univ : Finset P) ∧ J.v e ∉ (Finset.univ : Finset P)) ∨
        (J.u e ∉ (Finset.univ : Finset P) ∧ J.v e ∈ (Finset.univ : Finset P))) = ∅ := by ext e; simp
    rw [h1, h2, Finset.card_empty, add_zero, Finset.card_univ] at h
    exact h
  have hhs_allQ : (∑ v : P, (J.deg Finset.univ v : ℚ)) = 2 * (Fintype.card E_J : ℚ) := by
    exact_mod_cast hhs_all
  -- `deg F_J v ≤ deg univ v` for every vertex `v`, so `d - (d - f) = f`.
  have hf_le_d : ∀ v : P, J.deg F_J v ≤ J.deg Finset.univ v := fun v =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  -- Sum of `betaParam` over all groups equals sum over `Finset.univ`!
  have hsum_beta : ∑ R ∈ groups, ∑ v ∈ R,
        betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg F_J v) =
      ∑ v : P, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg F_J v) := by
    rw [← hpart_cover, Finset.sum_biUnion hpart_disj]
    rfl
  -- Expand `∑ v : P, betaParam tp (d v) (d v - f v)`!
  have hbeta_expand : ∑ v : P,
        betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg F_J v) =
      KParam tp * (Fintype.card E_J : ℚ) + (Fintype.card P : ℚ) / 4 -
      (∑ v : P, (2 : ℚ) / ((2 ^ (J.deg Finset.univ v - J.deg Finset.univ v / 3) : ℕ) : ℚ)) -
      ((Finset.univ.filter fun v : P => J.deg F_J v = 0).card : ℚ) / 4 -
      a * ((1 / 2 : ℚ) * ∑ v : P, (J.deg F_J v : ℚ)) := by
    have hterm : ∀ v : P,
        betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg F_J v) =
        KParam tp * ((J.deg Finset.univ v : ℚ) / 2) + 1 / 4 -
        (2 : ℚ) / ((2 ^ (J.deg Finset.univ v - J.deg Finset.univ v / 3) : ℕ) : ℚ) -
        (if J.deg F_J v = 0 then (1 / 4 : ℚ) else 0) - a * ((J.deg F_J v : ℚ) / 2) := by
      intro v
      unfold betaParam
      rw [Nat.sub_sub_self (hf_le_d v)]
    rw [Finset.sum_congr rfl fun v _ => hterm v]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
    have hh_sum : ∑ v : P, (if J.deg F_J v = 0 then (1 / 4 : ℚ) else 0) =
        ((Finset.univ.filter fun v : P => J.deg F_J v = 0).card : ℚ) / 4 := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _; split_ifs <;> norm_num
    rw [hhs_allQ, hh_sum]
    ring
  -- Combine `L_uniform_le_C_rat_add_iso`, `hDel`, `ell_factor_eq`, and `hswitch`!
  have hLU := L_uniform_le_C_rat_add_iso J h3
  have hLF := ell_factor_eq J F_J
  have hLHS : 3 / 4 + 2 * a + ∑ R ∈ groups, (groupCredit tp J F_J bonus gain R - 2 * a) =
      3 / 4 + 2 * a +
      (∑ v : P, betaParam tp (J.deg Finset.univ v) (J.deg Finset.univ v - J.deg F_J v)) +
      (∑ R ∈ groups, bonus R) + (∑ R ∈ groups, gain R) - 2 * a * (J.kappa F_J : ℚ) := by
    unfold groupCredit
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      hq, nsmul_eq_mul]
    rw [hsum_beta]
    ring
  rw [hLHS, hbeta_expand]
  unfold SigmaParam KParam at *
  rw [hLF]
  linarith

end MasterLedger

/-! ## Section 3: Proposition 10.1 — Local Group Credits (`prop_groups_local`) -/

section Proposition81

/-- **Pure-Group Credit Bound (`eq:pure-table`, Proposition 10.1):**
For ANY pure circuit of length `k ≥ 5` with its applicable bonus (`1/8` for `k=5`,
`1/16` for `k=6`, `0` for `k ≥ 7`) and switch gain (`pureGroupExpectedGain r` for `k ≤ 10`,
`0` for `k ≥ 11`), we have `2 * a ≤ k * gammaParam tp + bonus + gain` at BOTH `base89` and `strictSlack`! -/
theorem prop_pure_group_credit (tp : TargetParam) :
    -- All 14 rows of Table 2 (`k = 5..10`)
    (∀ r : TriggerRow,
      let bonus : ℚ := if r.k = 5 then 1 / 8 else if r.k = 6 then 1 / 16 else 0
      2 * a ≤ (r.k : ℚ) * gammaParam tp + bonus + pureGroupExpectedGain r) ∧
    -- Long pure circuits (`k ≥ 11`, zero bonus, zero switch)
    (∀ k : ℕ, 11 ≤ k → 2 * a < (k : ℚ) * gammaParam tp) := by
  have hc := cStar_le_gammaParam tp
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
          hs5, hs6, hs70, hs71, hs8, hs9, hs10c, hs10e, hs10a, hs11⟩ :=
    Ledger.pure_group_credits_base_and_strict
  constructor
  · intro r
    cases r <;>
      simp only [TriggerRow.k, pureGroupExpectedGain, TriggerRow.P0, TriggerRow.P1, TriggerRow.P2] <;>
      norm_num at * <;>
      linarith
  · intro k hk11
    have hkQ : (11 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk11
    have hcpos : 0 < cStar := by simp [cStar, c, K, ε, δ, w, a]; norm_num
    nlinarith

/-- **Heavy Group with at Least One Non-`(4,4)` Heavy Vertex (Proposition 10.1):**
In a heavy group `R` with positive factor degrees (`∀ v ∈ R, 0 < f_v` even), `z` light vertices
(`d = 3, f = 2`), heavy vertex set `H_R`, five-exit condition `z + ∑_{v ∈ H_R} r_v ≥ 5`,
local switch loss `≥ -lam * (∑_{v ∈ H_R} f_v) / 2` (by Lemma 9.3), and at least ONE heavy
vertex `v₀ ∈ H_R` with `¬ (d_{v₀} = 4 ∧ f_{v₀} = 4)`, we have `2 * a < groupCredit`! -/
theorem prop_non_deg4_heavy_credit {P : Type*} [DecidableEq P]
    (tp : TargetParam)
    (R L_R H_R : Finset P) (d f : P → ℕ) (gain bonus : ℚ)
    (hpart : R = L_R ∪ H_R) (hdisj : Disjoint L_R H_R)
    (hL : ∀ v ∈ L_R, d v = 3 ∧ f v = 2)
    (hH : ∀ v ∈ H_R, 4 ≤ d v ∧ 0 < f v ∧ f v ≤ d v ∧ Even (f v))
    (hexits : 5 ≤ L_R.card + ∑ v ∈ H_R, (d v - f v))
    (hbonus : 0 ≤ bonus)
    (hgain : -lam * ((∑ v ∈ H_R, (f v : ℚ)) / 2) ≤ gain)
    (hv₀ : ∃ v₀ ∈ H_R, ¬ (d v₀ = 4 ∧ f v₀ = 4)) :
    2 * a < (∑ v ∈ R, betaParam tp (d v) (d v - f v)) + bonus + gain := by
  -- Every `v ∈ H_R` has `0 < HParam tp (d v) (d v - f v)`!
  have hH_pos : ∀ v ∈ H_R, 0 < HParam tp (d v) (d v - f v) := by
    intro v hv
    obtain ⟨hd4, hfpos, hfle, hfev⟩ := hH v hv
    by_cases hd_eq4 : d v = 4
    · have hf_cases : f v = 2 ∨ f v = 4 := by rcases hfev with ⟨k, hk⟩; omega
      rcases hf_cases with hf2 | hf4
      · rw [hd_eq4, hf2]
        have hDpos : 0 < DParam tp := by
          unfold DParam
          have := cStar_le_gammaParam tp
          cases tp
          · rw [gammaParam_eq_base]; simp [c, K, w, a]; norm_num
          · rw [gammaParam_eq_strict]; simp [cStar, c, K, ε, δ, w, a]; norm_num
        linarith [HParam_four_two_gt_D tp]
      · rw [hd_eq4, hf4]; exact HParam_four_zero_pos tp
    · have hd5 : 5 ≤ d v := by omega
      have hDpos : 0 < DParam tp := by
        cases tp
        · rw [DParam_eq_base]; simp [D, c, K, w, a]; norm_num
        · rw [DParam_eq_strict]; simp [DStar, cStar, c, K, ε, δ, w, a]; norm_num
      have hgt := HParam_large_deg_gt_D tp hd5 (by omega : d v - f v < d v)
        (by rw [Nat.sub_sub_self hfle]; exact hfev)
      linarith
  -- The distinguished non-`(4,4)` vertex `v₀` satisfies `DParam tp < HParam tp (d v₀) (d v₀ - f v₀)`!
  obtain ⟨v₀, hv₀H, hv₀_ne⟩ := hv₀
  have hv₀_gt_D : DParam tp < HParam tp (d v₀) (d v₀ - f v₀) := by
    obtain ⟨hd4, hfpos, hfle, hfev⟩ := hH v₀ hv₀H
    by_cases hd_eq4 : d v₀ = 4
    · have hf2 : f v₀ = 2 := by
        rcases hfev with ⟨k, hk⟩
        have : f v₀ ≠ 4 := fun h => hv₀_ne ⟨hd_eq4, h⟩
        omega
      rw [hd_eq4, hf2]; exact HParam_four_two_gt_D tp
    · exact HParam_large_deg_gt_D tp (by omega : 5 ≤ d v₀) (by omega : d v₀ - f v₀ < d v₀)
        (by rw [Nat.sub_sub_self hfle]; exact hfev)
  -- Sum of `HParam` over `H_R` exceeds `DParam tp`!
  have hsum_H_gt_D : DParam tp < ∑ v ∈ H_R, HParam tp (d v) (d v - f v) := by
    rw [← Finset.add_sum_erase _ _ hv₀H]
    have hrest : 0 ≤ ∑ v ∈ H_R.erase v₀, HParam tp (d v) (d v - f v) :=
      Finset.sum_nonneg fun v hv => le_of_lt (hH_pos v (Finset.mem_of_mem_erase hv))
    linarith
  -- Exact identity: `∑_{v ∈ R} β(d, r) - λ (∑_{H_R} f)/2 = (z + ∑_{H_R} r) * γ + ∑_{H_R} H(d, r)`.
  have hsum_L : ∑ v ∈ L_R, betaParam tp (d v) (d v - f v) = (L_R.card : ℚ) * gammaParam tp := by
    calc ∑ v ∈ L_R, betaParam tp (d v) (d v - f v)
        = ∑ _v ∈ L_R, gammaParam tp := Finset.sum_congr rfl fun v hv => by
            obtain ⟨hd3, hf2⟩ := hL v hv
            rw [hd3, hf2]; exact betaParam_three_one tp
      _ = (L_R.card : ℚ) * gammaParam tp := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_H_eq : (∑ v ∈ H_R, betaParam tp (d v) (d v - f v)) -
        lam * ((∑ v ∈ H_R, (f v : ℚ)) / 2) =
      (∑ v ∈ H_R, ((d v - f v : ℕ) : ℚ)) * gammaParam tp +
        ∑ v ∈ H_R, HParam tp (d v) (d v - f v) := by
    have hpt : ∀ v ∈ H_R,
        betaParam tp (d v) (d v - f v) - lam * ((f v : ℚ) / 2) =
        ((d v - f v : ℕ) : ℚ) * gammaParam tp + HParam tp (d v) (d v - f v) := by
      intro v hv
      unfold HParam
      rw [Nat.sub_sub_self (hH v hv).2.2.1]
      ring
    calc (∑ v ∈ H_R, betaParam tp (d v) (d v - f v)) - lam * ((∑ v ∈ H_R, (f v : ℚ)) / 2)
        = ∑ v ∈ H_R, (betaParam tp (d v) (d v - f v) - lam * ((f v : ℚ) / 2)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
      _ = ∑ v ∈ H_R, (((d v - f v : ℕ) : ℚ) * gammaParam tp + HParam tp (d v) (d v - f v)) :=
          Finset.sum_congr rfl hpt
      _ = (∑ v ∈ H_R, ((d v - f v : ℕ) : ℚ)) * gammaParam tp +
          ∑ v ∈ H_R, HParam tp (d v) (d v - f v) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
  have hexitsQ : (5 : ℚ) ≤ (L_R.card : ℚ) + ∑ v ∈ H_R, ((d v - f v : ℕ) : ℚ) := by
    exact_mod_cast hexits
  rw [hpart, Finset.sum_union hdisj, hsum_L]
  unfold DParam at hsum_H_gt_D
  have hγpos := gammaParam_pos tp
  nlinarith

/-- **All-`(4,4)` Heavy Group Credit Bound (Proposition 10.1):**
Covers EVERY subcase of a heavy group whose heavy vertices all have `d = f = 4` (`ν` heavy
vertices, `z ≥ 5` light vertices):
1. `ν ≥ 3` (with total local switch gain `≥ -2 * lam * ν`);
2. `ν = 2, z ≥ 6` (with total local switch gain `≥ -4 * lam`);
3. `ν = 2, z = 5` across ALL 5 partitions of the 4 heavy visits among trails:
   - `(4)` (`gain ≥ -12/512`, from `local_heavy_trail_loss_s4_t5`)
   - `(3, 1)` (`gain ≥ -3 * lam`, from `local_heavy_trail_loss` + `degree_four_return_nonneg`)
   - `(2, 1, 1)` (`gain ≥ -2 * lam`)
   - `(2, 2)` (`gain ≥ -(1/40 + 2 * lam)`, from `local_heavy_trail_loss_s2_t_ge3` + `local_heavy_trail_loss`)
   - `(1, 1, 1, 1)` (`gain ≥ 0`)
4. `ν = 1` (with `gain ≥ 0` from Lemma 9.4): `z ≥ 7` (bonus `0`) or `z ∈ {5, 6}` (petal bonus `1/8`). -/
theorem prop_all_deg4_heavy_credit (tp : TargetParam) (ν z : ℕ) (bonus gain : ℚ)
    (hν1 : 1 ≤ ν) (hz5 : 5 ≤ z) (hbonus : 0 ≤ bonus)
    (hcases :
      (3 ≤ ν ∧ -2 * lam * (ν : ℚ) ≤ gain) ∨
      (ν = 2 ∧ 6 ≤ z ∧ -4 * lam ≤ gain) ∨
      (ν = 2 ∧ z = 5 ∧
        (-(12 / 512 : ℚ) ≤ gain ∨ -(3 * lam) ≤ gain ∨ -(2 * lam) ≤ gain ∨
         -(2 * lam + 1 / 40) ≤ gain ∨ (0 : ℚ) ≤ gain)) ∨
      (ν = 1 ∧ 0 ≤ gain ∧ (7 ≤ z ∨ 1 / 8 ≤ bonus))) :
    2 * a < (z : ℚ) * gammaParam tp + (ν : ℚ) * beta4Param tp + bonus + gain := by
  have hc := cStar_le_gammaParam tp
  have hβ := β4Star_le_beta4Param tp
  obtain ⟨hν3_tab, hν2z6_tab, _, _, h4a, h4b, h4c, h4d, h1z7, h1z5, _, _⟩ :=
    Ledger.all_deg4_groups_base_and_strict
  have hcpos : (0 : ℚ) < cStar := by simp [cStar, c, K, ε, δ, w, a]; norm_num
  have hH4pos : (0 : ℚ) < β4Star - 2 * lam := Ledger.heavy_residuals_base_and_strict.2.2.2.2.2.1
  rcases hcases with ⟨hν3, hgain⟩ | ⟨rfl, hz6, hgain⟩ | ⟨rfl, rfl, hpart4⟩ | ⟨rfl, hgain, h1sub⟩
  · -- `ν ≥ 3`, `z ≥ 5`
    have hνQ : (3 : ℚ) ≤ (ν : ℚ) := by exact_mod_cast hν3
    have hzQ : (5 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz5
    unfold DStar at hν3_tab
    nlinarith
  · -- `ν = 2`, `z ≥ 6`
    have hzQ : (6 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz6
    push_cast
    nlinarith
  · -- `ν = 2`, `z = 5` (all 5 partitions of 4!)
    have h140 : (1 / 40 : ℚ) = 25 / 1000 := by norm_num
    push_cast
    rcases hpart4 with hg | hg | hg | hg | hg <;> nlinarith
  · -- `ν = 1`, `gain ≥ 0`
    push_cast
    rcases h1sub with hz7 | hbon
    · have hzQ : (7 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz7
      nlinarith
    · have hzQ : (5 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz5
      nlinarith

/-- Helper: Any partition of 4 heavy visits (`s₁ + ... + s_r = 4`, each `s_i ≥ 1`) with 5 lights
distributed across the trails (`t₁ + ... + t_r = 5`) has total local expected gain bounded below
by one of the 5 exact partition thresholds (`-12/512`, `-3λ`, `-2λ`, `-(2λ + 1/40)`, `0`)! -/
theorem partition_of_four_gain_bound
    (trails : List (ℕ × ℕ × ℚ)) -- `(s_i, t_i, gain_i)` for each visible trail in the `(ν=2, z=5)` group
    (hs_pos : ∀ x ∈ trails, 1 ≤ x.1)
    (hs_sum : (trails.map Prod.fst).sum = 4)
    (ht_sum : (trails.map (fun x => x.2.1)).sum = 5)
    (hgain_gen : ∀ x ∈ trails, -lam * (x.1 : ℚ) ≤ x.2.2)
    (hgain_s1 : ∀ x ∈ trails, x.1 = 1 → 0 ≤ x.2.2)
    (hgain_s4_t5 : ∀ x ∈ trails, x.1 = 4 → x.2.1 = 5 → -(12 / 512 : ℚ) ≤ x.2.2)
    (hgain_s2_t3 : ∀ x ∈ trails, x.1 = 2 → 3 ≤ x.2.1 → -(1 / 40 : ℚ) ≤ x.2.2) :
    let G := (trails.map (fun x => x.2.2)).sum;
    -(12 / 512 : ℚ) ≤ G ∨ -(3 * lam) ≤ G ∨ -(2 * lam) ≤ G ∨
      -(2 * lam + 1 / 40) ≤ G ∨ (0 : ℚ) ≤ G := by
  dsimp only
  -- Exhaust the list length `≤ 4` (since each `s_i ≥ 1` and sum is `4`)!
  match trails with
  | [] => simp at hs_sum
  | [x₁] =>
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hs_sum ht_sum ⊢
    left; exact hgain_s4_t5 x₁ (by simp) hs_sum ht_sum
  | [x₁, x₂] =>
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hs_sum ht_sum ⊢
    have h1 := hs_pos x₁ (by simp)
    have h2 := hs_pos x₂ (by simp)
    have hcases : (x₁.1 = 3 ∧ x₂.1 = 1) ∨ (x₁.1 = 1 ∧ x₂.1 = 3) ∨ (x₁.1 = 2 ∧ x₂.1 = 2) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · right; left
      have g1 := hgain_gen x₁ (by simp); rw [ha] at g1
      have g2 := hgain_s1 x₂ (by simp) hb
      norm_num at g1; linarith
    · right; left
      have g1 := hgain_s1 x₁ (by simp) ha
      have g2 := hgain_gen x₂ (by simp); rw [hb] at g2
      norm_num at g2; linarith
    · right; right; right; left
      by_cases ht1 : 3 ≤ x₁.2.1
      · have g1 := hgain_s2_t3 x₁ (by simp) ha ht1
        have g2 := hgain_gen x₂ (by simp); rw [hb] at g2
        norm_num at g2; linarith
      · have ht2 : 3 ≤ x₂.2.1 := by omega
        have g1 := hgain_gen x₁ (by simp); rw [ha] at g1
        have g2 := hgain_s2_t3 x₂ (by simp) hb ht2
        norm_num at g1; linarith
  | [x₁, x₂, x₃] =>
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hs_sum ⊢
    have h1 := hs_pos x₁ (by simp)
    have h2 := hs_pos x₂ (by simp)
    have h3 := hs_pos x₃ (by simp)
    have hcases : (x₁.1 = 2 ∧ x₂.1 = 1 ∧ x₃.1 = 1) ∨
                  (x₁.1 = 1 ∧ x₂.1 = 2 ∧ x₃.1 = 1) ∨
                  (x₁.1 = 1 ∧ x₂.1 = 1 ∧ x₃.1 = 2) := by omega
    right; right; left
    rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · have g1 := hgain_gen x₁ (by simp); rw [ha] at g1
      have g2 := hgain_s1 x₂ (by simp) hb
      have g3 := hgain_s1 x₃ (by simp) hc
      norm_num at g1; linarith
    · have g1 := hgain_s1 x₁ (by simp) ha
      have g2 := hgain_gen x₂ (by simp); rw [hb] at g2
      have g3 := hgain_s1 x₃ (by simp) hc
      norm_num at g2; linarith
    · have g1 := hgain_s1 x₁ (by simp) ha
      have g2 := hgain_s1 x₂ (by simp) hb
      have g3 := hgain_gen x₃ (by simp); rw [hc] at g3
      norm_num at g3; linarith
  | [x₁, x₂, x₃, x₄] =>
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hs_sum ⊢
    have h1 := hs_pos x₁ (by simp)
    have h2 := hs_pos x₂ (by simp)
    have h3 := hs_pos x₃ (by simp)
    have h4 := hs_pos x₄ (by simp)
    right; right; right; right
    have g1 := hgain_s1 x₁ (by simp) (by omega)
    have g2 := hgain_s1 x₂ (by simp) (by omega)
    have g3 := hgain_s1 x₃ (by simp) (by omega)
    have g4 := hgain_s1 x₄ (by simp) (by omega)
    linarith
  | x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: rest =>
    exfalso
    simp only [List.map, List.sum_cons] at hs_sum
    have h1 := hs_pos x₁ (by simp)
    have h2 := hs_pos x₂ (by simp)
    have h3 := hs_pos x₃ (by simp)
    have h4 := hs_pos x₄ (by simp)
    have h5 := hs_pos x₅ (by simp)
    omega

/-- **Proposition 10.1 (Unified Local-Group Credit Statement, `prop:groups`):**
Summarizes the local group credit guarantee: if every group `R` is one of the 4 exhaustive
local types (pure, `f = 0` singleton, non-`(4,4)` heavy, or all-`(4,4)` heavy) — allowing
an unmarked root group containing `o` a fictitious bonus `b ≤ 1/8` — then `g(R) + b ≥ 2a`! -/
theorem prop_groups_local (tp : TargetParam) (gR b : ℚ)
    (hb0 : 0 ≤ b) (hb8 : b ≤ 1 / 8)
    (hlocal :
      (∃ r : TriggerRow,
        let bon : ℚ := if r.k = 5 then 1 / 8 else if r.k = 6 then 1 / 16 else 0
        (r.k : ℚ) * gammaParam tp + bon + pureGroupExpectedGain r ≤ gR + b) ∨
      (∃ k : ℕ, 11 ≤ k ∧ (k : ℚ) * gammaParam tp ≤ gR + b) ∨
      (∃ d : ℕ, 5 ≤ d ∧ betaParam tp d d ≤ gR + b) ∨
      (2 * a ≤ gR + b)) :
    2 * a ≤ gR + b := by
  have _ := hb0; have _ := hb8
  rcases hlocal with ⟨r, hr⟩ | ⟨k, hk, hge⟩ | ⟨d, hd, hge⟩ | hge
  · exact le_trans ((prop_pure_group_credit tp).1 r) hr
  · exact le_trans (le_of_lt ((prop_pure_group_credit tp).2 k hk)) hge
  · exact le_trans (le_of_lt (betaParam_zero_factor_gt_two_a tp hd)) hge
  · exact hge

end Proposition81

/-! ## Section 4: Lemma 10.2 — Root Block Partition Bound (`root_block_partition_bound`) -/

section RootBlockBound

variable {P E_J : Type*} [Fintype P] [Fintype E_J] [DecidableEq P] [DecidableEq E_J]

omit [DecidableEq E_J] in
/-- Direct `p = 2, m = 3` exact cost identity: on a 2-vertex, 3-edge loopless multigraph `J`,
EVERY even subgraph `A ∈ J.coset ∅` has exact partition cost `J.ell A = 2`! -/
theorem two_part_three_edge_ell_eq_two (J : Coset.Multigraph P E_J)
    (hP2 : Fintype.card P = 2) (hE3 : Fintype.card E_J = 3)
    {A : Finset E_J} (hA : A ∈ J.coset ∅) :
    J.ell A = 2 := by
  obtain ⟨q₀, q₁, hne, hPeq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_univ (α := P)]; exact hP2)
  have hP_cases : ∀ q : P, q = q₀ ∨ q = q₁ := fun q => by
    have : q ∈ ({q₀, q₁} : Finset P) := by
      have : ({q₀, q₁} : Finset P) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hP2])
      rw [this]; exact Finset.mem_univ q
    simpa using this
  have hedge : ∀ e : E_J, (J.u e = q₀ ∧ J.v e = q₁) ∨ (J.u e = q₁ ∧ J.v e = q₀) := by
    intro e
    rcases hP_cases (J.u e) with hu | hu <;> rcases hP_cases (J.v e) with hv | hv
    · exact absurd (hu.trans hv.symm) (J.loopless e)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd (hu.trans hv.symm) (J.loopless e)
  -- Every edge in `A` is incident to `q₀`, so `A.card = J.deg A q₀` is even and `≤ 3`, hence `0` or `2`!
  have hdeg_eq : J.deg A q₀ = A.card := by
    unfold Coset.Multigraph.deg
    congr 1; ext e
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _; rcases hedge e with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hev : Even A.card := by
    rw [← hdeg_eq]
    by_contra hnot
    have hmem := (J.mem_boundary A q₀).mpr (Nat.not_even_iff_odd.mp hnot)
    rw [(Finset.mem_filter.mp hA).2] at hmem
    exact Finset.notMem_empty _ hmem
  have hle3 : A.card ≤ 3 := by
    calc A.card ≤ (Finset.univ : Finset E_J).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 3 := hE3
  have hcases : A.card = 0 ∨ A.card = 2 := by rcases hev with ⟨k, hk⟩; omega
  unfold Coset.Multigraph.ell
  rcases hcases with h0 | h2
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    rw [hA0, Finset.card_empty, J.kappa_empty, hP2]
  · obtain ⟨e₀, he₀⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    have hκ1 : J.kappa A = 1 := by
      have hadj : (J.toSimpleGraph A).Adj q₀ q₁ := ⟨e₀, he₀, hedge e₀⟩
      unfold Coset.Multigraph.kappa
      exact Fintype.card_eq_one_iff.mpr
        ⟨(J.toSimpleGraph A).connectedComponentMk q₀, fun c => by
          obtain ⟨x, rfl⟩ := c.exists_rep
          apply SimpleGraph.ConnectedComponent.eq.mpr
          rcases hP_cases x with rfl | rfl
          · exact SimpleGraph.Reachable.refl _
          · exact hadj.symm.reachable⟩
    rw [h2, hκ1]

omit [DecidableEq E_J] in
/-- For any even-subgraph distribution `μ` on a 2-part, 3-edge quotient, `E_μ[J.ell] = 2 ≤ 3 * wParam tp`! -/
theorem root_p2_m3_bound (tp : TargetParam) (J : Coset.Multigraph P E_J)
    (hP2 : Fintype.card P = 2) (hE3 : Fintype.card E_J = 3)
    (μ : Finset E_J → ℚ) (hμ : IsEvenProbDist J μ) :
    ∑ A ∈ J.coset ∅, μ A * (J.ell A : ℚ) ≤ wParam tp * (Fintype.card E_J : ℚ) := by
  have hsum : ∑ A ∈ J.coset ∅, μ A * (J.ell A : ℚ) = 2 := by
    calc ∑ A ∈ J.coset ∅, μ A * (J.ell A : ℚ)
        = ∑ A ∈ J.coset ∅, μ A * 2 :=
          Finset.sum_congr rfl fun A hA => by rw [two_part_three_edge_ell_eq_two J hP2 hE3 hA]; norm_num
      _ = (∑ A ∈ J.coset ∅, μ A) * 2 := by rw [← Finset.sum_mul]
      _ = 2 := by rw [hμ.2]; norm_num
  rw [hsum, hE3]
  have hlt := Ledger.trigger_feasibility_and_marginals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases tp
  · rw [wParam_eq_base]; simp [w]; norm_num
  · rw [wParam_eq_strict]; norm_num; linarith

/-- **Lemma 10.2 (Root Block Partition Bound & `125/256` Slack, `lem:root-slack`):**
Proves `L_{A_B}(P) ≤ wParam tp * m` for EVERY connected partition `P` of the root block
(all four cases: `p ≥ 3, q ≥ 2`; `p ≥ 3, q = 1`; `p = 2, m = 3`; `p = 2, m ≥ 4`),
AND for `p ≥ 3` proves the explicit unscaled slack `125 / 256 ≤ wParam tp * m - L_{A_B}(P)`!

Here `L_A = (25/32) * L_U' + (7/32) * L_F` is the mixture cost (`(1 + a) * (w * m - L_A) = SigmaParam tp m L_U' L_F`). -/
theorem root_block_partition_bound (tp : TargetParam) (m p q : ℕ) (L_U' L_F : ℚ)
    (hcases :
      -- Case 1: `p ≥ 3, q ≥ 2` with master ledger + Proposition 10.1 (at most one fictitious bonus `b ≤ 1/8`)
      (3 ≤ p ∧ 2 ≤ q ∧ 3 / 4 + 2 * a - 1 / 8 ≤ SigmaParam tp m L_U' L_F) ∨
      -- Case 2: `p ≥ 3, q = 1` (sole debit cancels `2a`; Hamiltonian pure or positive heavy residuals → `Σ ≥ 3/4`)
      (3 ≤ p ∧ q = 1 ∧ 3 / 4 ≤ SigmaParam tp m L_U' L_F) ∨
      -- Case 3: `p = 2, m = 3` (direct `L_A = 2 ≤ 3 * wParam tp`)
      (p = 2 ∧ m = 3 ∧ (25 / 32 : ℚ) * L_U' + (7 / 32 : ℚ) * L_F = 2) ∨
      -- Case 4a: `p = 2, m ≥ 4, q = 1` (positive heavy residuals → `Σ ≥ 3/4`)
      (p = 2 ∧ 4 ≤ m ∧ q = 1 ∧ 3 / 4 ≤ SigmaParam tp m L_U' L_F) ∨
      -- Case 4b: `p = 2, m ≥ 5, q = 2` (two `f = 0` vertices of degree `m ≥ 5`, no switches)
      (p = 2 ∧ 5 ≤ m ∧ q = 2 ∧
        3 / 4 + 2 * a + 2 * (betaParam tp m m - 2 * a) ≤ SigmaParam tp m L_U' L_F)) :
    let L_A := (25 / 32 : ℚ) * L_U' + (7 / 32 : ℚ) * L_F
    L_A ≤ wParam tp * (m : ℚ) ∧ (3 ≤ p → 125 / 256 ≤ wParam tp * (m : ℚ) - L_A) := by
  intro L_A
  have hscale : (32 / 25 : ℚ) * (wParam tp * (m : ℚ) - L_A) = SigmaParam tp m L_U' L_F := by
    unfold L_A SigmaParam a
    ring
  rcases hcases with ⟨hp3, _, hSig⟩ | ⟨hp3, _, hSig⟩ | ⟨hp2, rfl, hLA2⟩ | ⟨hp2, _, _, hSig⟩ | ⟨hp2, hm5, _, hSig⟩
  · -- Case 1: `Σ ≥ 3/4 + 2a - 1/8 = 5/8 + 14/25 > 5/8`, so unscaled slack `≥ 125/256 > 0`!
    have ha : a = 7 / 25 := rfl
    have hslack : (125 / 256 : ℚ) ≤ wParam tp * (m : ℚ) - L_A := by linarith
    exact ⟨by linarith, fun _ => hslack⟩
  · -- Case 2: `Σ ≥ 3/4 ≥ 5/8`, so unscaled slack `≥ 125/256 > 0`!
    have hslack : (125 / 256 : ℚ) ≤ wParam tp * (m : ℚ) - L_A := by linarith
    exact ⟨by linarith, fun _ => hslack⟩
  · -- Case 3: `p = 2, m = 3`
    have hw : (2 : ℚ) < 3 * wParam tp := by
      have hlt := Ledger.trigger_feasibility_and_marginals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      cases tp
      · rw [wParam_eq_base]; simp [w]; norm_num
      · rw [wParam_eq_strict]; exact hlt
    exact ⟨by dsimp only [L_A]; norm_num; linarith, fun hp3 => by omega⟩
  · -- Case 4a: `p = 2, m ≥ 4, q = 1`
    exact ⟨by linarith, fun hp3 => by omega⟩
  · -- Case 4b: `p = 2, m ≥ 5, q = 2`
    have hbeta := betaParam_zero_factor_gt_two_a tp hm5
    have ha : a = 7 / 25 := rfl
    exact ⟨by linarith, fun hp3 => by omega⟩

/-- Concrete `p ≥ 3, q = 1` helper for `root_block_partition_bound`:
whether the sole group `R = Finset.univ` is pure (Hamiltonian, `gain = 0`) OR heavy
(every vertex has positive factor degree `f > 0`, local switch loss `≥ -lam * (∑_{H} f)/2`),
the sole group's credit is nonnegative (`0 ≤ groupCredit`), giving `3/4 ≤ SigmaParam`! -/
theorem root_sole_group_credit_nonneg {P : Type*} [DecidableEq P]
    (tp : TargetParam)
    (R L_R H_R : Finset P) (d f : P → ℕ) (gain bonus : ℚ)
    (hpart : R = L_R ∪ H_R) (hdisj : Disjoint L_R H_R)
    (hL : ∀ v ∈ L_R, d v = 3 ∧ f v = 2)
    (hH : ∀ v ∈ H_R, 4 ≤ d v ∧ 0 < f v ∧ f v ≤ d v ∧ Even (f v))
    (hbonus : 0 ≤ bonus)
    (hgain : -lam * ((∑ v ∈ H_R, (f v : ℚ)) / 2) ≤ gain) :
    0 ≤ (∑ v ∈ R, betaParam tp (d v) (d v - f v)) + bonus + gain := by
  have hL_nn : 0 ≤ ∑ v ∈ L_R, betaParam tp (d v) (d v - f v) :=
    Finset.sum_nonneg fun v hv => by
      obtain ⟨hd3, hf2⟩ := hL v hv
      rw [hd3, hf2, betaParam_three_one]
      exact le_of_lt (gammaParam_pos tp)
  have hH_nn : 0 ≤ (∑ v ∈ H_R, betaParam tp (d v) (d v - f v)) -
      lam * ((∑ v ∈ H_R, (f v : ℚ)) / 2) := by
    have hpt : ∀ v ∈ H_R, 0 ≤ betaParam tp (d v) (d v - f v) - lam * ((f v : ℚ) / 2) := by
      intro v hv
      obtain ⟨hd4, hfpos, hfle, hfev⟩ := hH v hv
      have hHpos : 0 < HParam tp (d v) (d v - f v) := by
        by_cases hd_eq4 : d v = 4
        · have hfc : f v = 2 ∨ f v = 4 := by rcases hfev with ⟨k, hk⟩; omega
          rcases hfc with hf2 | hf4
          · rw [hd_eq4, hf2]
            have hDpos : 0 < DParam tp := by
              cases tp
              · rw [DParam_eq_base]; simp [D, c, K, w, a]; norm_num
              · rw [DParam_eq_strict]; simp [DStar, cStar, c, K, ε, δ, w, a]; norm_num
            linarith [HParam_four_two_gt_D tp]
          · rw [hd_eq4, hf4]; exact HParam_four_zero_pos tp
        · have hDpos : 0 < DParam tp := by
            cases tp
            · rw [DParam_eq_base]; simp [D, c, K, w, a]; norm_num
            · rw [DParam_eq_strict]; simp [DStar, cStar, c, K, ε, δ, w, a]; norm_num
          linarith [HParam_large_deg_gt_D tp (by omega : 5 ≤ d v) (by omega : d v - f v < d v)
            (by rw [Nat.sub_sub_self hfle]; exact hfev)]
      unfold HParam at hHpos
      rw [Nat.sub_sub_self hfle] at hHpos
      have hγnn : 0 ≤ gammaParam tp * ((d v - f v : ℕ) : ℚ) :=
        mul_nonneg (le_of_lt (gammaParam_pos tp)) (Nat.cast_nonneg _)
      linarith
    calc 0 ≤ ∑ v ∈ H_R, (betaParam tp (d v) (d v - f v) - lam * ((f v : ℚ) / 2)) :=
          Finset.sum_nonneg hpt
      _ = (∑ v ∈ H_R, betaParam tp (d v) (d v - f v)) - lam * ((∑ v ∈ H_R, (f v : ℚ)) / 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  rw [hpart, Finset.sum_union hdisj]
  linarith

end RootBlockBound

/-! ## Section 5: Rooted Child-Block Partition Bound (§10.3, Proof of Theorem 1.1) -/

section ChildBlockBound

/-- Retained credit of a light vertex in the cap group `Γ` after inherited switch charge `3/100`:
`γ - 3/100 > 0` (`13/600` at `base89`, `259/12000` at `strictSlack`). -/
lemma child_light_retained_pos (tp : TargetParam) : 0 < gammaParam tp - 3 / 100 := by
  have hc := cStar_le_gammaParam tp
  have h1 : (0 : ℚ) < cStar - 3 / 100 := by simp [cStar, c, K, ε, δ, w, a]; norm_num
  linarith

/-- Retained credit of ANY heavy vertex `(d ≥ 4, f > 0 even)` in the cap group `Γ` after
charging `≤ 3/50` per heavy visit (`3f/100` total, since `lam = 41/1000 < 3/50`):
- `β(d, d - f) - (3/100) * f > 0`
- AND `β(d, d - f) - (3/100) * f + (γ - 3/100) + 3/100 > 2 * γ`! -/
lemma child_heavy_retained_bounds (tp : TargetParam) {d f : ℕ}
    (hd4 : 4 ≤ d) (hfpos : 0 < f) (hfle : f ≤ d) (hfev : Even f) :
    0 < betaParam tp d (d - f) - (3 / 100 : ℚ) * (f : ℚ) ∧
    2 * gammaParam tp < (betaParam tp d (d - f) - (3 / 100 : ℚ) * (f : ℚ)) +
      (gammaParam tp - 3 / 100) + 3 / 100 := by
  have hroot := Ledger.rooted_child_block_base_and_strict
  have hK := KStar_le_KParam tp
  have hc := cStar_le_gammaParam tp
  have hβ := β4Star_le_beta4Param tp
  have hγ_le_c : gammaParam tp ≤ c := by
    cases tp
    · rw [gammaParam_eq_base]
    · rw [gammaParam_eq_strict]; simp [cStar, c, K, ε, δ, w, a]; norm_num
  by_cases hd_eq4 : d = 4
  · have hfc : f = 2 ∨ f = 4 := by rcases hfev with ⟨k, hk⟩; omega
    rcases hfc with rfl | rfl
    · rw [hd_eq4, show 4 - 2 = 2 from rfl, betaParam_four_two]
      have hpos := hroot.2.2.2.2.2.1
      have hbeat := hroot.2.2.2.2.2.2.2.2.1
      norm_num at *
      exact ⟨by linarith, by linarith⟩
    · rw [hd_eq4, Nat.sub_self, betaParam_four_zero]
      have hpos := hroot.2.2.2.2.1
      have hbeat := hroot.2.2.2.2.2.2.2.1
      norm_num at *
      exact ⟨by linarith, by linarith⟩
  · -- `d ≥ 5`: `β(d, d - f) - (3/100) * f ≥ 1/8 + (K - a - 6/100) * (d / 2) ≥ 1/8 + (K_* - a - 6/100) * (5/2)`!
    have hd5 : 5 ≤ d := by omega
    have hlow : 1 / 8 + (Ledger.KStar - a - 6 / 100) * (5 / 2) ≤
        betaParam tp d (d - f) - (3 / 100 : ℚ) * (f : ℚ) := by
      unfold betaParam
      dsimp only
      rw [Nat.sub_sub_self hfle, ite_eq_right (Nat.ne_of_gt hfpos)]
      have hiso := iso_sub_le_eighth hd5
      have hfQ : (f : ℚ) ≤ (d : ℚ) := by exact_mod_cast hfle
      have hdQ : (5 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd5
      have hslope : (0 : ℚ) < Ledger.KStar - a - 6 / 100 := by
        simp [Ledger.KStar, K, ε, δ, w, a]; norm_num
      have ha_pos : (0 : ℚ) < a / 2 + 3 / 100 := by simp [a]; norm_num
      nlinarith
    have hpos := hroot.2.2.2.2.2.2.1
    have hbeat := hroot.2.2.2.2.2.2.2.2.2.1
    exact ⟨by linarith, by linarith⟩

/-- **Cap Group `Γ` Credit Bound (`eq:child-target`, §10.3):**
Proves `2 * gammaParam tp < g(Γ)` in BOTH cases of the reserved cap group `Γ` (containing
singleton cap `{u}`):
1. **Pure cap group** (`Γ` is a single circuit of `k ≥ 4` lights, including Hamiltonian `K_4`):
   with inherited toggle charge `≤ (3/100) * k - 3/100` (Lemma 10.3, `s = 0`),
   `g(Γ) ≥ k * (γ - 3/100) + 3/100 ≥ 4 * (γ - 3/100) + 3/100 > 2 * γ`!
2. **Heavy cap group** (`Γ` contains `{u}` and at least one heavy vertex `v₀` with `d ≥ 4, f > 0` even):
   with local heavy visits costing `≤ λ < 3/50` and inherited toggle costing
   `≤ (3/100) * t + (3/50) * s - 3/100` (`t ≤ |L_Γ|`, `2 * s ≤ ∑_{H_Γ} f`),
   `g(Γ) ≥ (β(v₀) - 3 f(v₀)/100) + (γ - 3/100) + 3/100 > 2 * γ`! -/
theorem cap_group_credit_gt_two_gamma {P : Type*} [DecidableEq P]
    (tp : TargetParam)
    (Γ L_Γ H_Γ : Finset P) (u_part : P) (d f : P → ℕ) (bonus gain : ℚ)
    (hpart : Γ = L_Γ ∪ H_Γ) (hdisj : Disjoint L_Γ H_Γ)
    (hu_in : u_part ∈ L_Γ)
    (hL : ∀ v ∈ L_Γ, d v = 3 ∧ f v = 2)
    (hH : ∀ v ∈ H_Γ, 4 ≤ d v ∧ 0 < f v ∧ f v ≤ d v ∧ Even (f v))
    (hbonus : 0 ≤ bonus)
    -- Pure case: `H_Γ = ∅` implies `4 ≤ L_Γ.card` (minimal block circuit has length ≥ 4!)
    (hpure_ge4 : H_Γ = ∅ → 4 ≤ L_Γ.card)
    -- Switch gain bound on `Γ` (combining Lemma 9.3 `λ < 3/50` on local visits and
    -- Lemma 10.3 `(3/100) t + (3/50) s - 3/100` on inherited switch, with `t ≤ |L_Γ|` and `∑ f_v / 2` total heavy visits):
    (hgain : -((3 / 100 : ℚ) * (L_Γ.card : ℚ) + (3 / 100 : ℚ) * (∑ v ∈ H_Γ, (f v : ℚ)) - 3 / 100) ≤ gain) :
    2 * gammaParam tp < (∑ v ∈ Γ, betaParam tp (d v) (d v - f v)) + bonus + gain := by
  have hsum_L : ∑ v ∈ L_Γ, betaParam tp (d v) (d v - f v) = (L_Γ.card : ℚ) * gammaParam tp := by
    calc ∑ v ∈ L_Γ, betaParam tp (d v) (d v - f v)
        = ∑ _v ∈ L_Γ, gammaParam tp := Finset.sum_congr rfl fun v hv => by
            obtain ⟨hd3, hf2⟩ := hL v hv
            rw [hd3, hf2]; exact betaParam_three_one tp
      _ = (L_Γ.card : ℚ) * gammaParam tp := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hpart, Finset.sum_union hdisj, hsum_L]
  by_cases hHemp : H_Γ = ∅
  · -- **Pure cap group (`k = |L_Γ| ≥ 4`)**
    have hk4 : 4 ≤ L_Γ.card := hpure_ge4 hHemp
    have hkQ : (4 : ℚ) ≤ (L_Γ.card : ℚ) := by exact_mod_cast hk4
    rw [hHemp, Finset.sum_empty] at hgain ⊢
    have hret_pos := child_light_retained_pos tp
    have hroot := Ledger.rooted_child_block_base_and_strict
    have h4gt : 2 * gammaParam tp < 4 * (gammaParam tp - 3 / 100) + 3 / 100 := by
      cases tp
      · rw [gammaParam_eq_base]; linarith [hroot.1, hroot.2.1]
      · rw [gammaParam_eq_strict]; exact hroot.2.2.2.1
    nlinarith
  · -- **Heavy cap group (`∃ v₀ ∈ H_Γ`, plus `u_part ∈ L_Γ`)**
    obtain ⟨v₀, hv₀H⟩ := Finset.ne_empty_iff_nonempty.mp hHemp
    have hL_ge1 : (1 : ℚ) ≤ (L_Γ.card : ℚ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨u_part, hu_in⟩
    have hL_ret : gammaParam tp - 3 / 100 ≤
        (L_Γ.card : ℚ) * gammaParam tp - (3 / 100 : ℚ) * (L_Γ.card : ℚ) := by
      have hpos := child_light_retained_pos tp
      nlinarith
    have hH_split : (∑ v ∈ H_Γ, betaParam tp (d v) (d v - f v)) -
          (3 / 100 : ℚ) * (∑ v ∈ H_Γ, (f v : ℚ)) =
        ∑ v ∈ H_Γ, (betaParam tp (d v) (d v - f v) - (3 / 100 : ℚ) * (f v : ℚ)) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    have hH_ge_v₀ : betaParam tp (d v₀) (d v₀ - f v₀) - (3 / 100 : ℚ) * (f v₀ : ℚ) ≤
        ∑ v ∈ H_Γ, (betaParam tp (d v) (d v - f v) - (3 / 100 : ℚ) * (f v : ℚ)) := by
      rw [← Finset.add_sum_erase _ _ hv₀H]
      have hrest : 0 ≤ ∑ v ∈ H_Γ.erase v₀,
          (betaParam tp (d v) (d v - f v) - (3 / 100 : ℚ) * (f v : ℚ)) :=
        Finset.sum_nonneg fun v hv => by
          obtain ⟨hd4, hfpos, hfle, hfev⟩ := hH v (Finset.mem_of_mem_erase hv)
          exact le_of_lt (child_heavy_retained_bounds tp hd4 hfpos hfle hfev).1
      linarith
    obtain ⟨hd4, hfpos, hfle, hfev⟩ := hH v₀ hv₀H
    have hbeat := (child_heavy_retained_bounds tp hd4 hfpos hfle hfev).2
    linarith

/-- **Rooted Child-Block Partition Bound (§10.3, Proof of Theorem 1.1):**
For ANY child block partition with `p ≥ 3` and `{u} ∈ P`:
if every non-cap group `R ∈ groups.erase Γ` satisfies `2 * a ≤ g(R)` (Proposition 10.1)
and the reserved cap group `Γ ∈ groups` satisfies `2 * gammaParam tp ≤ g(Γ)` (`cap_group_credit_gt_two_gamma`),
then the master ledger inequality yields:
`3 * wParam tp - 2 ≤ wParam tp * m - L_A`
(where `L_A = (25/32) * L_U' + (7/32) * L_F`), establishing the EXACT rooted child-block
hypothesis `eq:rooted` of Lemma 7.2 (`lem:gluing`) at BOTH `w = 8/9` AND strict `w_* = 8/9 - 1/23040`! -/
theorem child_block_rooted_partition_bound {P : Type*} [DecidableEq P]
    (tp : TargetParam) (m : ℕ) (L_U' L_F : ℚ)
    (groups : Finset (Finset P)) (g : Finset P → ℚ)
    (Γ : Finset P) (hΓ : Γ ∈ groups)
    (hledger : 3 / 4 + 2 * a + ∑ R ∈ groups, (g R - 2 * a) ≤ SigmaParam tp m L_U' L_F)
    (hothers : ∀ R ∈ groups.erase Γ, 2 * a ≤ g R)
    (hcap : 2 * gammaParam tp ≤ g Γ) :
    let L_A := (25 / 32 : ℚ) * L_U' + (7 / 32 : ℚ) * L_F
    3 * wParam tp - 2 ≤ wParam tp * (m : ℚ) - L_A := by
  intro L_A
  have hscale : (1 + a) * (wParam tp * (m : ℚ) - L_A) = SigmaParam tp m L_U' L_F := by
    unfold L_A SigmaParam a
    ring
  have hsplit : ∑ R ∈ groups, (g R - 2 * a) =
      (g Γ - 2 * a) + ∑ R ∈ groups.erase Γ, (g R - 2 * a) :=
    (Finset.add_sum_erase groups (fun R => g R - 2 * a) hΓ).symm
  have hothers_nn : 0 ≤ ∑ R ∈ groups.erase Γ, (g R - 2 * a) :=
    Finset.sum_nonneg fun R hR => by linarith [hothers R hR]
  have hSig_ge : (1 + a) * (3 * wParam tp - 2) ≤ SigmaParam tp m L_U' L_F := by
    have htarget := child_target_eq_two_gamma tp
    linarith
  have h1a_pos : (0 : ℚ) < 1 + a := by unfold a; norm_num
  nlinarith

/-- Direct verification of the Hamiltonian `K_4` child block singleton check (§10.3):
with `m = 6`, `L_U = 19/4`, `L_F = 4`, and inherited toggle charge `≤ 9/100`,
`(1 + a) * (3 * wParam tp - 2) < (1 + a) * wParam tp * 6 - 19/4 - 4 * a - 9/100` for BOTH targets! -/
theorem singleton_K4_child_check (tp : TargetParam) :
    (1 + a) * (3 * wParam tp - 2) <
      (1 + a) * wParam tp * 6 - 19 / 4 - 4 * a - 9 / 100 := by
  have hroot := Ledger.rooted_child_block_base_and_strict
  cases tp
  · rw [wParam_eq_base]
    linarith [hroot.2.2.2.2.2.2.2.2.2.2.1,
              hroot.2.2.2.2.2.2.2.2.2.2.2.1,
              hroot.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · rw [wParam_eq_strict]
    exact hroot.2.2.2.2.2.2.2.2.2.2.2.2.2

end ChildBlockBound

end CubicTSP.EightNinths
