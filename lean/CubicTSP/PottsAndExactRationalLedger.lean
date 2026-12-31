module
public import CubicTSP.FourTerminalCoset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section

/-!
# Potts All-Integer-Moment Domination, Exact Rational Budget Ledger & Las Vegas MWU

This module proves three self-contained, zero-`sorry` components:

## Part I — Potts & Cycle-Space Domination
For EVERY finite undirected loopless labelled multigraph `G = (V, E)`, EVERY `T ⊆ V`,
and EVERY integer `q ≥ 1` (in fact every `q : ℕ`):
1. `potts_all_integer_moment_domination`:
   `∑ A ∈ J_T, q ^ κ(V, A) ≤ ∑ A ∈ J_∅, q ^ κ(V, A)`.
2. `potts_exact_difference_identity`:
   Exact nonnegative gap formula summing `|C(J_σ)|` over all colorings `σ : V → Fin q`
   having a `T`-odd connected component in `J_σ`.
3. `cycle_space_containment_domination`:
   For every even subgraph `C ∈ J_∅`,
   `#{A ∈ J_T : C ⊆ A} ≤ #{A ∈ J_∅ : C ⊆ A}`.

## Part II — Exact Rational Budget Ledger (Section 10 & Appendix A.1)
Machine-checks over `ℚ` EVERY rational constant, trigger-table row, pure-group credit,
heavy-visit loss, heavy-residual bound, all-`(4,4)` partition case, rooted child-block
bound, singleton `K_4` check, girth-9 check, the regression witness `5c + 1/8 = 23/60 < 14/25`,
AND the strict-slack certificate (`δ = 1/23040`, `w_* = 8/9 - δ`, ratio `4/3 - 1/15360`,
`c_* = 619/12000`, `β₄_* = 1939/9000`).

## Part III — Las Vegas Simultaneous MWU Bound (Appendix A.2)
Proves over `ℝ` the exact log inequalities `x - x^2/2 ≤ log(1 + x) ≤ x` (`x ≥ 0`),
Markov acceptance probability `1 - (w - δ)/b = δ/(2b) > 0`, and the full MWU induction
showing `(1/T) ∑_{s < T} W s e ≤ b + 2η + log|E| / (η T) < 8/9` for every edge `e`.
-/

open Finset

namespace CubicTSP.Coset

/-! ## Part I: Potts All-Integer-Moment & Cycle-Space Domination -/

namespace Multigraph

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Monochromatic edges under a `q`-coloring `σ : V → Fin q`. -/
def monoEdges (G : Multigraph V E) {q : ℕ} (σ : V → Fin q) : Finset E :=
  Finset.univ.filter fun e => σ (G.u e) = σ (G.v e)

/-- Coloring-expansion identity: for any edge subset `A ⊆ E` and `q : ℕ`,
`q ^ κ(V, A)` equals the number of `q`-colorings `σ : V → Fin q` making every edge of `A`
monochromatic. -/
lemma pow_kappa_eq_card_colorings (G : Multigraph V E) (A : Finset E) (q : ℕ) :
    q ^ G.kappa A = (Finset.univ.filter fun σ : V → Fin q => A ⊆ G.monoEdges σ).card := by
  classical
  have hcard : q ^ G.kappa A =
      (Finset.univ : Finset ((G.toSimpleGraph A).ConnectedComponent → Fin q)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, kappa]
  rw [hcard]
  apply Finset.card_bij (fun f _ v => f ((G.toSimpleGraph A).connectedComponentMk v))
  · intro f _
    simp only [mem_filter, mem_univ, true_and]
    intro e he
    simp only [monoEdges, mem_filter, mem_univ, true_and]
    have hadj : (G.toSimpleGraph A).Adj (G.u e) (G.v e) := ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    rw [SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable]
  · intro f₁ _ f₂ _ h
    funext c
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact congrFun h v
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    have hconst : ∀ {x y : V}, (G.toSimpleGraph A).Reachable x y → σ x = σ y := by
      intro x y ⟨w⟩
      induction w with
      | nil => rfl
      | @cons a b c hadj p ih =>
        rcases hadj with ⟨e, heA, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hm := hσ heA
          simp only [monoEdges, mem_filter, mem_univ, true_and] at hm
          rw [← h1, hm, h2, ih]
        · have hm := hσ heA
          simp only [monoEdges, mem_filter, mem_univ, true_and] at hm
          rw [← h2, ← hm, h1, ih]
    let f : (G.toSimpleGraph A).ConnectedComponent → Fin q :=
      Quot.lift σ fun _ _ hr => hconst hr
    exact ⟨f, Finset.mem_univ _, rfl⟩

/-- Double-counting swap: `∑_{A ∈ J_T} q^{κ(V, A)} = ∑_{σ : V → [q]} |J_T(J_σ)|`. -/
lemma potts_sum_eq (G : Multigraph V E) (T : Finset V) (q : ℕ) :
    ∑ A ∈ G.coset T, q ^ G.kappa A =
      ∑ σ : V → Fin q, (G.cosetIn (G.monoEdges σ) T).card := by
  classical
  calc ∑ A ∈ G.coset T, q ^ G.kappa A
      = ∑ A ∈ G.coset T, (Finset.univ.filter fun σ : V → Fin q => A ⊆ G.monoEdges σ).card :=
        Finset.sum_congr rfl fun A _ => G.pow_kappa_eq_card_colorings A q
    _ = ∑ A ∈ G.coset T, ∑ σ : V → Fin q, if A ⊆ G.monoEdges σ then 1 else 0 := by
        apply Finset.sum_congr rfl; intro A _; rw [Finset.card_filter]
    _ = ∑ σ : V → Fin q, ∑ A ∈ G.coset T, if A ⊆ G.monoEdges σ then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ σ : V → Fin q, (G.cosetIn (G.monoEdges σ) T).card := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [← Finset.card_filter]
        rfl

/-- **Potts All-Integer-Moment Domination:**
For every finite loopless labelled multigraph `G`, every `T ⊆ V`, and every `q : ℕ`,
`∑_{A ∈ J_T} q ^ κ(V, A) ≤ ∑_{A ∈ J_∅} q ^ κ(V, A)`. -/
theorem potts_all_integer_moment_domination (G : Multigraph V E) (T : Finset V) (q : ℕ) :
    ∑ A ∈ G.coset T, q ^ G.kappa A ≤ ∑ A ∈ G.coset ∅, q ^ G.kappa A := by
  rw [G.potts_sum_eq T q, G.potts_sum_eq ∅ q]
  exact Finset.sum_le_sum fun σ _ => G.cosetIn_card_le (G.monoEdges σ) T

/-- Predicate that some connected component of the monochromatic subgraph `J_σ` meets `T`
in an odd number of vertices. -/
def hasOddMonoComponent (G : Multigraph V E) (T : Finset V) {q : ℕ} (σ : V → Fin q) : Prop :=
  ∃ c : (G.toSimpleGraph (G.monoEdges σ)).ConnectedComponent,
    Odd (T.filter fun v => (G.toSimpleGraph (G.monoEdges σ)).connectedComponentMk v = c).card

/-- **Exact Potts Difference Identity:**
`∑_{A ∈ J_T} q^{κ(V, A)} + ∑_{σ odd on T} |C(J_σ)| = ∑_{A ∈ J_∅} q^{κ(V, A)}`. -/
theorem potts_exact_difference_identity (G : Multigraph V E) (T : Finset V) (q : ℕ) :
    (∑ A ∈ G.coset T, q ^ G.kappa A) +
      ∑ σ ∈ @Finset.univ (V → Fin q) _ |>.filter (fun σ => G.hasOddMonoComponent T σ),
        (G.cosetIn (G.monoEdges σ) ∅).card =
      ∑ A ∈ G.coset ∅, q ^ G.kappa A := by
  classical
  rw [G.potts_sum_eq T q, G.potts_sum_eq ∅ q]
  have hterm : ∀ σ : V → Fin q,
      (G.cosetIn (G.monoEdges σ) T).card +
        (if G.hasOddMonoComponent T σ then (G.cosetIn (G.monoEdges σ) ∅).card else 0) =
      (G.cosetIn (G.monoEdges σ) ∅).card := by
    intro σ
    by_cases hodd : G.hasOddMonoComponent T σ
    · simp only [hodd, ↓reduceIte]
      have hemp : ¬ (G.cosetIn (G.monoEdges σ) T).Nonempty := by
        rw [G.exists_mem_cosetIn_iff]
        push Not
        rcases hodd with ⟨c, hc⟩
        exact ⟨c, hc⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, card_empty, zero_add]
    · simp only [hodd, ↓reduceIte, add_zero]
      have hne : (G.cosetIn (G.monoEdges σ) T).Nonempty := by
        rw [G.exists_mem_cosetIn_iff]
        intro c
        by_contra hnot
        exact hodd ⟨c, Nat.not_even_iff_odd.mp hnot⟩
      obtain ⟨A₀, hA₀⟩ := hne
      exact G.cosetIn_card_eq_of_mem hA₀
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => hterm σ

/-- **Cycle-Space Containment Domination:**
For every even subgraph `C ∈ J_∅` and every `T ⊆ V`,
`#{A ∈ J_T : C ⊆ A} ≤ #{A ∈ J_∅ : C ⊆ A}`. -/
theorem cycle_space_containment_domination (G : Multigraph V E) {C : Finset E}
    (hC : C ∈ G.coset ∅) (T : Finset V) :
    ((G.coset T).filter fun A => C ⊆ A).card ≤ ((G.coset ∅).filter fun A => C ⊆ A).card := by
  simp only [coset, mem_filter, mem_univ, true_and] at hC
  have hbij : ∀ (T' : Finset V),
      ((G.coset T').filter fun A => C ⊆ A).card = (G.cosetIn (Finset.univ \ C) T').card := by
    intro T'
    apply Finset.card_bij (fun A _ => A \ C)
    · intro A hA
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hA ⊢
      refine ⟨?_, fun e he => ?_⟩
      · have hsd : A \ C = symmDiff C A := by
          ext e; simp only [mem_symmDiff, mem_sdiff]
          have hsub : e ∈ C → e ∈ A := fun he => hA.2 he
          tauto
        rw [hsd, boundary_symmDiff, hC, hA.1, ← Finset.bot_eq_empty, bot_symmDiff]
      · simp only [mem_sdiff, mem_univ, true_and] at he ⊢
        exact he.2
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [mem_filter] at hA₁ hA₂
      ext e
      by_cases heC : e ∈ C
      · simp [hA₁.2 heC, hA₂.2 heC]
      · have h1 : e ∈ A₁ ↔ e ∈ A₁ \ C := by simp [heC]
        have h2 : e ∈ A₂ ↔ e ∈ A₂ \ C := by simp [heC]
        rw [h1, h2, heq]
    · intro B hB
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hB
      have hdisj : Disjoint C B := by
        rw [Finset.disjoint_left]
        intro e heC heB
        exact (Finset.mem_sdiff.mp (hB.2 heB)).2 heC
      refine ⟨C ∪ B, ?_, ?_⟩
      · simp only [coset, mem_filter, mem_univ, true_and]
        refine ⟨?_, Finset.subset_union_left⟩
        rw [union_eq_symmDiff_of_disjoint hdisj, boundary_symmDiff, hC, hB.1,
            ← Finset.bot_eq_empty, bot_symmDiff]
      · ext e; simp only [mem_sdiff, mem_union]
        have hd : e ∈ C → e ∉ B := fun he => Finset.disjoint_left.mp hdisj he
        tauto
  rw [hbij T, hbij ∅]
  exact G.cosetIn_card_le (Finset.univ \ C) T

end Multigraph

end CubicTSP.Coset

/-! ## Part II: Exact Rational Budget Ledger (Section 10 & Appendix A.1) -/

namespace CubicTSP.Ledger

/-- Core mixture parameter `a = 7/25`. -/
def a : ℚ := 7 / 25
/-- Base edgewise target `w = 8/9` (yielding `4/3 = (3/2) * w`). -/
def w : ℚ := 8 / 9
/-- Strict-slack step `δ = 1/23040` (Appendix A.1). -/
def δ : ℚ := 1 / 23040
/-- Strict edgewise target `w_* = 8/9 - 1/23040` (yielding `4/3 - 1/15360`). -/
def wStar : ℚ := w - δ
/-- Scaled slack per crossing edge `ε = (1 + a) * δ = 1/18000`. -/
def ε : ℚ := (1 + a) * δ
/-- Base edge-credit slope `K = (1 + a) * w - 3/4 = 349/900`. -/
def K : ℚ := (1 + a) * w - 3 / 4
/-- Strict edge-credit slope `K_* = K - ε`. -/
def KStar : ℚ := K - ε
/-- Base light-vertex credit `c = (3/2) * K - 1/4 - a = 31/600`. -/
def c : ℚ := (3 / 2) * K - 1 / 4 - a
/-- Strict light-vertex credit `c_* = c - (3/2) * ε = 619/12000`. -/
def cStar : ℚ := c - (3 / 2) * ε
/-- Base `(d=4, f=4)` heavy-vertex credit `β₄ = 2 * K - 2 * a = 97/450`. -/
def β4 : ℚ := 2 * K - 2 * a
/-- Strict `(d=4, f=4)` heavy-vertex credit `β₄_* = β₄ - 2 * ε = 1939/9000`. -/
def β4Star : ℚ := β4 - 2 * ε
/-- Heavy-visit switch-loss cap `λ = 41/1000`. -/
def lam : ℚ := 41 / 1000
/-- Base residual deficit `D = 2a - 5c = 181/600`. -/
def D : ℚ := 2 * a - 5 * c
/-- Strict residual deficit `D_* = 2a - 5c_*`. -/
def DStar : ℚ := 2 * a - 5 * cStar

/-- 1. Exact rational identities for all core budget parameters (Section 10 & Appendix A.1). -/
theorem core_identities :
    (1 + a = 32 / 25) ∧
    (2 * a = 14 / 25) ∧
    ((3 / 2 : ℚ) * w = 4 / 3) ∧
    ((3 / 2 : ℚ) * wStar = 4 / 3 - 1 / 15360) ∧
    (ε = 1 / 18000) ∧
    (K = 349 / 900) ∧
    (c = 31 / 600) ∧
    (2 * c = 31 / 300) ∧
    (cStar = 619 / 12000) ∧
    (β4 = 97 / 450) ∧
    (β4Star = 1939 / 9000) ∧
    ((1 + a) * (3 * w - 2) = 64 / 75) ∧
    ((1 + a) * (3 * w - 2) - 3 / 4 = 31 / 300) ∧
    ((1 + a) * (3 * wStar - 2) - 3 / 4 = 2 * cStar) ∧
    (D = 181 / 600) ∧
    (DStar = 29 / 96) := by
  simp only [DStar, D, β4Star, β4, cStar, c, K, ε, wStar, δ, w, a]
  norm_num

/-- 2. Nonroot child-block necessity witness (K₄ root + Petersen child):
`5c + 1/8 = 23/60 < 14/25 = 2a`, proving the original Proposition 5 second sentence
cannot apply to a nonroot block. -/
theorem regression_witness_line246 :
    5 * c + 1 / 8 = 23 / 60 ∧ (23 / 60 : ℚ) < 14 / 25 ∧ 14 / 25 = 2 * a := by
  simp only [c, K, w, a]
  norm_num

/-- 3. All 12 connected-exterior trigger-law feasibility checks (Section 7, trigger table),
plus max toggle probability `≤ 6/100`, marginal bound `21/32 < w_* < w`, and `p = 2, m = 3`. -/
theorem trigger_feasibility_and_marginals :
    -- 12 connected-exterior singleton mass checks (req ≤ avail = 2^(j-k))
    ((60 / 1000 : ℚ) / 5 ≤ 1 / 32) ∧
    ((47 / 1000 : ℚ) / 6 ≤ 1 / 64) ∧
    ((40 / 1000 : ℚ) / 7 ≤ 1 / 128) ∧
    ((25 / 1000 : ℚ) / 3 ≤ 1 / 64) ∧
    ((25 / 1000 : ℚ) / 8 ≤ 1 / 256) ∧
    ((25 / 1000 : ℚ) / 4 ≤ 1 / 128) ∧
    ((14 / 1000 : ℚ) / 9 ≤ 1 / 512) ∧
    ((14 / 1000 : ℚ) / 5 ≤ 1 / 256) ∧
    ((7 / 1000 : ℚ) ≤ 1 / 128) ∧
    ((6 / 1000 : ℚ) / 10 ≤ 1 / 1024) ∧
    ((6 / 1000 : ℚ) / 6 ≤ 1 / 512) ∧
    ((6 / 1000 : ℚ) / 2 ≤ 1 / 256) ∧
    -- Total toggle probabilities ≤ 6/100
    ((25 / 1000 : ℚ) + 1 / 64 ≤ 6 / 100) ∧
    ((14 / 1000 : ℚ) ≤ 6 / 100) ∧
    ((4 / 512 : ℚ) ≤ 6 / 100) ∧
    -- Edgewise marginal bound and p = 2, m = 3 base case
    ((1 / 2 + 6 / 100 + a) / (1 + a) = 21 / 32) ∧
    ((21 / 32 : ℚ) < wStar) ∧
    (wStar < w) ∧
    ((2 : ℚ) < 3 * wStar) := by
  simp only [wStar, δ, w, a]
  norm_num

/-- 4. Pure-group credit inequalities at BOTH `w = 8/9` AND strict `w_* = 8/9 - 1/23040`
for all circuit lengths `k = 5, 6, 7, 8, 9, 10 (conn & disc), ≥ 11`.
At `w_*`, length `k = 6` is exact: `6c_* + 1/16 + 4*(47/1000) = 14/25 = 2a`. -/
theorem pure_group_credits_base_and_strict :
    -- Base w = 8/9 (all strictly > 2a = 14/25)
    (2 * a < 5 * c + 1 / 8 + 3 * (60 / 1000)) ∧
    (2 * a < 6 * c + 1 / 16 + 4 * (47 / 1000)) ∧
    (2 * a < 7 * c + 5 * (40 / 1000)) ∧
    (2 * a < 7 * c + 5 * (25 / 1000 + 1 / 64)) ∧
    (2 * a < 8 * c + 6 * (25 / 1000)) ∧
    (2 * a < 9 * c + 7 * (14 / 1000)) ∧
    (2 * a < 10 * c + 8 * (6 / 1000)) ∧
    (2 * a < 10 * c + 8 * (3 / 512)) ∧
    (2 * a < 10 * c + 6 * (4 / 512)) ∧
    (2 * a < 11 * c) ∧
    -- Strict w_* = 8/9 - 1/23040 (k = 6 exact equality, all others strictly > 2a)
    (2 * a < 5 * cStar + 1 / 8 + 3 * (60 / 1000)) ∧
    (2 * a = 6 * cStar + 1 / 16 + 4 * (47 / 1000)) ∧
    (2 * a < 7 * cStar + 5 * (40 / 1000)) ∧
    (2 * a < 7 * cStar + 5 * (25 / 1000 + 1 / 64)) ∧
    (2 * a < 8 * cStar + 6 * (25 / 1000)) ∧
    (2 * a < 9 * cStar + 7 * (14 / 1000)) ∧
    (2 * a < 10 * cStar + 8 * (6 / 1000)) ∧
    (2 * a < 10 * cStar + 8 * (3 / 512)) ∧
    (2 * a < 10 * cStar + 6 * (4 / 512)) ∧
    (2 * a < 11 * cStar) := by
  simp only [cStar, c, K, ε, δ, w, a]
  norm_num

/-- 5. All 11 heavy-visit switch-loss bounds (`≤ λ = 41/1000`, Section 9, Lemma 9.3). -/
theorem heavy_visit_loss_table :
    ((60 / 1000 : ℚ) * (3 / 5) ≤ lam) ∧
    ((47 / 1000 : ℚ) * (4 / 6) ≤ lam) ∧
    ((40 / 1000 : ℚ) * (5 / 7) ≤ lam) ∧
    ((25 / 1000 : ℚ) + 1 / 64 ≤ lam) ∧
    ((25 / 1000 : ℚ) ≤ lam) ∧
    ((14 / 1000 : ℚ) ≤ lam) ∧
    (4 * (7 / 1000 : ℚ) ≤ lam) ∧
    ((6 / 1000 : ℚ) ≤ lam) ∧
    (3 * (6 / 1000 : ℚ) ≤ lam) ∧
    ((7 / 512 : ℚ) ≤ lam) ∧
    ((16 / 512 : ℚ) ≤ lam) := by
  simp only [lam]
  norm_num

/-- 6. Heavy-residual and large-degree inequalities at BOTH `w` and strict `w_*`
(Section 10 & Appendix A.1). -/
theorem heavy_residuals_base_and_strict :
    -- Zero-factor group credit > 2a
    (2 * a < 5 * K / 2 - 1 / 8) ∧
    ((844 / 1000 : ℚ) < 5 * KStar / 2 - 1 / 8) ∧
    (2 * a < 5 * KStar / 2 - 1 / 8) ∧
    -- Degree-4 residuals H(4,0) > 0 and H(4,2) > D (base & strict)
    (0 < β4 - 2 * lam) ∧
    (D < β4 + a - lam - 2 * c) ∧
    (0 < β4Star - 2 * lam) ∧
    (DStar < β4Star + a - lam - 2 * cStar) ∧
    -- Large-degree linear lower bound slopes > 0 (base & strict)
    (0 < KStar - a - lam) ∧
    (0 < (a + lam) / 2 - cStar) ∧
    -- Large-degree minima at (d=5, r=1) and (d=6, r=0) exceed D_* (and D)
    (D < 1 / 8 + (K - a - lam) * (5 / 2) + ((a + lam) / 2 - c) * 1) ∧
    (D < 1 / 8 + (K - a - lam) * (6 / 2)) ∧
    (DStar < 1 / 8 + (KStar - a - lam) * (5 / 2) + ((a + lam) / 2 - cStar) * 1) ∧
    (DStar < 1 / 8 + (KStar - a - lam) * (6 / 2)) := by
  simp only [DStar, D, β4Star, β4, cStar, c, KStar, K, ε, δ, w, a, lam]
  norm_num

/-- Generalized large-degree heavy residual: for all integers `d ≥ 5` and `r ≥ 0` with
`(d = 5 → r ≥ 1)` (forced by even `f = d - r`), the strict heavy residual beats `D_*`. -/
theorem heavy_residual_large_degree_all (d r : ℕ) (hd : 5 ≤ d) (hodd : d = 5 → 1 ≤ r) :
    DStar < 1 / 8 + (KStar - a - lam) * ((d : ℚ) / 2) + ((a + lam) / 2 - cStar) * (r : ℚ) := by
  have hslope1 : (0 : ℚ) < KStar - a - lam := by
    simp only [KStar, K, ε, δ, w, a, lam]; norm_num
  have hslope2 : (0 : ℚ) < (a + lam) / 2 - cStar := by
    simp only [cStar, c, K, ε, δ, w, a, lam]; norm_num
  by_cases h5 : d = 5
  · subst h5
    have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hodd rfl
    have hbase : DStar < 1 / 8 + (KStar - a - lam) * (5 / 2) + ((a + lam) / 2 - cStar) * 1 := by
      simp only [DStar, cStar, c, KStar, K, ε, δ, w, a, lam]; norm_num
    nlinarith
  · have hd6 : (6 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (by omega : 6 ≤ d)
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
    have hbase : DStar < 1 / 8 + (KStar - a - lam) * (6 / 2) := by
      simp only [DStar, cStar, c, KStar, K, ε, δ, w, a, lam]; norm_num
    nlinarith

/-- 7. All-`(4,4)` group checks (`ν ≥ 3`, `ν = 2`, `ν = 1`) and all 5 partitions of 4
at BOTH `w` and strict `w_*`. -/
theorem all_deg4_groups_base_and_strict :
    -- ν ≥ 3
    (DStar < 3 * (β4Star - 2 * lam)) ∧
    -- ν = 2, z ≥ 6
    (2 * a < 6 * cStar + 2 * (β4Star - 2 * lam)) ∧
    -- ν = 2, z = 5 exact unswitched surplus (base = 233/1800; strict loses 23/36000)
    ((5 * c + 2 * β4) - 2 * a = 233 / 1800) ∧
    ((5 * cStar + 2 * β4Star) - 2 * a = 233 / 1800 - 23 / 36000) ∧
    -- Strict surplus beats all 5 partitions of 4:
    -- (4): ≤ 12/512; (3+1): ≤ 3λ = 123/1000; (2+1+1): ≤ 2λ; (2+2): ≤ 2λ + 25/1000; (1+1+1+1): 0
    ((12 / 512 : ℚ) < (5 * cStar + 2 * β4Star) - 2 * a) ∧
    (3 * lam < (5 * cStar + 2 * β4Star) - 2 * a) ∧
    (2 * lam < (5 * cStar + 2 * β4Star) - 2 * a) ∧
    (2 * lam + 25 / 1000 < (5 * cStar + 2 * β4Star) - 2 * a) ∧
    -- ν = 1: z ≥ 7 (no bonus), z = 5, 6 (with 1/8 petal bonus), unbonused deficit 155/1800
    (2 * a < 7 * cStar + β4Star) ∧
    (2 * a < 5 * cStar + β4Star + 1 / 8) ∧
    (2 * a < 6 * cStar + β4Star + 1 / 8) ∧
    (2 * a - (5 * c + β4) = 155 / 1800) := by
  simp only [DStar, β4Star, β4, cStar, c, K, ε, δ, w, a, lam]
  norm_num

/-- 8. All rooted child-block inequalities (Section 10 & Appendix A.1),
including pure child group, all three heavy retained credits, and singleton `K_4`. -/
theorem rooted_child_block_base_and_strict :
    -- Pure child group (k ≥ 4)
    (4 * (c - 3 / 100) + 3 / 100 = 7 / 60) ∧
    ((7 / 60 : ℚ) = 2 * c + 1 / 75) ∧
    (2 * c < 4 * (cStar - 3 / 100) + 3 / 100) ∧
    (2 * cStar < 4 * (cStar - 3 / 100) + 3 / 100) ∧
    -- Heavy child group: 3 retained credits all positive (at strict w_*)
    (0 < β4Star - 12 / 100) ∧
    (0 < β4Star + a - 6 / 100) ∧
    (0 < 1 / 8 + (KStar - a - 6 / 100) * (5 / 2)) ∧
    -- One heavy + singleton u + 0.03 refund beats even old target 2c = 31/300 > 2c_*
    (2 * c < (β4Star - 12 / 100) + (cStar - 3 / 100) + 3 / 100) ∧
    (2 * c < (β4Star + a - 6 / 100) + (cStar - 3 / 100) + 3 / 100) ∧
    (2 * c < (1 / 8 + (KStar - a - 6 / 100) * (5 / 2)) + (cStar - 3 / 100) + 3 / 100) ∧
    -- Singleton K_4 child block (L_U = 19/4, L_F = 4, m = 6)
    ((1 + a) * w * 6 - 19 / 4 - 4 * a = 287 / 300) ∧
    ((287 / 300 : ℚ) - 9 / 100 = 13 / 15) ∧
    ((1 + a) * (3 * w - 2) < 13 / 15) ∧
    ((1 + a) * (3 * wStar - 2) < (1 + a) * wStar * 6 - 19 / 4 - 4 * a - 9 / 100) := by
  simp only [β4Star, β4, cStar, c, KStar, K, ε, wStar, δ, w, a]
  norm_num

/-- 9. Component-loss & girth-9 arithmetic (Section 3, Lemma 3.2). -/
theorem component_loss_and_girth9 :
    ((1 / 2 + 5 / 10 : ℚ) / 16 = 1 / 16) ∧
    ((2 / 16 : ℚ) - 1 / 16 = 1 / 16) ∧
    ((1 / 2 + 3 / 2 + 1 : ℚ) / 32 = 3 / 32) ∧
    ((2 / 16 : ℚ) - 3 / 32 = 1 / 32) ∧
    ((1 / 20 : ℚ) + (3 / 64) * (2 / 45) +
      (3 / 32) * ((1 / 10 - 1 / 15) + (1 / 11 - 1 / 15) + (1 / 12 - 1 / 15) +
                  (1 / 13 - 1 / 15) + (1 / 14 - 1 / 15)) < 1 / 16) := by
  norm_num

end CubicTSP.Ledger

/-! ## Part III: Las Vegas Simultaneous MWU Bound (Appendix A.2) -/

namespace CubicTSP.MWU

/-- Elementary quadratic lower bound `x - x^2 / 2 ≤ log(1 + x)` for all `x ≥ 0`. -/
lemma sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht
    have hpos : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using h1.log hpos
    have hpoly : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have h2 := (hasDerivAt_pow 2 t).div_const 2
        simpa [show (2 : ℝ) * t ^ (2 - 1) / 2 = t by ring] using h2
      exact (hasDerivAt_id t).sub hsq
    have hsub := hlog.sub hpoly
    have hval : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by
      field_simp [hpos]
      ring
    rwa [hval] at hsub
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
      rw [(hderiv t htm).deriv]
      exact div_nonneg (sq_nonneg t) (by linarith [Set.mem_Ici.mp htm])
  have hle := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
  simp only [g, add_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_self] at hle
  linarith

/-- Elementary upper bound `log(1 + x) ≤ x` for all `x ≥ 0`. -/
lemma log_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  linarith

/-- Rational Markov acceptance probability identity: `1 - (w - δ)/b = δ/(2b) > 0`
at `w = 8/9`, `δ = 1/23040`, `b = w - δ/2`. -/
theorem markov_acceptance_prob :
    let w : ℝ := 8 / 9
    let δ : ℝ := 1 / 23040
    let b : ℝ := w - δ / 2
    1 - (w - δ) / b = δ / (2 * b) ∧ 0 < δ / (2 * b) := by
  norm_num

/-- Exact rational arithmetic for the MWU slack margin:
`b + 2η + η/4 = 8/9 - (7/32)δ < 8/9` at `δ = 1/23040`, `b = 8/9 - δ/2`, `η = δ/8`. -/
theorem mwu_rational_slack :
    let w : ℝ := 8 / 9
    let δ : ℝ := 1 / 23040
    let b : ℝ := w - δ / 2
    let η : ℝ := δ / 8
    b + 2 * η + η / 4 = w - (7 / 32) * δ ∧ b + 2 * η + η / 4 < w := by
  norm_num

/-- **Full Las Vegas Simultaneous MWU Bound (Appendix A.2):**
Given `M = |E| ≥ 1`, `w = 8/9`, `δ = 1/23040`, `b = w - δ/2`, `η = δ/8`, and `T ≥ 4M / η²`,
for ANY sequence of `T` tours `W : Fin T → E → ℝ` with `0 ≤ W s e ≤ 2` whose multiplicative
weights `r (s + 1) e = r s e * (1 + η * W s e)` (with `r 0 e = 1`) satisfy the per-round
threshold `∑ e, r s e * W s e ≤ b * ∑ e, r s e`, EVERY edge `e : E` satisfies:
`(1 / T) * ∑ s, W s e ≤ b + 2 * η + log |E| / (η * T) < 8 / 9`. -/
theorem mwu_simultaneous_bound {E : Type*} [Fintype E] (hE : 0 < Fintype.card E)
    (T : ℕ) (W : Fin T → E → ℝ) (r : ℕ → E → ℝ)
    (hW0 : ∀ s e, 0 ≤ W s e) (hW2 : ∀ s e, W s e ≤ 2)
    (hr0 : ∀ e, r 0 e = 1)
    (hrupdate : ∀ (s : Fin T) (e : E),
      r (s.1 + 1) e = r s.1 e * (1 + ((1 / 23040 : ℝ) / 8) * W s e))
    (hthresh : ∀ s : Fin T,
      ∑ e : E, r s.1 e * W s e ≤ ((8 / 9 : ℝ) - (1 / 23040 : ℝ) / 2) * ∑ e : E, r s.1 e)
    (hT : 4 * (Fintype.card E : ℝ) / ((1 / 23040 : ℝ) / 8) ^ 2 ≤ (T : ℝ)) :
    ∀ e : E,
      (1 / (T : ℝ)) * ∑ s : Fin T, W s e ≤
        ((8 / 9 : ℝ) - (1 / 23040 : ℝ) / 2) + 2 * ((1 / 23040 : ℝ) / 8) +
          Real.log (Fintype.card E : ℝ) / (((1 / 23040 : ℝ) / 8) * (T : ℝ)) ∧
      ((8 / 9 : ℝ) - (1 / 23040 : ℝ) / 2) + 2 * ((1 / 23040 : ℝ) / 8) +
          Real.log (Fintype.card E : ℝ) / (((1 / 23040 : ℝ) / 8) * (T : ℝ)) < 8 / 9 := by
  set δ : ℝ := 1 / 23040
  set η : ℝ := δ / 8
  set b : ℝ := 8 / 9 - δ / 2
  set M : ℝ := (Fintype.card E : ℝ)
  have hηpos : 0 < η := by positivity
  have hbpos : 0 < b := by norm_num [b, δ]
  have hMge1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hE
  have hMpos : 0 < M := by linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < 4 * M / η ^ 2 := by positivity
    linarith
  -- Positivity of weights r k e for all k ≤ T
  have hrpos : ∀ k ≤ T, ∀ e : E, 0 < r k e := by
    intro k hk
    induction k with
    | zero => intro e; rw [hr0]; norm_num
    | succ k ih =>
      intro e
      have hkl : k < T := by omega
      rw [hrupdate ⟨k, hkl⟩ e]
      have hfac : 0 < 1 + η * W ⟨k, hkl⟩ e := by
        have := hW0 ⟨k, hkl⟩ e; nlinarith
      exact mul_pos (ih (by omega) e) hfac
  -- Upper bound on total weight: ∑ e, r k e ≤ M * (1 + η b)^k for all k ≤ T
  have htot : ∀ k ≤ T, ∑ e : E, r k e ≤ M * (1 + η * b) ^ k := by
    intro k hk
    induction k with
    | zero =>
      simp [hr0, M]
    | succ k ih =>
      have hkl : k < T := by omega
      calc ∑ e : E, r (k + 1) e
          = ∑ e : E, r k e * (1 + η * W ⟨k, hkl⟩ e) :=
            Finset.sum_congr rfl fun e _ => hrupdate ⟨k, hkl⟩ e
        _ = (∑ e : E, r k e) + η * ∑ e : E, r k e * W ⟨k, hkl⟩ e := by
            simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro e _; ring
        _ ≤ (∑ e : E, r k e) + η * (b * ∑ e : E, r k e) := by
            gcongr; exact hthresh ⟨k, hkl⟩
        _ = (∑ e : E, r k e) * (1 + η * b) := by ring
        _ ≤ (M * (1 + η * b) ^ k) * (1 + η * b) :=
            mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
        _ = M * (1 + η * b) ^ (k + 1) := by ring
  -- Lower bound on log r k e for each edge e
  have hlow : ∀ k (hk : k ≤ T) (e : E),
      η * (∑ s : Fin k, W ⟨s.1, by omega⟩ e) - 2 * η ^ 2 * (k : ℝ) ≤ Real.log (r k e) := by
    intro k
    induction k with
    | zero =>
      intro _ e
      simp [hr0]
    | succ k ih =>
      intro hk e
      have hkl : k < T := by omega
      have hrk : 0 < r k e := hrpos k (by omega) e
      have hfac : 0 < 1 + η * W ⟨k, hkl⟩ e := by
        have := hW0 ⟨k, hkl⟩ e; nlinarith
      rw [hrupdate ⟨k, hkl⟩ e, Real.log_mul hrk.ne' hfac.ne']
      have hstep : η * W ⟨k, hkl⟩ e - 2 * η ^ 2 ≤ Real.log (1 + η * W ⟨k, hkl⟩ e) := by
        have hx0 : 0 ≤ η * W ⟨k, hkl⟩ e := mul_nonneg hηpos.le (hW0 ⟨k, hkl⟩ e)
        have hlog := sub_sq_div_two_le_log_one_add hx0
        have hsq : (η * W ⟨k, hkl⟩ e) ^ 2 / 2 ≤ 2 * η ^ 2 := by
          have hw0 := hW0 ⟨k, hkl⟩ e
          have hw2 := hW2 ⟨k, hkl⟩ e
          nlinarith [sq_nonneg η, sq_nonneg (W ⟨k, hkl⟩ e)]
        exact (sub_le_sub_left hsq (η * W ⟨k, hkl⟩ e)).trans hlog
      have hsum : ∑ s : Fin (k + 1), W ⟨s.1, by omega⟩ e =
          (∑ s : Fin k, W ⟨s.1, by omega⟩ e) + W ⟨k, hkl⟩ e := by
        rw [Fin.sum_univ_castSucc]
        rfl
      have hprev := ih (by omega) e
      rw [hsum]
      push_cast
      linarith
  -- Combine lower and upper bounds at k = T
  intro e
  have hlowT : η * (∑ s : Fin T, W s e) - 2 * η ^ 2 * (T : ℝ) ≤ Real.log (r T e) := by
    simpa using hlow T le_rfl e
  have hre_le_tot : r T e ≤ M * (1 + η * b) ^ T := by
    have hmem : r T e ≤ ∑ e' : E, r T e' :=
      Finset.single_le_sum (fun e' _ => (hrpos T le_rfl e').le) (Finset.mem_univ e)
    exact hmem.trans (htot T le_rfl)
  have hlog_upper : Real.log (r T e) ≤ Real.log M + η * b * (T : ℝ) := by
    have h1 : Real.log (r T e) ≤ Real.log (M * (1 + η * b) ^ T) :=
      Real.log_le_log (hrpos T le_rfl e) hre_le_tot
    have hbase : 0 < 1 + η * b := by nlinarith
    rw [Real.log_mul hMpos.ne' (pow_pos hbase T).ne', Real.log_pow] at h1
    have hlog1 : Real.log (1 + η * b) ≤ η * b := log_one_add_le (mul_nonneg hηpos.le hbpos.le)
    nlinarith
  have hcomb : η * (∑ s : Fin T, W s e) ≤ (b + 2 * η) * (η * (T : ℝ)) + Real.log M := by
    nlinarith
  have hηTpos : 0 < η * (T : ℝ) := mul_pos hηpos hTpos
  refine ⟨?_, ?_⟩
  · have hdiv : (η * ∑ s : Fin T, W s e) / (η * (T : ℝ)) ≤
        ((b + 2 * η) * (η * (T : ℝ)) + Real.log M) / (η * (T : ℝ)) :=
      div_le_div_of_nonneg_right hcomb hηTpos.le
    have hL : (η * ∑ s : Fin T, W s e) / (η * (T : ℝ)) = (1 / (T : ℝ)) * ∑ s : Fin T, W s e := by
      field_simp [hηpos.ne', hTpos.ne']
    have hR : ((b + 2 * η) * (η * (T : ℝ)) + Real.log M) / (η * (T : ℝ)) =
        b + 2 * η + Real.log M / (η * (T : ℝ)) := by
      field_simp [hηTpos.ne']
    linarith
  · have hlogM : Real.log M ≤ M := by
      have := Real.log_le_sub_one_of_pos hMpos
      linarith
    have hterm : Real.log M / (η * (T : ℝ)) ≤ η / 4 := by
      rw [div_le_div_iff₀ hηTpos (by norm_num : (0 : ℝ) < 4)]
      have hTmul : 4 * M ≤ (T : ℝ) * η ^ 2 := by
        rwa [div_le_iff₀ (sq_pos_of_pos hηpos)] at hT
      nlinarith
    have hstrict : b + 2 * η + η / 4 < 8 / 9 := by
      norm_num [b, η, δ]
    linarith

end CubicTSP.MWU
