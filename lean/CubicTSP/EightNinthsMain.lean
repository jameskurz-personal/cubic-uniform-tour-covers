module
public import CubicTSP.EightNinthsBridge
public import CubicTSP.SimultaneousDeletions

@[expose] public section
noncomputable section

/-!
# Unconditional `8/9` & Strict-Slack `8/9 - 1/23040` Cubic Uniform Tour Cover Main Theorems

This module closes Theorem 1.1 (`4/3` and `4/3 - 1/15360` Metric TSP for all
`2/3`-uniform points, and Haddadan–Newman–Ravi Conjecture 2 / Haddadan–Newman Conjecture 4)
unconditionally with ZERO `sorry` and strictly standard Lean 4 axioms
(`[propext, Classical.choice, Quot.sound]`):

1. `simultaneousDeletionHypothesis_holds`: discharges `SimultaneousDeletionHypothesis.{u}` by
   plugging in `CubicTSP.SimultaneousDeletions.simultaneous_deletions_bound` (Lemma 9.1).
2. `cubic_uniform_tour_cover_eight_ninths`: exact `= 8/9` multiplicity-`≤ 2` uniform tour cover
   for every nonempty finite loopless 3-edge-connected cubic multigraph.
3. `cubic_uniform_tour_cover_strict_slack`: exact `= 8/9 - 1/23040` multiplicity-`≤ 2` uniform
   tour cover for every nonempty finite loopless 3-edge-connected cubic multigraph.
4. `target_cubic_eight_ninths_unconditional`: closes `Target_CubicUniformTourCoverEightNinths`
   unconditionally.
5. `target_eight_ninths_metric_tsp`, `target_strict_slack_metric_tsp`, and
   `exists_deterministic_tour_strict_slack_metric_tsp`: exact metric TSP cost ratio
   `4/3` and `4/3 - 1/15360` at every `2/3`-uniform subtour point.
-/

open Finset
open scoped BigOperators Classical
open CubicTSP.Coset
open CubicTSP.Reduction
open CubicTSP.BlockGluing

namespace CubicTSP.EightNinths

/-- **Unconditional Discharge of `SimultaneousDeletionHypothesis` (Lemma 9.1):**
Plugs `CubicTSP.SimultaneousDeletions.simultaneous_deletions_bound` directly into
`SimultaneousDeletionHypothesis.{u}` across all universe levels `u`. -/
theorem simultaneousDeletionHypothesis_holds.{u} :
    SimultaneousDeletionHypothesis.{u} := by
  intro V E P _ _ _ _ _ _ B hmin _ o BF π hcp hP
  dsimp only
  have h := SimultaneousDeletions.simultaneous_deletions_bound B hmin o BF π hcp hP
  dsimp only at h
  change GroupExpansion.C_rat (B.quotient π) ≤ _
  split_ifs at h with hq
  · convert h using 2
    · congr 1
      · congr 1
        · congr 1
          exact congrArg (Nat.cast (R := ℚ)) (congrArg Finset.card (Finset.ext fun g => by simp))
      · congr 1
        exact congrArg (Nat.cast (R := ℚ)) (congrArg Finset.card (Finset.ext fun g => by simp))
    · congr 1
      exact congrArg (Nat.cast (R := ℚ)) (congrArg Finset.card (Finset.ext fun g => by simp))
  · have hcard_le :
        Fintype.card (((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent) ≤ 1 := by
      convert Nat.le_of_lt_succ (Nat.lt_of_not_ge hq)
    have hsub := Fintype.card_le_one_iff_subsingleton.mp hcard_le
    have hne_false : ∀ g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent,
        ¬ (((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (π o) ≠ g) :=
      fun g hne => hne (@Subsingleton.elim _ hsub _ _)
    have hn5 : (Finset.univ.filter fun g =>
        ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (π o) ≠ g ∧
        GroupExpansion.IsPureGroup (B.quotient π) (B.proj π BF.edges) g 5).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _; exact fun hg => hne_false g hg.1
    have hn6 : (Finset.univ.filter fun g =>
        ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (π o) ≠ g ∧
        GroupExpansion.IsPureGroup (B.quotient π) (B.proj π BF.edges) g 6).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _; exact fun hg => hne_false g hg.1
    have hnP : (Finset.univ.filter fun g =>
        ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (π o) ≠ g ∧
        ∃ X z, GroupExpansion.IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _; exact fun hg => hne_false g hg.1
    rw [hn5, hn6, hnP]
    simpa using h

/-- **UNCONDITIONAL Parametrized Uniform Tour Cover (Theorem 1.1 & Strict Slack):**
For EVERY nonempty finite loopless 3-edge-connected cubic multigraph `G` and BOTH target
parameters `tp ∈ {.base89, .strictSlack}`, `G` admits a finite-support distribution on spanning
Eulerian multiplicity-`≤ 2` tours with exact edge marginal `= tp.val` on every edge. -/
theorem cubic_uniform_tour_cover_unconditional.{u} (tp : TargetParam)
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) [Nonempty V]
    (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (tp.val : ℝ)) :=
  cubic_uniform_tour_cover_of_deletion_hyp simultaneousDeletionHypothesis_holds.{u} tp G hreg h3

/-- **HEADLINE THEOREM 1 — UNCONDITIONAL Exact `8/9` Uniform Tour Cover (Theorem 1.1):**
Every nonempty finite loopless 3-edge-connected cubic multigraph `G` admits a finite-support
distribution on spanning Eulerian multiplicity-`≤ 2` tours with EXACT edge marginal `= 8/9`
simultaneously on every edge. -/
theorem cubic_uniform_tour_cover_eight_ninths.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) [Nonempty V]
    (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (8 / 9 : ℝ)) := by
  simpa [TargetParam.val] using
    cubic_uniform_tour_cover_unconditional.{u} .base89 G hreg h3

/-- **HEADLINE THEOREM 2 — UNCONDITIONAL Strict-Slack `8/9 - 1/23040` Uniform Tour Cover:**
Every nonempty finite loopless 3-edge-connected cubic multigraph `G` admits a finite-support
distribution on spanning Eulerian multiplicity-`≤ 2` tours with EXACT edge marginal
`= 8/9 - 1/23040` simultaneously on every edge. -/
theorem cubic_uniform_tour_cover_strict_slack.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) [Nonempty V]
    (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (8 / 9 - 1 / 23040 : ℝ)) := by
  simpa [TargetParam.val] using
    cubic_uniform_tour_cover_unconditional.{u} .strictSlack G hreg h3

/-- **Native `CubicTSP.Multigraph` Unconditional Exact Tour-Cover Law:**
Every nonempty finite loopless 3-edge-connected cubic `Multigraph V E` admits a native
`CubicTSP.Law {W : E → ℕ // G.TourBounded W}` with exact edge marginal `= tp.val` and exact
expected cost `= ((3/2) * tp.val) * ∑ e, c e * (2/3)` for any edge cost function `c : E → ℝ`. -/
theorem multigraph_uniform_tour_cover_unconditional (tp : TargetParam)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) [Nonempty V] (hC : G.Cubic) (h3 : G.KEdgeConnected 3) :
    ∃ ν : Law {W : E → ℕ // G.TourBounded W},
      (∀ e : E, ν.avg (fun W => (W.1 e : ℝ)) = (tp.val : ℝ)) ∧
      (∀ c : E → ℝ, ν.avg (fun W => ∑ e : E, c e * (W.1 e : ℝ)) =
        ((3 / 2 : ℝ) * (tp.val : ℝ)) * ∑ e : E, c e * (2 / 3 : ℝ)) :=
  multigraph_uniform_tour_cover_of_deletion_hyp simultaneousDeletionHypothesis_holds.{0} tp G hC h3

/-- **HEADLINE THEOREM 3 — UNCONDITIONAL Resolution of `Target_CubicUniformTourCoverEightNinths`:**
Every finite simple 3-edge-connected cubic graph `G` on `N ≥ 4` vertices admits a finitely
supported distribution on connected spanning Eulerian multisets `W` with `W_e ∈ {0, 1, 2}` and
`E[W_e] ≤ 8/9` simultaneously for every edge `e`
(Haddadan–Newman–Ravi Conjecture 2 / Haddadan–Newman Conjecture 4). -/
theorem target_cubic_eight_ninths_unconditional :
    ∀ (N M : ℕ) (G : Multigraph (Fin N) (Fin M)),
      4 ≤ N → G.Simple → G.Cubic → G.KEdgeConnected 3 →
      ∃ ν : Law {W : Fin M → ℕ // G.TourBounded W},
        ∀ e : Fin M, ν.avg (fun W => (W.1 e : ℝ)) ≤ 8 / 9 :=
  target_eight_ninths_of_deletion_hyp simultaneousDeletionHypothesis_holds.{0}

/-- **Exact `4/3` Metric TSP Ratio at Every `2/3`-Uniform Subtour Point:**
Every finite loopless 3-edge-connected cubic multigraph `G` on `N ≥ 2` vertices admits a bounded
tour law with exact edge load `8/9` and exact expected cost `(4/3) * ∑ e, c e * (2/3)`. -/
theorem target_eight_ninths_metric_tsp
    (N M : ℕ) (G : Multigraph (Fin N) (Fin M))
    (hN : 2 ≤ N) (hC : G.Cubic) (h3 : G.KEdgeConnected 3) :
    ∃ ν : Law {W : Fin M → ℕ // G.TourBounded W},
      (∀ e : Fin M, ν.avg (fun W => (W.1 e : ℝ)) = 8 / 9) ∧
      (∀ c : Fin M → ℝ, ν.avg (fun W => ∑ e : Fin M, c e * (W.1 e : ℝ)) =
        (4 / 3 : ℝ) * ∑ e : Fin M, c e * (2 / 3 : ℝ)) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ν, hmarg, hcost⟩ := multigraph_uniform_tour_cover_unconditional .base89 G hC h3
  refine ⟨ν, fun e => ?_, fun c => ?_⟩
  · rw [hmarg e]; norm_num [TargetParam.val]
  · rw [hcost c]; norm_num [TargetParam.val]

/-- **HEADLINE THEOREM 4 — UNCONDITIONAL Strict-Slack `4/3 - 1/15360` Metric TSP Ratio:**
Every finite loopless 3-edge-connected cubic multigraph `G` on `N ≥ 2` vertices admits a bounded
tour law with exact edge load `8/9 - 1/23040` and exact metric TSP cost ratio
`4/3 - 1/15360` (strictly below `4/3`!) at the `2/3`-uniform subtour point `x = (2/3) 1`. -/
theorem target_strict_slack_metric_tsp
    (N M : ℕ) (G : Multigraph (Fin N) (Fin M))
    (hN : 2 ≤ N) (hC : G.Cubic) (h3 : G.KEdgeConnected 3) :
    ∃ ν : Law {W : Fin M → ℕ // G.TourBounded W},
      (∀ e : Fin M, ν.avg (fun W => (W.1 e : ℝ)) = 8 / 9 - 1 / 23040) ∧
      (∀ c : Fin M → ℝ, ν.avg (fun W => ∑ e : Fin M, c e * (W.1 e : ℝ)) =
        (4 / 3 - 1 / 15360 : ℝ) * ∑ e : Fin M, c e * (2 / 3 : ℝ)) :=
  target_strict_slack_metric_tsp_of_deletion_hyp
    simultaneousDeletionHypothesis_holds.{0} N M G hN hC h3

/-- **Deterministic Tour Existence at Strict Ratio `4/3 - 1/15360`:**
For every finite loopless 3-edge-connected cubic multigraph `G` on `N ≥ 2` vertices and EVERY edge
cost function `c : Fin M → ℝ`, there exists a single deterministic spanning Eulerian
multiplicity-`≤ 2` tour `W` of cost at most `(4/3 - 1/15360) * ∑ e, c e * (2/3)`. -/
theorem exists_deterministic_tour_strict_slack_metric_tsp
    (N M : ℕ) (G : Multigraph (Fin N) (Fin M))
    (hN : 2 ≤ N) (hC : G.Cubic) (h3 : G.KEdgeConnected 3) (c : Fin M → ℝ) :
    ∃ W : Fin M → ℕ, G.TourBounded W ∧
      ∑ e : Fin M, c e * (W e : ℝ) ≤
        (4 / 3 - 1 / 15360 : ℝ) * ∑ e : Fin M, c e * (2 / 3 : ℝ) := by
  obtain ⟨ν, _, hcost⟩ := target_strict_slack_metric_tsp N M G hN hC h3
  obtain ⟨W, _, hle⟩ := ν.some_le (fun W => ∑ e : Fin M, c e * (W.1 e : ℝ))
  exact ⟨W.1, W.2, hle.trans_eq (hcost c)⟩

end CubicTSP.EightNinths
