module
public import CubicTSP

/-!
# Palomar Challenge Specification — Uniform Tour Covers on Cubic Graphs & Cycle-Space Bounds

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Clean, unconditional target and selected theorem specifications on finite undirected loopless
**labelled multigraphs** (`CubicTSP.Multigraph`), with zero hidden assumptions:

1. `Target_FourTerminalCosetDomination` / `four_terminal_coset` (PROVED):
   `∑_{A ∈ J_T} κ(G, A) ≤ ∑_{A ∈ C(G)} κ(G, A)` for every connected finite loopless labelled
   multigraph `G` and even `|T| ≤ 4`.
2. `Target_CubicC0` / `cubic_C0` (PROVED, Lemma 3.2):
   division-free `16 * ∑_{A ∈ C(H)} c_+(A) ≤ (N + 10) * |C(H)|` for every loopless
   3-edge-connected cubic multigraph `H` of order `N ≥ 2`.
3. `Target_CubicElevenEighths` / `cubic_eleven_eighths` (PROVED, Theorem 3.1):
   simultaneous bounded tour law with `E[W_e] ≤ 11/12 - 1/(2n)` (ratio `11/8 - 3/(4n)` at
   `x = 2/3`) on every loopless 3-edge-connected cubic multigraph.
4. `Target_QuarticElevenEighths` / `quartic_eleven_eighths` (PROVED, Theorem 1.2):
   simultaneous bounded tour law with `E[W_e] ≤ 11/16 - 5/(16n)` (ratio `11/8 - 5/(8n)` at
   `x = 1/2`) on every finite simple quartic atom of order `n ≥ 5`, together with the direct
   quartic component and partition theorems (`quartic_atom_C_bound`, `quartic_quotient_C_bound`,
   `quartic_atom_uniform_partition_bound`, `quartic_atom_tour_cover_weight_bound`,
   `lovasz_splitting_off`, `K23_vs_triangle_pointwise`, `edge_deletion_C_bound`).
5. `potts_all_integer_moments` (PROVED): universal Potts `q^κ` coset domination and exact
   difference identity for every nonnegative integer `q` and every terminal set `T`.
6. `exact_rational_ledger_8_9` (PROVED, Section 10 & Appendix A.1): complete exact rational
   budget ledger at `w = 8/9` and strict `w_* = 8/9 - 1/23040`.
7. `las_vegas_mwu_simultaneous` (PROVED, Appendix A.2): real-valued multiplicative-weights
   simultaneous tour bound strictly below `8/9`.
8. `subcubic_all_T_domination` (PROVED, Lemma 3.4): all-even-`T` parity-coset domination in
   every connected subcubic multigraph.
9. `path_transfer_11_8` (PROVED, Lemma 5.1, used in Theorem 1.3): merged-root path transfer and
   `w ≥ 1/2` (including cubic `11/12` and quartic `11/16`) budget transfer.
10. `prism_uniform_sharpness` & `squared_cycle_uniform_sharpness` (PROVED, Proposition 1.4):
    exact `11/8` sharpness of the uniform even-subgraph experiment on prisms `C_k □ K_2`
    and squared cycles `C_n^2`.
11. `C10_sq_quarter_marginal_obstruction` (PROVED, Proposition 6.4): no distribution over good
    perfect matchings of `C_{10}^2` (or any `C_{2k}^2`, `k ≥ 5`) achieves uniform `1/4` marginals.
12. `exact_eight_ninths_padding_mult_le_two` (PROVED, Section 1.1): exact multiplicity-2 padding
    from `E[W_e] ≤ 8/9` to `E[W'_e] = 8/9` on every edge.
13. `matching_complement_four_thirds_even_and_odd` (PROVED, Proposition 1.6): the even-order
    lift given vertex potentials, a matching, and a complement cover, and the odd-order
    root-slack inequality used in Proposition 1.6.
14. `block_gluing_uniform_tour_cover_eight_ninths` & `block_gluing_uniform_tour_cover_strict_slack`
    (PROVED, Section 7): inductive 3-edge-cut block-gluing interface theorems reducing global
    exact `8/9` and strict `8/9 - 1/23040` uniform tour covers on all 3-edge-connected cubic
    multigraphs to the rooted block condition `(R)` on minimal (cyclically 4-edge-connected) blocks.
15. `Target_CubicUniformTourCoverEightNinths` / `target_cubic_eight_ninths` (PROVED, Theorem 1.1),
    together with `cubic_uniform_tour_cover_eight_ninths`, `cubic_uniform_tour_cover_strict_slack`,
    `target_eight_ninths_metric_tsp`, `target_strict_slack_metric_tsp`, and
    `simultaneous_deletions_bound` (Lemma 9.1): unconditional exact `8/9` and strict
    `8/9 - 1/23040` multiplicity-`≤ 2` uniform tour covers on every nonempty loopless
    3-edge-connected cubic multigraph, giving exact metric TSP ratio `4/3 - 1/15360` at every
    `2/3`-uniform subtour point.

This file contains ZERO `sorry` declarations. Every proved theorem below is kernel-verified
using standard Lean 4 axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section
noncomputable section

namespace CubicTSP.Challenge

open CubicTSP CubicTSP.Multigraph

/-- **Palomar Target L1 (Four-Terminal Parity Coset Domination)**:
For every connected finite loopless labelled multigraph `G` and every even subset `T` of size at most 4,
the total component count over `T`-joins is at most that over even subgraphs (with equal cardinalities
`|J_T| = |C(G)|` already proved in `Multigraph.card_joinSet_eq_card_cycleSpace`). -/
def Target_FourTerminalCosetDomination : Prop :=
  ∀ (N M : ℕ) (G : Multigraph (Fin N) (Fin M)),
    G.Connected →
    ∀ T : Finset (Fin N), Even T.card → T.card ≤ 4 →
      ∑ A ∈ G.joinSet T, G.κ A ≤ ∑ A ∈ G.cycleSpace, G.κ A

/-- **Palomar Target L2 (Division-Free Lemma `C0`, Lemma 3.2)**:
For every finite loopless 3-edge-connected cubic multigraph `H` on `N ≥ 2` vertices,
  `16 * ∑_{A ∈ C(H)} c_+(A) ≤ (N + 10) * |C(H)|`. -/
def Target_CubicC0 : Prop := CubicC0Universal

/-- **Theorem 3.1 Target (Cubic `11/8 - 3/(4n)` Uniform Tour Cover)**:
Every finite loopless 3-edge-connected cubic multigraph `G` on `N ≥ 2` vertices admits a
finitely supported distribution on connected spanning Eulerian multisets `W` with `W_e ∈ {0, 1, 2}`
and `E[W_e] ≤ 11/12 - 1/(2N)` simultaneously for every edge `e`. -/
def Target_CubicElevenEighths : Prop :=
  ∀ (N M : ℕ) (G : Multigraph (Fin N) (Fin M)),
    2 ≤ N → G.Cubic → G.KEdgeConnected 3 →
    ∃ ν : Law {W : Fin M → ℕ // G.TourBounded W},
      ∀ e : Fin M, ν.avg (fun W => (W.1 e : ℝ)) ≤ 11 / 12 - 1 / (2 * (N : ℝ))

/-- **Theorem 1.2 Target (Quartic-Atom `11/8 - 5/(8n)` Uniform Tour Cover)**:
Every finite quartic atom `G` on `N ≥ 5` vertices admits a finitely supported distribution
on connected spanning Eulerian multisets `W` with `W_e ∈ {0, 1, 2}` and
`E[W_e] ≤ 11/16 - 5/(16N)` simultaneously for every edge `e`
(ratio `11/8 - 5/(8N)` at `x = 1/2`). -/
def Target_QuarticElevenEighths : Prop :=
  ∀ (N M : ℕ) (G : Multigraph (Fin N) (Fin M)),
    5 ≤ N → G.QuarticAtom →
    ∃ ν : Law {W : Fin M → ℕ // G.TourBounded W},
      ∀ e : Fin M, ν.avg (fun W => (W.1 e : ℝ)) ≤ 11 / 16 - 5 / (16 * (N : ℝ))

/-- **Theorem 1.1 Target (Haddadan–Newman–Ravi Conjecture 2 / Haddadan–Newman Conjecture 4)**:
Every finite simple 3-edge-connected cubic graph `G` on `N ≥ 4` vertices admits a
finitely supported distribution on connected spanning Eulerian multisets `W` with `W_e ∈ {0, 1, 2}`
and `E[W_e] ≤ 8/9` simultaneously for every edge `e`. -/
def Target_CubicUniformTourCoverEightNinths : Prop :=
  ∀ (N M : ℕ) (G : Multigraph (Fin N) (Fin M)),
    4 ≤ N → G.Simple → G.Cubic → G.KEdgeConnected 3 →
    ∃ ν : Law {W : Fin M → ℕ // G.TourBounded W},
      ∀ e : Fin M, ν.avg (fun W => (W.1 e : ℝ)) ≤ 8 / 9

/-! ## Verified Selected Theorems (zero `sorry`, standard axioms only) -/

/-- Verified bridge: Lemma `C0` implies the full Cubic `11/8 - 3/(4n)` uniform tour cover theorem. -/
theorem cubic_eleven_eighths_of_target_C0 :
    Target_CubicC0 → Target_CubicElevenEighths := by
  intro hC0 N M G hN hC h3
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  simpa using cubic_eleven_eighths_of_C0 hC0 G hC h3

/-- **1. UNCONDITIONAL Lemma `C0` (Lemma 3.2 / Palomar Target L2)**:
For every finite loopless 3-edge-connected cubic multigraph `H` on `N ≥ 2` vertices,
  `16 * ∑_{A ∈ C(H)} c_+(A) ≤ (N + 10) * |C(H)|`. -/
theorem cubic_C0 : Target_CubicC0 := cubic_C0_universal

/-- **2. UNCONDITIONAL Cubic `11/8 - 3/(4n)` Uniform Tour Cover (Theorem 3.1)**:
Every finite loopless 3-edge-connected cubic multigraph `G` on `N ≥ 2` vertices admits a
finitely supported distribution on connected spanning Eulerian multisets `W` with `W_e ∈ {0, 1, 2}`
and `E[W_e] ≤ 11/12 - 1/(2N)` simultaneously for every edge `e`. -/
theorem cubic_eleven_eighths : Target_CubicElevenEighths :=
  cubic_eleven_eighths_of_target_C0 cubic_C0

/-- **2b. UNCONDITIONAL Quartic-Atom `11/8 - 5/(8n)` Simultaneous Tour Cover (Theorem 1.2)**:
Every finite quartic atom `G` on `N ≥ 5` vertices admits a finitely supported distribution on
connected spanning Eulerian multisets `W` with `W_e ∈ {0, 1, 2}` and
`E[W_e] ≤ 11/16 - 5/(16N)` simultaneously for every edge `e`. -/
theorem quartic_eleven_eighths : Target_QuarticElevenEighths := by
  intro N M G hN hQ
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  simpa using G.quartic_eleven_eighths_unconditional hQ (by simpa using hN)

/-- **3. UNCONDITIONAL Four-Terminal Parity-Coset Domination (Palomar Target L1)**:
For every connected finite loopless labelled multigraph `G` and every even subset `T` of size at most 4,
`∑_{A ∈ J_T} κ(G, A) ≤ ∑_{A ∈ C(G)} κ(G, A)`. -/
theorem four_terminal_coset : Target_FourTerminalCosetDomination := by
  intro N M G hconn T heven hle
  exact G.four_terminal_coset_domination hconn T heven hle

/-- **4. Potts Nonnegative-Integer-Moment Domination**:
For every finite loopless labelled multigraph `G`, every `T ⊆ V`, and every nonnegative integer `q : ℕ`,
`∑_{A ∈ J_T} q ^ κ(G, A) ≤ ∑_{A ∈ C(G)} q ^ κ(G, A)`. -/
theorem potts_all_integer_moments {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Multigraph V E) (T : Finset V) (q : ℕ) :
    ∑ A ∈ G.joinSet T, q ^ G.κ A ≤ ∑ A ∈ G.cycleSpace, q ^ G.κ A :=
  G.potts_all_integer_moment_domination T q

/-- **5. UNCONDITIONAL Exact Rational Budget Ledger at `w = 8/9` and `w_* = 8/9 - 1/23040`
(Section 10 & Appendix A.1)**:
Bundles all exact rational identities, trigger feasibility bounds, pure-group credits,
heavy-visit switch-loss bounds, heavy residuals (including arbitrary `d ≥ 5`), all-`(4,4)`
partitions, rooted child-block bounds, and girth-9 component-loss arithmetic. -/
theorem exact_rational_ledger_8_9 :
    ((1 + Ledger.a = 32 / 25) ∧
      ((3 / 2 : ℚ) * Ledger.w = 4 / 3) ∧
      ((3 / 2 : ℚ) * Ledger.wStar = 4 / 3 - 1 / 15360) ∧
      (Ledger.c = 31 / 600) ∧
      (Ledger.cStar = 619 / 12000) ∧
      (Ledger.β4 = 97 / 450) ∧
      (Ledger.β4Star = 1939 / 9000)) ∧
    (2 * Ledger.a = 6 * Ledger.cStar + 1 / 16 + 4 * (47 / 1000)) ∧
    (2 * Ledger.a < 5 * Ledger.cStar + 1 / 8 + 3 * (60 / 1000)) ∧
    (∀ d r : ℕ, 5 ≤ d → (d = 5 → 1 ≤ r) →
      Ledger.DStar < 1 / 8 + (Ledger.KStar - Ledger.a - Ledger.lam) * ((d : ℚ) / 2) +
        ((Ledger.a + Ledger.lam) / 2 - Ledger.cStar) * (r : ℚ)) ∧
    ((1 + Ledger.a) * (3 * Ledger.wStar - 2) <
      (1 + Ledger.a) * Ledger.wStar * 6 - 19 / 4 - 4 * Ledger.a - 9 / 100) := by
  rcases Ledger.core_identities with
    ⟨h1a, _, hw, hwS, _, _, hc, _, hcS, hβ4, hβ4S, _, _, _, _, _⟩
  rcases Ledger.pure_group_credits_base_and_strict with
    ⟨_, _, _, _, _, _, _, _, _, _, h5s, h6s, _⟩
  rcases Ledger.rooted_child_block_base_and_strict with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hK4s⟩
  exact ⟨⟨h1a, hw, hwS, hc, hcS, hβ4, hβ4S⟩, h6s, h5s,
    Ledger.heavy_residual_large_degree_all, hK4s⟩

/-- **6. UNCONDITIONAL Las Vegas Simultaneous MWU Bound (Appendix A.2)**:
For `T ≥ 4 |E| / η²` rounds with `δ = 1/23040`, `b = 8/9 - δ/2`, and `η = δ/8`,
every edge achieves empirical mean load strictly below `8/9`. -/
theorem las_vegas_mwu_simultaneous {E : Type*} [Fintype E] (hE : 0 < Fintype.card E)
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
          Real.log (Fintype.card E : ℝ) / (((1 / 23040 : ℝ) / 8) * (T : ℝ)) < 8 / 9 :=
  MWU.mwu_simultaneous_bound hE T W r hW0 hW2 hr0 hrupdate hthresh hT

/-- **7. UNCONDITIONAL All-Even-`T` Subcubic Coset Domination (Lemma 3.4)**:
For every connected subcubic multigraph `G` (`∀ v, G.deg v ≤ 3`) and every even `T ⊆ V`
(with no restriction on `|T|`), `|J_T| = |C(G)|` and
`∑_{A ∈ J_T} κ(G, A) ≤ ∑_{A ∈ C(G)} κ(G, A)`. -/
theorem subcubic_all_T_domination {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Multigraph V E) (hconn : G.Connected)
    (hsub : ∀ v : V, G.deg v ≤ 3) (T : Finset V) (heven : Even T.card) :
    (G.joinSet T).card = G.cycleSpace.card ∧
      ∑ A ∈ G.joinSet T, G.κ A ≤ ∑ A ∈ G.cycleSpace, G.κ A :=
  G.subcubic_all_T_coset_domination hconn hsub T heven

/-- **8. UNCONDITIONAL Merged-Root Path Transfer & `11/8` Budget Transfer (Lemma 5.1, used in Theorem 1.3)**:
For every connected bridgeless multigraph `Q`, distinct terminals `s ≠ t`, and connected-parts
partition `π` separating `s` and `t`, the expected partition cost satisfies
`L_{A_{s,t}}(π) ≤ L_{U*}(π*) + m_{P_s, P_t} / 2`, so every `w`-budget bound with `w ≥ 1/2`
(in particular cubic `w = 11/12` and quartic `w = 11/16`, both corresponding to ratio `11/8`)
transfers verbatim from `Q*` to `Q`. -/
theorem path_transfer_11_8 {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] [DecidableEq I]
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
      LA ≤ (11 / 16 : ℚ) * (Fintype.card (Q.Crossing π) : ℚ)) :=
  Q.path_merged_root_transfer_core hconn hbridgeless s t hst π hparts hπst

/-- **9. UNCONDITIONAL Prism `11/8` Uniform-Experiment Sharpness (Proposition 1.4(a))**:
For every `k ≥ 3`, the prism `C_k □ K_2` is a simple 3-edge-connected cubic graph on which
every uniform-even-set completion rule `W(U) = 1_U + 2 · 1_{D(U)}` has average edge load at
least `11/12 - 2/(3k) - (1/3) · 2^(-k)` (ratio at least `11/8 - 1/k - 2^(-(k+1))` against `2/3`). -/
theorem prism_uniform_sharpness (k : ℕ) (hk : 3 ≤ k)
    (D : Finset (Sharpness.PrismEdge k) → Finset (Sharpness.PrismEdge k))
    (hD : letI : NeZero k := ⟨by omega⟩
      ∀ U ∈ (Sharpness.prismGraph k hk).coset ∅,
        ((Sharpness.prismGraph k hk).toSimpleGraph (U ∪ D U)).Preconnected) :
    letI : NeZero k := ⟨by omega⟩
    let avgLoad : ℚ :=
      (∑ U ∈ (Sharpness.prismGraph k hk).coset ∅, ((U.card + 2 * (D U).card : ℕ) : ℚ)) /
        (((Sharpness.prismGraph k hk).coset ∅).card * (Fintype.card (Sharpness.PrismEdge k) : ℚ))
    Reduction.IsSimple (Sharpness.prismGraph k hk) ∧
    Reduction.IsRegular (Sharpness.prismGraph k hk) 3 ∧
    Reduction.IsKEdgeConnected (Sharpness.prismGraph k hk) 3 ∧
    (11 / 12 : ℚ) - 2 / (3 * (k : ℚ)) - (1 / 3 : ℚ) * (1 / 2 : ℚ) ^ k ≤ avgLoad ∧
    (11 / 8 : ℚ) - 1 / (k : ℚ) - (1 / 2 : ℚ) ^ (k + 1) ≤ avgLoad / (2 / 3 : ℚ) := by
  have h := Sharpness.prism_uniform_tour_sharpness k hk D hD
  exact ⟨Sharpness.prism_simple k hk, Sharpness.prism_cubic k hk,
    Sharpness.prism_three_edge_connected k hk, h.1, h.2⟩

/-- **10. UNCONDITIONAL Squared-Cycle `11/8` Uniform-Experiment Sharpness (Proposition 1.4(b))**:
For every `n ≥ 7`, the squared cycle `C_n^2` is a simple connected 4-regular graph on which
every uniform-even-set completion rule `W(U) = 1_U + 2 · 1_{D(U)}` has average edge load at
least `11/16 - 1/n` (ratio at least `11/8 - 2/n` against `1/2`). -/
theorem squared_cycle_uniform_sharpness (n : ℕ) (hn : 7 ≤ n)
    (D : Finset (Sharpness.SqEdge n) → Finset (Sharpness.SqEdge n))
    (hD : letI : NeZero n := ⟨by omega⟩
      ∀ U ∈ (Sharpness.squaredCycle n (by omega)).coset ∅,
        ((Sharpness.squaredCycle n (by omega)).toSimpleGraph (U ∪ D U)).Preconnected) :
    letI : NeZero n := ⟨by omega⟩
    let avgLoad : ℚ :=
      (∑ U ∈ (Sharpness.squaredCycle n (by omega)).coset ∅, ((U.card + 2 * (D U).card : ℕ) : ℚ)) /
        (((Sharpness.squaredCycle n (by omega)).coset ∅).card * (Fintype.card (Sharpness.SqEdge n) : ℚ))
    Reduction.IsSimple (Sharpness.squaredCycle n (by omega)) ∧
    Reduction.IsRegular (Sharpness.squaredCycle n (by omega)) 4 ∧
    (Sharpness.squaredCycle n (by omega)).Connected ∧
    (11 / 16 : ℚ) - 1 / (n : ℚ) ≤ avgLoad ∧
    (11 / 8 : ℚ) - 2 / (n : ℚ) ≤ avgLoad / (1 / 2 : ℚ) := by
  have h := Sharpness.sq_uniform_tour_sharpness n hn D hD
  exact ⟨Sharpness.sq_simple n (by omega), Sharpness.sq_four_regular n (by omega),
    Sharpness.sq_connected n (by omega), h.1, h.2⟩

/-- **11. UNCONDITIONAL `C_{10}^2` Quarter-Marginal Good-Matching Obstruction (Proposition 6.4)**:
Every probability distribution on good perfect matchings of `C_{10}^2` assigns some even-index
long edge marginal probability at most `1/5 < 1/4`, ruling out uniform `1/4` marginals. -/
theorem C10_sq_quarter_marginal_obstruction
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (M : Ω → Finset (Sharpness.SqEdge 10))
    (hM : ∀ ω, Reduction.IsGoodPerfectMatching (Sharpness.squaredCycle 10 (by omega)) (M ω)) :
    (∃ e ∈ Sharpness.evenLongEdges 5,
      (∑ ω ∈ Finset.univ.filter (fun ω => e ∈ M ω), p ω) ≤ 1 / 5) ∧
    ¬ (∀ e : Sharpness.SqEdge 10,
      (1 / 4 : ℚ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => e ∈ M ω), p ω) :=
  Sharpness.no_uniform_quarter_good_pm_C10 p hp_nonneg hp_sum M hM

/-- **12. UNCONDITIONAL Exact `8/9` Multiplicity-2 Padding Lemma (Section 1.1)**:
Any finite-support distribution on bounded tours `W_e ∈ {0, 1, 2}` of `G : Multigraph V E`
with `E[W_e] ≤ 8/9` can be padded to exact mean `E[W'_e] = 8/9` on every edge while
preserving `G.TourBounded`. -/
theorem exact_eight_ninths_padding_mult_le_two {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Multigraph V E)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (W : Ω → E → ℕ) (hTour : ∀ ω, G.TourBounded (W ω))
    (hmean : ∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℚ) ≤ 8 / 9) :
    ∃ (p' : Ω × (E → Bool) → ℚ) (W' : Ω × (E → Bool) → E → ℕ),
      (∀ ω', 0 ≤ p' ω') ∧
      (∑ ω' : Ω × (E → Bool), p' ω' = 1) ∧
      (∀ ω', G.TourBounded (W' ω')) ∧
      (∀ e : E, ∑ ω' : Ω × (E → Bool), p' ω' * (W' ω' e : ℚ) = 8 / 9) :=
  G.exact_eight_ninths_padding_core p hp_nonneg hp_sum W hTour hmean

/-- **13. Matching-Complement Components of Proposition 1.6 (even-order lift and odd-order root-slack inequality)**:
Combines the even-order 4-regular matching-complement lift to expected and deterministic
tour cost at most `(4/3) · c(x) = (4/3) · (2 ∑_v π_v)` with the odd-order root-slack
inequality `(8/9)(3 S + μ) - (125/128) μ = (4/3)(2 S) - (101/1152) μ ≤ (4/3)(2 S)`. -/
theorem matching_complement_four_thirds_even_and_odd {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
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
      (8 / 9 : ℚ) * (3 * S + μ) - (125 / 128 : ℚ) * μ ≤ (4 / 3 : ℚ) * (2 * S)) :=
  H.matching_complement_four_thirds_core hQ π hπ c hc M hM p hp_nonneg hp_sum W hTour hcover

/-- **14. Block-Gluing Interface at `w = 8/9` (Section 7)**:
If every minimal (cyclically 4-edge-connected) rooted cubic block `(B, r)` satisfies the local
rooted block condition `(R)` at `w = 8/9` (`3w - 2 = 2/3`), then every nonempty 3-edge-connected
cubic multigraph `G` admits an exact `8/9`-uniform multiplicity-2 tour cover. -/
theorem block_gluing_uniform_tour_cover_eight_ninths.{u}
    (hLocal : ∀ {V' E' : Type u} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (B : Coset.Multigraph V' E') (r : V'),
      BlockGluing.IsMinimalCubicBlock B → BlockGluing.RootedBlockCondition B r (8 / 9))
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (hne : Nonempty V)
    (hreg : Reduction.IsRegular G 3) (h3 : Reduction.IsKEdgeConnected G 3) :
    (3 * ((8 : ℚ) / 9) - 2 = 2 / 3) ∧
    (∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, Reduction.IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (8 / 9 : ℝ))) :=
  BlockGluing.block_gluing_uniform_tour_cover_eight_ninths hLocal G hne hreg h3

/-- **15. Block-Gluing Interface at Strict Slack `w_* = 8/9 - 1/23040` (Section 7 & Appendix A.1)**:
If every minimal (cyclically 4-edge-connected) rooted cubic block `(B, r)` satisfies the local
rooted block condition `(R)` at `w_* = 8/9 - 1/23040` (`3 w_* - 2 = 5119/7680`), then every
nonempty 3-edge-connected cubic multigraph `G` admits an exact `w_*`-uniform multiplicity-2
tour cover. -/
theorem block_gluing_uniform_tour_cover_strict_slack.{u}
    (hLocal : ∀ {V' E' : Type u} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (B : Coset.Multigraph V' E') (r : V'),
      BlockGluing.IsMinimalCubicBlock B → BlockGluing.RootedBlockCondition B r BlockGluing.wStrict)
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (hne : Nonempty V)
    (hreg : Reduction.IsRegular G 3) (h3 : Reduction.IsKEdgeConnected G 3) :
    (BlockGluing.wStrict = 20479 / 23040 ∧ 3 * BlockGluing.wStrict - 2 = 5119 / 7680) ∧
    (∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, Reduction.IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (BlockGluing.wStrict : ℝ))) :=
  BlockGluing.block_gluing_uniform_tour_cover_strict_slack hLocal G hne hreg h3

/-- **16. Quartic Atom Nonempty Component Bound (Lemma 4.5)**:
For every finite simple quartic atom `H` of order `n ≥ 5`,
`C(H) = E_U[c_+(A)] ≤ n / 16 + 11 / 16`. -/
theorem quartic_atom_C_bound {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {H : Coset.Multigraph V E} (hH : H.IsQuarticAtom) :
    ((∑ A ∈ H.coset ∅, (H.cPlus A : ℚ)) / (H.coset ∅).card) ≤
      (Fintype.card V : ℚ) / 16 + 11 / 16 :=
  Coset.Multigraph.quartic_atom_C_bound hH

/-- **17. Quartic Quotient Component Bound (Proof of Theorem 4.1 after Lemma 4.7)**:
For every finite simple quartic atom `H` of order `n ≥ 5` and every connected-parts partition
`π : V → Q` with `3 ≤ |Q|`,
`C(H / π) ≤ expandOrder(H / π) / 16 + 11 / 16`. -/
theorem quartic_quotient_C_bound {V E Q : Type*} [Fintype V] [Fintype E] [Fintype Q]
    [DecidableEq V] [DecidableEq E] [DecidableEq Q]
    {H : Coset.Multigraph V E} (hH : H.IsQuarticAtom)
    {π : V → Q} (hπ : H.ConnectedPartition π) (h3 : 3 ≤ Fintype.card Q) :
    let J := H.quotient π
    (∑ B ∈ J.coset ∅, (J.cPlus B : ℚ)) / ((J.coset ∅).card : ℚ) ≤
      (J.expandOrder : ℚ) / 16 + 11 / 16 :=
  Coset.Multigraph.quartic_quotient_C_bound hH hπ h3

/-- **18. Quartic Atom Uniform Partition Bound (Theorem 4.1)**:
For every finite simple quartic atom `H` of order `n ≥ 5` and every connected-parts partition
`π : V → Q` with `2 ≤ |Q|`,
`E_U[κ(H / π, proj π A) - 1] ≤ (3 / 32 - 5 / (32 * n)) * m_π`. -/
theorem quartic_atom_uniform_partition_bound {V E Q : Type*} [Fintype V] [Fintype E] [Fintype Q]
    [DecidableEq V] [DecidableEq E] [DecidableEq Q]
    {H : Coset.Multigraph V E} (hH : H.IsQuarticAtom)
    {π : V → Q} (hπ : H.ConnectedPartition π) (hQ2 : 2 ≤ Fintype.card Q) :
    let m : ℕ := Fintype.card (H.Crossing π)
    (∑ A ∈ H.coset ∅, (((H.quotient π).kappa (H.proj π A) - 1 : ℕ) : ℚ)) /
        ((H.coset ∅).card : ℚ) ≤
      (3 / 32 - 5 / (32 * (Fintype.card V : ℚ))) * (m : ℚ) :=
  Coset.Multigraph.quartic_atom_uniform_partition_bound hH hπ hQ2

/-- **19. Quartic Atom Tour-Cover Weight Bound (Theorem 1.2 Weight Form)**:
For every finite simple quartic atom `H` of order `n ≥ 5` and every connected-parts partition
`π : V → Q` with `2 ≤ |Q|`,
`m_π / 2 + 2 * E_U[κ(H / π, proj π A) - 1] ≤ (11 / 8 - 5 / (8 * n)) * (m_π / 2)`. -/
theorem quartic_atom_tour_cover_weight_bound {V E Q : Type*} [Fintype V] [Fintype E] [Fintype Q]
    [DecidableEq V] [DecidableEq E] [DecidableEq Q]
    {H : Coset.Multigraph V E} (hH : H.IsQuarticAtom)
    {π : V → Q} (hπ : H.ConnectedPartition π) (hQ2 : 2 ≤ Fintype.card Q) :
    let m : ℕ := Fintype.card (H.Crossing π)
    (m : ℚ) / 2 +
      2 * ((∑ A ∈ H.coset ∅, (((H.quotient π).kappa (H.proj π A) - 1 : ℕ) : ℚ)) /
        ((H.coset ∅).card : ℚ)) ≤
      (11 / 8 - 5 / (8 * (Fintype.card V : ℚ))) * ((m : ℚ) / 2) :=
  Coset.Multigraph.quartic_atom_tour_cover_weight_bound hH hπ hQ2

/-- **20. UNCONDITIONAL Lovász Splitting-Off Lemma (Preserving 4-Edge-Cuts)**:
For every Eulerian multigraph `J` and vertex `v` whose remaining non-trivial vertex cuts
in `V \ {v}` all have size at least 4, the edges incident to `v` can be completely paired off
while preserving 4-edge-connectivity on `V \ {v}`. -/
theorem lovasz_splitting_off {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (J : Coset.Multigraph V E) (v : V)
    (heven : ∀ x : V, Even (J.deg Finset.univ x))
    (hcut4 : ∀ X : Finset {x : V // x ≠ v}, X.Nonempty → X ≠ Finset.univ →
      4 ≤ (J.edgesCut (X.map ⟨Subtype.val, Subtype.val_injective⟩)).card) :
    let R := {x : V // x ≠ v}
    let Sv := {e : E // J.u e = v ∨ J.v e = v}
    let endpt : Sv → R := fun e =>
      if hu : J.u e.1 = v then ⟨J.v e.1, fun hv => J.loopless e.1 (hu.trans hv.symm)⟩
      else ⟨J.u e.1, hu⟩
    let eR : Finset R → ℕ := fun X =>
      (Finset.univ.filter fun e : E =>
        ∃ (hu : J.u e ≠ v) (hv : J.v e ≠ v),
          (⟨J.u e, hu⟩ ∈ X ∧ ⟨J.v e, hv⟩ ∉ X) ∨ (⟨J.u e, hu⟩ ∉ X ∧ ⟨J.v e, hv⟩ ∈ X)).card
    let k := J.deg Finset.univ v / 2
    ∃ slot : Sv → Fin k,
      (∀ i : Fin k, (Finset.univ.filter fun e : Sv => slot e = i).card = 2) ∧
      (∀ X : Finset R, X.Nonempty → X ≠ Finset.univ →
        4 ≤ eR X + (Finset.univ.filter fun i : Fin k =>
          (∃ e : Sv, slot e = i ∧ endpt e ∈ X) ∧ (∃ e : Sv, slot e = i ∧ endpt e ∉ X)).card) :=
  Coset.Multigraph.lovasz_splitting_off J v heven hcut4

/-- **21. UNCONDITIONAL Pointwise `K_{2,3}`-to-Triangle Replacement Bound (Lemma 4.4)**:
Over every even port pattern `P` and valid external tip-connectivity labeling `lab`,
replacing `K_{2,3}` by `K_3` changes the component sum by `0` on orbits `o110`/`o211` and
by at most `+1` on the remaining four orbits (total excess `≤ 1/16`). -/
theorem K23_vs_triangle_pointwise (P : Finset (Fin 6)) (hP : P ∈ Coset.evenPortPatterns)
    (lab : Fin 3 → Fin 3) (hval : Coset.ValidExtLab P lab) :
    ((Coset.portOrbit P = .o110 ∨ Coset.portOrbit P = .o211) →
      (∑ J ∈ Coset.gadgetK23.coset (Coset.oddTips5 P), Coset.cMeetK23 J P lab) =
        2 * (∑ J ∈ Coset.gadgetK3.coset (Coset.oddTips P), Coset.cMeetK3 J P lab)) ∧
    ((Coset.portOrbit P = .o000 ∨ Coset.portOrbit P = .o200 ∨
      Coset.portOrbit P = .o220 ∨ Coset.portOrbit P = .o222) →
      (∑ J ∈ Coset.gadgetK23.coset (Coset.oddTips5 P), Coset.cMeetK23 J P lab) ≤
        2 * (∑ J ∈ Coset.gadgetK3.coset (Coset.oddTips P), Coset.cMeetK3 J P lab) + 1) :=
  Coset.K23_vs_triangle_pointwise P hP lab hval

/-- **22. UNCONDITIONAL Cycle-Space Edge Deletion Bound (Lemma 4.2)**:
For any non-parallel edge `e₀ = xy` with connected remainder `V \ {x, y}` and degrees
`a + 1, b + 1` (`a, b ≥ 1`), `C(G) ≤ C(G - e₀) + 2 / 2^(a + b)`. -/
theorem edge_deletion_C_bound {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Coset.Multigraph V E) (e₀ : E) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hnopar : ∀ e : E, ((G.u e = G.u e₀ ∧ G.v e = G.v e₀) ∨
      (G.u e = G.v e₀ ∧ G.v e = G.u e₀)) → e = e₀)
    (hRconn : ∀ r₁ ∈ (Finset.univ.erase (G.u e₀)).erase (G.v e₀),
              ∀ r₂ ∈ (Finset.univ.erase (G.u e₀)).erase (G.v e₀),
              (G.toSimpleGraph (G.edgesIn ((Finset.univ.erase (G.u e₀)).erase (G.v e₀)))).Reachable r₁ r₂)
    (hdegx : G.deg Finset.univ (G.u e₀) = a + 1)
    (hdegy : G.deg Finset.univ (G.v e₀) = b + 1) :
    ((∑ A ∈ G.coset ∅, (G.cPlus A : ℚ)) / (G.coset ∅).card) ≤
      ((∑ Z ∈ (G.deleteEdge e₀).coset ∅, ((G.deleteEdge e₀).cPlus Z : ℚ)) /
        ((G.deleteEdge e₀).coset ∅).card) +
      (2 : ℚ) / (2 : ℚ) ^ (a + b) :=
  Coset.Multigraph.edge_deletion_C_bound G e₀ ha hb hnopar hRconn hdegx hdegy

/-- **23. UNCONDITIONAL Resolution of `Target_CubicUniformTourCoverEightNinths` (Theorem 1.1)**:
Every finite simple 3-edge-connected cubic graph `G` on `N ≥ 4` vertices admits a finitely
supported distribution on connected spanning Eulerian multisets `W` with `W_e ∈ {0, 1, 2}` and
`E[W_e] ≤ 8/9` simultaneously for every edge `e`
(Haddadan–Newman–Ravi Conjecture 2 / Haddadan–Newman Conjecture 4). -/
theorem target_cubic_eight_ninths : Target_CubicUniformTourCoverEightNinths :=
  EightNinths.target_cubic_eight_ninths_unconditional

/-- **24. UNCONDITIONAL Exact `8/9` Uniform Tour Cover (Theorem 1.1, All 3-EC Cubic Multigraphs)**:
Every nonempty finite loopless 3-edge-connected cubic multigraph `G` admits a finite-support
distribution on spanning Eulerian multiplicity-`≤ 2` tours with exact edge marginal `= 8/9`
simultaneously on every edge. -/
theorem cubic_uniform_tour_cover_eight_ninths.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) [Nonempty V]
    (hreg : Reduction.IsRegular G 3) (h3 : Reduction.IsKEdgeConnected G 3) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, Reduction.IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (8 / 9 : ℝ)) :=
  EightNinths.cubic_uniform_tour_cover_eight_ninths.{u} G hreg h3

/-- **25. UNCONDITIONAL Strict-Slack `8/9 - 1/23040` Uniform Tour Cover**:
Every nonempty finite loopless 3-edge-connected cubic multigraph `G` admits a finite-support
distribution on spanning Eulerian multiplicity-`≤ 2` tours with exact edge marginal
`= 8/9 - 1/23040` simultaneously on every edge. -/
theorem cubic_uniform_tour_cover_strict_slack.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) [Nonempty V]
    (hreg : Reduction.IsRegular G 3) (h3 : Reduction.IsKEdgeConnected G 3) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, Reduction.IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (8 / 9 - 1 / 23040 : ℝ)) :=
  EightNinths.cubic_uniform_tour_cover_strict_slack.{u} G hreg h3

/-- **26. UNCONDITIONAL Exact `4/3` Metric TSP Ratio at Every `2/3`-Uniform Point**:
Every finite loopless 3-edge-connected cubic multigraph `G` on `N ≥ 2` vertices admits a bounded
tour law with exact edge load `8/9` and exact expected cost `(4/3) * ∑ e, c e * (2/3)`. -/
theorem target_eight_ninths_metric_tsp
    (N M : ℕ) (G : Multigraph (Fin N) (Fin M))
    (hN : 2 ≤ N) (hC : G.Cubic) (h3 : G.KEdgeConnected 3) :
    ∃ ν : Law {W : Fin M → ℕ // G.TourBounded W},
      (∀ e : Fin M, ν.avg (fun W => (W.1 e : ℝ)) = 8 / 9) ∧
      (∀ c : Fin M → ℝ, ν.avg (fun W => ∑ e : Fin M, c e * (W.1 e : ℝ)) =
        (4 / 3 : ℝ) * ∑ e : Fin M, c e * (2 / 3 : ℝ)) :=
  EightNinths.target_eight_ninths_metric_tsp N M G hN hC h3

/-- **27. UNCONDITIONAL Strict-Slack `4/3 - 1/15360` Metric TSP Ratio at Every `2/3`-Uniform Point**:
Every finite loopless 3-edge-connected cubic multigraph `G` on `N ≥ 2` vertices admits a bounded
tour law with exact edge load `8/9 - 1/23040` and exact metric TSP cost ratio `4/3 - 1/15360`
at the `2/3`-uniform subtour point. -/
theorem target_strict_slack_metric_tsp
    (N M : ℕ) (G : Multigraph (Fin N) (Fin M))
    (hN : 2 ≤ N) (hC : G.Cubic) (h3 : G.KEdgeConnected 3) :
    ∃ ν : Law {W : Fin M → ℕ // G.TourBounded W},
      (∀ e : Fin M, ν.avg (fun W => (W.1 e : ℝ)) = 8 / 9 - 1 / 23040) ∧
      (∀ c : Fin M → ℝ, ν.avg (fun W => ∑ e : Fin M, c e * (W.1 e : ℝ)) =
        (4 / 3 - 1 / 15360 : ℝ) * ∑ e : Fin M, c e * (2 / 3 : ℝ)) :=
  EightNinths.target_strict_slack_metric_tsp N M G hN hC h3

/-- **28. UNCONDITIONAL Simultaneous-Deletions Bound (Lemma 9.1)**:
Discharges `EightNinths.SimultaneousDeletionHypothesis` unconditionally across all universe levels. -/
theorem simultaneous_deletions_bound.{u} :
    EightNinths.SimultaneousDeletionHypothesis.{u} :=
  EightNinths.simultaneousDeletionHypothesis_holds.{u}

/-! ## Additional Verified Nonvacuity & Structural Checkpoints -/

/-- Verified base cases & nonvacuity witnesses for Lemma `C0` (`Θ₃` and `K₄`). -/
theorem C0_nonvacuous_witnesses :
    theta3.Cubic ∧ theta3.KEdgeConnected 3 ∧ theta3.SatisfiesC0 ∧
    K4.Simple ∧ K4.Cubic ∧ K4.KEdgeConnected 3 ∧ K4.SatisfiesC0 :=
  ⟨theta3_cubic, theta3_threeEdgeConnected, theta3_satisfiesC0,
   K4_simple, K4_cubic, K4_threeEdgeConnected, K4_satisfiesC0⟩

/-- Verified equal coset cardinalities: `|J_T| = |C(G)|` for every connected
multigraph and every even terminal set `T`. -/
theorem four_terminal_coset_equal_card (N M : ℕ) (G : Multigraph (Fin N) (Fin M))
    (hconn : G.Connected) (T : Finset (Fin N)) (heven : Even T.card) :
    (G.joinSet T).card = G.cycleSpace.card :=
  G.card_joinSet_eq_card_cycleSpace hconn heven

/-- Verified Blackboard Cap Identity (Lemma 7.1):
for every degree-3 cap vertex `u` and every even subgraph `A`,
deleting the cap subtracts exactly 2 from the partition cost `ℓ`. -/
theorem blackboard_cap_identity {V E Q : Type*} [Fintype V] [Fintype E] [Fintype Q]
    [DecidableEq V] [DecidableEq E] [DecidableEq Q] [Nonempty Q]
    (G : Multigraph V E) (u : V) (hdeg : G.deg u = 3)
    (π_in : InnerV u → Q) {A : Finset E} (hA : G.EvenSubgraph A) :
    (G.deleteCap u).partCost π_in (G.innerEdges u A) + 2 =
      G.partCost (extendCap u π_in) A :=
  G.cap_gluing_identity u hdeg π_in hA

end CubicTSP.Challenge
