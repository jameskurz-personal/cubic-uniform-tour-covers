module
public import CubicTSP.PathTransferAndCapIdentity

@[expose] public section

/-!
# Matching-Complement Bridge to 4/3 and Exact 8/9 Multiplicity-2 Padding

This module formalizes two structural results from Sections 1 and 6:

1. **Exact 8/9 Multiplicity-2 Padding Lemma (Section 1.1):**
   Given any finite-support probability distribution of tours `W` of a finite loopless
   multigraph `G` with edge multiplicities `W_e ∈ {0, 1, 2}` and expected loads
   `E[W_e] ≤ 8/9` for every edge `e`, there exists a finite-support probability
   distribution of tours `W'` of `G` with **exact** expected loads `E[W'_e] = 8/9`
   for every edge `e` while preserving `W'_e ∈ {0, 1, 2}` everywhere.
   The proof uses the exact multiplicity-2 identity
   `E[W_e] + 2 · Pr(W_e = 0) = 2 - Pr(W_e = 1) ≥ 1 > 8/9`,
   which yields `0 ≤ (8/9 - E[W_e]) / (2 · Pr(W_e = 0)) ≤ 1` and pads only unused edges
   independently with two copies. (Proved generally for every target `α ≤ 1` in
   `exact_alpha_padding_mult_le_two`, and specialized to `α = 8/9` in
   `exact_eight_ninths_padding_mult_le_two`.)

2. **Matching-Complement Reduction to 4/3 (Proposition 1.6 & Lemma 6.1):**
   - `weighted_handshaking`: `∑_{e ∈ S} (π(u e) + π(v e)) = ∑_v deg_S(v) · π(v)`.
   - `vertex_potential_nonneg` (Lemma 6.1(ii)): nonnegativity of vertex potentials `π_v ≥ 0`
     under the metric triangle inequality when `π_u + π_v ≤ c_{uv}` with equality on `E(H)`.
   - `half_integral_cost_eq_two_sum_potential` (Lemma 6.1(iii)): `c · (1/2 · 1_E) = 2 ∑_v π_v`
     for every 4-regular multigraph `H`.
   - `delete_perfect_matching_cubic`: deleting a perfect matching `M` from a 4-regular
     multigraph `H` yields a cubic multigraph `H - M`.
   - `even_atom_good_matching_gives_four_thirds`: given a 4-regular graph `H` (in particular
     any even-order quartic atom), nonnegative vertex potentials `π_v ≥ 0` inducing
     `c_e = π(u e) + π(v e)`, a good perfect matching `M` (so `H - M` is 3-edge-connected
     cubic), and an `8/9`-uniform tour cover on `H - M`, the lifted distribution of tours
     on `H` has expected cost at most `(4/3) · c(x) = (4/3) · (2 ∑_v π_v)`, and some
     deterministic tour in its support attains cost at most `(4/3) · c(x)`.
   - `odd_atom_root_slack_gives_four_thirds`: the exact rational root-slack inequality
     `(8/9)(3 S + μ) - (125/128) μ = (4/3)(2 S) - (101/1152) μ ≤ (4/3)(2 S)` for `μ ≥ 0`.
-/

open Finset
open CubicTSP.Coset
open CubicTSP.Coset.Multigraph

namespace CubicTSP.Reduction

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ## Section 1: Tours, Regularity, Edge Connectivity, and Subgraph Deletion -/

/-- Multiset degree of vertex `v` under edge-multiplicity vector `W : E → ℕ`. -/
def multDeg (G : Multigraph V E) (W : E → ℕ) (v : V) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => G.u e = v ∨ G.v e = v), W e

/-- Support of an edge-multiplicity vector `W : E → ℕ`. -/
def supportEdges (W : E → ℕ) : Finset E :=
  Finset.univ.filter (fun e => 0 < W e)

/-- A tour of `G` is a connected spanning multiset of edges `W : E → ℕ` in which every
vertex has even degree. -/
def IsTour (G : Multigraph V E) (W : E → ℕ) : Prop :=
  (∀ v : V, Even (multDeg G W v)) ∧ (G.toSimpleGraph (supportEdges W)).Preconnected

/-- `G` is `d`-regular if every vertex has total degree `d`. -/
def IsRegular (G : Multigraph V E) (d : ℕ) : Prop :=
  ∀ v : V, G.deg Finset.univ v = d

/-- `G` is simple if no two distinct edge labels share the same unordered pair of endpoints. -/
def IsSimple (G : Multigraph V E) : Prop :=
  ∀ e₁ e₂ : E,
    ((G.u e₁ = G.u e₂ ∧ G.v e₁ = G.v e₂) ∨ (G.u e₁ = G.v e₂ ∧ G.v e₁ = G.u e₂)) → e₁ = e₂

/-- `G` is `k`-edge-connected if every nonempty proper vertex cut has at least `k` edges. -/
def IsKEdgeConnected (G : Multigraph V E) (k : ℕ) : Prop :=
  ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → k ≤ (G.edgesCut X).card

/-- A quartic atom is a simple connected 4-regular graph of order at least 5 in which
every proper cut (both shores of size at least 2) has at least 6 edges. -/
def IsQuarticAtom (H : Multigraph V E) : Prop :=
  IsSimple H ∧ H.Connected ∧ IsRegular H 4 ∧ 5 ≤ Fintype.card V ∧
    ∀ X : Finset V, 2 ≤ X.card → 2 ≤ (Finset.univ \ X).card → 6 ≤ (H.edgesCut X).card

/-- A subset of edges `M ⊆ E` is a perfect matching if every vertex is incident to
exactly one edge of `M`. -/
def IsPerfectMatching (G : Multigraph V E) (M : Finset E) : Prop :=
  ∀ v : V, G.deg M v = 1

/-- Subgraph `G - M` obtained by deleting an edge subset `M ⊆ E`. -/
def deleteEdges (G : Multigraph V E) (M : Finset E) : Multigraph V {e : E // e ∉ M} where
  u e := G.u e.1
  v e := G.v e.1
  loopless e := G.loopless e.1

/-- A perfect matching `M` of `H` is good if `H - M` is 3-edge-connected. -/
def IsGoodPerfectMatching (H : Multigraph V E) (M : Finset E) : Prop :=
  IsPerfectMatching H M ∧ IsKEdgeConnected (deleteEdges H M) 3

/-- Lift an edge-multiplicity vector on `H - M` to `H` by assigning multiplicity `0` on `M`. -/
def liftMult (M : Finset E) (W : {e : E // e ∉ M} → ℕ) (e : E) : ℕ :=
  if h : e ∈ M then 0 else W ⟨e, h⟩

/-! ## Section 2: Exact Multiplicity-2 Padding Lemma (Section 1.1) -/

/-- Product-sum identity for independent Bernoulli flips `b : E → Bool`. -/
lemma sum_bool_prod_eq_prod_add (f : E → Bool → ℚ) :
    ∑ b : E → Bool, ∏ e : E, f e (b e) = ∏ e : E, (f e true + f e false) := by
  rw [← Fintype.prod_sum (fun e b => f e b)]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp

/-- Total probability mass of a product Bernoulli distribution on `E → Bool` is `1`. -/
lemma sum_bool_bernoulli_eq_one (q : E → ℚ) :
    ∑ b : E → Bool, ∏ e : E, (if b e then q e else 1 - q e) = 1 := by
  rw [sum_bool_prod_eq_prod_add (fun e b => if b then q e else 1 - q e)]
  refine Finset.prod_eq_one fun e _ => ?_
  simp

/-- Marginal of a product Bernoulli distribution on the single event `b e₀ = true`. -/
lemma sum_bool_ite_prod_eq (q : E → ℚ) (e₀ : E) :
    ∑ b : E → Bool, (if b e₀ then (∏ e : E, if b e then q e else 1 - q e) else 0) = q e₀ := by
  let f : E → Bool → ℚ := fun e b =>
    if e = e₀ then (if b then q e else 0) else (if b then q e else 1 - q e)
  have hterm : ∀ b : E → Bool,
      (if b e₀ then (∏ e : E, if b e then q e else 1 - q e) else 0) = ∏ e : E, f e (b e) := by
    intro b
    cases hb : b e₀ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [f, hb])
    | true =>
      simp only [↓reduceIte]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e = e₀
      · subst he; simp [f, hb]
      · simp [f, he]
  simp_rw [hterm]
  rw [sum_bool_prod_eq_prod_add]
  rw [Finset.prod_eq_single e₀]
  · simp [f]
  · intro e _ he
    simp [f, he]
  · intro h; exact absurd (Finset.mem_univ e₀) h

/-- Pointwise multiplicity-2 identity: for `w ≤ 2`,
`w + 2 · 1_{w = 0} = 2 - 1_{w = 1}` (and hence `≥ 1`). -/
lemma mult_add_two_zero_ind_eq {w : ℕ} (hw : w ≤ 2) :
    (w : ℚ) + 2 * (if w = 0 then (1 : ℚ) else 0) = 2 - (if w = 1 then (1 : ℚ) else 0) := by
  interval_cases w <;> norm_num

omit [Fintype E] [DecidableEq E] in
/-- Exact identity from Section 1.1: for any finite-support distribution of edge
multiplicities `W_e ∈ {0, 1, 2}`,
`E[W_e] + 2 · Pr(W_e = 0) = 2 - Pr(W_e = 1) ≥ 1`. -/
theorem mean_add_two_zero_prob_eq {Ω : Type*} [Fintype Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (W : Ω → E → ℕ) (hW_le : ∀ ω e, W ω e ≤ 2) (e : E) :
    (∑ ω : Ω, p ω * (W ω e : ℚ)) +
        2 * (∑ ω ∈ Finset.univ.filter (fun ω => W ω e = 0), p ω) =
      2 - (∑ ω ∈ Finset.univ.filter (fun ω => W ω e = 1), p ω) ∧
    (1 : ℚ) ≤ (∑ ω : Ω, p ω * (W ω e : ℚ)) +
        2 * (∑ ω ∈ Finset.univ.filter (fun ω => W ω e = 0), p ω) := by
  have hid :
      (∑ ω : Ω, p ω * (W ω e : ℚ)) +
        2 * (∑ ω ∈ Finset.univ.filter (fun ω => W ω e = 0), p ω) =
      2 - (∑ ω ∈ Finset.univ.filter (fun ω => W ω e = 1), p ω) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hpt : ∀ ω : Ω,
        p ω * (W ω e : ℚ) + 2 * (if W ω e = 0 then p ω else 0) =
          2 * p ω - (if W ω e = 1 then p ω else 0) := by
      intro ω
      have hle := hW_le ω e
      generalize hval : W ω e = w at hle ⊢
      interval_cases w <;> simp <;> ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]
  refine ⟨hid, ?_⟩
  rw [hid]
  have hpr1_le : ∑ ω ∈ Finset.univ.filter (fun ω => W ω e = 1), p ω ≤ 1 := by
    calc ∑ ω ∈ Finset.univ.filter (fun ω => W ω e = 1), p ω
        ≤ ∑ ω : Ω, p ω := Finset.sum_le_univ_sum_of_nonneg hp_nonneg
      _ = 1 := hp_sum
  linarith

omit [Fintype V] [DecidableEq E] in
/-- Adding two copies of an arbitrary subset of unused edges preserves the `IsTour` property
and preserves the multiplicity bound `≤ 2`. -/
lemma pad_unused_edges_isTour (G : Multigraph V E) (W : E → ℕ) (hW : IsTour G W)
    (hW_le : ∀ e, W e ≤ 2) (b : E → Bool) :
    IsTour G (fun e => if W e = 0 ∧ b e then 2 else W e) ∧
      ∀ e, (if W e = 0 ∧ b e then 2 else W e) ≤ 2 := by
  let W' : E → ℕ := fun e => if W e = 0 ∧ b e then 2 else W e
  have hle : ∀ e, W' e ≤ 2 := by
    intro e
    dsimp [W']
    split_ifs
    · omega
    · exact hW_le e
  refine ⟨⟨?_, ?_⟩, hle⟩
  · intro v
    change Even (multDeg G W' v)
    have hdiff : ∀ e : E, W' e = W e + (if W e = 0 ∧ b e then 2 else 0) := by
      intro e
      dsimp [W']
      by_cases h : W e = 0 ∧ b e = true
      · simp [h]
      · simp [h]
    unfold multDeg
    simp_rw [hdiff]
    rw [Finset.sum_add_distrib]
    refine Even.add (hW.1 v) ?_
    refine Finset.even_sum _ fun e _ => ?_
    split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  · intro x y
    have hsub : supportEdges W ⊆ supportEdges W' := by
      intro e he
      simp only [supportEdges, mem_filter, mem_univ, true_and] at he ⊢
      dsimp [W']
      split_ifs with h
      · omega
      · exact he
    exact G.reachable_mono hsub (hW.2 x y)

omit [Fintype V] in
/-- **General Exact Multiplicity-2 Padding Lemma (Section 1.1):**
Given ANY finite-support probability distribution `(Ω, p, W)` of tours of `G` with
`W_e ∈ {0, 1, 2}` and `E[W_e] ≤ α` for some target `α ≤ 1`, there exists a finite-support
probability distribution `(Ω × (E → Bool), p', W')` of tours of `G` with `W'_e ∈ {0, 1, 2}`
and **exact** expected load `E[W'_e] = α` for every edge `e : E`. -/
theorem exact_alpha_padding_mult_le_two (G : Multigraph V E)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (W : Ω → E → ℕ) (hTour : ∀ ω, IsTour G (W ω)) (hW_le : ∀ ω e, W ω e ≤ 2)
    (α : ℚ) (hα_le_one : α ≤ 1)
    (hmean : ∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℚ) ≤ α) :
    ∃ (p' : Ω × (E → Bool) → ℚ) (W' : Ω × (E → Bool) → E → ℕ),
      (∀ ω', 0 ≤ p' ω') ∧
      (∑ ω' : Ω × (E → Bool), p' ω' = 1) ∧
      (∀ ω', IsTour G (W' ω')) ∧
      (∀ ω' e, W' ω' e ≤ 2) ∧
      (∀ e : E, ∑ ω' : Ω × (E → Bool), p' ω' * (W' ω' e : ℚ) = α) := by
  let μ : E → ℚ := fun e => ∑ ω : Ω, p ω * (W ω e : ℚ)
  let z : E → ℚ := fun e => ∑ ω ∈ Finset.univ.filter (fun ω => W ω e = 0), p ω
  let q : E → ℚ := fun e => if z e = 0 then 0 else (α - μ e) / (2 * z e)
  have hz_nonneg : ∀ e, 0 ≤ z e := fun e =>
    Finset.sum_nonneg fun ω _ => hp_nonneg ω
  have hge1 : ∀ e, (1 : ℚ) ≤ μ e + 2 * z e := fun e =>
    (mean_add_two_zero_prob_eq p hp_nonneg hp_sum W hW_le e).2
  have hq_nonneg : ∀ e, 0 ≤ q e := by
    intro e
    dsimp [q]
    split_ifs with hz0
    · exact le_rfl
    · have hzpos : 0 < z e := lt_of_le_of_ne (hz_nonneg e) (Ne.symm hz0)
      exact div_nonneg (sub_nonneg.mpr (hmean e)) (by linarith)
  have hq_le_one : ∀ e, q e ≤ 1 := by
    intro e
    dsimp [q]
    split_ifs with hz0
    · norm_num
    · have hzpos : 0 < z e := lt_of_le_of_ne (hz_nonneg e) (Ne.symm hz0)
      rw [div_le_one (by linarith)]
      linarith [hge1 e, hα_le_one]
  have h2zq : ∀ e, 2 * z e * q e = α - μ e := by
    intro e
    dsimp [q]
    split_ifs with hz0
    · have h1 := hge1 e
      have h2 := hmean e
      rw [hz0] at h1 ⊢
      linarith
    · have h2z : 2 * z e ≠ 0 := mul_ne_zero (by norm_num) hz0
      field_simp [h2z]
  let p' : Ω × (E → Bool) → ℚ := fun ω' =>
    p ω'.1 * ∏ e : E, (if ω'.2 e then q e else 1 - q e)
  let W' : Ω × (E → Bool) → E → ℕ := fun ω' e =>
    if W ω'.1 e = 0 ∧ ω'.2 e then 2 else W ω'.1 e
  refine ⟨p', W', ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨ω, b⟩
    refine mul_nonneg (hp_nonneg ω) (Finset.prod_nonneg fun e _ => ?_)
    split_ifs
    · exact hq_nonneg e
    · linarith [hq_le_one e]
  · simp only [p']
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_bool_bernoulli_eq_one, mul_one]
    exact hp_sum
  · intro ⟨ω, b⟩
    exact (pad_unused_edges_isTour G (W ω) (hTour ω) (hW_le ω) b).1
  · intro ⟨ω, b⟩ e
    exact (pad_unused_edges_isTour G (W ω) (hTour ω) (hW_le ω) b).2 e
  · intro e₀
    simp only [p', W']
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ ω : Ω, ∀ b : E → Bool,
        p ω * (∏ e : E, if b e = true then q e else 1 - q e) *
            ((if W ω e₀ = 0 ∧ b e₀ = true then 2 else W ω e₀ : ℕ) : ℚ) =
          (p ω * (W ω e₀ : ℚ)) * (∏ e : E, if b e = true then q e else 1 - q e) +
          (if W ω e₀ = 0 then 2 * p ω else 0) *
            (if b e₀ = true then (∏ e : E, if b e = true then q e else 1 - q e) else 0) := by
      intro ω b
      by_cases h0 : W ω e₀ = 0 <;> cases hb : b e₀ <;> simp [h0] <;> ring
    have hinner : ∀ ω : Ω,
        ∑ b : E → Bool,
          p ω * (∏ e : E, if b e = true then q e else 1 - q e) *
              ((if W ω e₀ = 0 ∧ b e₀ = true then 2 else W ω e₀ : ℕ) : ℚ) =
          p ω * (W ω e₀ : ℚ) + (if W ω e₀ = 0 then 2 * p ω else 0) * q e₀ := by
      intro ω
      simp_rw [hsplit ω]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_bool_bernoulli_eq_one, sum_bool_ite_prod_eq, mul_one]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib]
    have hsecond :
        ∑ ω : Ω, (if W ω e₀ = 0 then 2 * p ω else 0) * q e₀ = 2 * z e₀ * q e₀ := by
      rw [← Finset.sum_mul]
      congr 1
      dsimp [z]
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> ring
    rw [hsecond, h2zq e₀]
    dsimp [μ]
    ring

omit [Fintype V] in
/-- **Exact `8/9` Multiplicity-2 Padding Lemma (Section 1.1):**
Given ANY finite-support probability distribution of tours `W` of `G` with edge
multiplicities `W_e ∈ {0, 1, 2}` and `E[W_e] ≤ 8/9` for every edge `e`, there exists
a finite-support probability distribution of tours `W'` of `G` with **exact** expected
load `E[W'_e] = 8/9` for every edge `e`, while preserving `W'_e ∈ {0, 1, 2}` everywhere. -/
theorem exact_eight_ninths_padding_mult_le_two (G : Multigraph V E)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (W : Ω → E → ℕ) (hTour : ∀ ω, IsTour G (W ω)) (hW_le : ∀ ω e, W ω e ≤ 2)
    (hmean : ∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℚ) ≤ 8 / 9) :
    ∃ (p' : Ω × (E → Bool) → ℚ) (W' : Ω × (E → Bool) → E → ℕ),
      (∀ ω', 0 ≤ p' ω') ∧
      (∑ ω' : Ω × (E → Bool), p' ω' = 1) ∧
      (∀ ω', IsTour G (W' ω')) ∧
      (∀ ω' e, W' ω' e ≤ 2) ∧
      (∀ e : E, ∑ ω' : Ω × (E → Bool), p' ω' * (W' ω' e : ℚ) = 8 / 9) :=
  exact_alpha_padding_mult_le_two G p hp_nonneg hp_sum W hTour hW_le (8 / 9) (by norm_num) hmean

/-! ## Section 3: Vertex Potentials and Weighted Handshaking (Lemma 6.1) -/

omit [Fintype E] [DecidableEq E] in
/-- Weighted handshaking identity: for any edge subset `S ⊆ E` and vertex potentials `π : V → ℚ`,
`∑_{e ∈ S} (π(u e) + π(v e)) = ∑_{v ∈ V} deg_S(v) · π(v)`. -/
theorem weighted_handshaking (G : Multigraph V E) (S : Finset E) (π : V → ℚ) :
    ∑ e ∈ S, (π (G.u e) + π (G.v e)) = ∑ v : V, (G.deg S v : ℚ) * π v := by
  have hend : ∀ e : E,
      π (G.u e) + π (G.v e) = ∑ v : V, if G.u e = v ∨ G.v e = v then π v else 0 := by
    intro e
    have hset : Finset.univ.filter (fun v : V => G.u e = v ∨ G.v e = v) = {G.u e, G.v e} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      tauto
    rw [← Finset.sum_filter, hset, Finset.sum_pair (G.loopless e)]
  simp_rw [hend]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter]
  simp only [Multigraph.deg, Finset.sum_const, nsmul_eq_mul]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- **Lemma 6.1(ii) (Vertex Potential Nonnegativity):**
If `c` is a symmetric metric satisfying the triangle inequality on `V`, `π_a + π_b ≤ c_{ab}`
for all pairs with equality on every edge of `H`, and every vertex `v` has at least two
distinct neighbors in `H`, then `π_v ≥ 0` for all `v ∈ V`. -/
theorem vertex_potential_nonneg (H : Multigraph V E) (c : V → V → ℚ) (π : V → ℚ)
    (htri : ∀ x y z : V, c x z ≤ c x y + c y z)
    (hsym : ∀ x y : V, c x y = c y x)
    (hdual : ∀ x y : V, π x + π y ≤ c x y)
    (htight : ∀ e : E, π (H.u e) + π (H.v e) = c (H.u e) (H.v e))
    (h2nbr : ∀ v : V, ∃ a b : V, a ≠ b ∧
      (H.toSimpleGraph Finset.univ).Adj v a ∧ (H.toSimpleGraph Finset.univ).Adj v b) :
    ∀ v : V, 0 ≤ π v := by
  intro v
  obtain ⟨a, b, _, hva, hvb⟩ := h2nbr v
  have hcva : c v a = π v + π a := by
    rcases hva with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [← h1, ← h2, ← htight e]
    · rw [← h1, ← h2, hsym, ← htight e]; ring
  have hcvb : c v b = π v + π b := by
    rcases hvb with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [← h1, ← h2, ← htight e]
    · rw [← h1, ← h2, hsym, ← htight e]; ring
  have h1 : π a + π b ≤ c a b := hdual a b
  have h2 : c a b ≤ c a v + c v b := htri a v b
  rw [hsym a v, hcva, hcvb] at h2
  linarith

omit [DecidableEq E] in
/-- **Lemma 6.1(iii) (Half-Integral LP Value):**
For any 4-regular multigraph `H` with edge costs `c_e = π(u e) + π(v e)`, the cost of the
half-integral vector `x = (1/2) · 1_{E(H)}` equals `2 ∑_v π_v`. -/
theorem half_integral_cost_eq_two_sum_potential (H : Multigraph V E)
    (hreg : IsRegular H 4) (π : V → ℚ) (c : E → ℚ)
    (hc : ∀ e, c e = π (H.u e) + π (H.v e)) :
    ∑ e : E, ((1 / 2 : ℚ) * c e) = 2 * ∑ v : V, π v := by
  rw [← Finset.mul_sum]
  simp_rw [hc]
  rw [weighted_handshaking]
  have hdeg : ∀ v : V, (H.deg Finset.univ v : ℚ) * π v = 4 * π v := fun v => by
    rw [hreg v]; norm_num
  simp_rw [hdeg, ← Finset.mul_sum]
  ring

/-! ## Section 4: Matching Deletion and Tour Lifting (Proposition 1.6) -/

omit [Fintype V] in
/-- Degree in `G - M` equals degree in `univ \ M`. -/
lemma deg_deleteEdges (G : Multigraph V E) (M : Finset E) (v : V) :
    (deleteEdges G M).deg Finset.univ v = G.deg (Finset.univ \ M) v := by
  unfold Multigraph.deg deleteEdges
  apply Finset.card_bij (fun e _ => e.1)
  · intro e he
    simp only [mem_filter, mem_univ, true_and, mem_sdiff] at he ⊢
    exact ⟨e.2, he⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    simp only [mem_filter, mem_sdiff, mem_univ, true_and] at he
    exact ⟨⟨e, he.1⟩, by simp [he.2], rfl⟩

omit [Fintype V] in
/-- Degree splits additively across `univ \ M` and `M`. -/
lemma deg_sdiff_add_deg (G : Multigraph V E) (M : Finset E) (v : V) :
    G.deg (Finset.univ \ M) v + G.deg M v = G.deg Finset.univ v := by
  unfold Multigraph.deg
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
    by_cases hM : e ∈ M <;> simp [hM]
  · rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [mem_filter, mem_sdiff, mem_univ, true_and] at he1 he2
    exact he1.1 he2.1

omit [Fintype V] in
/-- Deleting a perfect matching `M` from a 4-regular multigraph `H` yields a cubic multigraph. -/
theorem delete_perfect_matching_cubic (H : Multigraph V E) (M : Finset E)
    (hreg : IsRegular H 4) (hM : IsPerfectMatching H M) :
    IsRegular (deleteEdges H M) 3 := by
  intro v
  rw [deg_deleteEdges]
  have hsum := deg_sdiff_add_deg H M v
  rw [hreg v, hM v] at hsum
  omega

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- Deleting a perfect matching from a simple multigraph leaves a simple multigraph. -/
lemma deleteEdges_simple (H : Multigraph V E) (M : Finset E) (hsim : IsSimple H) :
    IsSimple (deleteEdges H M) := by
  intro e₁ e₂ h
  exact Subtype.ext (hsim e₁.1 e₂.1 h)

omit [Fintype V] in
/-- Multiset degree of `liftMult M W` in `H` equals multiset degree of `W` in `H - M`. -/
lemma multDeg_liftMult (H : Multigraph V E) (M : Finset E)
    (W : {e : E // e ∉ M} → ℕ) (v : V) :
    multDeg H (liftMult M W) v = multDeg (deleteEdges H M) W v := by
  unfold multDeg
  have hzero :
      ∑ e ∈ Finset.univ.filter (fun e => H.u e = v ∨ H.v e = v), liftMult M W e =
        ∑ e ∈ (Finset.univ \ M).filter (fun e => H.u e = v ∨ H.v e = v), liftMult M W e := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro e he
      simp only [mem_filter, mem_sdiff, mem_univ, true_and] at he ⊢
      exact he.2
    · intro e _ henot
      simp only [mem_filter, mem_sdiff, mem_univ, true_and] at henot
      unfold liftMult
      split_ifs with hM
      · rfl
      · exfalso
        exact henot ⟨hM, by
          simp only [mem_filter, mem_univ, true_and] at *
          assumption⟩
  rw [hzero]
  symm
  refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
  · intro e he
    have he' : H.u e.1 = v ∨ H.v e.1 = v := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩, he'⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    have he' := Finset.mem_filter.mp he
    have hnotM : e ∉ M := (Finset.mem_sdiff.mp he'.1).2
    exact ⟨⟨e, hnotM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩, rfl⟩
  · intro e _
    simp [liftMult, e.2]

omit [Fintype V] in
/-- Lifting any tour `W` of `H - M` by assigning multiplicity `0` on `M` yields a tour of `H`. -/
theorem liftMult_isTour (H : Multigraph V E) (M : Finset E)
    (W : {e : E // e ∉ M} → ℕ) (hW : IsTour (deleteEdges H M) W) :
    IsTour H (liftMult M W) := by
  refine ⟨fun v => ?_, fun x y => ?_⟩
  · rw [multDeg_liftMult]
    exact hW.1 v
  · obtain ⟨w⟩ := hW.2 x y
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj p ih =>
      rcases hadj with ⟨e, he, hab⟩
      have he' : 0 < W e := (Finset.mem_filter.mp he).2
      have hadj' : (H.toSimpleGraph (supportEdges (liftMult M W))).Adj a b := by
        refine ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hab⟩
        simp [liftMult, e.2, he']
      exact hadj'.reachable.trans ih

omit [Fintype E] in
/-- Lifting preserves the multiplicity upper bound `≤ 2`. -/
lemma liftMult_le_two (M : Finset E) (W : {e : E // e ∉ M} → ℕ)
    (hW : ∀ e, W e ≤ 2) (e : E) :
    liftMult M W e ≤ 2 := by
  unfold liftMult
  split_ifs
  · omega
  · exact hW _

/-- Cost of a lifted tour in `H` equals the cost of the tour in `H - M`. -/
lemma cost_liftMult (M : Finset E) (c : E → ℚ) (W : {e : E // e ∉ M} → ℕ) :
    ∑ e : E, c e * (liftMult M W e : ℚ) =
      ∑ e : {e : E // e ∉ M}, c e.1 * (W e : ℚ) := by
  have hzero :
      ∑ e : E, c e * (liftMult M W e : ℚ) =
        ∑ e ∈ (Finset.univ \ M), c e * (liftMult M W e : ℚ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro e _ he
    simp only [mem_sdiff, mem_univ, true_and, not_not] at he
    simp [liftMult, he]
  rw [hzero]
  symm
  refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
  · intro e _
    simp [e.2]
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    simp only [mem_sdiff, mem_univ, true_and] at he
    exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
  · intro e _
    simp [liftMult, e.2]

/-- Averaging principle: for any finite probability distribution `(Ω, p)` and observable `f`,
some outcome `ω₀` satisfies `f ω₀ ≤ ∑ ω, p ω * f ω`. -/
lemma exists_le_expectation {Ω : Type*} [Fintype Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (f : Ω → ℚ) :
    ∃ ω₀ : Ω, f ω₀ ≤ ∑ ω : Ω, p ω * f ω := by
  by_contra h
  push Not at h
  have hstrict : ∑ ω : Ω, p ω * (∑ ω' : Ω, p ω' * f ω') < ∑ ω : Ω, p ω * f ω := by
    have hne : ∃ ω₁ : Ω, 0 < p ω₁ := by
      by_contra hall
      push Not at hall
      have hzero : ∑ ω : Ω, p ω = 0 :=
        Finset.sum_eq_zero fun ω _ => le_antisymm (hall ω) (hp_nonneg ω)
      linarith
    obtain ⟨ω₁, hω₁⟩ := hne
    refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₁, Finset.mem_univ _, ?_⟩
    · exact mul_le_mul_of_nonneg_left (le_of_lt (h ω)) (hp_nonneg ω)
    · exact mul_lt_mul_of_pos_left (h ω₁) hω₁
  rw [← Finset.sum_mul, hp_sum, one_mul] at hstrict
  exact lt_irrefl _ hstrict

/-- **Proposition 1.6 (Even-Order Matching-Complement Reduction to `4/3`):**
Given a 4-regular multigraph `H` with nonnegative vertex potentials `π : V → ℚ` inducing
edge costs `c e = π (H.u e) + π (H.v e)`, a perfect matching `M` of `H`, and an
`8/9`-uniform tour cover `(Ω, p, W)` on the cubic subgraph `H - M`:
1. Every lifted multiset `W_H ω := liftMult M (W ω)` is a tour of `H`.
2. The expected tour cost is at most `(4/3) · (2 ∑_v π_v) = (4/3) · c(x)` where
   `x = (1/2) · 1_{E(H)}`.
3. There exists a deterministic tour `W₀` of `H` of cost at most `(4/3) · (2 ∑_v π_v)`. -/
theorem even_atom_good_matching_gives_four_thirds
    (H : Multigraph V E) (hreg : IsRegular H 4)
    (π : V → ℚ) (hπ : ∀ v : V, 0 ≤ π v)
    (c : E → ℚ) (hc : ∀ e : E, c e = π (H.u e) + π (H.v e))
    (M : Finset E) (hM : IsPerfectMatching H M)
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (W : Ω → {e : E // e ∉ M} → ℕ)
    (hTour : ∀ ω, IsTour (deleteEdges H M) (W ω))
    (hcover : ∀ e : {e : E // e ∉ M}, ∑ ω : Ω, p ω * (W ω e : ℚ) ≤ 8 / 9) :
    (∀ ω, IsTour H (liftMult M (W ω))) ∧
    (∑ ω : Ω, p ω * (∑ e : E, c e * (liftMult M (W ω) e : ℚ)) ≤
      (4 / 3 : ℚ) * (2 * ∑ v : V, π v)) ∧
    (∑ ω : Ω, p ω * (∑ e : E, c e * (liftMult M (W ω) e : ℚ)) ≤
      (4 / 3 : ℚ) * (∑ e : E, ((1 / 2 : ℚ) * c e))) ∧
    (∃ W₀ : E → ℕ, IsTour H W₀ ∧
      ∑ e : E, c e * (W₀ e : ℚ) ≤ (4 / 3 : ℚ) * (2 * ∑ v : V, π v)) := by
  have hlift_tour : ∀ ω, IsTour H (liftMult M (W ω)) := fun ω =>
    liftMult_isTour H M (W ω) (hTour ω)
  have hc_nonneg : ∀ e : E, 0 ≤ c e := fun e => by
    rw [hc e]; exact add_nonneg (hπ _) (hπ _)
  have hcubic : IsRegular (deleteEdges H M) 3 :=
    delete_perfect_matching_cubic H M hreg hM
  have hsum_cost : ∑ e : {e : E // e ∉ M}, c e.1 = 3 * ∑ v : V, π v := by
    have h1 : ∀ e : {e : E // e ∉ M},
        c e.1 = π ((deleteEdges H M).u e) + π ((deleteEdges H M).v e) := fun e => hc e.1
    simp_rw [h1]
    rw [weighted_handshaking (deleteEdges H M) Finset.univ π]
    have hdeg3 : ∀ v : V, ((deleteEdges H M).deg Finset.univ v : ℚ) * π v = 3 * π v := fun v => by
      rw [hcubic v]; norm_num
    simp_rw [hdeg3, ← Finset.mul_sum]
  have hexp :
      ∑ ω : Ω, p ω * (∑ e : E, c e * (liftMult M (W ω) e : ℚ)) ≤
        (4 / 3 : ℚ) * (2 * ∑ v : V, π v) := by
    have hrew :
        ∑ ω : Ω, p ω * (∑ e : E, c e * (liftMult M (W ω) e : ℚ)) =
          ∑ e : {e : E // e ∉ M}, c e.1 * (∑ ω : Ω, p ω * (W ω e : ℚ)) := by
      simp_rw [cost_liftMult, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [hrew]
    calc ∑ e : {e : E // e ∉ M}, c e.1 * (∑ ω : Ω, p ω * (W ω e : ℚ))
        ≤ ∑ e : {e : E // e ∉ M}, c e.1 * (8 / 9 : ℚ) := by
          refine Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (hcover e) (hc_nonneg e.1)
      _ = (8 / 9 : ℚ) * ∑ e : {e : E // e ∉ M}, c e.1 := by
          rw [← Finset.sum_mul, mul_comm]
      _ = (8 / 9 : ℚ) * (3 * ∑ v : V, π v) := by rw [hsum_cost]
      _ = (4 / 3 : ℚ) * (2 * ∑ v : V, π v) := by ring
  have hcx : ∑ e : E, ((1 / 2 : ℚ) * c e) = 2 * ∑ v : V, π v :=
    half_integral_cost_eq_two_sum_potential H hreg π c hc
  obtain ⟨ω₀, hω₀⟩ := exists_le_expectation p hp_nonneg hp_sum
    (fun ω => ∑ e : E, c e * (liftMult M (W ω) e : ℚ))
  refine ⟨hlift_tour, hexp, ?_, ⟨liftMult M (W ω₀), hlift_tour ω₀, hω₀.trans hexp⟩⟩
  rw [hcx]
  exact hexp

/-- **Quartic-Atom Interface for Proposition 1.6 (Even Order):**
If `H` is a quartic atom with a good perfect matching `M`, then `H - M` is a simple
3-edge-connected cubic graph, and applying any `8/9`-uniform tour cover on `H - M`
yields a tour of `H` of cost at most `(4/3) · (2 ∑_v π_v) = (4/3) · c(x)`. -/
theorem even_atom_good_matching_gives_four_thirds_atom
    (H : Multigraph V E) (hatom : IsQuarticAtom H)
    (M : Finset E) (hgood : IsGoodPerfectMatching H M)
    (π : V → ℚ) (hπ : ∀ v : V, 0 ≤ π v)
    (c : E → ℚ) (hc : ∀ e : E, c e = π (H.u e) + π (H.v e))
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (W : Ω → {e : E // e ∉ M} → ℕ)
    (hTour : ∀ ω, IsTour (deleteEdges H M) (W ω))
    (hcover : ∀ e : {e : E // e ∉ M}, ∑ ω : Ω, p ω * (W ω e : ℚ) ≤ 8 / 9) :
    IsSimple (deleteEdges H M) ∧
    IsRegular (deleteEdges H M) 3 ∧
    IsKEdgeConnected (deleteEdges H M) 3 ∧
    (∑ ω : Ω, p ω * (∑ e : E, c e * (liftMult M (W ω) e : ℚ)) ≤
      (4 / 3 : ℚ) * (2 * ∑ v : V, π v)) ∧
    (∃ W₀ : E → ℕ, IsTour H W₀ ∧
      ∑ e : E, c e * (W₀ e : ℚ) ≤ (4 / 3 : ℚ) * (2 * ∑ v : V, π v)) := by
  have hmain := even_atom_good_matching_gives_four_thirds H hatom.2.2.1 π hπ c hc M hgood.1
    p hp_nonneg hp_sum W hTour hcover
  exact ⟨deleteEdges_simple H M hatom.1,
    delete_perfect_matching_cubic H M hatom.2.2.1 hgood.1,
    hgood.2, hmain.2.1, hmain.2.2.2⟩

/-- **Exact-Padding Combination:**
When the `8/9`-uniform tour cover on `H - M` has multiplicities in `{0, 1, 2}`, padding
unused edges of `H - M` produces a multiplicity-2 tour distribution on `H` whose expected
cost equals `(4/3) · (2 ∑_v π_v)` *exactly* and is supported on tours of `H` with
`W'_e ∈ {0, 1, 2}`. -/
theorem even_atom_good_matching_exact_padding_four_thirds
    (H : Multigraph V E) (hreg : IsRegular H 4)
    (π : V → ℚ) (c : E → ℚ) (hc : ∀ e : E, c e = π (H.u e) + π (H.v e))
    (M : Finset E) (hM : IsPerfectMatching H M)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (W : Ω → {e : E // e ∉ M} → ℕ)
    (hTour : ∀ ω, IsTour (deleteEdges H M) (W ω))
    (hW_le : ∀ ω e, W ω e ≤ 2)
    (hcover : ∀ e : {e : E // e ∉ M}, ∑ ω : Ω, p ω * (W ω e : ℚ) ≤ 8 / 9) :
    ∃ (p' : Ω × ({e : E // e ∉ M} → Bool) → ℚ)
      (W' : Ω × ({e : E // e ∉ M} → Bool) → E → ℕ),
      (∀ ω', 0 ≤ p' ω') ∧
      (∑ ω', p' ω' = 1) ∧
      (∀ ω', IsTour H (W' ω')) ∧
      (∀ ω' e, W' ω' e ≤ 2) ∧
      (∑ ω', p' ω' * (∑ e : E, c e * (W' ω' e : ℚ)) = (4 / 3 : ℚ) * (2 * ∑ v : V, π v)) := by
  obtain ⟨p', Wsub, hp'0, hp'1, hT', hle', hexact⟩ :=
    exact_eight_ninths_padding_mult_le_two (deleteEdges H M) p hp_nonneg hp_sum W hTour hW_le hcover
  refine ⟨p', fun ω' => liftMult M (Wsub ω'), hp'0, hp'1,
    fun ω' => liftMult_isTour H M (Wsub ω') (hT' ω'),
    fun ω' e => liftMult_le_two M (Wsub ω') (hle' ω') e, ?_⟩
  have hcubic : IsRegular (deleteEdges H M) 3 :=
    delete_perfect_matching_cubic H M hreg hM
  have hsum_cost : ∑ e : {e : E // e ∉ M}, c e.1 = 3 * ∑ v : V, π v := by
    have h1 : ∀ e : {e : E // e ∉ M},
        c e.1 = π ((deleteEdges H M).u e) + π ((deleteEdges H M).v e) := fun e => hc e.1
    simp_rw [h1]
    rw [weighted_handshaking (deleteEdges H M) Finset.univ π]
    have hdeg3 : ∀ v : V, ((deleteEdges H M).deg Finset.univ v : ℚ) * π v = 3 * π v := fun v => by
      rw [hcubic v]; norm_num
    simp_rw [hdeg3, ← Finset.mul_sum]
  have hrew :
      ∑ ω', p' ω' * (∑ e : E, c e * (liftMult M (Wsub ω') e : ℚ)) =
        ∑ e : {e : E // e ∉ M}, c e.1 * (∑ ω', p' ω' * (Wsub ω' e : ℚ)) := by
    simp_rw [cost_liftMult, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun ω' _ => by ring
  rw [hrew]
  simp_rw [hexact]
  rw [← Finset.sum_mul, hsum_cost]
  ring

/-- **Proposition 1.6 (Odd-Order Root-Slack Budget Inequality, Section 6.2):**
In the odd-order reduction, splitting a minimum-potential vertex `v` (`μ = π_v ≥ 0`)
gives total edge cost `3 S + μ` (`S = ∑_u π_u`), while integrating the root-block slack
`σ(s) ≥ 125/256` over `[0, 2μ)` subtracts `(125/128) μ`, yielding the strict improvement
`(8/9)(3 S + μ) - (125/128) μ = (4/3)(2 S) - (101/1152) μ ≤ (4/3)(2 S)`. -/
theorem odd_atom_root_slack_gives_four_thirds (S μ : ℚ) (hμ : 0 ≤ μ) :
    (8 / 9 : ℚ) * (3 * S + μ) - (125 / 128 : ℚ) * μ =
      (4 / 3 : ℚ) * (2 * S) - (101 / 1152 : ℚ) * μ ∧
    (8 / 9 : ℚ) * (3 * S + μ) - (125 / 128 : ℚ) * μ ≤ (4 / 3 : ℚ) * (2 * S) := by
  constructor
  · ring
  · linarith

end CubicTSP.Reduction

