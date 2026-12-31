module
public import CubicTSP.MatchingComplementReduction
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Sharpness of 11/8 for the Uniform Experiment and Matching-Marginal Obstruction

This module formalizes three exact results from Sections 1, 3.5, 4.4, and 6.3:

1. **Prisms `C_k □ K_2` (`k ≥ 3`) — Proposition 1.4(a) & Section 3.5:**
   - Explicit construction of `prismGraph k` as a simple, connected, 3-edge-connected
     cubic graph with `2k` vertices and `3k` edges.
   - Exact cycle-space cardinality `|J_∅(C_k □ K_2)| = 2^(k+1)` and isolated-vertex
     probability `1/4`.
   - Exact ladder-interval lower bound on expected nonempty components:
     `C(C_k □ K_2) ≥ k/8 - k · 2^(-(k+1))`.
   - Exact lower bound on average expected edge load for any uniform-even-set tour
     `W = 1_U + 2 · 1_D`: at least `11/12 - 2/(3k) - (1/3) · 2^(-k)` (ratio at least
     `11/8 - 1/k - 2^(-(k+1))` relative to `x = (2/3) · 1_E`, tending to `11/8`).

2. **Squared Cycles `C_n^2` (`n ≥ 7`) — Proposition 1.4(b) & Section 4.4:**
   - Explicit construction of `squaredCycle n` as a simple, connected, 4-regular graph
     with `n` vertices and `2n` edges.
   - Exact bijection `((ZMod n → Bool) × Bool) ≃ J_∅(C_n^2)` via gap parity.
   - Exact lower bound `C(C_n^2) ≥ n/16` via start gaps, isolated-vertex probability `1/8`,
     and average expected edge load at least `11/16 - 1/n` (ratio at least `11/8 - 2/n`).

3. **No Uniform `1/4`-Marginal Good Perfect Matchings on `C_{2k}^2` (`k ≥ 5`) — Proposition 6.4:**
   - Every good perfect matching `M` of `C_{2k}^2` (meaning `C_{2k}^2 - M` is 3-edge-connected)
     contains at most one of the `k` even-index long edges `{2i, 2i + 2}`.
   - Consequently, for every probability distribution on good perfect matchings of `C_{2k}^2`,
     some edge has marginal probability at most `1/k`, ruling out uniform `1/4` marginals
     for every `k ≥ 5` (with `C_{10}^2` attaining `≤ 1/5 < 1/4`).
-/

open Finset
open CubicTSP.Coset
open CubicTSP.Coset.Multigraph
open CubicTSP.Reduction

namespace CubicTSP.Sharpness

open scoped Classical

/-! ## Section 1: General Component Decomposition and Cycle-Cut Helpers -/

section GeneralHelpers

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Vertices of degree 0 (isolated vertices) in `(V, A)`. -/
def isolatedVerts (G : Multigraph V E) (A : Finset E) : Finset V :=
  Finset.univ.filter fun v => G.deg A v = 0

/-- Number of nonempty connected components of `(V, A)` (components containing at least
one vertex of positive degree in `A`). -/
noncomputable def nonemptyComps (G : Multigraph V E) (A : Finset E) : ℕ :=
  (Finset.univ.filter fun c : (G.toSimpleGraph A).ConnectedComponent =>
    ∃ v : V, (G.toSimpleGraph A).connectedComponentMk v = c ∧ 0 < G.deg A v).card

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma not_adj_of_deg_zero (G : Multigraph V E) {A : Finset E} {v : V}
    (hv : G.deg A v = 0) (w : V) : ¬ (G.toSimpleGraph A).Adj v w := by
  rintro ⟨e, heA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hmem : e ∈ A.filter (fun e' => G.u e' = G.u e ∨ G.v e' = G.u e) :=
      Finset.mem_filter.mpr ⟨heA, Or.inl rfl⟩
    have hpos : 0 < G.deg A (G.u e) := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  · have hmem : e ∈ A.filter (fun e' => G.u e' = G.v e ∨ G.v e' = G.v e) :=
      Finset.mem_filter.mpr ⟨heA, Or.inr rfl⟩
    have hpos : 0 < G.deg A (G.v e) := Finset.card_pos.mpr ⟨e, hmem⟩
    omega

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma eq_of_reachable_of_deg_zero (G : Multigraph V E) {A : Finset E} {v w : V}
    (hv : G.deg A v = 0) (hr : (G.toSimpleGraph A).Reachable v w) : v = w := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons hadj _ => exact absurd hadj (not_adj_of_deg_zero G hv _)

omit [Fintype E] [DecidableEq E] in
/-- Exact decomposition `κ(V, A) = |isolatedVerts(A)| + nonemptyComps(A)`. -/
theorem kappa_eq_isolated_add_nonemptyComps (G : Multigraph V E) (A : Finset E) :
    G.kappa A = (isolatedVerts G A).card + nonemptyComps G A := by
  unfold kappa nonemptyComps
  rw [← Finset.card_univ]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun c : (G.toSimpleGraph A).ConnectedComponent =>
      ∃ v : V, (G.toSimpleGraph A).connectedComponentMk v = c ∧ 0 < G.deg A v)
  rw [← hsplit, add_comm]
  congr 1
  symm
  refine Finset.card_bij (fun v _ => (G.toSimpleGraph A).connectedComponentMk v) ?_ ?_ ?_
  · intro v hv
    have hv0 : G.deg A v = 0 := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨w, hw, hpos⟩
    have hr : (G.toSimpleGraph A).Reachable v w :=
      SimpleGraph.ConnectedComponent.exact hw.symm
    have heq : v = w := eq_of_reachable_of_deg_zero G hv0 hr
    subst heq
    omega
  · intro v₁ hv₁ v₂ hv₂ heq
    have hv₁0 : G.deg A v₁ = 0 := (Finset.mem_filter.mp hv₁).2
    exact eq_of_reachable_of_deg_zero G hv₁0 (SimpleGraph.ConnectedComponent.exact heq)
  · intro c hc
    have hnot := (Finset.mem_filter.mp hc).2
    obtain ⟨v, rfl⟩ := c.exists_rep
    have hv0 : G.deg A v = 0 := by
      by_contra hne
      exact hnot ⟨v, rfl, Nat.pos_of_ne_zero hne⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩, rfl⟩

omit [Fintype E] [DecidableEq E] in
/-- Lower bound on `nonemptyComps`: any finite family of positive-degree representatives
that are pairwise unreachable in `(V, A)` witnesses at least `|S|` nonempty components. -/
theorem card_le_nonemptyComps_of_not_reachable {α : Type*} (G : Multigraph V E) (A : Finset E)
    (S : Finset α) (rep : α → V)
    (hpos : ∀ a ∈ S, 0 < G.deg A (rep a))
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (G.toSimpleGraph A).Reachable (rep a) (rep b)) :
    S.card ≤ nonemptyComps G A := by
  unfold nonemptyComps
  refine Finset.card_le_card_of_injOn (fun a => (G.toSimpleGraph A).connectedComponentMk (rep a))
    ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rep a, rfl, hpos a ha⟩⟩
  · intro a ha b hb heq
    by_contra hne
    exact hsep a ha b hb hne (SimpleGraph.ConnectedComponent.exact heq)

omit [Fintype E] [DecidableEq V] in
/-- Adding an edge subset `B` decreases `κ` by at most `|B|`. -/
lemma kappa_le_kappa_union_add_card (G : Multigraph V E) (U B : Finset E) :
    G.kappa U ≤ G.kappa (U ∪ B) + B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert e B he ih =>
    rw [Finset.card_insert_of_notMem he, Finset.union_insert]
    by_cases hr : (G.toSimpleGraph (U ∪ B)).Reachable (G.u e) (G.v e)
    · rw [G.kappa_insert_of_reachable (U ∪ B) e hr]; omega
    · have hk := G.kappa_insert_of_not_reachable (U ∪ B) e hr; omega

omit [Fintype E] [DecidableEq V] in
/-- If `(V, U ∪ D)` is connected on a nonempty vertex set, then `κ(V, U) - 1 ≤ |D|`. -/
theorem kappa_sub_one_le_card_of_connected (G : Multigraph V E) [Nonempty V]
    (U D : Finset E) (hconn : (G.toSimpleGraph (U ∪ D)).Preconnected) :
    G.kappa U - 1 ≤ D.card := by
  have hk1 : G.kappa (U ∪ D) = 1 := by
    unfold kappa
    have v₀ : V := Classical.arbitrary V
    exact Fintype.card_eq_one_iff.mpr
      ⟨(G.toSimpleGraph (U ∪ D)).connectedComponentMk v₀, fun c => by
        obtain ⟨v, rfl⟩ := c.exists_rep
        exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v v₀)⟩
  have hle := kappa_le_kappa_union_add_card G U D
  rw [hk1] at hle
  omega

omit [Fintype V] [DecidableEq E] in
/-- No path in `A` can leave a vertex set `K` if `A` is disjoint from `edgesCut K`. -/
lemma mem_of_reachable_of_disjoint_cut (G : Multigraph V E) {A : Finset E} {K : Finset V}
    (hdisj : Disjoint A (G.edgesCut K)) {x y : V}
    (hx : x ∈ K) (hr : (G.toSimpleGraph A).Reachable x y) : y ∈ K := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hx
  | @cons a b c hadj p ih =>
    apply ih
    rcases hadj with ⟨e, heA, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · by_contra hb
      have hcut : e ∈ G.edgesCut K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨h1.symm ▸ hx, h2.symm ▸ hb⟩⟩
      exact Finset.disjoint_left.mp hdisj heA hcut
    · by_contra hb
      have hcut : e ∈ G.edgesCut K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h1.symm ▸ hb, h2.symm ▸ hx⟩⟩
      exact Finset.disjoint_left.mp hdisj heA hcut

omit [DecidableEq E] in
/-- Computing `κ(V, A)` when `A ⊆ edgesOut K` and `V \ K` is connected under `A` and nonempty:
every vertex in `K` is isolated, and `V \ K` forms a single connected component, so
`κ(V, A) = |K| + 1`. -/
lemma kappa_eq_card_add_one_of_isolated_and_connected (G : Multigraph V E)
    (A : Finset E) (K : Finset V) (hA : A ⊆ G.edgesOut K)
    (v₀ : V) (hv₀ : v₀ ∉ K)
    (hconn : ∀ x : V, x ∉ K → (G.toSimpleGraph A).Reachable x v₀) :
    G.kappa A = K.card + 1 := by
  have hdeg0 : ∀ v ∈ K, G.deg A v = 0 := by
    intro v hv
    rw [Multigraph.deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e heA hinc
    have hout := (Finset.mem_filter.mp (hA heA)).2
    rcases hinc with rfl | rfl
    · exact hout.1 hv
    · exact hout.2 hv
  have hdisj : Disjoint A (G.edgesCut K) := by
    rw [Finset.disjoint_left]
    intro e heA hcut
    have hout := (Finset.mem_filter.mp (hA heA)).2
    have hcu := (Finset.mem_filter.mp hcut).2
    rcases hcu with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hout.1 h1
    · exact hout.2 h2
  unfold kappa
  rw [← Finset.card_univ]
  let c₀ : (G.toSimpleGraph A).ConnectedComponent := (G.toSimpleGraph A).connectedComponentMk v₀
  have hbij : (Finset.univ.erase c₀).card = K.card := by
    symm
    refine Finset.card_bij (fun v _ => (G.toSimpleGraph A).connectedComponentMk v) ?_ ?_ ?_
    · intro v hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hr : (G.toSimpleGraph A).Reachable v v₀ :=
        SimpleGraph.ConnectedComponent.exact heq
      exact hv₀ (eq_of_reachable_of_deg_zero G (hdeg0 v hv) hr ▸ hv)
    · intro v₁ hv₁ v₂ hv₂ heq
      exact eq_of_reachable_of_deg_zero G (hdeg0 v₁ hv₁)
        (SimpleGraph.ConnectedComponent.exact heq)
    · intro c hc
      have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
      obtain ⟨v, rfl⟩ := c.exists_rep
      by_cases hv : v ∈ K
      · exact ⟨v, hv, rfl⟩
      · exfalso
        exact hne (SimpleGraph.ConnectedComponent.eq.mpr (hconn v hv))
  have h1 := Finset.card_erase_add_one (Finset.mem_univ c₀)
  omega

/-- Every nonempty proper subset of `ZMod k` (`k ≥ 1`) has at least two boundary steps
`i → i + 1` crossing between `S` and `Sᶜ`. -/
lemma zmod_cycle_cut_ge_two {k : ℕ} [NeZero k] (S : Finset (ZMod k))
    (hne : S.Nonempty) (hprop : S ≠ Finset.univ) :
    2 ≤ (Finset.univ.filter fun i : ZMod k =>
      (i ∈ S ∧ i + 1 ∉ S) ∨ (i ∉ S ∧ i + 1 ∈ S)).card := by
  obtain ⟨a, ha⟩ := hne
  have hex_out : ∃ b : ZMod k, b ∉ S := by
    by_contra hall
    push Not at hall
    apply hprop
    ext x
    simp [hall x]
  obtain ⟨b, hb⟩ := hex_out
  have hwalk : ∀ (m : ℕ) (x : ZMod k), x ∈ S → x + (m : ZMod k) ∉ S →
      ∃ i : ZMod k, i ∈ S ∧ i + 1 ∉ S := by
    intro m
    induction m with
    | zero => intro x hx hnx; simp at hnx; exact absurd hx hnx
    | succ m ih =>
      intro x hx hnx
      by_cases h1 : x + 1 ∈ S
      · have hnx' : (x + 1) + (m : ZMod k) ∉ S := by
          have heq : (x + 1) + (m : ZMod k) = x + ((m + 1 : ℕ) : ZMod k) := by push_cast; ring
          rwa [heq]
        exact ih (x + 1) h1 hnx'
      · exact ⟨x, hx, h1⟩
  have hwalk' : ∀ (m : ℕ) (x : ZMod k), x ∉ S → x + (m : ZMod k) ∈ S →
      ∃ i : ZMod k, i ∉ S ∧ i + 1 ∈ S := by
    intro m
    induction m with
    | zero => intro x hnx hx; simp at hx; exact absurd hx hnx
    | succ m ih =>
      intro x hnx hx
      by_cases h1 : x + 1 ∈ S
      · exact ⟨x, hnx, h1⟩
      · have hx' : (x + 1) + (m : ZMod k) ∈ S := by
          have heq : (x + 1) + (m : ZMod k) = x + ((m + 1 : ℕ) : ZMod k) := by push_cast; ring
          rwa [heq]
        exact ih (x + 1) h1 hx'
  have hb_eq : a + (((b - a).val : ℕ) : ZMod k) = b := by
    rw [ZMod.natCast_zmod_val]; ring
  have ha_eq : b + (((a - b).val : ℕ) : ZMod k) = a := by
    rw [ZMod.natCast_zmod_val]; ring
  obtain ⟨i₁, hi₁_in, hi₁_out⟩ := hwalk (b - a).val a ha (hb_eq.symm ▸ hb)
  obtain ⟨i₂, hi₂_out, hi₂_in⟩ := hwalk' (a - b).val b hb (ha_eq.symm ▸ ha)
  have hne12 : i₁ ≠ i₂ := fun h => hi₂_out (h ▸ hi₁_in)
  have hsub : ({i₁, i₂} : Finset (ZMod k)) ⊆
      Finset.univ.filter fun i : ZMod k => (i ∈ S ∧ i + 1 ∉ S) ∨ (i ∉ S ∧ i + 1 ∈ S) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hx with rfl | rfl
    · exact Or.inl ⟨hi₁_in, hi₁_out⟩
    · exact Or.inr ⟨hi₂_out, hi₂_in⟩
  calc 2 = ({i₁, i₂} : Finset (ZMod k)).card := (Finset.card_pair hne12).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Cyclic interval `{a, a + 1, ..., a + d - 1}` in `ZMod n`. -/
def cycInterval {n : ℕ} (a : ZMod n) (d : ℕ) : Finset (ZMod n) :=
  (Finset.range d).image fun j : ℕ => a + (j : ZMod n)

lemma natCast_inj_on_lt {n : ℕ} [NeZero n] {j₁ j₂ : ℕ} (h1 : j₁ < n) (h2 : j₂ < n)
    (heq : (j₁ : ZMod n) = (j₂ : ZMod n)) : j₁ = j₂ := by
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
  exact hval

lemma card_cycInterval {n : ℕ} [NeZero n] (a : ZMod n) {d : ℕ} (hd : d ≤ n) :
    (cycInterval a d).card = d := by
  unfold cycInterval
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  have h1 : j₁ < n := lt_of_lt_of_le (Finset.mem_range.mp hj₁) hd
  have h2 : j₂ < n := lt_of_lt_of_le (Finset.mem_range.mp hj₂) hd
  exact natCast_inj_on_lt h1 h2 (add_left_cancel heq)

lemma mem_cycInterval_iff {n : ℕ} (a x : ZMod n) (d : ℕ) :
    x ∈ cycInterval a d ↔ ∃ j < d, a + (j : ZMod n) = x := by
  unfold cycInterval
  simp only [Finset.mem_image, Finset.mem_range]

lemma zmod_natCast_ne_zero {n : ℕ} [NeZero n] {m : ℕ} (hm0 : 0 < m) (hmn : m < n) :
    (m : ZMod n) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hmn, ZMod.val_zero] at hval
  omega

end GeneralHelpers

/-! ## Section 2: Prisms `C_k □ K_2` (`k ≥ 3`) — Proposition 1.4(a) & Section 3.5 -/

section PrismSection

/-- Edge labels of the prism graph `C_k □ K_2`: `k` top-cycle edges, `k` bottom-cycle edges,
and `k` rungs. -/
inductive PrismEdge (k : ℕ) where
  | top (i : ZMod k)
  | bot (i : ZMod k)
  | rung (i : ZMod k)
  deriving DecidableEq

/-- Equivalence `PrismEdge k ≃ ZMod k ⊕ ZMod k ⊕ ZMod k` providing `Fintype`. -/
def prismEdgeEquiv (k : ℕ) : PrismEdge k ≃ ZMod k ⊕ ZMod k ⊕ ZMod k where
  toFun
    | .top i => Sum.inl i
    | .bot i => Sum.inr (Sum.inl i)
    | .rung i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl i => .top i
    | Sum.inr (Sum.inl i) => .bot i
    | Sum.inr (Sum.inr i) => .rung i
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with i | (i | i) <;> rfl

instance prismEdgeFintype (k : ℕ) [NeZero k] : Fintype (PrismEdge k) :=
  Fintype.ofEquiv _ (prismEdgeEquiv k).symm

/-- The prism graph `C_k □ K_2` (`k ≥ 3`) as a loopless labelled multigraph on
`ZMod k × Fin 2` with `3k` edges. -/
def prismGraph (k : ℕ) (hk : 3 ≤ k) : Multigraph (ZMod k × Fin 2) (PrismEdge k) where
  u
    | .top i => (i, 0)
    | .bot i => (i, 1)
    | .rung i => (i, 0)
  v
    | .top i => (i + 1, 0)
    | .bot i => (i + 1, 1)
    | .rung i => (i, 1)
  loopless e := by
    have : NeZero k := ⟨by omega⟩
    have h1 : (1 : ZMod k) ≠ 0 := by
      simpa using zmod_natCast_ne_zero (n := k) (m := 1) (by omega) (by omega)
    cases e with
    | top i =>
      intro h
      have hi : i = i + 1 := congrArg Prod.fst h
      exact h1 (by linear_combination -hi)
    | bot i =>
      intro h
      have hi : i = i + 1 := congrArg Prod.fst h
      exact h1 (by linear_combination -hi)
    | rung i =>
      intro h
      have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd h
      exact absurd h01 (by decide)

lemma prism_card_verts (k : ℕ) (hk : 3 ≤ k) :
    letI : NeZero k := ⟨by omega⟩
    Fintype.card (ZMod k × Fin 2) = 2 * k := by
  have : NeZero k := ⟨by omega⟩
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  ring

lemma prism_card_edges (k : ℕ) (hk : 3 ≤ k) :
    letI : NeZero k := ⟨by omega⟩
    Fintype.card (PrismEdge k) = 3 * k := by
  have : NeZero k := ⟨by omega⟩
  rw [Fintype.card_congr (prismEdgeEquiv k)]
  simp only [Fintype.card_sum, ZMod.card]
  ring

/-- `C_k □ K_2` (`k ≥ 3`) is a simple graph. -/
theorem prism_simple (k : ℕ) (hk : 3 ≤ k) : IsSimple (prismGraph k hk) := by
  have : NeZero k := ⟨by omega⟩
  have h2 : (2 : ZMod k) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := k) (m := 2) (by omega) (by omega)
  intro e₁ e₂ h
  cases e₁ with
  | top i =>
    cases e₂ with
    | top j =>
      rcases h with ⟨h1, _⟩ | ⟨h1, h2'⟩
      · have hi : i = j := congrArg Prod.fst h1
        rw [hi]
      · have hi1 : i = j + 1 := congrArg Prod.fst h1
        have hi2 : i + 1 = j := congrArg Prod.fst h2'
        exact absurd (by linear_combination -hi1 + hi2) h2
    | bot j =>
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [prismGraph] at h1
    | rung j =>
      rcases h with ⟨_, h2'⟩ | ⟨h1, _⟩
      · simp [prismGraph] at h2'
      · simp [prismGraph] at h1
  | bot i =>
    cases e₂ with
    | top j =>
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [prismGraph] at h1
    | bot j =>
      rcases h with ⟨h1, _⟩ | ⟨h1, h2'⟩
      · have hi : i = j := congrArg Prod.fst h1
        rw [hi]
      · have hi1 : i = j + 1 := congrArg Prod.fst h1
        have hi2 : i + 1 = j := congrArg Prod.fst h2'
        exact absurd (by linear_combination -hi1 + hi2) h2
    | rung j =>
      rcases h with ⟨h1, _⟩ | ⟨_, h2'⟩
      · simp [prismGraph] at h1
      · simp [prismGraph] at h2'
  | rung i =>
    cases e₂ with
    | top j =>
      rcases h with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> simp [prismGraph] at h2'
    | bot j =>
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [prismGraph] at h1
    | rung j =>
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hi : i = j := congrArg Prod.fst h1
        rw [hi]
      · simp [prismGraph] at h1

/-- Incident edges at any vertex of `C_k □ K_2`. -/
lemma prism_incident_eq (k : ℕ) (hk : 3 ≤ k) (i : ZMod k) :
    letI : NeZero k := ⟨by omega⟩
    (Finset.univ.filter fun e : PrismEdge k =>
      (prismGraph k hk).u e = (i, 0) ∨ (prismGraph k hk).v e = (i, 0)) =
      {PrismEdge.top (i - 1), PrismEdge.top i, PrismEdge.rung i} ∧
    (Finset.univ.filter fun e : PrismEdge k =>
      (prismGraph k hk).u e = (i, 1) ∨ (prismGraph k hk).v e = (i, 1)) =
      {PrismEdge.bot (i - 1), PrismEdge.bot i, PrismEdge.rung i} := by
  have : NeZero k := ⟨by omega⟩
  constructor
  · ext e
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    cases e with
    | top j =>
      simp only [prismGraph, Prod.mk.injEq, and_true, PrismEdge.top.injEq, reduceCtorEq, or_false]
      constructor
      · rintro (rfl | h)
        · exact Or.inr rfl
        · exact Or.inl (by linear_combination h)
      · rintro (rfl | rfl)
        · exact Or.inr (by ring)
        · exact Or.inl rfl
    | bot j =>
      simp [prismGraph]
    | rung j =>
      simp [prismGraph]
  · ext e
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    cases e with
    | top j =>
      simp [prismGraph]
    | bot j =>
      simp only [prismGraph, Prod.mk.injEq, and_true, PrismEdge.bot.injEq, reduceCtorEq, or_false]
      constructor
      · rintro (rfl | h)
        · exact Or.inr rfl
        · exact Or.inl (by linear_combination h)
      · rintro (rfl | rfl)
        · exact Or.inr (by ring)
        · exact Or.inl rfl
    | rung j =>
      simp [prismGraph]

/-- `C_k □ K_2` (`k ≥ 3`) is cubic (3-regular). -/
theorem prism_cubic (k : ℕ) (hk : 3 ≤ k) :
    letI : NeZero k := ⟨by omega⟩
    IsRegular (prismGraph k hk) 3 := by
  have : NeZero k := ⟨by omega⟩
  have h1 : (1 : ZMod k) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := k) (m := 1) (by omega) (by omega)
  intro ⟨i, b⟩
  unfold Multigraph.deg
  fin_cases b
  · change (Finset.univ.filter fun e : PrismEdge k =>
      (prismGraph k hk).u e = (i, (0 : Fin 2)) ∨ (prismGraph k hk).v e = (i, (0 : Fin 2))).card = 3
    rw [(prism_incident_eq k hk i).1]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp only [mem_insert, mem_singleton, PrismEdge.top.injEq, reduceCtorEq, or_false]
      intro h
      exact h1 (by linear_combination -h)
  · change (Finset.univ.filter fun e : PrismEdge k =>
      (prismGraph k hk).u e = (i, (1 : Fin 2)) ∨ (prismGraph k hk).v e = (i, (1 : Fin 2))).card = 3
    rw [(prism_incident_eq k hk i).2]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp only [mem_insert, mem_singleton, PrismEdge.bot.injEq, reduceCtorEq, or_false]
      intro h
      exact h1 (by linear_combination -h)

/-- `C_k □ K_2` (`k ≥ 3`) is connected. -/
theorem prism_connected (k : ℕ) (hk : 3 ≤ k) :
    letI : NeZero k := ⟨by omega⟩
    (prismGraph k hk).Connected := by
  have : NeZero k := ⟨by omega⟩
  have htop : ∀ m : ℕ, ((prismGraph k hk).toSimpleGraph Finset.univ).Reachable (0, 0) ((m : ZMod k), 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hadj : ((prismGraph k hk).toSimpleGraph Finset.univ).Adj
          ((m : ZMod k), 0) (((m + 1 : ℕ) : ZMod k), 0) := by
        refine ⟨PrismEdge.top (m : ZMod k), Finset.mem_univ _, Or.inl ⟨rfl, ?_⟩⟩
        simp [prismGraph]
      exact ih.trans hadj.reachable
  have hreach0 : ∀ x : ZMod k × Fin 2,
      ((prismGraph k hk).toSimpleGraph Finset.univ).Reachable (0, 0) x := by
    intro ⟨i, b⟩
    have hi : ((prismGraph k hk).toSimpleGraph Finset.univ).Reachable (0, 0) (i, 0) := by
      simpa [ZMod.natCast_zmod_val] using htop i.val
    fin_cases b
    · exact hi
    · have hrung : ((prismGraph k hk).toSimpleGraph Finset.univ).Adj (i, 0) (i, 1) :=
        ⟨PrismEdge.rung i, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
      exact hi.trans hrung.reachable
  intro x y
  exact (hreach0 x).symm.trans (hreach0 y)

/-- `C_k □ K_2` (`k ≥ 3`) is 3-edge-connected. -/
theorem prism_three_edge_connected (k : ℕ) (hk : 3 ≤ k) :
    letI : NeZero k := ⟨by omega⟩
    IsKEdgeConnected (prismGraph k hk) 3 := by
  have : NeZero k := ⟨by omega⟩
  intro X hne hprop
  let S₀ : Finset (ZMod k) := Finset.univ.filter fun i => (i, (0 : Fin 2)) ∈ X
  let S₁ : Finset (ZMod k) := Finset.univ.filter fun i => (i, (1 : Fin 2)) ∈ X
  let Tcut : Finset (PrismEdge k) :=
    (Finset.univ.filter fun i : ZMod k => (i ∈ S₀ ∧ i + 1 ∉ S₀) ∨ (i ∉ S₀ ∧ i + 1 ∈ S₀)).image
      PrismEdge.top
  let Bcut : Finset (PrismEdge k) :=
    (Finset.univ.filter fun i : ZMod k => (i ∈ S₁ ∧ i + 1 ∉ S₁) ∨ (i ∉ S₁ ∧ i + 1 ∈ S₁)).image
      PrismEdge.bot
  let Rcut : Finset (PrismEdge k) :=
    (Finset.univ.filter fun i : ZMod k => (i ∈ S₀ ∧ i ∉ S₁) ∨ (i ∉ S₀ ∧ i ∈ S₁)).image
      PrismEdge.rung
  have hsub : Tcut ∪ Bcut ∪ Rcut ⊆ (prismGraph k hk).edgesCut X := by
    intro e he
    simp only [Finset.mem_union, Tcut, Bcut, Rcut, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, S₀, S₁] at he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases he with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;> exact hi
  have hdisjTB : Disjoint Tcut Bcut := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact absurd h (by simp)
  have hdisjTBR : Disjoint (Tcut ∪ Bcut) Rcut := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h1 with hT | hB
    · rcases Finset.mem_image.mp hT with ⟨_, _, h⟩; exact absurd h (by simp)
    · rcases Finset.mem_image.mp hB with ⟨_, _, h⟩; exact absurd h (by simp)
  have hcard_eq : (Tcut ∪ Bcut ∪ Rcut).card = Tcut.card + Bcut.card + Rcut.card := by
    rw [Finset.card_union_of_disjoint hdisjTBR, Finset.card_union_of_disjoint hdisjTB]
  have hcard_T : Tcut.card =
      (Finset.univ.filter fun i : ZMod k => (i ∈ S₀ ∧ i + 1 ∉ S₀) ∨ (i ∉ S₀ ∧ i + 1 ∈ S₀)).card :=
    Finset.card_image_of_injective _ (fun _ _ h => PrismEdge.top.inj h)
  have hcard_B : Bcut.card =
      (Finset.univ.filter fun i : ZMod k => (i ∈ S₁ ∧ i + 1 ∉ S₁) ∨ (i ∉ S₁ ∧ i + 1 ∈ S₁)).card :=
    Finset.card_image_of_injective _ (fun _ _ h => PrismEdge.bot.inj h)
  have hcard_R : Rcut.card =
      (Finset.univ.filter fun i : ZMod k => (i ∈ S₀ ∧ i ∉ S₁) ∨ (i ∉ S₀ ∧ i ∈ S₁)).card :=
    Finset.card_image_of_injective _ (fun _ _ h => PrismEdge.rung.inj h)
  have hle : Tcut.card + Bcut.card + Rcut.card ≤ ((prismGraph k hk).edgesCut X).card := by
    rw [← hcard_eq]; exact Finset.card_le_card hsub
  by_cases h0ne : S₀.Nonempty <;> by_cases h0u : S₀ = Finset.univ <;>
    by_cases h1ne : S₁.Nonempty <;> by_cases h1u : S₁ = Finset.univ
  · -- S₀ = univ, S₁ = univ → X = univ, impossible
    exfalso; apply hprop; ext ⟨i, b⟩
    simp only [mem_univ, iff_true]
    fin_cases b
    · have : i ∈ S₀ := by rw [h0u]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp this).2
    · have : i ∈ S₁ := by rw [h1u]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp this).2
  · -- S₀ = univ, S₁ nontrivial: Bcut ≥ 2, Rcut ≥ 1
    have hB2 : 2 ≤ Bcut.card := hcard_B ▸ zmod_cycle_cut_ge_two S₁ h1ne h1u
    have hex : ∃ i : ZMod k, i ∉ S₁ := by
      by_contra hall; push Not at hall; apply h1u; ext x; simp [hall x]
    obtain ⟨i, hi⟩ := hex
    have hR1 : 1 ≤ Rcut.card := by
      rw [hcard_R]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inl ⟨h0u ▸ Finset.mem_univ i, hi⟩⟩⟩
    omega
  · -- S₁ = ∅ and S₁ = univ impossible
    exfalso; exact h1ne (h1u ▸ Finset.univ_nonempty)
  · -- S₀ = univ, S₁ = ∅: all k rungs cross
    have hRk : Rcut.card = k := by
      rw [hcard_R]
      have hfilt : (Finset.univ.filter fun i : ZMod k =>
          (i ∈ S₀ ∧ i ∉ S₁) ∨ (i ∉ S₀ ∧ i ∈ S₁)) = Finset.univ := by
        ext i
        have hnot1 : i ∉ S₁ := fun h => h1ne ⟨i, h⟩
        simp [h0u, hnot1]
      rw [hfilt, Finset.card_univ, ZMod.card]
    omega
  · -- S₀ nontrivial, S₁ = univ: Tcut ≥ 2, Rcut ≥ 1
    have hT2 : 2 ≤ Tcut.card := hcard_T ▸ zmod_cycle_cut_ge_two S₀ h0ne h0u
    have hex : ∃ i : ZMod k, i ∉ S₀ := by
      by_contra hall; push Not at hall; apply h0u; ext x; simp [hall x]
    obtain ⟨i, hi⟩ := hex
    have hR1 : 1 ≤ Rcut.card := by
      rw [hcard_R]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr ⟨hi, h1u ▸ Finset.mem_univ i⟩⟩⟩
    omega
  · -- Both S₀ and S₁ nontrivial: Tcut ≥ 2, Bcut ≥ 2
    have hT2 : 2 ≤ Tcut.card := hcard_T ▸ zmod_cycle_cut_ge_two S₀ h0ne h0u
    have hB2 : 2 ≤ Bcut.card := hcard_B ▸ zmod_cycle_cut_ge_two S₁ h1ne h1u
    omega
  · exfalso; exact h1ne (h1u ▸ Finset.univ_nonempty)
  · -- S₀ nontrivial, S₁ = ∅: Tcut ≥ 2, Rcut ≥ 1
    have hT2 : 2 ≤ Tcut.card := hcard_T ▸ zmod_cycle_cut_ge_two S₀ h0ne h0u
    obtain ⟨i, hi⟩ := h0ne
    have hnot1 : i ∉ S₁ := fun h => h1ne ⟨i, h⟩
    have hR1 : 1 ≤ Rcut.card := by
      rw [hcard_R]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hi, hnot1⟩⟩⟩
    omega
  · exfalso; exact h0ne (h0u ▸ Finset.univ_nonempty)
  · exfalso; exact h0ne (h0u ▸ Finset.univ_nonempty)
  · exfalso; exact h0ne (h0u ▸ Finset.univ_nonempty)
  · exfalso; exact h0ne (h0u ▸ Finset.univ_nonempty)
  · -- S₀ = ∅, S₁ = univ: all k rungs cross
    have hRk : Rcut.card = k := by
      rw [hcard_R]
      have hfilt : (Finset.univ.filter fun i : ZMod k =>
          (i ∈ S₀ ∧ i ∉ S₁) ∨ (i ∉ S₀ ∧ i ∈ S₁)) = Finset.univ := by
        ext i
        have hnot0 : i ∉ S₀ := fun h => h0ne ⟨i, h⟩
        simp [h1u, hnot0]
      rw [hfilt, Finset.card_univ, ZMod.card]
    omega
  · -- S₀ = ∅, S₁ nontrivial: Bcut ≥ 2, Rcut ≥ 1
    have hB2 : 2 ≤ Bcut.card := hcard_B ▸ zmod_cycle_cut_ge_two S₁ h1ne h1u
    obtain ⟨i, hi⟩ := h1ne
    have hnot0 : i ∉ S₀ := fun h => h0ne ⟨i, h⟩
    have hR1 : 1 ≤ Rcut.card := by
      rw [hcard_R]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hnot0, hi⟩⟩⟩
    omega
  · exfalso; exact h1ne (h1u ▸ Finset.univ_nonempty)
  · -- S₀ = ∅, S₁ = ∅ → X = ∅, impossible
    exfalso
    obtain ⟨⟨i, b⟩, hx⟩ := hne
    fin_cases b
    · exact h0ne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    · exact h1ne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

/-- Every edge of `C_k □ K_2` belongs to a 4-cycle in `J_∅`. -/
lemma prism_even_cover (k : ℕ) (hk : 3 ≤ k) :
    letI : NeZero k := ⟨by omega⟩
    ∀ e : PrismEdge k, ∃ C ∈ (prismGraph k hk).coset ∅, e ∈ C := by
  have : NeZero k := ⟨by omega⟩
  have h1 : (1 : ZMod k) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := k) (m := 1) (by omega) (by omega)
  have hsq : ∀ i : ZMod k,
      ({PrismEdge.top i, PrismEdge.bot i, PrismEdge.rung i, PrismEdge.rung (i + 1)} :
        Finset (PrismEdge k)) ∈ (prismGraph k hk).coset ∅ := by
    intro i
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Multigraph.boundary, Finset.filter_eq_empty_iff]
    intro ⟨j, b⟩ _
    rw [Nat.not_odd_iff_even]
    unfold Multigraph.deg
    let Q : Finset (PrismEdge k) :=
      {PrismEdge.top i, PrismEdge.bot i, PrismEdge.rung i, PrismEdge.rung (i + 1)}
    change Even (Q.filter fun e => (prismGraph k hk).u e = (j, b) ∨
      (prismGraph k hk).v e = (j, b)).card
    fin_cases b
    · change Even (Q.filter fun e => (prismGraph k hk).u e = (j, (0 : Fin 2)) ∨
        (prismGraph k hk).v e = (j, (0 : Fin 2))).card
      by_cases hj1 : j = i
      · subst hj1
        have hfilt : Q.filter (fun e => (prismGraph k hk).u e = (j, 0) ∨
            (prismGraph k hk).v e = (j, 0)) = {PrismEdge.top j, PrismEdge.rung j} := by
          ext e
          simp only [Q, mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl | rfl | rfl), hinc⟩
            · exact Or.inl rfl
            · simp [prismGraph] at hinc
            · exact Or.inr rfl
            · simp only [prismGraph, Prod.mk.injEq, and_true] at hinc
              rcases hinc with h | ⟨h, _⟩ <;> exact absurd (by linear_combination h) h1
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
        rw [hfilt, Finset.card_pair (by simp)]
        exact ⟨1, rfl⟩
      · by_cases hj2 : j = i + 1
        · subst hj2
          have hfilt : Q.filter (fun e => (prismGraph k hk).u e = (i + 1, 0) ∨
              (prismGraph k hk).v e = (i + 1, 0)) = {PrismEdge.top i, PrismEdge.rung (i + 1)} := by
            ext e
            simp only [Q, mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨(rfl | rfl | rfl | rfl), hinc⟩
              · exact Or.inl rfl
              · simp [prismGraph] at hinc
              · simp only [prismGraph, Prod.mk.injEq, and_true] at hinc
                rcases hinc with h | ⟨h, _⟩ <;> exact absurd (by linear_combination -h) h1
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, Or.inr rfl⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
          rw [hfilt, Finset.card_pair (by simp)]
          exact ⟨1, rfl⟩
        · have hfilt : Q.filter (fun e => (prismGraph k hk).u e = (j, 0) ∨
              (prismGraph k hk).v e = (j, 0)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro e he hinc
            simp only [Q, mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl
            · simp only [prismGraph, Prod.mk.injEq, and_true] at hinc
              rcases hinc with h | h
              · exact hj1 h.symm
              · exact hj2 h.symm
            · simp [prismGraph] at hinc
            · simp only [prismGraph, Prod.mk.injEq, and_true] at hinc
              rcases hinc with h | ⟨h, _⟩ <;> exact hj1 h.symm
            · simp only [prismGraph, Prod.mk.injEq, and_true] at hinc
              rcases hinc with h | ⟨h, _⟩ <;> exact hj2 h.symm
          rw [hfilt, Finset.card_empty]
          exact ⟨0, rfl⟩
    · change Even (Q.filter fun e => (prismGraph k hk).u e = (j, (1 : Fin 2)) ∨
        (prismGraph k hk).v e = (j, (1 : Fin 2))).card
      by_cases hj1 : j = i
      · subst hj1
        have hfilt : Q.filter (fun e => (prismGraph k hk).u e = (j, 1) ∨
            (prismGraph k hk).v e = (j, 1)) = {PrismEdge.bot j, PrismEdge.rung j} := by
          ext e
          simp only [Q, mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl | rfl | rfl), hinc⟩
            · simp [prismGraph] at hinc
            · exact Or.inl rfl
            · exact Or.inr rfl
            · simp only [prismGraph, Prod.mk.injEq, and_true] at hinc
              rcases hinc with ⟨h, _⟩ | h <;> exact absurd (by linear_combination h) h1
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr rfl⟩
        rw [hfilt, Finset.card_pair (by simp)]
        exact ⟨1, rfl⟩
      · by_cases hj2 : j = i + 1
        · subst hj2
          have hfilt : Q.filter (fun e => (prismGraph k hk).u e = (i + 1, 1) ∨
              (prismGraph k hk).v e = (i + 1, 1)) = {PrismEdge.bot i, PrismEdge.rung (i + 1)} := by
            ext e
            simp only [Q, mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨(rfl | rfl | rfl | rfl), hinc⟩
              · simp [prismGraph] at hinc
              · exact Or.inl rfl
              · simp only [prismGraph, Prod.mk.injEq, and_true] at hinc
                rcases hinc with ⟨h, _⟩ | h <;> exact absurd (by linear_combination -h) h1
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), Or.inr rfl⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr rfl⟩
          rw [hfilt, Finset.card_pair (by simp)]
          exact ⟨1, rfl⟩
        · have hfilt : Q.filter (fun e => (prismGraph k hk).u e = (j, 1) ∨
              (prismGraph k hk).v e = (j, 1)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro e he hinc
            simp only [Q, mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl
            · simp [prismGraph] at hinc
            · simp only [prismGraph, Prod.mk.injEq, and_true] at hinc
              rcases hinc with h | h
              · exact hj1 h.symm
              · exact hj2 h.symm
            · simp only [prismGraph, Prod.mk.injEq, and_true] at hinc
              rcases hinc with ⟨h, _⟩ | h <;> exact hj1 h.symm
            · simp only [prismGraph, Prod.mk.injEq, and_true] at hinc
              rcases hinc with ⟨h, _⟩ | h <;> exact hj2 h.symm
          rw [hfilt, Finset.card_empty]
          exact ⟨0, rfl⟩
  intro e
  cases e with
  | top i => exact ⟨_, hsq i, by simp⟩
  | bot i => exact ⟨_, hsq i, by simp⟩
  | rung i => exact ⟨_, hsq i, by simp⟩

/-- Exact cardinality of the cycle space of `C_k □ K_2`: `|J_∅(C_k □ K_2)| = 2^(k + 1)`. -/
theorem prism_coset_card (k : ℕ) (hk : 3 ≤ k) :
    letI : NeZero k := ⟨by omega⟩
    ((prismGraph k hk).coset ∅).card = 2 ^ (k + 1) := by
  have : NeZero k := ⟨by omega⟩
  rw [Multigraph.coset_eq_cosetIn_univ, Multigraph.cosetIn_empty_card_eq_two_pow_nullity]
  congr 1
  unfold Multigraph.nullity
  have hk1 : (prismGraph k hk).kappa Finset.univ = 1 := by
    unfold Multigraph.kappa
    have hconn := prism_connected k hk
    exact Fintype.card_eq_one_iff.mpr
      ⟨((prismGraph k hk).toSimpleGraph Finset.univ).connectedComponentMk (0, 0), fun c => by
        obtain ⟨v, rfl⟩ := c.exists_rep
        exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v (0, 0))⟩
  rw [Finset.card_univ, prism_card_edges k hk, prism_card_verts k hk, hk1]
  omega

/-- Each vertex of `C_k □ K_2` is isolated in exactly `2^(k - 1)` even sets (probability `1/4`). -/
theorem prism_isolated_card (k : ℕ) (hk : 3 ≤ k) (x : ZMod k × Fin 2) :
    letI : NeZero k := ⟨by omega⟩
    (((prismGraph k hk).coset ∅).filter fun U => (prismGraph k hk).deg U x = 0).card =
      2 ^ (k - 1) := by
  have : NeZero k := ⟨by omega⟩
  have hEq :
      (((prismGraph k hk).coset ∅).filter fun U => (prismGraph k hk).deg U x = 0) =
        (prismGraph k hk).cosetIn ((prismGraph k hk).edgesOut {x}) ∅ := by
    ext U
    simp only [Multigraph.cosetIn, Multigraph.coset, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hbd, hdeg⟩
      refine ⟨hbd, fun e heU => ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_singleton]
      constructor
      · intro hu
        have hpos : 0 < (prismGraph k hk).deg U x :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heU, Or.inl hu⟩⟩
        omega
      · intro hv
        have hpos : 0 < (prismGraph k hk).deg U x :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heU, Or.inr hv⟩⟩
        omega
    · rintro ⟨hbd, hsub⟩
      refine ⟨hbd, ?_⟩
      rw [Multigraph.deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e heU hinc
      have hout := (Finset.mem_filter.mp (hsub heU)).2
      simp only [Finset.mem_singleton] at hout
      rcases hinc with hu | hv
      · exact hout.1 hu
      · exact hout.2 hv
  rw [hEq, Multigraph.cosetIn_empty_card_eq_two_pow_nullity]
  congr 1
  unfold Multigraph.nullity
  -- Card of edgesOut {x} = 3k - 3
  have hedges : ((prismGraph k hk).edgesOut {x}).card = 3 * k - 3 := by
    have hcomp : ((prismGraph k hk).edgesOut {x}).card +
        (prismGraph k hk).deg Finset.univ x = Fintype.card (PrismEdge k) := by
      unfold Multigraph.edgesOut Multigraph.deg
      rw [← Finset.card_union_of_disjoint]
      · convert Finset.card_univ
        ext e
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton]
        tauto
      · rw [Finset.disjoint_left]
        intro e h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        simp only [Finset.mem_singleton] at h1'
        rcases h2' with hu | hv
        · exact h1'.1 hu
        · exact h1'.2 hv
    have hdeg3 : (prismGraph k hk).deg Finset.univ x = 3 := prism_cubic k hk x
    have hm : Fintype.card (PrismEdge k) = 3 * k := prism_card_edges k hk
    omega
  -- Kappa of edgesOut {x} = 2
  have hkappa : (prismGraph k hk).kappa ((prismGraph k hk).edgesOut {x}) = 2 := by
    rcases x with ⟨i₀, b₀⟩
    let opp : Fin 2 := if b₀ = 0 then 1 else 0
    have hopp_ne : opp ≠ b₀ := by fin_cases b₀ <;> decide
    have hv₀ : (i₀, opp) ∉ ({(i₀, b₀)} : Finset (ZMod k × Fin 2)) := by
      simp [hopp_ne]
    have hstep_opp : ∀ j : ZMod k,
        ((prismGraph k hk).toSimpleGraph ((prismGraph k hk).edgesOut {(i₀, b₀)})).Adj
          (j, opp) (j + 1, opp) := by
      intro j
      fin_cases b₀
      · refine ⟨PrismEdge.bot j, ?_, Or.inl ⟨rfl, rfl⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp [prismGraph]
      · refine ⟨PrismEdge.top j, ?_, Or.inl ⟨rfl, rfl⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp [prismGraph]
    have hcyc_opp : ∀ m : ℕ,
        ((prismGraph k hk).toSimpleGraph ((prismGraph k hk).edgesOut {(i₀, b₀)})).Reachable
          (i₀, opp) (i₀ + (m : ZMod k), opp) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hadj := hstep_opp (i₀ + (m : ZMod k))
        convert ih.trans hadj.reachable using 2
        push_cast; ring
    have hall_opp : ∀ j : ZMod k,
        ((prismGraph k hk).toSimpleGraph ((prismGraph k hk).edgesOut {(i₀, b₀)})).Reachable
          (j, opp) (i₀, opp) := by
      intro j
      have h := hcyc_opp (j - i₀).val
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at h
      exact h.symm
    have hconn : ∀ y : ZMod k × Fin 2, y ∉ ({(i₀, b₀)} : Finset (ZMod k × Fin 2)) →
        ((prismGraph k hk).toSimpleGraph ((prismGraph k hk).edgesOut {(i₀, b₀)})).Reachable
          y (i₀, opp) := by
      intro ⟨j, b⟩ hy
      by_cases hb : b = opp
      · subst hb; exact hall_opp j
      · have hb' : b = b₀ := by fin_cases b <;> fin_cases b₀ <;> simp_all [opp]
        subst hb'
        have hj : j ≠ i₀ := by
          intro heq; subst heq; exact hy (Finset.mem_singleton.mpr rfl)
        have hrung : ((prismGraph k hk).toSimpleGraph ((prismGraph k hk).edgesOut {(i₀, b)})).Adj
            (j, b) (j, opp) := by
          refine ⟨PrismEdge.rung j, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp [prismGraph, hj]
          · fin_cases b <;> simp [prismGraph, opp]
        exact hrung.reachable.trans (hall_opp j)
    have hk := kappa_eq_card_add_one_of_isolated_and_connected (prismGraph k hk)
      ((prismGraph k hk).edgesOut {(i₀, b₀)}) {(i₀, b₀)} (Subset.refl _) (i₀, opp) hv₀ hconn
    simpa using hk
  rw [hedges, hkappa, prism_card_verts k hk]
  omega

/-- Vertex set of `r` consecutive columns `i, i + 1, ..., i + r - 1` of `C_k □ K_2`. -/
def ladderVerts {k : ℕ} (i : ZMod k) (r : ℕ) : Finset (ZMod k × Fin 2) :=
  (cycInterval i r) ×ˢ Finset.univ

/-- Perimeter circuit `Q(i, r)` of the `r`-column ladder (`2 ≤ r ≤ k - 1`):
the two end rungs `i` and `i + (r - 1)` together with the `r - 1` top and `r - 1` bottom
edges spanning columns `i` through `i + r - 1`. -/
def ladderPerimeter {k : ℕ} (i : ZMod k) (r : ℕ) : Finset (PrismEdge k) :=
  {PrismEdge.rung i, PrismEdge.rung (i + ((r - 1 : ℕ) : ZMod k))} ∪
  ((Finset.range (r - 1)).image fun j : ℕ => PrismEdge.top (i + (j : ZMod k))) ∪
  ((Finset.range (r - 1)).image fun j : ℕ => PrismEdge.bot (i + (j : ZMod k)))

lemma ladderPerimeter_subset_edgesIn (k : ℕ) (hk : 3 ≤ k) (i : ZMod k) {r : ℕ}
    (hr2 : 2 ≤ r) :
    letI : NeZero k := ⟨by omega⟩
    ladderPerimeter i r ⊆ (prismGraph k hk).edgesIn (ladderVerts i r) := by
  have : NeZero k := ⟨by omega⟩
  intro e he
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  simp only [ladderPerimeter, mem_union, mem_insert, mem_singleton, mem_image, mem_range] at he
  rcases he with ((rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · refine ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩ <;>
      exact (mem_cycInterval_iff i i r).mpr ⟨0, by omega, by simp⟩
  · refine ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩ <;>
      exact (mem_cycInterval_iff i _ r).mpr ⟨r - 1, by omega, rfl⟩
  · refine ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · exact (mem_cycInterval_iff i _ r).mpr ⟨j, by omega, rfl⟩
    · dsimp [prismGraph]
      refine (mem_cycInterval_iff i _ r).mpr ⟨j + 1, by omega, ?_⟩
      push_cast; ring
  · refine ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · exact (mem_cycInterval_iff i _ r).mpr ⟨j, by omega, rfl⟩
    · dsimp [prismGraph]
      refine (mem_cycInterval_iff i _ r).mpr ⟨j + 1, by omega, ?_⟩
      push_cast; ring

lemma ladderPerimeter_mem_coset_empty (k : ℕ) (hk : 3 ≤ k) (i : ZMod k) {r : ℕ}
    (hr2 : 2 ≤ r) (hrk : r ≤ k - 1) :
    letI : NeZero k := ⟨by omega⟩
    ladderPerimeter i r ∈ (prismGraph k hk).coset ∅ := by
  have : NeZero k := ⟨by omega⟩
  have h1 : (1 : ZMod k) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := k) (m := 1) (by omega) (by omega)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [Multigraph.boundary, Finset.filter_eq_empty_iff]
  intro ⟨x, b⟩ _
  rw [Nat.not_odd_iff_even]
  -- Helper: membership of top/bot/rung in ladderPerimeter
  have hmem_top : ∀ t : ZMod k, PrismEdge.top t ∈ ladderPerimeter i r ↔
      ∃ j < r - 1, i + (j : ZMod k) = t := by
    intro t
    simp [ladderPerimeter]
  have hmem_bot : ∀ t : ZMod k, PrismEdge.bot t ∈ ladderPerimeter i r ↔
      ∃ j < r - 1, i + (j : ZMod k) = t := by
    intro t
    simp [ladderPerimeter]
  have hmem_rung : ∀ t : ZMod k, PrismEdge.rung t ∈ ladderPerimeter i r ↔
      t = i ∨ t = i + ((r - 1 : ℕ) : ZMod k) := by
    intro t
    simp [ladderPerimeter]
  -- Incident edges in ladderPerimeter are a subset of the 3 edges incident to (x, b) in G
  have hsub_inc : (ladderPerimeter i r).filter
      (fun e => (prismGraph k hk).u e = (x, b) ∨ (prismGraph k hk).v e = (x, b)) =
      (Finset.univ.filter fun e => (prismGraph k hk).u e = (x, b) ∨
        (prismGraph k hk).v e = (x, b)).filter (fun e => e ∈ ladderPerimeter i r) := by
    ext e; simp [and_comm]
  unfold Multigraph.deg
  rw [hsub_inc]
  -- Check each of the 3 incident edges by case-splitting on (x - i).val
  let d : ℕ := (x - i).val
  have hd_lt : d < k := ZMod.val_lt (x - i)
  have hx_eq : x = i + (d : ZMod k) := by
    dsimp [d]; rw [ZMod.natCast_zmod_val]; ring
  have hxm1 : x - 1 = i + ((d : ZMod k) - 1) := by rw [hx_eq]; ring
  have htop_x : PrismEdge.top x ∈ ladderPerimeter i r ↔ d < r - 1 := by
    rw [hmem_top]
    constructor
    · rintro ⟨j, hj, heq⟩
      rw [hx_eq] at heq
      have hjd := natCast_inj_on_lt (n := k) (by omega) hd_lt (add_left_cancel heq)
      omega
    · intro h; exact ⟨d, h, hx_eq.symm⟩
  have hbot_x : PrismEdge.bot x ∈ ladderPerimeter i r ↔ d < r - 1 := by
    rw [hmem_bot]
    constructor
    · rintro ⟨j, hj, heq⟩
      rw [hx_eq] at heq
      have hjd := natCast_inj_on_lt (n := k) (by omega) hd_lt (add_left_cancel heq)
      omega
    · intro h; exact ⟨d, h, hx_eq.symm⟩
  have htop_xm1 : PrismEdge.top (x - 1) ∈ ladderPerimeter i r ↔ 0 < d ∧ d ≤ r - 1 := by
    rw [hmem_top]
    constructor
    · rintro ⟨j, hj, heq⟩
      have heq' : ((j + 1 : ℕ) : ZMod k) = (d : ZMod k) := by
        push_cast
        have h' : i + (j : ZMod k) + 1 = i + (d : ZMod k) := by
          rw [heq, ← hx_eq]; ring
        exact add_left_cancel (by linear_combination h')
      have hjd := natCast_inj_on_lt (n := k) (by omega) hd_lt heq'
      omega
    · rintro ⟨hd0, hdr⟩
      refine ⟨d - 1, by omega, ?_⟩
      rw [hx_eq]
      have : ((d - 1 : ℕ) : ZMod k) + 1 = (d : ZMod k) := by
        calc ((d - 1 : ℕ) : ZMod k) + 1 = (((d - 1) + 1 : ℕ) : ZMod k) := by push_cast; rfl
          _ = (d : ZMod k) := by rw [show d - 1 + 1 = d by omega]
      linear_combination this
  have hbot_xm1 : PrismEdge.bot (x - 1) ∈ ladderPerimeter i r ↔ 0 < d ∧ d ≤ r - 1 := by
    rw [hmem_bot]
    constructor
    · rintro ⟨j, hj, heq⟩
      have heq' : ((j + 1 : ℕ) : ZMod k) = (d : ZMod k) := by
        push_cast
        have h' : i + (j : ZMod k) + 1 = i + (d : ZMod k) := by
          rw [heq, ← hx_eq]; ring
        exact add_left_cancel (by linear_combination h')
      have hjd := natCast_inj_on_lt (n := k) (by omega) hd_lt heq'
      omega
    · rintro ⟨hd0, hdr⟩
      refine ⟨d - 1, by omega, ?_⟩
      rw [hx_eq]
      have : ((d - 1 : ℕ) : ZMod k) + 1 = (d : ZMod k) := by
        calc ((d - 1 : ℕ) : ZMod k) + 1 = (((d - 1) + 1 : ℕ) : ZMod k) := by push_cast; rfl
          _ = (d : ZMod k) := by rw [show d - 1 + 1 = d by omega]
      linear_combination this
  have hrung_x : PrismEdge.rung x ∈ ladderPerimeter i r ↔ d = 0 ∨ d = r - 1 := by
    rw [hmem_rung]
    constructor
    · rintro (heq | heq)
      · rw [hx_eq] at heq
        have h0 : (d : ZMod k) = (0 : ℕ) := by
          push_cast; linear_combination heq
        exact Or.inl (natCast_inj_on_lt (n := k) hd_lt (by omega) h0)
      · rw [hx_eq] at heq
        exact Or.inr (natCast_inj_on_lt (n := k) hd_lt (by omega) (add_left_cancel heq))
    · rintro (h0 | hr)
      · left; rw [hx_eq, h0]; simp
      · right; rw [hx_eq, hr]
  have hne_top : PrismEdge.top (x - 1) ≠ PrismEdge.top x := by
    intro h; have h' := PrismEdge.top.inj h; exact h1 (by linear_combination -h')
  have hne_bot : PrismEdge.bot (x - 1) ≠ PrismEdge.bot x := by
    intro h; have h' := PrismEdge.bot.inj h; exact h1 (by linear_combination -h')
  fin_cases b
  · change Even ((Finset.univ.filter fun e : PrismEdge k =>
        (prismGraph k hk).u e = (x, (0 : Fin 2)) ∨ (prismGraph k hk).v e = (x, (0 : Fin 2))).filter
        (fun e => e ∈ ladderPerimeter i r)).card
    rw [(prism_incident_eq k hk x).1]
    by_cases hd0 : d = 0
    · have h1' : PrismEdge.top (x - 1) ∉ ladderPerimeter i r := by rw [htop_xm1]; omega
      have h2' : PrismEdge.top x ∈ ladderPerimeter i r := by rw [htop_x]; omega
      have h3' : PrismEdge.rung x ∈ ladderPerimeter i r := by rw [hrung_x]; omega
      have hset : ({PrismEdge.top (x - 1), PrismEdge.top x, PrismEdge.rung x} : Finset (PrismEdge k)).filter
          (· ∈ ladderPerimeter i r) = {PrismEdge.top x, PrismEdge.rung x} := by
        ext e; simp only [mem_filter, mem_insert, mem_singleton]; constructor
        · rintro ⟨(rfl | rfl | rfl), he⟩
          · exact absurd he h1'
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), h2'⟩
          · exact ⟨Or.inr (Or.inr rfl), h3'⟩
      rw [hset, Finset.card_pair (by simp)]; exact ⟨1, rfl⟩
    · by_cases hdr1 : d < r - 1
      · have h1' : PrismEdge.top (x - 1) ∈ ladderPerimeter i r := by rw [htop_xm1]; omega
        have h2' : PrismEdge.top x ∈ ladderPerimeter i r := by rw [htop_x]; omega
        have h3' : PrismEdge.rung x ∉ ladderPerimeter i r := by rw [hrung_x]; omega
        have hset : ({PrismEdge.top (x - 1), PrismEdge.top x, PrismEdge.rung x} : Finset (PrismEdge k)).filter
            (· ∈ ladderPerimeter i r) = {PrismEdge.top (x - 1), PrismEdge.top x} := by
          ext e; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · rintro ⟨(rfl | rfl | rfl), he⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd he h3'
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, h1'⟩
            · exact ⟨Or.inr (Or.inl rfl), h2'⟩
        rw [hset, Finset.card_pair hne_top]; exact ⟨1, rfl⟩
      · by_cases hdr : d = r - 1
        · have h1' : PrismEdge.top (x - 1) ∈ ladderPerimeter i r := by rw [htop_xm1]; omega
          have h2' : PrismEdge.top x ∉ ladderPerimeter i r := by rw [htop_x]; omega
          have h3' : PrismEdge.rung x ∈ ladderPerimeter i r := by rw [hrung_x]; omega
          have hset : ({PrismEdge.top (x - 1), PrismEdge.top x, PrismEdge.rung x} : Finset (PrismEdge k)).filter
              (· ∈ ladderPerimeter i r) = {PrismEdge.top (x - 1), PrismEdge.rung x} := by
            ext e; simp only [mem_filter, mem_insert, mem_singleton]; constructor
            · rintro ⟨(rfl | rfl | rfl), he⟩
              · exact Or.inl rfl
              · exact absurd he h2'
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, h1'⟩
              · exact ⟨Or.inr (Or.inr rfl), h3'⟩
          rw [hset, Finset.card_pair (by simp)]; exact ⟨1, rfl⟩
        · have h1' : PrismEdge.top (x - 1) ∉ ladderPerimeter i r := by rw [htop_xm1]; omega
          have h2' : PrismEdge.top x ∉ ladderPerimeter i r := by rw [htop_x]; omega
          have h3' : PrismEdge.rung x ∉ ladderPerimeter i r := by rw [hrung_x]; omega
          have hset : ({PrismEdge.top (x - 1), PrismEdge.top x, PrismEdge.rung x} : Finset (PrismEdge k)).filter
              (· ∈ ladderPerimeter i r) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro e he
            simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> assumption
          rw [hset, Finset.card_empty]; exact ⟨0, rfl⟩
  · change Even ((Finset.univ.filter fun e : PrismEdge k =>
        (prismGraph k hk).u e = (x, (1 : Fin 2)) ∨ (prismGraph k hk).v e = (x, (1 : Fin 2))).filter
        (fun e => e ∈ ladderPerimeter i r)).card
    rw [(prism_incident_eq k hk x).2]
    by_cases hd0 : d = 0
    · have h1' : PrismEdge.bot (x - 1) ∉ ladderPerimeter i r := by rw [hbot_xm1]; omega
      have h2' : PrismEdge.bot x ∈ ladderPerimeter i r := by rw [hbot_x]; omega
      have h3' : PrismEdge.rung x ∈ ladderPerimeter i r := by rw [hrung_x]; omega
      have hset : ({PrismEdge.bot (x - 1), PrismEdge.bot x, PrismEdge.rung x} : Finset (PrismEdge k)).filter
          (· ∈ ladderPerimeter i r) = {PrismEdge.bot x, PrismEdge.rung x} := by
        ext e; simp only [mem_filter, mem_insert, mem_singleton]; constructor
        · rintro ⟨(rfl | rfl | rfl), he⟩
          · exact absurd he h1'
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), h2'⟩
          · exact ⟨Or.inr (Or.inr rfl), h3'⟩
      rw [hset, Finset.card_pair (by simp)]; exact ⟨1, rfl⟩
    · by_cases hdr1 : d < r - 1
      · have h1' : PrismEdge.bot (x - 1) ∈ ladderPerimeter i r := by rw [hbot_xm1]; omega
        have h2' : PrismEdge.bot x ∈ ladderPerimeter i r := by rw [hbot_x]; omega
        have h3' : PrismEdge.rung x ∉ ladderPerimeter i r := by rw [hrung_x]; omega
        have hset : ({PrismEdge.bot (x - 1), PrismEdge.bot x, PrismEdge.rung x} : Finset (PrismEdge k)).filter
            (· ∈ ladderPerimeter i r) = {PrismEdge.bot (x - 1), PrismEdge.bot x} := by
          ext e; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · rintro ⟨(rfl | rfl | rfl), he⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd he h3'
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, h1'⟩
            · exact ⟨Or.inr (Or.inl rfl), h2'⟩
        rw [hset, Finset.card_pair hne_bot]; exact ⟨1, rfl⟩
      · by_cases hdr : d = r - 1
        · have h1' : PrismEdge.bot (x - 1) ∈ ladderPerimeter i r := by rw [hbot_xm1]; omega
          have h2' : PrismEdge.bot x ∉ ladderPerimeter i r := by rw [hbot_x]; omega
          have h3' : PrismEdge.rung x ∈ ladderPerimeter i r := by rw [hrung_x]; omega
          have hset : ({PrismEdge.bot (x - 1), PrismEdge.bot x, PrismEdge.rung x} : Finset (PrismEdge k)).filter
              (· ∈ ladderPerimeter i r) = {PrismEdge.bot (x - 1), PrismEdge.rung x} := by
            ext e; simp only [mem_filter, mem_insert, mem_singleton]; constructor
            · rintro ⟨(rfl | rfl | rfl), he⟩
              · exact Or.inl rfl
              · exact absurd he h2'
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, h1'⟩
              · exact ⟨Or.inr (Or.inr rfl), h3'⟩
          rw [hset, Finset.card_pair (by simp)]; exact ⟨1, rfl⟩
        · have h1' : PrismEdge.bot (x - 1) ∉ ladderPerimeter i r := by rw [hbot_xm1]; omega
          have h2' : PrismEdge.bot x ∉ ladderPerimeter i r := by rw [hbot_x]; omega
          have h3' : PrismEdge.rung x ∉ ladderPerimeter i r := by rw [hrung_x]; omega
          have hset : ({PrismEdge.bot (x - 1), PrismEdge.bot x, PrismEdge.rung x} : Finset (PrismEdge k)).filter
              (· ∈ ladderPerimeter i r) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro e he
            simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> assumption
          rw [hset, Finset.card_empty]; exact ⟨0, rfl⟩

/-- Every vertex of `ladderVerts i r` is reachable from `(i, 0)` using only `ladderPerimeter i r`. -/
lemma ladderPerimeter_reachable (k : ℕ) (hk : 3 ≤ k) (i : ZMod k) {r : ℕ}
    (hr2 : 2 ≤ r) :
    letI : NeZero k := ⟨by omega⟩
    ∀ y ∈ ladderVerts i r,
      ((prismGraph k hk).toSimpleGraph (ladderPerimeter i r)).Reachable (i, 0) y := by
  have : NeZero k := ⟨by omega⟩
  have htop : ∀ m : ℕ, m < r →
      ((prismGraph k hk).toSimpleGraph (ladderPerimeter i r)).Reachable
        (i, 0) (i + (m : ZMod k), 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hadj : ((prismGraph k hk).toSimpleGraph (ladderPerimeter i r)).Adj
          (i + (m : ZMod k), 0) (i + ((m + 1 : ℕ) : ZMod k), 0) := by
        refine ⟨PrismEdge.top (i + (m : ZMod k)), ?_, Or.inl ⟨rfl, ?_⟩⟩
        · simp only [ladderPerimeter, mem_union, mem_image, mem_range]
          exact Or.inl (Or.inr ⟨m, by omega, rfl⟩)
        · simp only [prismGraph, Prod.mk.injEq, and_true]; push_cast; ring
      exact (ih (by omega)).trans hadj.reachable
  have hrung0 : ((prismGraph k hk).toSimpleGraph (ladderPerimeter i r)).Reachable (i, 0) (i, 1) :=
    SimpleGraph.Adj.reachable ⟨PrismEdge.rung i, by simp [ladderPerimeter], Or.inl ⟨rfl, rfl⟩⟩
  have hbot : ∀ m : ℕ, m < r →
      ((prismGraph k hk).toSimpleGraph (ladderPerimeter i r)).Reachable
        (i, 1) (i + (m : ZMod k), 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hadj : ((prismGraph k hk).toSimpleGraph (ladderPerimeter i r)).Adj
          (i + (m : ZMod k), 1) (i + ((m + 1 : ℕ) : ZMod k), 1) := by
        refine ⟨PrismEdge.bot (i + (m : ZMod k)), ?_, Or.inl ⟨rfl, ?_⟩⟩
        · simp only [ladderPerimeter, mem_union, mem_image, mem_range]
          exact Or.inr ⟨m, by omega, rfl⟩
        · simp only [prismGraph, Prod.mk.injEq, and_true]; push_cast; ring
      exact (ih (by omega)).trans hadj.reachable
  intro ⟨x, b⟩ hy
  have hx := (Finset.mem_product.mp hy).1
  obtain ⟨j, hj, rfl⟩ := (mem_cycInterval_iff i x r).mp hx
  fin_cases b
  · exact htop j hj
  · exact hrung0.trans (hbot j hj)

/-- Event that the `r`-column ladder at `i` is realized as a perimeter circuit component of `U`. -/
def IsLadderComp (k : ℕ) (hk : 3 ≤ k) (U : Finset (PrismEdge k)) (i : ZMod k) (r : ℕ) : Prop :=
  letI : NeZero k := ⟨by omega⟩
  U ∩ (prismGraph k hk).edgesIn (ladderVerts i r) = ladderPerimeter i r ∧
    Disjoint U ((prismGraph k hk).edgesCut (ladderVerts i r))

/-- Number of edges completely outside `ladderVerts i r` is `3(k - r) - 2`. -/
lemma prism_edgesOut_ladder_card (k : ℕ) (hk : 3 ≤ k) (i : ZMod k) {r : ℕ}
    (hr2 : 2 ≤ r) (hrk : r ≤ k - 1) :
    letI : NeZero k := ⟨by omega⟩
    ((prismGraph k hk).edgesOut (ladderVerts i r)).card = 3 * (k - r) - 2 := by
  have : NeZero k := ⟨by omega⟩
  let A_rung : Finset (PrismEdge k) :=
    (Finset.Ico r k).image fun j : ℕ => PrismEdge.rung (i + (j : ZMod k))
  let A_top : Finset (PrismEdge k) :=
    (Finset.Ico r (k - 1)).image fun j : ℕ => PrismEdge.top (i + (j : ZMod k))
  let A_bot : Finset (PrismEdge k) :=
    (Finset.Ico r (k - 1)).image fun j : ℕ => PrismEdge.bot (i + (j : ZMod k))
  have hmem_col : ∀ t : ZMod k, t ∈ cycInterval i r ↔ (t - i).val < r := by
    intro t
    rw [mem_cycInterval_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hsub : i + (j : ZMod k) - i = (j : ZMod k) := by ring
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      exact hj
    · intro hlt
      refine ⟨(t - i).val, hlt, ?_⟩
      rw [ZMod.natCast_zmod_val]; ring
  have hEq : (prismGraph k hk).edgesOut (ladderVerts i r) = A_rung ∪ A_top ∪ A_bot := by
    ext e
    simp only [Multigraph.edgesOut, ladderVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, and_true, hmem_col, Finset.mem_union, A_rung, A_top, A_bot,
      Finset.mem_image, Finset.mem_Ico]
    cases e with
    | rung t =>
      simp only [prismGraph, and_self, PrismEdge.rung.injEq, reduceCtorEq, and_false,
        exists_false, or_false]
      constructor
      · intro hge
        exact ⟨(t - i).val, ⟨by omega, ZMod.val_lt _⟩, by rw [ZMod.natCast_zmod_val]; ring⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, heq⟩
        rw [← heq]
        have hsub : i + (j : ZMod k) - i = (j : ZMod k) := by ring
        rw [hsub, ZMod.val_natCast_of_lt hj2]; omega
    | top t =>
      simp only [prismGraph, PrismEdge.top.injEq, reduceCtorEq, and_false, exists_false,
        false_or, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        have hlt := ZMod.val_lt (t - i)
        have hnotk1 : (t - i).val ≠ k - 1 := by
          intro heq
          have hsub : t + 1 - i = 0 := by
            have ht : t - i = ((k - 1 : ℕ) : ZMod k) := by
              rw [← heq, ZMod.natCast_zmod_val]
            have hsum : ((k - 1 : ℕ) : ZMod k) + 1 = (k : ZMod k) := by
              calc ((k - 1 : ℕ) : ZMod k) + 1 = (((k - 1) + 1 : ℕ) : ZMod k) := by push_cast; rfl
                _ = (k : ZMod k) := by rw [show k - 1 + 1 = k by omega]
            have hk0 : (k : ZMod k) = 0 := ZMod.natCast_self k
            linear_combination ht + hsum + hk0
          rw [hsub, ZMod.val_zero] at h2
          omega
        exact ⟨(t - i).val, ⟨by omega, by omega⟩, by rw [ZMod.natCast_zmod_val]; ring⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, heq⟩
        rw [← heq]
        have hsub1 : i + (j : ZMod k) - i = (j : ZMod k) := by ring
        have hsub2 : i + (j : ZMod k) + 1 - i = ((j + 1 : ℕ) : ZMod k) := by push_cast; ring
        rw [hsub1, hsub2, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
        omega
    | bot t =>
      simp only [prismGraph, PrismEdge.bot.injEq, reduceCtorEq, and_false, exists_false, false_or]
      constructor
      · rintro ⟨h1, h2⟩
        have hlt := ZMod.val_lt (t - i)
        have hnotk1 : (t - i).val ≠ k - 1 := by
          intro heq
          have hsub : t + 1 - i = 0 := by
            have ht : t - i = ((k - 1 : ℕ) : ZMod k) := by
              rw [← heq, ZMod.natCast_zmod_val]
            have hsum : ((k - 1 : ℕ) : ZMod k) + 1 = (k : ZMod k) := by
              calc ((k - 1 : ℕ) : ZMod k) + 1 = (((k - 1) + 1 : ℕ) : ZMod k) := by push_cast; rfl
                _ = (k : ZMod k) := by rw [show k - 1 + 1 = k by omega]
            have hk0 : (k : ZMod k) = 0 := ZMod.natCast_self k
            linear_combination ht + hsum + hk0
          rw [hsub, ZMod.val_zero] at h2
          omega
        exact ⟨(t - i).val, ⟨by omega, by omega⟩, by rw [ZMod.natCast_zmod_val]; ring⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, heq⟩
        rw [← heq]
        have hsub1 : i + (j : ZMod k) - i = (j : ZMod k) := by ring
        have hsub2 : i + (j : ZMod k) + 1 - i = ((j + 1 : ℕ) : ZMod k) := by push_cast; ring
        rw [hsub1, hsub2, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
        omega
  rw [hEq]
  have hd1 : Disjoint A_rung A_top := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; exact absurd h (by simp)
  have hd2 : Disjoint (A_rung ∪ A_top) A_bot := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h | h
    · rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; exact absurd h' (by simp)
    · rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; exact absurd h' (by simp)
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hc1 : A_rung.card = k - r := by
    dsimp [A_rung]
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro j₁ hj₁ j₂ hj₂ heq
    exact natCast_inj_on_lt (n := k) (Finset.mem_Ico.mp hj₁).2 (Finset.mem_Ico.mp hj₂).2
      (add_left_cancel (PrismEdge.rung.inj heq))
  have hc2 : A_top.card = k - 1 - r := by
    dsimp [A_top]
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro j₁ hj₁ j₂ hj₂ heq
    exact natCast_inj_on_lt (n := k) (by have := (Finset.mem_Ico.mp hj₁).2; omega)
      (by have := (Finset.mem_Ico.mp hj₂).2; omega)
      (add_left_cancel (PrismEdge.top.inj heq))
  have hc3 : A_bot.card = k - 1 - r := by
    dsimp [A_bot]
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro j₁ hj₁ j₂ hj₂ heq
    exact natCast_inj_on_lt (n := k) (by have := (Finset.mem_Ico.mp hj₁).2; omega)
      (by have := (Finset.mem_Ico.mp hj₂).2; omega)
      (add_left_cancel (PrismEdge.bot.inj heq))
  rw [hc1, hc2, hc3]
  omega

/-- Number of even sets of `C_k □ K_2` realizing the ladder perimeter `Q(i, r)` as a component
is exactly `2^(k - r - 1)` (probability `2^(-r - 2)`). -/
theorem prism_ladder_comp_card (k : ℕ) (hk : 3 ≤ k) (i : ZMod k) {r : ℕ}
    (hr2 : 2 ≤ r) (hrk : r ≤ k - 1) :
    letI : NeZero k := ⟨by omega⟩
    (((prismGraph k hk).coset ∅).filter fun U => IsLadderComp k hk U i r).card =
      2 ^ (k - r - 1) := by
  have : NeZero k := ⟨by omega⟩
  let L := ladderVerts i r
  let Q := ladderPerimeter i r
  have hQin : Q ⊆ (prismGraph k hk).edgesIn L := ladderPerimeter_subset_edgesIn k hk i hr2
  have hQbd : (prismGraph k hk).boundary Q = ∅ :=
    (Finset.mem_filter.mp (ladderPerimeter_mem_coset_empty k hk i hr2 hrk)).2
  have hdisj_in_out : Disjoint ((prismGraph k hk).edgesIn L) ((prismGraph k hk).edgesOut L) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hdisj_in_cut : Disjoint ((prismGraph k hk).edgesIn L) ((prismGraph k hk).edgesCut L) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h h1'.2
    · exact h h1'.1
  have hdisj_out_cut : Disjoint ((prismGraph k hk).edgesOut L) ((prismGraph k hk).edgesCut L) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    rcases (Finset.mem_filter.mp h2).2 with ⟨h, _⟩ | ⟨_, h⟩
    · exact h1'.1 h
    · exact h1'.2 h
  have hbij :
      (((prismGraph k hk).coset ∅).filter fun U => IsLadderComp k hk U i r).card =
        ((prismGraph k hk).cosetIn ((prismGraph k hk).edgesOut L) ∅).card := by
    symm
    refine Finset.card_bij (fun R _ => Q ∪ R) ?_ ?_ ?_
    · intro R hR
      simp only [Multigraph.cosetIn, Multigraph.coset, mem_filter, mem_univ, true_and] at hR ⊢
      have hdisjQR : Disjoint Q R := hdisj_in_out.mono hQin hR.2
      refine ⟨?_, ?_, ?_⟩
      · rw [union_eq_symmDiff_of_disjoint hdisjQR, Multigraph.boundary_symmDiff, hQbd, hR.1]
        simp
      · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hQin,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj_in_out.symm.mono_left hR.2),
          Finset.union_empty]
      · exact Finset.disjoint_union_left.mpr
          ⟨hdisj_in_cut.mono_left hQin, hdisj_out_cut.mono_left hR.2⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      have hsub1 := (Finset.mem_filter.mp hR₁).2
      have hsub2 := (Finset.mem_filter.mp hR₂).2
      have h1 := congrArg (· ∩ (prismGraph k hk).edgesOut L) heq
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_in_out.mono_left hQin),
        Finset.empty_union, Finset.empty_union,
        Finset.inter_eq_left.mpr hsub1, Finset.inter_eq_left.mpr hsub2] at h1
      exact h1
    · intro U hU
      have hU' := Finset.mem_filter.mp hU
      have hbdU : (prismGraph k hk).boundary U = ∅ := (Finset.mem_filter.mp hU'.1).2
      have hUin : U ∩ (prismGraph k hk).edgesIn L = Q := hU'.2.1
      have hUcut : Disjoint U ((prismGraph k hk).edgesCut L) := hU'.2.2
      let R := U ∩ (prismGraph k hk).edgesOut L
      have hUeq : Q ∪ R = U := by
        ext e
        simp only [mem_union, R, mem_inter]
        constructor
        · rintro (heQ | ⟨heU, _⟩)
          · have : e ∈ U ∩ (prismGraph k hk).edgesIn L := hUin.symm ▸ heQ
            exact (Finset.mem_inter.mp this).1
          · exact heU
        · intro heU
          by_cases hu : (prismGraph k hk).u e ∈ L <;> by_cases hv : (prismGraph k hk).v e ∈ L
          · left
            rw [← hUin]
            exact Finset.mem_inter.mpr ⟨heU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩⟩
          · exfalso
            exact Finset.disjoint_left.mp hUcut heU
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hu, hv⟩⟩)
          · exfalso
            exact Finset.disjoint_left.mp hUcut heU
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hu, hv⟩⟩)
          · right
            exact ⟨heU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩⟩
      refine ⟨R, ?_, hUeq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.inter_subset_right⟩
      have hdisjQR : Disjoint Q R := hdisj_in_out.mono hQin Finset.inter_subset_right
      have hbdQR : (prismGraph k hk).boundary (Q ∪ R) = ∅ := hUeq.symm ▸ hbdU
      rw [union_eq_symmDiff_of_disjoint hdisjQR, Multigraph.boundary_symmDiff, hQbd] at hbdQR
      simpa using hbdQR
  rw [hbij, Multigraph.cosetIn_empty_card_eq_two_pow_nullity]
  congr 1
  unfold Multigraph.nullity
  have hedges : ((prismGraph k hk).edgesOut L).card = 3 * (k - r) - 2 :=
    prism_edgesOut_ladder_card k hk i hr2 hrk
  have hLcard : L.card = 2 * r := by
    dsimp [L, ladderVerts]
    rw [Finset.card_product, card_cycInterval i (by omega), Finset.card_univ, Fintype.card_fin]
    ring
  have hmem_col : ∀ t : ZMod k, t ∈ cycInterval i r ↔ (t - i).val < r := by
    intro t
    rw [mem_cycInterval_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hsub : i + (j : ZMod k) - i = (j : ZMod k) := by ring
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]; exact hj
    · intro hlt; refine ⟨(t - i).val, hlt, ?_⟩; rw [ZMod.natCast_zmod_val]; ring
  have hkappa : (prismGraph k hk).kappa ((prismGraph k hk).edgesOut L) = 2 * r + 1 := by
    have hv₀ : (i + (r : ZMod k), (0 : Fin 2)) ∉ L := by
      simp only [L, ladderVerts, mem_product, mem_univ, and_true, hmem_col]
      have hsub : i + (r : ZMod k) - i = (r : ZMod k) := by ring
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      omega
    have htop_out : ∀ m : ℕ, m < k - r →
        ((prismGraph k hk).toSimpleGraph ((prismGraph k hk).edgesOut L)).Reachable
          (i + (r : ZMod k), 0) (i + ((r + m : ℕ) : ZMod k), 0) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hadj : ((prismGraph k hk).toSimpleGraph ((prismGraph k hk).edgesOut L)).Adj
            (i + ((r + m : ℕ) : ZMod k), 0) (i + ((r + m + 1 : ℕ) : ZMod k), 0) := by
          refine ⟨PrismEdge.top (i + ((r + m : ℕ) : ZMod k)), ?_, Or.inl ⟨rfl, ?_⟩⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [prismGraph, L, ladderVerts, mem_product, mem_univ, and_true, hmem_col]
            have h1 : i + ((r + m : ℕ) : ZMod k) - i = ((r + m : ℕ) : ZMod k) := by ring
            have h2 : i + ((r + m : ℕ) : ZMod k) + 1 - i = ((r + m + 1 : ℕ) : ZMod k) := by
              push_cast; ring
            rw [h1, h2, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
            omega
          · simp only [prismGraph, Prod.mk.injEq, and_true]; push_cast; ring
        exact (ih (by omega)).trans hadj.reachable
    have hconn : ∀ y : ZMod k × Fin 2, y ∉ L →
        ((prismGraph k hk).toSimpleGraph ((prismGraph k hk).edgesOut L)).Reachable
          y (i + (r : ZMod k), 0) := by
      intro ⟨x, b⟩ hy
      simp only [L, ladderVerts, mem_product, mem_univ, and_true, hmem_col] at hy
      have hge : r ≤ (x - i).val := by omega
      have hlt : (x - i).val < k := ZMod.val_lt _
      let m := (x - i).val - r
      have hxm : i + ((r + m : ℕ) : ZMod k) = x := by
        have hrm : r + m = (x - i).val := by omega
        rw [hrm, ZMod.natCast_zmod_val]; ring
      have hreach0 : ((prismGraph k hk).toSimpleGraph ((prismGraph k hk).edgesOut L)).Reachable
          (x, 0) (i + (r : ZMod k), 0) := by
        rw [← hxm]; exact (htop_out m (by omega)).symm
      fin_cases b
      · exact hreach0
      · have hrung : ((prismGraph k hk).toSimpleGraph ((prismGraph k hk).edgesOut L)).Adj
            (x, 1) (x, 0) := by
          refine ⟨PrismEdge.rung x, ?_, Or.inr ⟨rfl, rfl⟩⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [prismGraph, L, ladderVerts, mem_product, mem_univ, and_true, hmem_col]
          omega
        exact hrung.reachable.trans hreach0
    have hk' := kappa_eq_card_add_one_of_isolated_and_connected (prismGraph k hk)
      ((prismGraph k hk).edgesOut L) L (Subset.refl _) (i + (r : ZMod k), 0) hv₀ hconn
    rw [hLcard] at hk'
    exact hk'
  rw [hedges, hkappa, prism_card_verts k hk]
  omega

/-- Distinct ladder parameters `(i₁, r₁) ≠ (i₂, r₂)` (`2 ≤ r₁, r₂ ≤ k - 1`) have distinct
vertex sets `ladderVerts i₁ r₁ ≠ ladderVerts i₂ r₂`. -/
lemma ladderVerts_inj (k : ℕ) (hk : 3 ≤ k) {i₁ i₂ : ZMod k} {r₁ r₂ : ℕ}
    (hr₁ : 2 ≤ r₁ ∧ r₁ ≤ k - 1) (hr₂ : 2 ≤ r₂ ∧ r₂ ≤ k - 1)
    (heq : ladderVerts i₁ r₁ = ladderVerts i₂ r₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  have : NeZero k := ⟨by omega⟩
  have hcol : cycInterval i₁ r₁ = cycInterval i₂ r₂ := by
    ext x
    have h := Finset.ext_iff.mp heq (x, 0)
    simpa [ladderVerts] using h
  have hcard : r₁ = r₂ := by
    have hc := congrArg Finset.card hcol
    rw [card_cycInterval i₁ (by omega), card_cycInterval i₂ (by omega)] at hc
    exact hc
  subst hcard
  refine ⟨?_, rfl⟩
  -- `i₁ - 1 ∉ cycInterval i₁ r₁`, while every other `i₁ + j` (`1 ≤ j < r₁`) has predecessor in it.
  have hi1_in : i₁ ∈ cycInterval i₂ r₁ := by
    rw [← hcol]; exact (mem_cycInterval_iff i₁ i₁ r₁).mpr ⟨0, by omega, by simp⟩
  obtain ⟨j, hj, hij⟩ := (mem_cycInterval_iff i₂ i₁ r₁).mp hi1_in
  by_cases hj0 : j = 0
  · subst hj0; simpa using hij.symm
  · exfalso
    have hpred_in : i₁ - 1 ∈ cycInterval i₂ r₁ := by
      refine (mem_cycInterval_iff i₂ (i₁ - 1) r₁).mpr ⟨j - 1, by omega, ?_⟩
      rw [← hij]
      have hnat : ((j - 1 : ℕ) : ZMod k) + 1 = (j : ZMod k) := by
        calc ((j - 1 : ℕ) : ZMod k) + 1 = (((j - 1) + 1 : ℕ) : ZMod k) := by push_cast; rfl
          _ = (j : ZMod k) := by rw [show j - 1 + 1 = j by omega]
      linear_combination hnat
    rw [← hcol] at hpred_in
    obtain ⟨m, hm, hm_eq⟩ := (mem_cycInterval_iff i₁ (i₁ - 1) r₁).mp hpred_in
    have hmk : ((m + 1 : ℕ) : ZMod k) = 0 := by
      push_cast; linear_combination hm_eq
    exact zmod_natCast_ne_zero (n := k) (m := m + 1) (by omega) (by omega) hmk

/-- For every even set `U` of `C_k □ K_2`, the number of realized ladder perimeter circuits
lower-bounds `nonemptyComps (prismGraph k hk) U`. -/
lemma prism_ladder_comps_le_nonemptyComps (k : ℕ) (hk : 3 ≤ k) (U : Finset (PrismEdge k)) :
    letI : NeZero k := ⟨by omega⟩
    (((Finset.univ : Finset (ZMod k)) ×ˢ Finset.Icc 2 (k - 1)).filter
      fun p => IsLadderComp k hk U p.1 p.2).card ≤ nonemptyComps (prismGraph k hk) U := by
  have : NeZero k := ⟨by omega⟩
  refine card_le_nonemptyComps_of_not_reachable (prismGraph k hk) U _ (fun p => (p.1, 0)) ?_ ?_
  · intro ⟨i, r⟩ hp
    have hp' := Finset.mem_filter.mp hp
    have hUin : U ∩ (prismGraph k hk).edgesIn (ladderVerts i r) = ladderPerimeter i r := hp'.2.1
    have hrung_mem : PrismEdge.rung i ∈ U := by
      have h1 : PrismEdge.rung i ∈ ladderPerimeter i r := by simp [ladderPerimeter]
      rw [← hUin] at h1
      exact (Finset.mem_inter.mp h1).1
    exact Finset.card_pos.mpr ⟨PrismEdge.rung i,
      Finset.mem_filter.mpr ⟨hrung_mem, Or.inl rfl⟩⟩
  · intro ⟨i₁, r₁⟩ hp₁ ⟨i₂, r₂⟩ hp₂ hne hr
    have hp₁' := Finset.mem_filter.mp hp₁
    have hp₂' := Finset.mem_filter.mp hp₂
    have hr₁ : 2 ≤ r₁ ∧ r₁ ≤ k - 1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp₁'.1).2
    have hr₂ : 2 ≤ r₂ ∧ r₂ ≤ k - 1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp₂'.1).2
    have hQ₁_sub : ladderPerimeter i₁ r₁ ⊆ U := by
      rw [← hp₁'.2.1]; exact Finset.inter_subset_left
    have hQ₂_sub : ladderPerimeter i₂ r₂ ⊆ U := by
      rw [← hp₂'.2.1]; exact Finset.inter_subset_left
    have hL_eq : ladderVerts i₁ r₁ = ladderVerts i₂ r₂ := by
      ext y
      constructor
      · intro hy
        have h1 : ((prismGraph k hk).toSimpleGraph U).Reachable (i₁, 0) y :=
          (prismGraph k hk).reachable_mono hQ₁_sub (ladderPerimeter_reachable k hk i₁ hr₁.1 y hy)
        have h2 : ((prismGraph k hk).toSimpleGraph U).Reachable (i₂, 0) y := hr.symm.trans h1
        have hi2 : (i₂, (0 : Fin 2)) ∈ ladderVerts i₂ r₂ :=
          Finset.mem_product.mpr ⟨(mem_cycInterval_iff i₂ i₂ r₂).mpr ⟨0, by omega, by simp⟩,
            Finset.mem_univ _⟩
        exact mem_of_reachable_of_disjoint_cut (prismGraph k hk) hp₂'.2.2 hi2 h2
      · intro hy
        have h1 : ((prismGraph k hk).toSimpleGraph U).Reachable (i₂, 0) y :=
          (prismGraph k hk).reachable_mono hQ₂_sub (ladderPerimeter_reachable k hk i₂ hr₂.1 y hy)
        have h2 : ((prismGraph k hk).toSimpleGraph U).Reachable (i₁, 0) y := hr.trans h1
        have hi1 : (i₁, (0 : Fin 2)) ∈ ladderVerts i₁ r₁ :=
          Finset.mem_product.mpr ⟨(mem_cycInterval_iff i₁ i₁ r₁).mpr ⟨0, by omega, by simp⟩,
            Finset.mem_univ _⟩
        exact mem_of_reachable_of_disjoint_cut (prismGraph k hk) hp₁'.2.2 hi1 h2
    obtain ⟨hi, hr'⟩ := ladderVerts_inj k hk hr₁ hr₂ hL_eq
    exact hne (Prod.ext hi hr')

/-- Geometric sum helper: `∑ r ∈ Icc 2 (k - 1), 2 ^ (k - r - 1) = 2 ^ (k - 2) - 1`. -/
lemma sum_two_pow_Icc (k : ℕ) (hk : 3 ≤ k) :
    ∑ r ∈ Finset.Icc 2 (k - 1), 2 ^ (k - r - 1) = 2 ^ (k - 2) - 1 := by
  have hbij : ∑ r ∈ Finset.Icc 2 (k - 1), 2 ^ (k - r - 1) = ∑ j ∈ Finset.range (k - 2), 2 ^ j := by
    refine Finset.sum_bij (fun r _ => k - r - 1) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨k - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r _; rfl
  rw [hbij]
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ j + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have h := hgeom (k - 2)
  omega

/-- **Exact Ladder-Interval Lower Bound on Nonempty Components of `C_k □ K_2` (Section 3.5):**
Division-free sum bound `k * (2^(k - 2) - 1) ≤ ∑ U ∈ J_∅, nonemptyComps(U)` and rational
expectation bound `C(C_k □ K_2) ≥ k / 8 - k · 2^(-(k + 1))`. -/
theorem prism_expected_nonempty_comps_ge (k : ℕ) (hk : 3 ≤ k) :
    letI : NeZero k := ⟨by omega⟩
    k * (2 ^ (k - 2) - 1) ≤
      ∑ U ∈ (prismGraph k hk).coset ∅, nonemptyComps (prismGraph k hk) U ∧
    (k : ℚ) / 8 - (k : ℚ) * (1 / 2 : ℚ) ^ (k + 1) ≤
      (∑ U ∈ (prismGraph k hk).coset ∅, (nonemptyComps (prismGraph k hk) U : ℚ)) /
        (((prismGraph k hk).coset ∅).card : ℚ) := by
  have : NeZero k := ⟨by omega⟩
  have hnat : k * (2 ^ (k - 2) - 1) ≤
      ∑ U ∈ (prismGraph k hk).coset ∅, nonemptyComps (prismGraph k hk) U := by
    calc k * (2 ^ (k - 2) - 1)
        = ∑ _i : ZMod k, ∑ r ∈ Finset.Icc 2 (k - 1), 2 ^ (k - r - 1) := by
            rw [sum_two_pow_Icc k hk, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      _ = ∑ p ∈ (Finset.univ : Finset (ZMod k)) ×ˢ Finset.Icc 2 (k - 1), 2 ^ (k - p.2 - 1) := by
            rw [Finset.sum_product]
      _ = ∑ p ∈ (Finset.univ : Finset (ZMod k)) ×ˢ Finset.Icc 2 (k - 1),
            (((prismGraph k hk).coset ∅).filter fun U => IsLadderComp k hk U p.1 p.2).card := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hr := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
            exact (prism_ladder_comp_card k hk p.1 hr.1 hr.2).symm
      _ = ∑ U ∈ (prismGraph k hk).coset ∅,
            (((Finset.univ : Finset (ZMod k)) ×ˢ Finset.Icc 2 (k - 1)).filter
              fun p => IsLadderComp k hk U p.1 p.2).card := by
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
      _ ≤ ∑ U ∈ (prismGraph k hk).coset ∅, nonemptyComps (prismGraph k hk) U := by
            refine Finset.sum_le_sum fun U _ => prism_ladder_comps_le_nonemptyComps k hk U
  refine ⟨hnat, ?_⟩
  rw [prism_coset_card k hk]
  have hcast : ((k * (2 ^ (k - 2) - 1) : ℕ) : ℚ) ≤
      ∑ U ∈ (prismGraph k hk).coset ∅, (nonemptyComps (prismGraph k hk) U : ℚ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
  rw [show (((2 ^ (k + 1) : ℕ) : ℚ)) = (2 : ℚ) ^ (k + 1) by push_cast; rfl]
  rw [le_div_iff₀ hpos]
  have hpow : (1 : ℕ) ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  have hcast' : ((k * (2 ^ (k - 2) - 1) : ℕ) : ℚ) = (k : ℚ) * ((2 : ℚ) ^ (k - 2) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hpow_eq : (2 : ℚ) ^ (k + 1) = 8 * (2 : ℚ) ^ (k - 2) := by
    have hk_eq : k + 1 = 3 + (k - 2) := by omega
    rw [hk_eq, pow_add]
    norm_num
  have hEq_lhs : ((k : ℚ) / 8 - (k : ℚ) * (1 / 2 : ℚ) ^ (k + 1)) * (2 : ℚ) ^ (k + 1) =
      (k : ℚ) * ((2 : ℚ) ^ (k - 2) - 1) := by
    rw [sub_mul, mul_assoc, ← mul_pow]
    norm_num
    rw [hpow_eq]
    ring
  rw [hEq_lhs, ← hcast']
  exact hcast

/-- **Proposition 1.4(a) (Exact `11/8` Sharpness on Prisms `C_k □ K_2`, `k ≥ 3`):**
For EVERY completion rule `D : Finset (PrismEdge k) → Finset (PrismEdge k)` making
`W(U) = 1_U + 2 · 1_{D(U)}` a tour of `C_k □ K_2` for every even set `U ∈ J_∅`:
1. The average of `E[W_e]` over the `3k` edges is at least
   `11/12 - 2/(3k) - (1/3) · 2^(-k)`.
2. Relative to the `2/3`-uniform LP point `x = (2/3) · 1_E`, the expected cost ratio is at
   least `11/8 - 1/k - 2^(-(k + 1))` (which approaches `11/8` as `k → ∞`). -/
theorem prism_uniform_tour_sharpness (k : ℕ) (hk : 3 ≤ k)
    (D : Finset (PrismEdge k) → Finset (PrismEdge k))
    (hD : letI : NeZero k := ⟨by omega⟩
      ∀ U ∈ (prismGraph k hk).coset ∅,
        ((prismGraph k hk).toSimpleGraph (U ∪ D U)).Preconnected) :
    letI : NeZero k := ⟨by omega⟩
    let avgLoad : ℚ :=
      (∑ U ∈ (prismGraph k hk).coset ∅, ((U.card + 2 * (D U).card : ℕ) : ℚ)) /
        (((prismGraph k hk).coset ∅).card * (Fintype.card (PrismEdge k) : ℚ))
    (11 / 12 : ℚ) - 2 / (3 * (k : ℚ)) - (1 / 3 : ℚ) * (1 / 2 : ℚ) ^ k ≤ avgLoad ∧
    (11 / 8 : ℚ) - 1 / (k : ℚ) - (1 / 2 : ℚ) ^ (k + 1) ≤ avgLoad / (2 / 3 : ℚ) := by
  have : NeZero k := ⟨by omega⟩
  have hU_sum :
      2 * ∑ U ∈ (prismGraph k hk).coset ∅, U.card =
        (3 * k) * 2 ^ (k + 1) := by
    have h := (prismGraph k hk).two_mul_sum_card_of_even_cover (prism_even_cover k hk) ∅
    rw [prism_card_edges k hk, prism_coset_card k hk] at h
    exact h
  have hiso_sum :
      ∑ U ∈ (prismGraph k hk).coset ∅, (isolatedVerts (prismGraph k hk) U).card =
        (2 * k) * 2 ^ (k - 1) := by
    unfold isolatedVerts
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod k × Fin 2,
        ∑ U ∈ (prismGraph k hk).coset ∅, (if (prismGraph k hk).deg U x = 0 then 1 else 0) =
          2 ^ (k - 1) := by
      intro x
      rw [← Finset.card_filter]
      exact prism_isolated_card k hk x
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, prism_card_verts k hk, smul_eq_mul]
  have hne_sum :
      k * (2 ^ (k - 2) - 1) ≤
        ∑ U ∈ (prismGraph k hk).coset ∅, nonemptyComps (prismGraph k hk) U :=
    (prism_expected_nonempty_comps_ge k hk).1
  have hkappa_sum :
      (2 * k) * 2 ^ (k - 1) + k * (2 ^ (k - 2) - 1) ≤
        ∑ U ∈ (prismGraph k hk).coset ∅, (prismGraph k hk).kappa U := by
    have hdec :
        ∑ U ∈ (prismGraph k hk).coset ∅, (prismGraph k hk).kappa U =
          ∑ U ∈ (prismGraph k hk).coset ∅, (isolatedVerts (prismGraph k hk) U).card +
          ∑ U ∈ (prismGraph k hk).coset ∅, nonemptyComps (prismGraph k hk) U := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun U _ => kappa_eq_isolated_add_nonemptyComps _ U
    rw [hdec, hiso_sum]
    omega
  have hD_sum :
      ∑ U ∈ (prismGraph k hk).coset ∅, (prismGraph k hk).kappa U ≤
        ∑ U ∈ (prismGraph k hk).coset ∅, (D U).card + 2 ^ (k + 1) := by
    have h1 : ∑ U ∈ (prismGraph k hk).coset ∅, (prismGraph k hk).kappa U ≤
        ∑ U ∈ (prismGraph k hk).coset ∅, ((D U).card + 1) := by
      refine Finset.sum_le_sum fun U hU => ?_
      have : Nonempty (ZMod k × Fin 2) := ⟨(0, 0)⟩
      have hkd := kappa_sub_one_le_card_of_connected (prismGraph k hk) U (D U) (hD U hU)
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, prism_coset_card k hk, smul_eq_mul, mul_one] at h1
    exact h1
  -- Rational version
  have hU_q : ∑ U ∈ (prismGraph k hk).coset ∅, (U.card : ℚ) =
      (3 * (k : ℚ)) * (2 : ℚ) ^ k := by
    have hq : (2 : ℚ) * ∑ U ∈ (prismGraph k hk).coset ∅, (U.card : ℚ) =
        (3 * (k : ℚ)) * (2 : ℚ) ^ (k + 1) := by exact_mod_cast hU_sum
    rw [pow_succ] at hq
    linarith
  have hpow1 : (2 : ℚ) ^ (k - 1) = (2 : ℚ) ^ k / 2 := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk1, pow_succ]
    ring
  have hpow2 : (2 : ℚ) ^ (k - 2) = (2 : ℚ) ^ k / 4 := by
    have hk2 : k = (k - 2) + 2 := by omega
    conv_rhs => rw [hk2, pow_add]
    ring
  have hD_q :
      (k : ℚ) * (2 : ℚ) ^ k + (k : ℚ) * ((2 : ℚ) ^ k / 4 - 1) - (2 : ℚ) ^ (k + 1) ≤
        ∑ U ∈ (prismGraph k hk).coset ∅, ((D U).card : ℚ) := by
    have h1 : (((2 * k) * 2 ^ (k - 1) + k * (2 ^ (k - 2) - 1) : ℕ) : ℚ) ≤
        ∑ U ∈ (prismGraph k hk).coset ∅, ((D U).card : ℚ) + (2 : ℚ) ^ (k + 1) := by
      have hcomb := le_trans hkappa_sum hD_sum
      exact_mod_cast hcomb
    have h1le : (1 : ℕ) ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      hpow1, hpow2] at h1
    linarith
  have htot_q :
      (11 / 2 : ℚ) * (k : ℚ) * (2 : ℚ) ^ k - 2 * (k : ℚ) - 2 * (2 : ℚ) ^ (k + 1) ≤
        ∑ U ∈ (prismGraph k hk).coset ∅, ((U.card + 2 * (D U).card : ℕ) : ℚ) := by
    have hsplit : ∑ U ∈ (prismGraph k hk).coset ∅, ((U.card + 2 * (D U).card : ℕ) : ℚ) =
        (∑ U ∈ (prismGraph k hk).coset ∅, (U.card : ℚ)) +
        2 * (∑ U ∈ (prismGraph k hk).coset ∅, ((D U).card : ℚ)) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsplit, hU_q]
    linarith
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  have hden_eq :
      (((prismGraph k hk).coset ∅).card : ℚ) * (Fintype.card (PrismEdge k) : ℚ) =
        (2 : ℚ) ^ (k + 1) * (3 * (k : ℚ)) := by
    rw [prism_coset_card k hk, prism_card_edges k hk]
    push_cast; rfl
  have hden_pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) * (3 * (k : ℚ)) := by positivity
  have havg1 :
      (11 / 12 : ℚ) - 2 / (3 * (k : ℚ)) - (1 / 3 : ℚ) * (1 / 2 : ℚ) ^ k ≤
        (∑ U ∈ (prismGraph k hk).coset ∅, ((U.card + 2 * (D U).card : ℕ) : ℚ)) /
          (((prismGraph k hk).coset ∅).card * (Fintype.card (PrismEdge k) : ℚ)) := by
    rw [hden_eq, le_div_iff₀ hden_pos]
    have hlhs :
        ((11 / 12 : ℚ) - 2 / (3 * (k : ℚ)) - (1 / 3 : ℚ) * (1 / 2 : ℚ) ^ k) *
          ((2 : ℚ) ^ (k + 1) * (3 * (k : ℚ))) =
        (11 / 2 : ℚ) * (k : ℚ) * (2 : ℚ) ^ k - 2 * (k : ℚ) - 2 * (2 : ℚ) ^ (k + 1) := by
      have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkpos
      have hhalf : (1 / 2 : ℚ) ^ k * (2 : ℚ) ^ (k + 1) = 2 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
      have h1 : (11 / 12 : ℚ) * ((2 : ℚ) ^ (k + 1) * (3 * (k : ℚ))) =
          (11 / 2 : ℚ) * (k : ℚ) * (2 : ℚ) ^ k := by
        rw [pow_succ]; ring
      have h2 : (2 / (3 * (k : ℚ))) * ((2 : ℚ) ^ (k + 1) * (3 * (k : ℚ))) =
          2 * (2 : ℚ) ^ (k + 1) := by
        field_simp [hkne]
      have h3 : ((1 / 3 : ℚ) * (1 / 2 : ℚ) ^ k) * ((2 : ℚ) ^ (k + 1) * (3 * (k : ℚ))) =
          2 * (k : ℚ) := by
        calc ((1 / 3 : ℚ) * (1 / 2 : ℚ) ^ k) * ((2 : ℚ) ^ (k + 1) * (3 * (k : ℚ)))
            = ((1 / 2 : ℚ) ^ k * (2 : ℚ) ^ (k + 1)) * (k : ℚ) := by ring
          _ = 2 * (k : ℚ) := by rw [hhalf]
      rw [sub_mul, sub_mul, h1, h2, h3]
      ring
    rw [hlhs]
    exact htot_q
  refine ⟨havg1, ?_⟩
  have hratio :
      ((11 / 12 : ℚ) - 2 / (3 * (k : ℚ)) - (1 / 3 : ℚ) * (1 / 2 : ℚ) ^ k) / (2 / 3 : ℚ) =
        (11 / 8 : ℚ) - 1 / (k : ℚ) - (1 / 2 : ℚ) ^ (k + 1) := by
    rw [pow_succ]
    field_simp [ne_of_gt hkpos]
    ring
  rw [← hratio]
  exact div_le_div_of_nonneg_right havg1 (by norm_num)

end PrismSection

/-! ## Section 3: Squared Cycles `C_n^2` (`n ≥ 5`) — Proposition 1.4(b) & Proposition 6.4 -/

section SquaredCycleSection

/-- Edge labels of the squared cycle `C_n^2`: `n` short edges `{i, i + 1}` and `n` long
edges `{i, i + 2}`. -/
inductive SqEdge (n : ℕ) where
  | short (i : ZMod n)
  | long (i : ZMod n)
  deriving DecidableEq

/-- Equivalence `SqEdge n ≃ ZMod n ⊕ ZMod n` providing `Fintype`. -/
def sqEdgeEquiv (n : ℕ) : SqEdge n ≃ ZMod n ⊕ ZMod n where
  toFun
    | .short i => Sum.inl i
    | .long i => Sum.inr i
  invFun
    | Sum.inl i => .short i
    | Sum.inr i => .long i
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with i | i <;> rfl

instance sqEdgeFintype (n : ℕ) [NeZero n] : Fintype (SqEdge n) :=
  Fintype.ofEquiv _ (sqEdgeEquiv n).symm

/-- The squared cycle `C_n^2` (`n ≥ 5`) on vertex set `ZMod n` with `2n` edges. -/
def squaredCycle (n : ℕ) (hn : 5 ≤ n) : Multigraph (ZMod n) (SqEdge n) where
  u
    | .short i => i
    | .long i => i
  v
    | .short i => i + 1
    | .long i => i + 2
  loopless e := by
    have : NeZero n := ⟨by omega⟩
    have h1 : (1 : ZMod n) ≠ 0 := by
      simpa using zmod_natCast_ne_zero (n := n) (m := 1) (by omega) (by omega)
    have h2 : (2 : ZMod n) ≠ 0 := by
      simpa using zmod_natCast_ne_zero (n := n) (m := 2) (by omega) (by omega)
    cases e with
    | short i => intro h; exact h1 (by linear_combination -h)
    | long i => intro h; exact h2 (by linear_combination -h)

lemma sq_card_verts (n : ℕ) (hn : 5 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    Fintype.card (ZMod n) = n := by
  have : NeZero n := ⟨by omega⟩
  exact ZMod.card n

lemma sq_card_edges (n : ℕ) (hn : 5 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    Fintype.card (SqEdge n) = 2 * n := by
  have : NeZero n := ⟨by omega⟩
  rw [Fintype.card_congr (sqEdgeEquiv n)]
  simp only [Fintype.card_sum, ZMod.card]
  ring

/-- `C_n^2` (`n ≥ 5`) is a simple graph. -/
theorem sq_simple (n : ℕ) (hn : 5 ≤ n) : IsSimple (squaredCycle n hn) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 1) (by omega) (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 3) (by omega) (by omega)
  have h4 : (4 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 4) (by omega) (by omega)
  intro e₁ e₂ h
  cases e₁ with
  | short i =>
    cases e₂ with
    | short j =>
      dsimp [squaredCycle] at h
      rcases h with ⟨h1', _⟩ | ⟨h1', h2'⟩
      · exact congrArg SqEdge.short h1'
      · exact absurd (by linear_combination -h1' + h2') h2
    | long j =>
      dsimp [squaredCycle] at h
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact absurd (by linear_combination h1' - h2') h1
      · exact absurd (by linear_combination -h1' + h2') h3
  | long i =>
    cases e₂ with
    | short j =>
      dsimp [squaredCycle] at h
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact absurd (by linear_combination -h1' + h2') h1
      · exact absurd (by linear_combination -h1' + h2') h3
    | long j =>
      dsimp [squaredCycle] at h
      rcases h with ⟨h1', _⟩ | ⟨h1', h2'⟩
      · exact congrArg SqEdge.long h1'
      · exact absurd (by linear_combination -h1' + h2') h4

/-- Incident edges at vertex `i` in `C_n^2`: `{short (i - 1), short i, long (i - 2), long i}`. -/
lemma sq_incident_eq (n : ℕ) (hn : 5 ≤ n) (i : ZMod n) :
    letI : NeZero n := ⟨by omega⟩
    (Finset.univ.filter fun e : SqEdge n =>
      (squaredCycle n hn).u e = i ∨ (squaredCycle n hn).v e = i) =
      {SqEdge.short (i - 1), SqEdge.short i, SqEdge.long (i - 2), SqEdge.long i} := by
  have : NeZero n := ⟨by omega⟩
  ext e
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  cases e with
  | short j =>
    simp only [squaredCycle, SqEdge.short.injEq, reduceCtorEq, or_false]
    constructor
    · rintro (rfl | h)
      · exact Or.inr rfl
      · exact Or.inl (by linear_combination h)
    · rintro (rfl | rfl)
      · exact Or.inr (by ring)
      · exact Or.inl rfl
  | long j =>
    simp only [squaredCycle, SqEdge.long.injEq, reduceCtorEq, false_or]
    constructor
    · rintro (rfl | h)
      · exact Or.inr rfl
      · exact Or.inl (by linear_combination h)
    · rintro (rfl | rfl)
      · exact Or.inr (by ring)
      · exact Or.inl rfl

/-- `C_n^2` (`n ≥ 5`) is 4-regular. -/
theorem sq_four_regular (n : ℕ) (hn : 5 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    IsRegular (squaredCycle n hn) 4 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 1) (by omega) (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 2) (by omega) (by omega)
  intro i
  unfold Multigraph.deg
  rw [sq_incident_eq n hn i]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [mem_singleton, SqEdge.long.injEq]
    intro h; exact h2 (by linear_combination -h)
  · simp
  · simp only [mem_insert, mem_singleton, SqEdge.short.injEq, reduceCtorEq, or_false]
    intro h; exact h1 (by linear_combination -h)

/-- `C_n^2` (`n ≥ 5`) is connected. -/
theorem sq_connected (n : ℕ) (hn : 5 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    (squaredCycle n hn).Connected := by
  have : NeZero n := ⟨by omega⟩
  have hwalk : ∀ m : ℕ, ((squaredCycle n hn).toSimpleGraph Finset.univ).Reachable 0 (m : ZMod n) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hadj : ((squaredCycle n hn).toSimpleGraph Finset.univ).Adj
          (m : ZMod n) ((m + 1 : ℕ) : ZMod n) := by
        refine ⟨SqEdge.short (m : ZMod n), Finset.mem_univ _, Or.inl ⟨rfl, ?_⟩⟩
        simp [squaredCycle]
      exact ih.trans hadj.reachable
  intro x y
  have hx : ((squaredCycle n hn).toSimpleGraph Finset.univ).Reachable 0 x := by
    simpa [ZMod.natCast_zmod_val] using hwalk x.val
  have hy : ((squaredCycle n hn).toSimpleGraph Finset.univ).Reachable 0 y := by
    simpa [ZMod.natCast_zmod_val] using hwalk y.val
  exact hx.symm.trans hy

/-- Every edge of `C_n^2` belongs to a triangle `{short i, short (i + 1), long i} ∈ J_∅`. -/
lemma sq_even_cover (n : ℕ) (hn : 5 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    ∀ e : SqEdge n, ∃ C ∈ (squaredCycle n hn).coset ∅, e ∈ C := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 1) (by omega) (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 2) (by omega) (by omega)
  have htri : ∀ i : ZMod n,
      ({SqEdge.short i, SqEdge.short (i + 1), SqEdge.long i} : Finset (SqEdge n)) ∈
        (squaredCycle n hn).coset ∅ := by
    intro i
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Multigraph.boundary, Finset.filter_eq_empty_iff]
    intro j _
    rw [Nat.not_odd_iff_even]
    let Q : Finset (SqEdge n) := {SqEdge.short i, SqEdge.short (i + 1), SqEdge.long i}
    change Even (Q.filter fun e => (squaredCycle n hn).u e = j ∨ (squaredCycle n hn).v e = j).card
    by_cases hj0 : j = i
    · subst hj0
      have hfilt : Q.filter (fun e => (squaredCycle n hn).u e = j ∨ (squaredCycle n hn).v e = j) =
          {SqEdge.short j, SqEdge.long j} := by
        ext e; simp only [Q, mem_filter, mem_insert, mem_singleton]; constructor
        · rintro ⟨(rfl | rfl | rfl), hinc⟩
          · exact Or.inl rfl
          · simp only [squaredCycle] at hinc
            rcases hinc with h | h
            · exact absurd (by linear_combination h) h1
            · exact absurd (by linear_combination h) h2
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
      rw [hfilt, Finset.card_pair (by simp)]; exact ⟨1, rfl⟩
    · by_cases hj1 : j = i + 1
      · subst hj1
        have hfilt : Q.filter (fun e => (squaredCycle n hn).u e = i + 1 ∨
            (squaredCycle n hn).v e = i + 1) = {SqEdge.short i, SqEdge.short (i + 1)} := by
          ext e; simp only [Q, mem_filter, mem_insert, mem_singleton]; constructor
          · rintro ⟨(rfl | rfl | rfl), hinc⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · simp only [squaredCycle] at hinc
              rcases hinc with h | h
              · exact absurd (by linear_combination -h) h1
              · exact absurd (by linear_combination h) h1
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Or.inr rfl⟩
            · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        have hne : SqEdge.short i ≠ SqEdge.short (i + 1) := by
          intro h; exact h1 (by linear_combination -(SqEdge.short.inj h))
        rw [hfilt, Finset.card_pair hne]; exact ⟨1, rfl⟩
      · by_cases hj2 : j = i + 2
        · subst hj2
          have hfilt : Q.filter (fun e => (squaredCycle n hn).u e = i + 2 ∨
              (squaredCycle n hn).v e = i + 2) = {SqEdge.short (i + 1), SqEdge.long i} := by
            ext e; simp only [Q, mem_filter, mem_insert, mem_singleton]; constructor
            · rintro ⟨(rfl | rfl | rfl), hinc⟩
              · simp only [squaredCycle] at hinc
                rcases hinc with h | h
                · exact absurd (by linear_combination -h) h2
                · exact absurd (by linear_combination -h) h1
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), Or.inr (by simp [squaredCycle]; ring)⟩
              · exact ⟨Or.inr (Or.inr rfl), Or.inr rfl⟩
          rw [hfilt, Finset.card_pair (by simp)]; exact ⟨1, rfl⟩
        · have hfilt : Q.filter (fun e => (squaredCycle n hn).u e = j ∨
              (squaredCycle n hn).v e = j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro e he hinc
            simp only [Q, mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · simp only [squaredCycle] at hinc
              rcases hinc with h | h
              · exact hj0 h.symm
              · exact hj1 h.symm
            · simp only [squaredCycle] at hinc
              rcases hinc with h | h
              · exact hj1 h.symm
              · exact hj2 (by linear_combination -h)
            · simp only [squaredCycle] at hinc
              rcases hinc with h | h
              · exact hj0 h.symm
              · exact hj2 h.symm
          rw [hfilt, Finset.card_empty]; exact ⟨0, rfl⟩
  intro e
  cases e with
  | short i => exact ⟨_, htri i, by simp⟩
  | long i => exact ⟨_, htri i, by simp⟩

/-- Exact cardinality of the cycle space of `C_n^2`: `|J_∅(C_n^2)| = 2^(n + 1)`. -/
theorem sq_coset_card (n : ℕ) (hn : 5 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    ((squaredCycle n hn).coset ∅).card = 2 ^ (n + 1) := by
  have : NeZero n := ⟨by omega⟩
  rw [Multigraph.coset_eq_cosetIn_univ, Multigraph.cosetIn_empty_card_eq_two_pow_nullity]
  congr 1
  unfold Multigraph.nullity
  have hk1 : (squaredCycle n hn).kappa Finset.univ = 1 := by
    unfold Multigraph.kappa
    have hconn := sq_connected n hn
    exact Fintype.card_eq_one_iff.mpr
      ⟨((squaredCycle n hn).toSimpleGraph Finset.univ).connectedComponentMk 0, fun c => by
        obtain ⟨v, rfl⟩ := c.exists_rep
        exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v 0)⟩
  rw [Finset.card_univ, sq_card_edges n hn, sq_card_verts n hn, hk1]
  omega

/-- Each vertex of `C_n^2` (`n ≥ 5`) is isolated in exactly `2^(n - 2)` even sets
(probability `1/8`). -/
theorem sq_isolated_card (n : ℕ) (hn : 5 ≤ n) (x : ZMod n) :
    letI : NeZero n := ⟨by omega⟩
    (((squaredCycle n hn).coset ∅).filter fun U => (squaredCycle n hn).deg U x = 0).card =
      2 ^ (n - 2) := by
  have : NeZero n := ⟨by omega⟩
  have hEq :
      (((squaredCycle n hn).coset ∅).filter fun U => (squaredCycle n hn).deg U x = 0) =
        (squaredCycle n hn).cosetIn ((squaredCycle n hn).edgesOut {x}) ∅ := by
    ext U
    simp only [Multigraph.cosetIn, Multigraph.coset, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hbd, hdeg⟩
      refine ⟨hbd, fun e heU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [Finset.mem_singleton]
      constructor
      · intro hu
        have hpos : 0 < (squaredCycle n hn).deg U x :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heU, Or.inl hu⟩⟩
        omega
      · intro hv
        have hpos : 0 < (squaredCycle n hn).deg U x :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heU, Or.inr hv⟩⟩
        omega
    · rintro ⟨hbd, hsub⟩
      refine ⟨hbd, ?_⟩
      rw [Multigraph.deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e heU hinc
      have hout := (Finset.mem_filter.mp (hsub heU)).2
      simp only [Finset.mem_singleton] at hout
      rcases hinc with hu | hv
      · exact hout.1 hu
      · exact hout.2 hv
  rw [hEq, Multigraph.cosetIn_empty_card_eq_two_pow_nullity]
  congr 1
  unfold Multigraph.nullity
  have hedges : ((squaredCycle n hn).edgesOut {x}).card = 2 * n - 4 := by
    have hcomp : ((squaredCycle n hn).edgesOut {x}).card +
        (squaredCycle n hn).deg Finset.univ x = Fintype.card (SqEdge n) := by
      unfold Multigraph.edgesOut Multigraph.deg
      rw [← Finset.card_union_of_disjoint]
      · convert Finset.card_univ
        ext e; simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        simp only [Finset.mem_singleton] at h1'
        rcases h2' with hu | hv
        · exact h1'.1 hu
        · exact h1'.2 hv
    have hdeg4 := sq_four_regular n hn x
    have hm := sq_card_edges n hn
    omega
  have hkappa : (squaredCycle n hn).kappa ((squaredCycle n hn).edgesOut {x}) = 2 := by
    have h1 : (1 : ZMod n) ≠ 0 := by
      simpa using zmod_natCast_ne_zero (n := n) (m := 1) (by omega) (by omega)
    have hv₀ : x + 1 ∉ ({x} : Finset (ZMod n)) := by
      simp only [Finset.mem_singleton]
      intro h; exact h1 (by linear_combination h)
    have hwalk : ∀ m : ℕ, m < n - 1 →
        ((squaredCycle n hn).toSimpleGraph ((squaredCycle n hn).edgesOut {x})).Reachable
          (x + 1) (x + ((m + 1 : ℕ) : ZMod n)) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hadj : ((squaredCycle n hn).toSimpleGraph ((squaredCycle n hn).edgesOut {x})).Adj
            (x + ((m + 1 : ℕ) : ZMod n)) (x + ((m + 2 : ℕ) : ZMod n)) := by
          refine ⟨SqEdge.short (x + ((m + 1 : ℕ) : ZMod n)), ?_, Or.inl ⟨rfl, ?_⟩⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [squaredCycle, Finset.mem_singleton]
            constructor
            · intro h
              exact zmod_natCast_ne_zero (n := n) (m := m + 1) (by omega) (by omega)
                (by linear_combination h)
            · intro h
              have h' : ((m + 2 : ℕ) : ZMod n) = 0 := by push_cast at h ⊢; linear_combination h
              exact zmod_natCast_ne_zero (n := n) (m := m + 2) (by omega) (by omega) h'
          · simp only [squaredCycle]; push_cast; ring
        exact (ih (by omega)).trans hadj.reachable
    have hconn : ∀ y : ZMod n, y ∉ ({x} : Finset (ZMod n)) →
        ((squaredCycle n hn).toSimpleGraph ((squaredCycle n hn).edgesOut {x})).Reachable
          y (x + 1) := by
      intro y hy
      simp only [Finset.mem_singleton] at hy
      have hpos : 0 < (y - x).val := by
        by_contra h0
        have hv0 : (y - x).val = 0 := by omega
        have hsub0 : y - x = 0 := by rw [← ZMod.natCast_zmod_val (y - x), hv0]; simp
        exact hy (by linear_combination hsub0)
      have hlt : (y - x).val < n := ZMod.val_lt _
      have hy_eq : x + ((((y - x).val - 1) + 1 : ℕ) : ZMod n) = y := by
        rw [show (y - x).val - 1 + 1 = (y - x).val by omega, ZMod.natCast_zmod_val]; ring
      rw [← hy_eq]
      exact (hwalk ((y - x).val - 1) (by omega)).symm
    have hk := kappa_eq_card_add_one_of_isolated_and_connected (squaredCycle n hn)
      ((squaredCycle n hn).edgesOut {x}) {x} (Subset.refl _) (x + 1) hv₀ hconn
    simpa using hk
  rw [hedges, hkappa, sq_card_verts n hn]
  omega

/-- The 3 edges of `C_n^2` crossing the gap between vertex `g` and vertex `g + 1`:
`{short g, long (g - 1), long g}`. -/
def gapEdges {n : ℕ} (g : ZMod n) : Finset (SqEdge n) :=
  {SqEdge.short g, SqEdge.long (g - 1), SqEdge.long g}

/-- **Unified Gap-Cut Lemma for `C_n^2` (`n ≥ 5`):**
For any cyclic interval `X = cycInterval (g₁ + 1) d` with `2 ≤ d` and `d + 2 ≤ n`,
letting `g₂ = g₁ + d`, every edge of `C_n^2` crossing `X` belongs to
`gapEdges g₁ ∪ gapEdges g₂`. -/
lemma sq_edgesCut_cycInterval_subset (n : ℕ) (hn : 5 ≤ n) (g₁ : ZMod n) {d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    (squaredCycle n hn).edgesCut (cycInterval (g₁ + 1) d) ⊆
      gapEdges g₁ ∪ gapEdges (g₁ + (d : ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  have hmem_X : ∀ t : ZMod n, t ∈ cycInterval (g₁ + 1) d ↔ (t - (g₁ + 1)).val < d := by
    intro t
    rw [mem_cycInterval_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hsub : g₁ + 1 + (j : ZMod n) - (g₁ + 1) = (j : ZMod n) := by ring
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]; exact hj
    · intro hlt
      refine ⟨(t - (g₁ + 1)).val, hlt, ?_⟩
      rw [ZMod.natCast_zmod_val]; ring
  intro e he
  have hcut := (Finset.mem_filter.mp he).2
  cases e with
  | short t =>
    simp only [squaredCycle, hmem_X] at hcut
    let a := (t - (g₁ + 1)).val
    have ha_lt : a < n := ZMod.val_lt _
    have ht_eq : t = g₁ + 1 + (a : ZMod n) := by
      dsimp [a]; rw [ZMod.natCast_zmod_val]; ring
    have hstep : t + 1 - (g₁ + 1) = ((a + 1 : ℕ) : ZMod n) := by
      rw [ht_eq]; push_cast; ring
    rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha1_lt : a + 1 < n := by omega
      rw [hstep, ZMod.val_natCast_of_lt ha1_lt] at h2
      have ha_eq : a = d - 1 := by omega
      have ht_g2 : t = g₁ + (d : ZMod n) := by
        rw [ht_eq, ha_eq]
        calc g₁ + 1 + ((d - 1 : ℕ) : ZMod n) = g₁ + (((d - 1) + 1 : ℕ) : ZMod n) := by
              push_cast; ring
          _ = g₁ + (d : ZMod n) := by rw [show d - 1 + 1 = d by omega]
      rw [ht_g2]
      exact Finset.mem_union_right _ (by simp [gapEdges])
    · by_cases ha1 : a + 1 < n
      · rw [hstep, ZMod.val_natCast_of_lt ha1] at h2; omega
      · have ha_eq : a = n - 1 := by omega
        have ht_g1 : t = g₁ := by
          rw [ht_eq, ha_eq]
          have hsum : (1 : ZMod n) + ((n - 1 : ℕ) : ZMod n) = (n : ZMod n) := by
            calc (1 : ZMod n) + ((n - 1 : ℕ) : ZMod n) = (((n - 1) + 1 : ℕ) : ZMod n) := by
                  push_cast; ring
              _ = (n : ZMod n) := by rw [show n - 1 + 1 = n by omega]
          have hn0 : (n : ZMod n) = 0 := ZMod.natCast_self n
          linear_combination hsum + hn0
        rw [ht_g1]
        exact Finset.mem_union_left _ (by simp [gapEdges])
  | long t =>
    simp only [squaredCycle, hmem_X] at hcut
    let a := (t - (g₁ + 1)).val
    have ha_lt : a < n := ZMod.val_lt _
    have ht_eq : t = g₁ + 1 + (a : ZMod n) := by
      dsimp [a]; rw [ZMod.natCast_zmod_val]; ring
    have hstep : t + 2 - (g₁ + 1) = ((a + 2 : ℕ) : ZMod n) := by
      rw [ht_eq]; push_cast; ring
    rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha2_lt : a + 2 < n := by omega
      rw [hstep, ZMod.val_natCast_of_lt ha2_lt] at h2
      have hcases : a = d - 2 ∨ a = d - 1 := by omega
      rcases hcases with ha_eq | ha_eq
      · have ht_g2m1 : t = g₁ + (d : ZMod n) - 1 := by
          rw [ht_eq, ha_eq]
          have hnat : ((d - 2 : ℕ) : ZMod n) + 2 = (d : ZMod n) := by
            calc ((d - 2 : ℕ) : ZMod n) + 2 = (((d - 2) + 2 : ℕ) : ZMod n) := by push_cast; rfl
              _ = (d : ZMod n) := by rw [show d - 2 + 2 = d by omega]
          linear_combination hnat
        rw [ht_g2m1]
        exact Finset.mem_union_right _ (by simp [gapEdges])
      · have ht_g2 : t = g₁ + (d : ZMod n) := by
          rw [ht_eq, ha_eq]
          have hnat : ((d - 1 : ℕ) : ZMod n) + 1 = (d : ZMod n) := by
            calc ((d - 1 : ℕ) : ZMod n) + 1 = (((d - 1) + 1 : ℕ) : ZMod n) := by push_cast; rfl
              _ = (d : ZMod n) := by rw [show d - 1 + 1 = d by omega]
          linear_combination hnat
        rw [ht_g2]
        exact Finset.mem_union_right _ (by simp [gapEdges])
    · by_cases ha2 : a + 2 < n
      · rw [hstep, ZMod.val_natCast_of_lt ha2] at h2; omega
      · have hcases : a = n - 2 ∨ a = n - 1 := by omega
        rcases hcases with ha_eq | ha_eq
        · have ht_g1m1 : t = g₁ - 1 := by
            rw [ht_eq, ha_eq]
            have hsum : ((n - 2 : ℕ) : ZMod n) + 2 = (n : ZMod n) := by
              calc ((n - 2 : ℕ) : ZMod n) + 2 = (((n - 2) + 2 : ℕ) : ZMod n) := by push_cast; rfl
                _ = (n : ZMod n) := by rw [show n - 2 + 2 = n by omega]
            have hn0 : (n : ZMod n) = 0 := ZMod.natCast_self n
            linear_combination hsum + hn0
          rw [ht_g1m1]
          exact Finset.mem_union_left _ (by simp [gapEdges])
        · have ht_g1 : t = g₁ := by
            rw [ht_eq, ha_eq]
            have hsum : ((n - 1 : ℕ) : ZMod n) + 1 = (n : ZMod n) := by
              calc ((n - 1 : ℕ) : ZMod n) + 1 = (((n - 1) + 1 : ℕ) : ZMod n) := by push_cast; rfl
                _ = (n : ZMod n) := by rw [show n - 1 + 1 = n by omega]
            have hn0 : (n : ZMod n) = 0 := ZMod.natCast_self n
            linear_combination hsum + hn0
          rw [ht_g1]
          exact Finset.mem_union_left _ (by simp [gapEdges])

/-! ### Part A: Exact Sharpness of `11/8` on `C_n^2` (`n ≥ 7`) — Proposition 1.4(b) -/

/-- Parameterization of even sets of `C_n^2` by long-edge indicators `x : ZMod n → Bool`
and common gap parity `z : Bool`, via `y_i = z ⊕ x_{i-1} ⊕ x_i`. -/
noncomputable def sqEvenSet {n : ℕ} [NeZero n] (x : ZMod n → Bool) (z : Bool) : Finset (SqEdge n) :=
  Finset.univ.filter fun e =>
    match e with
    | .long i => x i = true
    | .short i => (xor z (xor (x (i - 1)) (x i))) = true

lemma sqEvenSet_mem_coset (n : ℕ) (hn : 5 ≤ n) (x : ZMod n → Bool) (z : Bool) :
    letI : NeZero n := ⟨by omega⟩
    sqEvenSet x z ∈ (squaredCycle n hn).coset ∅ := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 1) (by omega) (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 2) (by omega) (by omega)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [Multigraph.boundary, Finset.filter_eq_empty_iff]
  intro i _
  rw [Nat.not_odd_iff_even]
  have hsub_inc : (sqEvenSet x z).filter
      (fun e => (squaredCycle n hn).u e = i ∨ (squaredCycle n hn).v e = i) =
      (Finset.univ.filter fun e => (squaredCycle n hn).u e = i ∨
        (squaredCycle n hn).v e = i).filter (fun e => e ∈ sqEvenSet x z) := by
    ext e; simp [and_comm]
  unfold Multigraph.deg
  rw [hsub_inc, sq_incident_eq n hn i]
  have hcard_4 : ∀ (p : SqEdge n → Prop) [DecidablePred p],
      (({SqEdge.short (i - 1), SqEdge.short i, SqEdge.long (i - 2), SqEdge.long i} :
        Finset (SqEdge n)).filter p).card =
        (if p (SqEdge.short (i - 1)) then 1 else 0) +
        (if p (SqEdge.short i) then 1 else 0) +
        (if p (SqEdge.long (i - 2)) then 1 else 0) +
        (if p (SqEdge.long i) then 1 else 0) := by
    intro p _
    rw [Finset.card_filter]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp only [mem_singleton, SqEdge.long.injEq]
      intro h; exact h2 (by linear_combination -h)
    · simp
    · simp only [mem_insert, mem_singleton, SqEdge.short.injEq, reduceCtorEq, or_false]
      intro h; exact h1 (by linear_combination -h)
  rw [hcard_4]
  have hmem_s1 : SqEdge.short (i - 1) ∈ sqEvenSet x z ↔
      xor z (xor (x (i - 2)) (x (i - 1))) = true := by
    simp [sqEvenSet, show i - 1 - 1 = i - 2 by ring]
  have hmem_s2 : SqEdge.short i ∈ sqEvenSet x z ↔
      xor z (xor (x (i - 1)) (x i)) = true := by
    simp [sqEvenSet]
  have hmem_l1 : SqEdge.long (i - 2) ∈ sqEvenSet x z ↔ x (i - 2) = true := by
    simp [sqEvenSet]
  have hmem_l2 : SqEdge.long i ∈ sqEvenSet x z ↔ x i = true := by
    simp [sqEvenSet]
  simp only [hmem_s1, hmem_s2, hmem_l1, hmem_l2]
  cases z <;> cases x (i - 2) <;> cases x (i - 1) <;> cases x i <;> decide

lemma sqEvenSet_inj (n : ℕ) [NeZero n] :
    Function.Injective (fun p : (ZMod n → Bool) × Bool => sqEvenSet p.1 p.2) := by
  rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ heq
  have hx : x₁ = x₂ := by
    funext i
    have h := Finset.ext_iff.mp heq (SqEdge.long i)
    simp only [sqEvenSet, mem_filter, mem_univ, true_and] at h
    cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
  subst hx
  have hz : z₁ = z₂ := by
    have h := Finset.ext_iff.mp heq (SqEdge.short 0)
    simp only [sqEvenSet, mem_filter, mem_univ, true_and] at h
    cases z₁ <;> cases z₂ <;> cases x₁ (0 - 1) <;> cases x₁ 0 <;> simp_all
  exact Prod.ext rfl hz

/-- A vertex `i : ZMod n` is a *start* of `x` if `x_{i-2} = x_{i-1} = false` and `x_i = true`. -/
def isStart {n : ℕ} (x : ZMod n → Bool) (i : ZMod n) : Prop :=
  x (i - 2) = false ∧ x (i - 1) = false ∧ x i = true

/-- For `n ≥ 7`, every start `i` of `x` gives a distinct nonempty component of `sqEvenSet x false`. -/
lemma sq_starts_le_nonemptyComps (n : ℕ) (hn : 7 ≤ n) (x : ZMod n → Bool) :
    letI : NeZero n := ⟨by omega⟩
    (Finset.univ.filter fun i : ZMod n => isStart x i).card ≤
      nonemptyComps (squaredCycle n (by omega)) (sqEvenSet x false) := by
  have : NeZero n := ⟨by omega⟩
  refine card_le_nonemptyComps_of_not_reachable (squaredCycle n (by omega)) (sqEvenSet x false)
    (Finset.univ.filter fun i : ZMod n => isStart x i) id ?_ ?_
  · intro i hi
    have hst : isStart x i := (Finset.mem_filter.mp hi).2
    have hlong : SqEdge.long i ∈ sqEvenSet x false := by
      simp [sqEvenSet, hst.2.2]
    exact Finset.card_pos.mpr ⟨SqEdge.long i, Finset.mem_filter.mpr ⟨hlong, Or.inl rfl⟩⟩
  · intro i hi j hj hij hr
    have hsi : isStart x i := (Finset.mem_filter.mp hi).2
    have hsj : isStart x j := (Finset.mem_filter.mp hj).2
    dsimp [isStart] at hsi hsj
    let d := (j - i).val
    have hd_lt : d < n := ZMod.val_lt _
    have hd_pos : 0 < d := by
      by_contra h0
      have hv0 : (j - i).val = 0 := by omega
      have hsub0 : j - i = 0 := by rw [← ZMod.natCast_zmod_val (j - i), hv0]; simp
      exact hij (by linear_combination -hsub0)
    have hj_eq : j = i + (d : ZMod n) := by
      dsimp [d]; rw [ZMod.natCast_zmod_val]; ring
    have hd_ne1 : d ≠ 1 := by
      intro h1; have : j - 1 = i := by rw [hj_eq, h1]; simp
      rw [this] at hsj; rw [hsi.2.2] at hsj; exact absurd hsj.2.1 (by decide)
    have hd_ne2 : d ≠ 2 := by
      intro h2; have : j - 2 = i := by rw [hj_eq, h2]; simp
      rw [this] at hsj; rw [hsi.2.2] at hsj; exact absurd hsj.1 (by decide)
    have hd_nen1 : d ≠ n - 1 := by
      intro hn1
      have : i - 1 = j := by
        rw [hj_eq, hn1]
        have hsum : ((n - 1 : ℕ) : ZMod n) + 1 = (n : ZMod n) := by
          calc ((n - 1 : ℕ) : ZMod n) + 1 = (((n - 1) + 1 : ℕ) : ZMod n) := by push_cast; rfl
            _ = (n : ZMod n) := by rw [show n - 1 + 1 = n by omega]
        have hn0 : (n : ZMod n) = 0 := ZMod.natCast_self n
        linear_combination -(hsum + hn0)
      rw [this] at hsi; rw [hsj.2.2] at hsi; exact absurd hsi.2.1 (by decide)
    have hd_nen2 : d ≠ n - 2 := by
      intro hn2
      have : i - 2 = j := by
        rw [hj_eq, hn2]
        have hsum : ((n - 2 : ℕ) : ZMod n) + 2 = (n : ZMod n) := by
          calc ((n - 2 : ℕ) : ZMod n) + 2 = (((n - 2) + 2 : ℕ) : ZMod n) := by push_cast; rfl
            _ = (n : ZMod n) := by rw [show n - 2 + 2 = n by omega]
        have hn0 : (n : ZMod n) = 0 := ZMod.natCast_self n
        linear_combination -(hsum + hn0)
      rw [this] at hsi; rw [hsj.2.2] at hsi; exact absurd hsi.1 (by decide)
    have hd2 : 2 ≤ d := by omega
    have hdn : d + 2 ≤ n := by omega
    -- Gap disjointness at `i - 1` and `j - 1`
    have hgap_disj : ∀ t : ZMod n, isStart x t →
        Disjoint (sqEvenSet x false) (gapEdges (t - 1)) := by
      intro t hst
      rw [Finset.disjoint_left]
      intro e heU heG
      simp only [gapEdges, mem_insert, mem_singleton] at heG
      simp only [sqEvenSet, mem_filter, mem_univ, true_and] at heU
      rcases heG with rfl | rfl | rfl
      · dsimp at heU
        have hsub : t - 1 - 1 = t - 2 := by ring
        rw [hsub, hst.1, hst.2.1] at heU; exact absurd heU (by decide)
      · dsimp at heU
        have hsub : t - 1 - 1 = t - 2 := by ring
        rw [hsub, hst.1] at heU; exact absurd heU (by decide)
      · dsimp at heU
        rw [hst.2.1] at heU; exact absurd heU (by decide)
    have hcut_sub := sq_edgesCut_cycInterval_subset n (by omega) (i - 1) hd2 hdn
    have hX_eq : cycInterval ((i - 1) + 1) d = cycInterval i d := by congr 1; ring
    have hg2_eq : (i - 1) + (d : ZMod n) = j - 1 := by rw [hj_eq]; ring
    rw [hX_eq, hg2_eq] at hcut_sub
    have hdisj_cut : Disjoint (sqEvenSet x false)
        ((squaredCycle n (by omega)).edgesCut (cycInterval i d)) :=
      Finset.disjoint_of_subset_right hcut_sub
        (Finset.disjoint_union_right.mpr ⟨hgap_disj i hsi, hgap_disj j hsj⟩)
    have hi_in : i ∈ cycInterval i d :=
      (mem_cycInterval_iff i i d).mpr ⟨0, by omega, by simp⟩
    have hj_in : j ∈ cycInterval i d :=
      mem_of_reachable_of_disjoint_cut (squaredCycle n (by omega)) hdisj_cut hi_in hr
    obtain ⟨m, hm, hmeq⟩ := (mem_cycInterval_iff i j d).mp hj_in
    rw [hj_eq] at hmeq
    have hmd := natCast_inj_on_lt (n := n) (by omega) hd_lt (add_left_cancel hmeq)
    omega

/-- Counting bit-vectors `x : ZMod n → Bool` with `isStart x i`: exactly `2^(n - 3)`. -/
lemma card_start_vectors (n : ℕ) (hn : 5 ≤ n) (i : ZMod n) :
    letI : NeZero n := ⟨by omega⟩
    (Finset.univ.filter fun x : ZMod n → Bool => isStart x i).card = 2 ^ (n - 3) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 1) (by omega) (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 2) (by omega) (by omega)
  let S : Finset (ZMod n) := {i - 2, i - 1, i}
  have hScard : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [mem_singleton]; intro h; exact h1 (by linear_combination -h)
    · simp only [mem_insert, mem_singleton]; rintro (h | h)
      · exact h1 (by linear_combination -h)
      · exact h2 (by linear_combination -h)
  have hcompl_card : Fintype.card {t : ZMod n // t ∉ S} = n - 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, ZMod.card, hScard]
  have hbij :
      (Finset.univ.filter fun x : ZMod n → Bool => isStart x i).card =
        Fintype.card ({t : ZMod n // t ∉ S} → Bool) := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun (f : {t : ZMod n // t ∉ S} → Bool) _ =>
        fun t : ZMod n =>
          if h : t ∉ S then f ⟨t, h⟩
          else if t = i then true else false) ?_ ?_ ?_
    · intro f _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hm2 : i - 2 ∈ S := by simp [S]
      have hm1 : i - 1 ∈ S := by simp [S]
      have hm0 : i ∈ S := by simp [S]
      have hne2 : i - 2 ≠ i := fun h => h2 (by linear_combination -h)
      have hne1 : i - 1 ≠ i := fun h => h1 (by linear_combination -h)
      refine ⟨?_, ?_, ?_⟩
      · simp [hm2, hne2]
      · simp [hm1, hne1]
      · simp [hm0]
    · intro f₁ _ f₂ _ heq
      funext ⟨t, ht⟩
      have h := congrFun heq t
      simp [ht] at h
      exact h
    · intro x hx
      have hst : isStart x i := (Finset.mem_filter.mp hx).2
      refine ⟨fun t => x t.1, Finset.mem_univ _, ?_⟩
      funext t
      by_cases ht : t ∉ S
      · simp [ht]
      · simp only [not_not, S, mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · have hne2 : i - 2 ≠ i := fun h => h2 (by linear_combination -h)
          simp [S, hne2, hst.1]
        · have hne1 : i - 1 ≠ i := fun h => h1 (by linear_combination -h)
          simp [S, hne1, hst.2.1]
        · simp [S, hst.2.2]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, hcompl_card]

/-- **Section 4.4 Lower Bound on Nonempty Components of `C_n^2` (`n ≥ 7`):**
`n * 2^(n - 3) ≤ ∑ U ∈ J_∅(C_n^2), nonemptyComps(U)` and hence `C(C_n^2) ≥ n / 16`. -/
theorem sq_expected_nonempty_comps_ge (n : ℕ) (hn : 7 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    n * 2 ^ (n - 3) ≤
      ∑ U ∈ (squaredCycle n (by omega)).coset ∅, nonemptyComps (squaredCycle n (by omega)) U ∧
    (n : ℚ) / 16 ≤
      (∑ U ∈ (squaredCycle n (by omega)).coset ∅,
          (nonemptyComps (squaredCycle n (by omega)) U : ℚ)) /
        (((squaredCycle n (by omega)).coset ∅).card : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  have hsub :
      (Finset.univ.image fun x : ZMod n → Bool => sqEvenSet x false) ⊆
        (squaredCycle n (by omega)).coset ∅ := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨x, _, rfl⟩
    exact sqEvenSet_mem_coset n (by omega) x false
  have hinj : Set.InjOn (fun x : ZMod n → Bool => sqEvenSet x false)
      (↑(Finset.univ : Finset (ZMod n → Bool))) := by
    intro x₁ _ x₂ _ heq
    exact congrArg Prod.fst (@sqEvenSet_inj n _ (x₁, false) (x₂, false) heq)
  have hnat : n * 2 ^ (n - 3) ≤
      ∑ U ∈ (squaredCycle n (by omega)).coset ∅, nonemptyComps (squaredCycle n (by omega)) U := by
    calc n * 2 ^ (n - 3)
        = ∑ i : ZMod n, 2 ^ (n - 3) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      _ = ∑ i : ZMod n, (Finset.univ.filter fun x : ZMod n → Bool => isStart x i).card := by
            refine Finset.sum_congr rfl fun i _ => (card_start_vectors n (by omega) i).symm
      _ = ∑ x : ZMod n → Bool, (Finset.univ.filter fun i : ZMod n => isStart x i).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ ≤ ∑ x : ZMod n → Bool, nonemptyComps (squaredCycle n (by omega)) (sqEvenSet x false) := by
            refine Finset.sum_le_sum fun x _ => sq_starts_le_nonemptyComps n hn x
      _ = ∑ U ∈ Finset.univ.image (fun x : ZMod n → Bool => sqEvenSet x false),
            nonemptyComps (squaredCycle n (by omega)) U := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ U ∈ (squaredCycle n (by omega)).coset ∅,
            nonemptyComps (squaredCycle n (by omega)) U :=
            Finset.sum_le_sum_of_subset hsub
  refine ⟨hnat, ?_⟩
  rw [sq_coset_card n (by omega)]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (n + 1) := by positivity
  rw [show (((2 ^ (n + 1) : ℕ) : ℚ)) = (2 : ℚ) ^ (n + 1) by push_cast; rfl]
  rw [le_div_iff₀ hpos]
  have hpow : (2 : ℚ) ^ (n + 1) = 16 * (2 : ℚ) ^ (n - 3) := by
    have hn_eq : n + 1 = 4 + (n - 3) := by omega
    rw [hn_eq, pow_add]; norm_num
  have hcast : ((n * 2 ^ (n - 3) : ℕ) : ℚ) ≤
      ∑ U ∈ (squaredCycle n (by omega)).coset ∅,
        (nonemptyComps (squaredCycle n (by omega)) U : ℚ) := by
    exact_mod_cast hnat
  calc (n : ℚ) / 16 * (2 : ℚ) ^ (n + 1)
      = (n : ℚ) * (2 : ℚ) ^ (n - 3) := by rw [hpow]; ring
    _ = ((n * 2 ^ (n - 3) : ℕ) : ℚ) := by push_cast; rfl
    _ ≤ _ := hcast

/-- **Proposition 1.4(b) (Exact `11/8` Sharpness on Squared Cycles `C_n^2`, `n ≥ 7`):**
For EVERY completion rule `D : Finset (SqEdge n) → Finset (SqEdge n)` making
`W(U) = 1_U + 2 · 1_{D(U)}` a tour of `C_n^2` for every even set `U ∈ J_∅`:
1. The average of `E[W_e]` over the `2n` edges is at least `11/16 - 1/n`.
2. Relative to the half-integral LP point `x = (1/2) · 1_E`, the expected cost ratio is at
   least `11/8 - 2/n` (approaching `11/8` as `n → ∞`). -/
theorem sq_uniform_tour_sharpness (n : ℕ) (hn : 7 ≤ n)
    (D : Finset (SqEdge n) → Finset (SqEdge n))
    (hD : letI : NeZero n := ⟨by omega⟩
      ∀ U ∈ (squaredCycle n (by omega)).coset ∅,
        ((squaredCycle n (by omega)).toSimpleGraph (U ∪ D U)).Preconnected) :
    letI : NeZero n := ⟨by omega⟩
    let avgLoad : ℚ :=
      (∑ U ∈ (squaredCycle n (by omega)).coset ∅, ((U.card + 2 * (D U).card : ℕ) : ℚ)) /
        (((squaredCycle n (by omega)).coset ∅).card * (Fintype.card (SqEdge n) : ℚ))
    (11 / 16 : ℚ) - 1 / (n : ℚ) ≤ avgLoad ∧
    (11 / 8 : ℚ) - 2 / (n : ℚ) ≤ avgLoad / (1 / 2 : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  have hU_sum :
      2 * ∑ U ∈ (squaredCycle n (by omega)).coset ∅, U.card = (2 * n) * 2 ^ (n + 1) := by
    have h := (squaredCycle n (by omega)).two_mul_sum_card_of_even_cover
      (sq_even_cover n (by omega)) ∅
    rw [sq_card_edges n (by omega), sq_coset_card n (by omega)] at h
    exact h
  have hiso_sum :
      ∑ U ∈ (squaredCycle n (by omega)).coset ∅,
        (isolatedVerts (squaredCycle n (by omega)) U).card = n * 2 ^ (n - 2) := by
    unfold isolatedVerts
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod n,
        ∑ U ∈ (squaredCycle n (by omega)).coset ∅,
          (if (squaredCycle n (by omega)).deg U x = 0 then 1 else 0) = 2 ^ (n - 2) := by
      intro x; rw [← Finset.card_filter]; exact sq_isolated_card n (by omega) x
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hne_sum :
      n * 2 ^ (n - 3) ≤
        ∑ U ∈ (squaredCycle n (by omega)).coset ∅,
          nonemptyComps (squaredCycle n (by omega)) U :=
    (sq_expected_nonempty_comps_ge n hn).1
  have hkappa_sum :
      n * 2 ^ (n - 2) + n * 2 ^ (n - 3) ≤
        ∑ U ∈ (squaredCycle n (by omega)).coset ∅, (squaredCycle n (by omega)).kappa U := by
    have hdec :
        ∑ U ∈ (squaredCycle n (by omega)).coset ∅, (squaredCycle n (by omega)).kappa U =
          ∑ U ∈ (squaredCycle n (by omega)).coset ∅,
            (isolatedVerts (squaredCycle n (by omega)) U).card +
          ∑ U ∈ (squaredCycle n (by omega)).coset ∅,
            nonemptyComps (squaredCycle n (by omega)) U := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun U _ => kappa_eq_isolated_add_nonemptyComps _ U
    rw [hdec, hiso_sum]
    omega
  have hD_sum :
      ∑ U ∈ (squaredCycle n (by omega)).coset ∅, (squaredCycle n (by omega)).kappa U ≤
        ∑ U ∈ (squaredCycle n (by omega)).coset ∅, (D U).card + 2 ^ (n + 1) := by
    have h1 :
        ∑ U ∈ (squaredCycle n (by omega)).coset ∅, (squaredCycle n (by omega)).kappa U ≤
          ∑ U ∈ (squaredCycle n (by omega)).coset ∅, ((D U).card + 1) := by
      refine Finset.sum_le_sum fun U hU => ?_
      have : Nonempty (ZMod n) := ⟨0⟩
      have hkd := kappa_sub_one_le_card_of_connected (squaredCycle n (by omega)) U (D U) (hD U hU)
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, sq_coset_card n (by omega),
      smul_eq_mul, mul_one] at h1
    exact h1
  have hU_q : ∑ U ∈ (squaredCycle n (by omega)).coset ∅, (U.card : ℚ) =
      (n : ℚ) * (2 : ℚ) ^ (n + 1) := by
    have hq : (2 : ℚ) * ∑ U ∈ (squaredCycle n (by omega)).coset ∅, (U.card : ℚ) =
        (2 * (n : ℚ)) * (2 : ℚ) ^ (n + 1) := by exact_mod_cast hU_sum
    linarith
  have hpow2 : (2 : ℚ) ^ (n - 2) = (2 : ℚ) ^ (n + 1) / 8 := by
    have h : n + 1 = (n - 2) + 3 := by omega
    conv_rhs => rw [h, pow_add]
    ring
  have hpow3 : (2 : ℚ) ^ (n - 3) = (2 : ℚ) ^ (n + 1) / 16 := by
    have h : n + 1 = (n - 3) + 4 := by omega
    conv_rhs => rw [h, pow_add]
    ring
  have hD_q :
      (3 / 16 : ℚ) * (n : ℚ) * (2 : ℚ) ^ (n + 1) - (2 : ℚ) ^ (n + 1) ≤
        ∑ U ∈ (squaredCycle n (by omega)).coset ∅, ((D U).card : ℚ) := by
    have h1 : (((n * 2 ^ (n - 2) + n * 2 ^ (n - 3) : ℕ) : ℚ)) ≤
        ∑ U ∈ (squaredCycle n (by omega)).coset ∅, ((D U).card : ℚ) + (2 : ℚ) ^ (n + 1) := by
      exact_mod_cast le_trans hkappa_sum hD_sum
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow2, hpow3] at h1
    linarith
  have htot_q :
      (11 / 8 : ℚ) * (n : ℚ) * (2 : ℚ) ^ (n + 1) - 2 * (2 : ℚ) ^ (n + 1) ≤
        ∑ U ∈ (squaredCycle n (by omega)).coset ∅, ((U.card + 2 * (D U).card : ℕ) : ℚ) := by
    have hsplit :
        ∑ U ∈ (squaredCycle n (by omega)).coset ∅, ((U.card + 2 * (D U).card : ℕ) : ℚ) =
          (∑ U ∈ (squaredCycle n (by omega)).coset ∅, (U.card : ℚ)) +
          2 * (∑ U ∈ (squaredCycle n (by omega)).coset ∅, ((D U).card : ℚ)) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsplit, hU_q]
    linarith
  have hnpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hden_eq :
      (((squaredCycle n (by omega)).coset ∅).card : ℚ) * (Fintype.card (SqEdge n) : ℚ) =
        (2 : ℚ) ^ (n + 1) * (2 * (n : ℚ)) := by
    rw [sq_coset_card n (by omega), sq_card_edges n (by omega)]
    push_cast; rfl
  have hden_pos : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * (2 * (n : ℚ)) := by positivity
  have havg1 :
      (11 / 16 : ℚ) - 1 / (n : ℚ) ≤
        (∑ U ∈ (squaredCycle n (by omega)).coset ∅, ((U.card + 2 * (D U).card : ℕ) : ℚ)) /
          (((squaredCycle n (by omega)).coset ∅).card * (Fintype.card (SqEdge n) : ℚ)) := by
    rw [hden_eq, le_div_iff₀ hden_pos]
    have hlhs :
        ((11 / 16 : ℚ) - 1 / (n : ℚ)) * ((2 : ℚ) ^ (n + 1) * (2 * (n : ℚ))) =
          (11 / 8 : ℚ) * (n : ℚ) * (2 : ℚ) ^ (n + 1) - 2 * (2 : ℚ) ^ (n + 1) := by
      field_simp [ne_of_gt hnpos]
      ring
    rw [hlhs]
    exact htot_q
  refine ⟨havg1, ?_⟩
  have hratio : ((11 / 16 : ℚ) - 1 / (n : ℚ)) / (1 / 2 : ℚ) = (11 / 8 : ℚ) - 2 / (n : ℚ) := by
    field_simp [ne_of_gt hnpos]
    ring
  rw [← hratio]
  exact div_le_div_of_nonneg_right havg1 (by norm_num)

/-! ### Part B: Parity Obstruction to Uniform `1/4`-Marginal Good Matchings on `C_{2k}^2` (Proposition 6.4) -/

/-- The `k` even-index long edges `{2i, 2i + 2}` of `C_{2k}^2`. -/
def evenLongEdges (k : ℕ) : Finset (SqEdge (2 * k)) :=
  (Finset.range k).image fun i : ℕ => SqEdge.long ((2 * i : ℕ) : ZMod (2 * k))

lemma card_evenLongEdges (k : ℕ) (hk : 5 ≤ k) :
    letI : NeZero (2 * k) := ⟨by omega⟩
    (evenLongEdges k).card = k := by
  have : NeZero (2 * k) := ⟨by omega⟩
  unfold evenLongEdges
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i₁ hi₁ i₂ hi₂ heq
  have h1 : 2 * i₁ < 2 * k := by have := Finset.mem_range.mp hi₁; omega
  have h2 : 2 * i₂ < 2 * k := by have := Finset.mem_range.mp hi₂; omega
  have h2eq := natCast_inj_on_lt (n := 2 * k) h1 h2 (SqEdge.long.inj heq)
  omega

/-- If a perfect matching `M` of `C_n^2` (`n ≥ 5`) contains the long edge `{a, a + 2}`,
then `M` contains at least two of the three edges crossing either gap `a` or gap `a + 1`,
leaving at most one edge in `E \ M` across that gap. -/
lemma pm_long_forces_heavy_gap (n : ℕ) (hn : 5 ≤ n) (M : Finset (SqEdge n))
    (hM : letI : NeZero n := ⟨by omega⟩; IsPerfectMatching (squaredCycle n hn) M)
    (a : ZMod n) (ha : SqEdge.long a ∈ M) :
    ∃ g : ZMod n, (g = a ∨ g = a + 1) ∧ (gapEdges g \ M).card ≤ 1 := by
  have : NeZero n := ⟨by omega⟩
  have hdeg_a1 : (squaredCycle n hn).deg M (a + 1) = 1 := hM (a + 1)
  have hne : (M.filter fun e => (squaredCycle n hn).u e = a + 1 ∨
      (squaredCycle n hn).v e = a + 1).Nonempty :=
    Finset.card_pos.mp (by rw [← Multigraph.deg, hdeg_a1]; omega)
  obtain ⟨e, he⟩ := hne
  have heM : e ∈ M := (Finset.mem_filter.mp he).1
  have heInc : (squaredCycle n hn).u e = a + 1 ∨ (squaredCycle n hn).v e = a + 1 :=
    (Finset.mem_filter.mp he).2
  have heMem : e ∈ ({SqEdge.short a, SqEdge.short (a + 1),
      SqEdge.long (a - 1), SqEdge.long (a + 1)} : Finset (SqEdge n)) := by
    have h := sq_incident_eq n hn (a + 1)
    have h1 : a + 1 - 1 = a := by ring
    have h2 : a + 1 - 2 = a - 1 := by ring
    rw [h1, h2] at h
    rw [← h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heInc⟩
  simp only [mem_insert, mem_singleton] at heMem
  rcases heMem with rfl | rfl | rfl | rfl
  · -- `short a ∈ M` contradicts `deg M a = 1` (since `long a ∈ M` is also incident to `a`)
    exfalso
    have hsub : ({SqEdge.short a, SqEdge.long a} : Finset (SqEdge n)) ⊆
        M.filter fun e => (squaredCycle n hn).u e = a ∨ (squaredCycle n hn).v e = a := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨heM, Or.inl rfl⟩
      · exact Finset.mem_filter.mpr ⟨ha, Or.inl rfl⟩
    have h2 : 2 ≤ (squaredCycle n hn).deg M a := by
      calc 2 = ({SqEdge.short a, SqEdge.long a} : Finset (SqEdge n)).card :=
            (Finset.card_pair (by simp)).symm
        _ ≤ _ := Finset.card_le_card hsub
    have h1 := hM a
    omega
  · -- `short (a + 1) ∈ M` contradicts `deg M (a + 2) = 1`
    exfalso
    have hsub : ({SqEdge.short (a + 1), SqEdge.long a} : Finset (SqEdge n)) ⊆
        M.filter fun e => (squaredCycle n hn).u e = a + 2 ∨ (squaredCycle n hn).v e = a + 2 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨heM, Or.inr (by simp [squaredCycle]; ring)⟩
      · exact Finset.mem_filter.mpr ⟨ha, Or.inr rfl⟩
    have h2 : 2 ≤ (squaredCycle n hn).deg M (a + 2) := by
      calc 2 = ({SqEdge.short (a + 1), SqEdge.long a} : Finset (SqEdge n)).card :=
            (Finset.card_pair (by simp)).symm
        _ ≤ _ := Finset.card_le_card hsub
    have h1 := hM (a + 2)
    omega
  · -- `long (a - 1) ∈ M`: gap `a` has both `long (a - 1)` and `long a` in `M`
    refine ⟨a, Or.inl rfl, ?_⟩
    have hsub : gapEdges a \ M ⊆ {SqEdge.short a} := by
      intro x hx
      have hxG := (Finset.mem_sdiff.mp hx).1
      have hxM := (Finset.mem_sdiff.mp hx).2
      simp only [gapEdges, mem_insert, mem_singleton] at hxG
      rcases hxG with rfl | rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd heM hxM
      · exact absurd ha hxM
    exact (Finset.card_le_card hsub).trans (by simp)
  · -- `long (a + 1) ∈ M`: gap `a + 1` has both `long a` and `long (a + 1)` in `M`
    refine ⟨a + 1, Or.inr rfl, ?_⟩
    have hsub : gapEdges (a + 1) \ M ⊆ {SqEdge.short (a + 1)} := by
      intro x hx
      have hxG := (Finset.mem_sdiff.mp hx).1
      have hxM := (Finset.mem_sdiff.mp hx).2
      simp only [gapEdges, mem_insert, mem_singleton] at hxG
      rcases hxG with rfl | rfl | rfl
      · exact Finset.mem_singleton_self _
      · rw [show a + 1 - 1 = a by ring] at hxM; exact absurd ha hxM
      · exact absurd heM hxM
    exact (Finset.card_le_card hsub).trans (by simp)

/-- **Proposition 6.4 (Part 1 — Parity Obstruction in `C_{2k}^2`, `k ≥ 5`):**
Every good perfect matching `M` of `C_{2k}^2` (i.e., `C_{2k}^2 - M` is 3-edge-connected)
contains at most ONE of the `k` even-index long edges `{2i, 2i + 2}`. -/
theorem good_pm_even_long_le_one (k : ℕ) (hk : 5 ≤ k) (M : Finset (SqEdge (2 * k)))
    (hM : letI : NeZero (2 * k) := ⟨by omega⟩
      IsGoodPerfectMatching (squaredCycle (2 * k) (by omega)) M) :
    (M ∩ evenLongEdges k).card ≤ 1 := by
  have : NeZero (2 * k) := ⟨by omega⟩
  by_contra hgt
  have htwo : 1 < (M ∩ evenLongEdges k).card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp htwo
  have he₁M : e₁ ∈ M := (Finset.mem_inter.mp he₁).1
  have he₂M : e₂ ∈ M := (Finset.mem_inter.mp he₂).1
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp he₁).2
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp he₂).2
  rw [Finset.mem_range] at hi hj
  have hij : i ≠ j := fun h => hne12 (by rw [h])
  let a : ZMod (2 * k) := ((2 * i : ℕ) : ZMod (2 * k))
  let b : ZMod (2 * k) := ((2 * j : ℕ) : ZMod (2 * k))
  -- Since `M` is a perfect matching, `long a` and `long b` are vertex-disjoint:
  have hab_ne_a2 : b ≠ a + 2 := by
    intro hba
    have hsub : ({SqEdge.long a, SqEdge.long b} : Finset (SqEdge (2 * k))) ⊆
        M.filter fun e => (squaredCycle (2 * k) (by omega)).u e = a + 2 ∨
          (squaredCycle (2 * k) (by omega)).v e = a + 2 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he₁M, Or.inr rfl⟩
      · exact Finset.mem_filter.mpr ⟨he₂M, Or.inl hba⟩
    have h2 : 2 ≤ (squaredCycle (2 * k) (by omega)).deg M (a + 2) := by
      calc 2 = ({SqEdge.long a, SqEdge.long b} : Finset (SqEdge (2 * k))).card :=
            (Finset.card_pair hne12).symm
        _ ≤ _ := Finset.card_le_card hsub
    have h1 := hM.1 (a + 2)
    omega
  have hab_ne_b2 : a ≠ b + 2 := by
    intro hab
    have hsub : ({SqEdge.long a, SqEdge.long b} : Finset (SqEdge (2 * k))) ⊆
        M.filter fun e => (squaredCycle (2 * k) (by omega)).u e = b + 2 ∨
          (squaredCycle (2 * k) (by omega)).v e = b + 2 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he₁M, Or.inl hab⟩
      · exact Finset.mem_filter.mpr ⟨he₂M, Or.inr rfl⟩
    have h2 : 2 ≤ (squaredCycle (2 * k) (by omega)).deg M (b + 2) := by
      calc 2 = ({SqEdge.long a, SqEdge.long b} : Finset (SqEdge (2 * k))).card :=
            (Finset.card_pair hne12).symm
        _ ≤ _ := Finset.card_le_card hsub
    have h1 := hM.1 (b + 2)
    omega
  -- Compute `(b - a).val`: it is even, nonzero, not `2`, and not `2k - 2`, hence in `[4, 2k - 4]`!
  let Δ : ℕ := (b - a).val
  have hΔ_lt : Δ < 2 * k := ZMod.val_lt _
  have hΔ_even : Even Δ := by
    by_cases hle : i ≤ j
    · have hsub : b - a = ((2 * (j - i) : ℕ) : ZMod (2 * k)) := by
        dsimp [a, b]
        have hnat : 2 * i + 2 * (j - i) = 2 * j := by omega
        have hcast : ((2 * i : ℕ) : ZMod (2 * k)) + ((2 * (j - i) : ℕ) : ZMod (2 * k)) =
            ((2 * j : ℕ) : ZMod (2 * k)) := by
          rw [← Nat.cast_add, hnat]
        linear_combination -hcast
      dsimp [Δ]
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      exact ⟨j - i, by ring⟩
    · have hsub : b - a = ((2 * (k + j - i) : ℕ) : ZMod (2 * k)) := by
        dsimp [a, b]
        have hnat : 2 * i + 2 * (k + j - i) = 2 * k + 2 * j := by omega
        have hcast : ((2 * i : ℕ) : ZMod (2 * k)) + ((2 * (k + j - i) : ℕ) : ZMod (2 * k)) =
            ((2 * k : ℕ) : ZMod (2 * k)) + ((2 * j : ℕ) : ZMod (2 * k)) := by
          rw [← Nat.cast_add, ← Nat.cast_add, hnat]
        have h2k0 : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self (2 * k)
        linear_combination -hcast - h2k0
      dsimp [Δ]
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      exact ⟨k + j - i, by ring⟩
  have hΔ_ne0 : Δ ≠ 0 := by
    intro h0
    dsimp [Δ] at h0
    have hba0 : b - a = 0 := by rw [← ZMod.natCast_zmod_val (b - a), h0]; simp
    have hab : a = b := by linear_combination -hba0
    exact hne12 (congrArg SqEdge.long hab)
  have hΔ_ne2 : Δ ≠ 2 := by
    intro h2
    dsimp [Δ] at h2
    have hba2 : b - a = 2 := by rw [← ZMod.natCast_zmod_val (b - a), h2]; simp
    exact hab_ne_a2 (by linear_combination hba2)
  have hΔ_ne2km2 : Δ ≠ 2 * k - 2 := by
    intro h2m
    dsimp [Δ] at h2m
    have hba : b - a = ((2 * k - 2 : ℕ) : ZMod (2 * k)) := by
      rw [← ZMod.natCast_zmod_val (b - a), h2m]
    have hsum : ((2 * k - 2 : ℕ) : ZMod (2 * k)) + 2 = ((2 * k : ℕ) : ZMod (2 * k)) := by
      calc ((2 * k - 2 : ℕ) : ZMod (2 * k)) + 2 = (((2 * k - 2) + 2 : ℕ) : ZMod (2 * k)) := by
            push_cast; rfl
        _ = ((2 * k : ℕ) : ZMod (2 * k)) := by rw [show 2 * k - 2 + 2 = 2 * k by omega]
    have h2k0 : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self (2 * k)
    exact hab_ne_b2 (by linear_combination -(hba + hsum + h2k0))
  obtain ⟨m, hm⟩ := hΔ_even
  have hΔ_bounds : 4 ≤ Δ ∧ Δ ≤ 2 * k - 4 := by omega
  -- Apply `pm_long_forces_heavy_gap` to `a` and `b`
  obtain ⟨g₁, hg₁, hcard₁⟩ := pm_long_forces_heavy_gap (2 * k) (by omega) M hM.1 a he₁M
  obtain ⟨g₂, hg₂, hcard₂⟩ := pm_long_forces_heavy_gap (2 * k) (by omega) M hM.1 b he₂M
  let d : ℕ := (g₂ - g₁).val
  have hd_bounds : 3 ≤ d ∧ d ≤ 2 * k - 3 := by
    have hb_eq : b - a = (Δ : ZMod (2 * k)) := (ZMod.natCast_zmod_val (b - a)).symm
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · have : d = Δ := rfl
      omega
    · have hsub : b + 1 - a = ((Δ + 1 : ℕ) : ZMod (2 * k)) := by
        push_cast; linear_combination hb_eq
      have : d = Δ + 1 := by dsimp [d]; rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      omega
    · have hsub : b - (a + 1) = ((Δ - 1 : ℕ) : ZMod (2 * k)) := by
        have h1 : ((Δ - 1 : ℕ) : ZMod (2 * k)) + 1 = (Δ : ZMod (2 * k)) := by
          calc ((Δ - 1 : ℕ) : ZMod (2 * k)) + 1 = (((Δ - 1) + 1 : ℕ) : ZMod (2 * k)) := by
                push_cast; rfl
            _ = (Δ : ZMod (2 * k)) := by rw [show Δ - 1 + 1 = Δ by omega]
        linear_combination hb_eq - h1
      have : d = Δ - 1 := by dsimp [d]; rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      omega
    · have hsub : (b + 1) - (a + 1) = (Δ : ZMod (2 * k)) := by linear_combination hb_eq
      have : d = Δ := by dsimp [d]; rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      omega
  -- Cut `X = cycInterval (g₁ + 1) d` is nonempty, proper, and has ≤ 2 edges in `(C_{2k}^2 - M)`
  let X := cycInterval (g₁ + 1) d
  have hXcard : X.card = d := card_cycInterval (g₁ + 1) (by omega)
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hXprop : X ≠ Finset.univ := by
    intro h
    have hc := congrArg Finset.card h
    rw [hXcard, Finset.card_univ, ZMod.card] at hc
    omega
  have hg2_eq : g₁ + (d : ZMod (2 * k)) = g₂ := by
    dsimp [d]; rw [ZMod.natCast_zmod_val]; ring
  have hcut_sub := sq_edgesCut_cycInterval_subset (2 * k) (by omega) g₁
    (by omega : 2 ≤ d) (by omega : d + 2 ≤ 2 * k)
  rw [hg2_eq] at hcut_sub
  -- Map `edgesCut X` in `deleteEdges _ M` injectively into `(gapEdges g₁ \ M) ∪ (gapEdges g₂ \ M)`
  have hdel_le :
      ((deleteEdges (squaredCycle (2 * k) (by omega)) M).edgesCut X).card ≤
        ((gapEdges g₁ \ M) ∪ (gapEdges g₂ \ M)).card := by
    refine Finset.card_le_card_of_injOn (fun e => e.1) ?_ ?_
    · intro e he
      have hecut : e.1 ∈ (squaredCycle (2 * k) (by omega)).edgesCut X :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      have hmem := hcut_sub hecut
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1, e.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, e.2⟩)
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
  have hle2 : ((deleteEdges (squaredCycle (2 * k) (by omega)) M).edgesCut X).card ≤ 2 := by
    calc ((deleteEdges (squaredCycle (2 * k) (by omega)) M).edgesCut X).card
        ≤ ((gapEdges g₁ \ M) ∪ (gapEdges g₂ \ M)).card := hdel_le
      _ ≤ (gapEdges g₁ \ M).card + (gapEdges g₂ \ M).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add hcard₁ hcard₂
      _ = 2 := rfl
  have hge3 := hM.2 X hXne hXprop
  omega

/-- **Proposition 6.4 (Part 2 — Marginal Obstruction on `C_{2k}^2`, `k ≥ 5`):**
For EVERY finite-support probability distribution `(Ω, p, M)` over good perfect matchings
of `C_{2k}^2` (`k ≥ 5`):
1. The sum of edge marginals over the `k` even-index long edges is at most `1`.
2. Some even-index long edge has marginal probability at most `1 / k`.
3. No such distribution can assign marginal probability `≥ 1/4` (in particular `= 1/4`)
   to every edge of `C_{2k}^2`. -/
theorem no_uniform_quarter_good_pm (k : ℕ) (hk : 5 ≤ k)
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (M : Ω → Finset (SqEdge (2 * k)))
    (hM : letI : NeZero (2 * k) := ⟨by omega⟩
      ∀ ω, IsGoodPerfectMatching (squaredCycle (2 * k) (by omega)) (M ω)) :
    (∑ e ∈ evenLongEdges k, ∑ ω ∈ Finset.univ.filter (fun ω => e ∈ M ω), p ω) ≤ 1 ∧
    (∃ e ∈ evenLongEdges k,
      (∑ ω ∈ Finset.univ.filter (fun ω => e ∈ M ω), p ω) ≤ 1 / (k : ℚ)) ∧
    ¬ (∀ e : SqEdge (2 * k),
      (1 / 4 : ℚ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => e ∈ M ω), p ω) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hsum_le :
      (∑ e ∈ evenLongEdges k, ∑ ω ∈ Finset.univ.filter (fun ω => e ∈ M ω), p ω) ≤ 1 := by
    have hswap :
        (∑ e ∈ evenLongEdges k, ∑ ω ∈ Finset.univ.filter (fun ω => e ∈ M ω), p ω) =
          ∑ ω : Ω, p ω * ((M ω ∩ evenLongEdges k).card : ℚ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hcard : ((M ω ∩ evenLongEdges k).card : ℚ) =
          ∑ e ∈ evenLongEdges k, (if e ∈ M ω then (1 : ℚ) else 0) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext e; simp [and_comm]
      rw [hcard, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [hswap]
    calc ∑ ω : Ω, p ω * ((M ω ∩ evenLongEdges k).card : ℚ)
        ≤ ∑ ω : Ω, p ω * 1 := by
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp_nonneg ω)
          exact_mod_cast good_pm_even_long_le_one k hk (M ω) (hM ω)
      _ = 1 := by simp [hp_sum]
  have hcard_k : (evenLongEdges k).card = k := card_evenLongEdges k hk
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hex_min : ∃ e ∈ evenLongEdges k,
      (∑ ω ∈ Finset.univ.filter (fun ω => e ∈ M ω), p ω) ≤ 1 / (k : ℚ) := by
    by_contra h
    push Not at h
    have hne : (evenLongEdges k).Nonempty := Finset.card_pos.mp (by omega)
    have hstrict :
        ∑ _e ∈ evenLongEdges k, (1 / (k : ℚ)) <
          ∑ e ∈ evenLongEdges k, ∑ ω ∈ Finset.univ.filter (fun ω => e ∈ M ω), p ω :=
      Finset.sum_lt_sum_of_nonempty hne fun e he => h e he
    rw [Finset.sum_const, hcard_k, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hkpos)] at hstrict
    linarith
  refine ⟨hsum_le, hex_min, ?_⟩
  intro hunif
  obtain ⟨e, _, he⟩ := hex_min
  have h14 := hunif e
  have h4k : (1 / (k : ℚ)) < (1 / 4 : ℚ) := by
    have hk5 : (4 : ℚ) < (k : ℚ) := by exact_mod_cast (show 4 < k by omega)
    exact one_div_lt_one_div_of_lt (by norm_num) hk5
  linarith

/-- Concrete `C_{10}^2` (`k = 5`) instantiation of Proposition 6.4: every distribution on
good perfect matchings of `C_{10}^2` assigns some edge marginal probability at most `1/5 < 1/4`. -/
theorem no_uniform_quarter_good_pm_C10
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℚ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (M : Ω → Finset (SqEdge 10))
    (hM : ∀ ω, IsGoodPerfectMatching (squaredCycle 10 (by omega)) (M ω)) :
    (∃ e ∈ evenLongEdges 5,
      (∑ ω ∈ Finset.univ.filter (fun ω => e ∈ M ω), p ω) ≤ 1 / 5) ∧
    ¬ (∀ e : SqEdge 10,
      (1 / 4 : ℚ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => e ∈ M ω), p ω) := by
  have h := no_uniform_quarter_good_pm 5 (by omega) p hp_nonneg hp_sum M hM
  refine ⟨?_, h.2.2⟩
  simpa using h.2.1

end SquaredCycleSection

end CubicTSP.Sharpness
