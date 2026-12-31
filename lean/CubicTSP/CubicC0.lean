module
public import CubicTSP.CapGluing
public import CubicTSP.KruskalCompletion
public import CubicTSP.CubicExpansion

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Finset
open scoped BigOperators Classical

namespace CubicTSP.Multigraph

/-! # Lemma C0 (Base Cases & 3-Cut Splicing), Cubic 11/8 - 3/(4n), and Quartic 11/8 - 5/(8n)

This module proves (with ZERO `sorry` and standard axioms only):
1. Exact division-free statement `SatisfiesC0 H`:
     `16 * ∑ A ∈ H.cycleSpace, H.cPlus A ≤ (Fintype.card V + 10) * H.cycleSpace.card`
   and equivalence with `E[c_+] ≤ (N + 10) / 16 = 3/4 + (N - 2) / 16`.
2. **Base Case 1 (`satisfiesC0_of_card_eq_two`)**: EVERY loopless 3-edge-connected cubic
   multigraph on 2 vertices satisfies `C0` with exact equality (`16 * 3 = 48 = 12 * 4`),
   witnessed by the explicit triple edge `theta3`.
3. **Base Case 2 (`satisfiesC0_of_card_eq_four`)**: EVERY loopless 3-edge-connected cubic
   multigraph on 4 vertices satisfies `C0` with exact equality (`16 * 7 = 112 = 14 * 8`),
   witnessed by the explicit complete graph `K4`.
4. **Exact 3-Cut Splicing Recurrence (`cPlus_three_cut_splice`, `satisfiesC0_of_proper_three_cut`)**:
   At any proper 3-cut `S`, capping each shore yields smaller loopless 3-edge-connected cubic
   multigraphs `H₁, H₂` of orders `|S| + 1` and `|Sᶜ| + 1` satisfying
     `E_H[c_+] = E_{H₁}[c_+] + E_{H₂}[c_+] - 3 / 4`,
   so `H₁.SatisfiesC0 ∧ H₂.SatisfiesC0 → H.SatisfiesC0`.
5. **Theorem `cubic_eleven_eighths_of_C0`**: Unconditional derivation from `C0` of the
   simultaneous tour cover bound `E[W_e] ≤ 11/12 - 1/(2n)` (ratio `11/8 - 3/(4n)` at `x = 2/3`)
   for EVERY loopless 3-edge-connected cubic multigraph on `n` vertices!
6. **Theorem `quartic_eleven_eighths_of_Q0`**: Unconditional derivation from the quartic
   quotient component bound `Q0` of the simultaneous tour cover bound `E[W_e] ≤ 11/16 - 5/(16n)`
   (ratio `11/8 - 5/(8n)` at `x = 1/2`) for EVERY simple 4-edge-connected quartic atom on `n ≥ 5` vertices!
-/

section C0Def

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Division-free Palomar Target L2 statement of Lemma `C0`:
`16 * ∑_{A ∈ C(H)} c_+(A) ≤ (|V| + 10) * |C(H)|`. -/
def SatisfiesC0 (H : Multigraph V E) : Prop :=
  16 * ∑ A ∈ H.cycleSpace, H.cPlus A ≤ (Fintype.card V + 10) * H.cycleSpace.card

/-- Universal Lemma `C0` predicate over all finite loopless 3-edge-connected cubic multigraphs. -/
def CubicC0Universal : Prop :=
  ∀ (N M : ℕ) (H : Multigraph (Fin N) (Fin M)),
    2 ≤ N → H.Cubic → H.KEdgeConnected 3 → H.SatisfiesC0

theorem satisfiesC0_iff_avg (H : Multigraph V E) :
    H.SatisfiesC0 ↔
      (Law.uniform H.cycleSpace H.cycleSpace_nonempty).avg (fun A => (H.cPlus A : ℝ)) ≤
        ((Fintype.card V : ℝ) + 10) / 16 := by
  rw [SatisfiesC0, Law.uniform_avg]
  have hpos : (0 : ℝ) < (H.cycleSpace.card : ℝ) :=
    Nat.cast_pos.mpr H.cycleSpace_nonempty.card_pos
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 16)]
  constructor
  · intro h
    have hR : (16 : ℝ) * ((∑ A ∈ H.cycleSpace, H.cPlus A : ℕ) : ℝ) ≤
        (((Fintype.card V + 10) * H.cycleSpace.card : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hR
    linarith
  · intro h
    have hR : ((16 * ∑ A ∈ H.cycleSpace, H.cPlus A : ℕ) : ℝ) ≤
        (((Fintype.card V + 10) * H.cycleSpace.card : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hR

end C0Def

/-! ## Base Case 1: Every 2-Vertex 3-Edge-Connected Cubic Multigraph (`Θ₃`) -/

section BaseCases

/-- Explicit triple-edge multigraph `Θ₃` on 2 vertices and 3 parallel edges. -/
def theta3 : Multigraph (Fin 2) (Fin 3) where
  a _ := 0
  b _ := 1
  loopless _ := by decide

theorem theta3_cubic : theta3.Cubic := by
  intro v; fin_cases v <;> decide

theorem theta3_threeEdgeConnected : theta3.KEdgeConnected 3 := by
  intro S ⟨⟨v, hv⟩, hne⟩
  have hcard : S.card = 1 := by
    have hpos : 0 < S.card := card_pos.mpr ⟨v, hv⟩
    have hlt : S.card < 2 := by
      have hle2 : S.card ≤ 2 := by simpa using card_le_univ S
      by_contra hge
      exact hne (eq_univ_of_card S (by simp; omega))
    omega
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
  have := theta3_cubic u
  unfold deg starAt at this
  omega

/-- Every loopless 3-edge-connected cubic multigraph on 2 vertices satisfies `C0` with exact equality. -/
theorem satisfiesC0_of_card_eq_two {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (H : Multigraph V E)
    (hV : Fintype.card V = 2) (hC : H.Cubic) (h3 : H.KEdgeConnected 3) :
    H.SatisfiesC0 := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hE : Fintype.card E = 3 := by have := H.cubic_edge_count hC; omega
  have hconn : H.Connected := H.connected_of_kEdgeConnected (by omega) h3
  have hCcard : H.cycleSpace.card = 4 := by
    have h := H.card_cycleSpace_mul_pow hconn
    rw [hV, hE] at h
    norm_num at h
    omega
  -- Every nonempty `A ∈ H.cycleSpace` has `H.cPlus A = 1`, and `∅` has `H.cPlus ∅ = 0`.
  have hcPlus_ne : ∀ A ∈ H.cycleSpace, A ≠ ∅ → H.cPlus A = 1 := by
    intro A _ hAne
    obtain ⟨e, heA⟩ := Finset.ne_empty_iff_nonempty.mp hAne
    have hconnA : H.ConnectedSubgraph A := by
      intro u v
      have hpair : ({H.a e, H.b e} : Finset V) = Finset.univ :=
        eq_univ_of_card _ (by rw [card_pair (H.loopless e), hV])
      have hu : u = H.a e ∨ u = H.b e := by
        have : u ∈ ({H.a e, H.b e} : Finset V) := hpair ▸ mem_univ u
        simpa using this
      have hv : v = H.a e ∨ v = H.b e := by
        have : v ∈ ({H.a e, H.b e} : Finset V) := hpair ▸ mem_univ v
        simpa using this
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact H.reach_refl A _
      · exact Relation.ReflTransGen.single ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨e, heA, Or.inr ⟨rfl, rfl⟩⟩
      · exact H.reach_refl A _
    have hκ1 : H.κ A = 1 := (H.κ_eq_one_iff A).mpr hconnA
    have hiso0 : H.isoCount A = 0 := by
      unfold isoCount
      rw [card_eq_zero]
      ext v
      simp only [isoSet, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      have hpair : ({H.a e, H.b e} : Finset V) = Finset.univ :=
        eq_univ_of_card _ (by rw [card_pair (H.loopless e), hV])
      have hv : v = H.a e ∨ v = H.b e := by
        have : v ∈ ({H.a e, H.b e} : Finset V) := hpair ▸ mem_univ v
        simpa using this
      intro hempty
      have hmem : e ∈ H.starAt v ∩ A :=
        mem_inter.mpr ⟨(H.mem_starAt v e).mpr (by rcases hv with rfl | rfl <;> simp), heA⟩
      rw [hempty] at hmem; exact notMem_empty e hmem
    have hsum := H.κ_eq_cPlus_add_isoCount A
    omega
  have hsum : ∑ A ∈ H.cycleSpace, H.cPlus A = 3 := by
    rw [← add_sum_erase _ _ H.empty_mem_cycleSpace, H.cPlus_empty, zero_add]
    calc ∑ A ∈ H.cycleSpace.erase ∅, H.cPlus A
        = ∑ _A ∈ H.cycleSpace.erase ∅, 1 :=
          sum_congr rfl fun A hA => hcPlus_ne A (mem_erase.mp hA).2 (mem_erase.mp hA).1
      _ = (H.cycleSpace.erase ∅).card := by simp
      _ = 3 := by rw [card_erase_of_mem H.empty_mem_cycleSpace, hCcard]
  unfold SatisfiesC0
  rw [hsum, hV, hCcard]

theorem theta3_satisfiesC0 : theta3.SatisfiesC0 :=
  satisfiesC0_of_card_eq_two theta3 (by simp) theta3_cubic theta3_threeEdgeConnected

/-! ## Base Case 2: Every 4-Vertex 3-Edge-Connected Cubic Multigraph (`K₄`) -/

/-- Explicit complete graph `K₄` on 4 vertices and 6 edges. -/
def K4 : Multigraph (Fin 4) (Fin 6) where
  a e := match e with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 2
  b e := match e with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 3
  loopless e := by fin_cases e <;> decide

theorem K4_cubic : K4.Cubic := by
  intro v; fin_cases v <;> decide

theorem K4_threeEdgeConnected : K4.KEdgeConnected 3 := by
  intro S ⟨hSne, hSneU⟩
  have hdec : ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ → 3 ≤ (K4.cut S).card := by
    decide
  exact hdec S hSne hSneU

theorem K4_simple : K4.Simple :=
  K4.simple_of_cubic_3ec K4_cubic K4_threeEdgeConnected (by simp)

/-- In a simple graph, every nonempty component of an even subgraph contains at least 3 vertices. -/
lemma three_le_card_nonemptyComp_of_simple {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (H : Multigraph V E) (hS : H.Simple)
    {A : Finset E} (hA : H.EvenSubgraph A) (c : H.Comp A) (hc : c ∈ H.nonemptyComps A) :
    3 ≤ (Finset.univ.filter fun v : V => Quotient.mk (H.compSetoid A) v = c).card := by
  rcases (mem_filter.mp hc).2 with ⟨e₁, he₁A, rfl⟩
  let v := H.a e₁
  have hstar_pos : 0 < (H.starAt v ∩ A).card :=
    card_pos.mpr ⟨e₁, mem_inter.mpr ⟨(H.mem_starAt v e₁).mpr (Or.inl rfl), he₁A⟩⟩
  have hstar_ge2 : 2 ≤ (H.starAt v ∩ A).card := by
    rcases hA v with ⟨k, hk⟩; omega
  have her_pos : 0 < ((H.starAt v ∩ A).erase e₁).card := by
    rw [card_erase_of_mem (mem_inter.mpr ⟨(H.mem_starAt v e₁).mpr (Or.inl rfl), he₁A⟩)]
    omega
  obtain ⟨e₂, he₂_er⟩ := card_pos.mp her_pos
  obtain ⟨he21, he₂_mem⟩ := mem_erase.mp he₂_er
  obtain ⟨he₂star, he₂A⟩ := mem_inter.mp he₂_mem
  let w₁ := H.b e₁
  let w₂ := if H.a e₂ = v then H.b e₂ else H.a e₂
  have hvw1 : v ≠ w₁ := H.loopless e₁
  have hvw2 : v ≠ w₂ := by
    dsimp only [w₂]; split_ifs with h
    · exact fun h' => H.loopless e₂ (h.trans h')
    · exact Ne.symm h
  have hw12 : w₁ ≠ w₂ := by
    intro heq
    apply he21
    apply hS e₂ e₁
    have hpair₂ : ({H.a e₂, H.b e₂} : Finset V) = {v, w₂} := by
      dsimp only [w₂]
      split_ifs with h
      · rw [h]
      · have hb : H.b e₂ = v := ((H.mem_starAt v e₂).mp he₂star).resolve_left h
        rw [hb, Finset.pair_comm]
    rw [hpair₂, ← heq]
  have hsub : ({v, w₁, w₂} : Finset V) ⊆
      Finset.univ.filter fun x : V => Quotient.mk (H.compSetoid A) x = Quotient.mk (H.compSetoid A) v := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, Quotient.sound ?_⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact H.reach_refl A v
    · rcases mem_insert.mp hx with rfl | hx
      · exact Relation.ReflTransGen.single ⟨e₁, he₁A, Or.inr ⟨rfl, rfl⟩⟩
      · rw [mem_singleton.mp hx]
        dsimp only [w₂]
        split_ifs with h
        · exact Relation.ReflTransGen.single ⟨e₂, he₂A, Or.inr ⟨h, rfl⟩⟩
        · have hb : H.b e₂ = v := ((H.mem_starAt v e₂).mp he₂star).resolve_left h
          exact Relation.ReflTransGen.single ⟨e₂, he₂A, Or.inl ⟨rfl, hb⟩⟩
  have hcard3 : ({v, w₁, w₂} : Finset V).card = 3 := by
    have h1 : v ∉ ({w₁, w₂} : Finset V) := by simp [hvw1, hvw2]
    have h2 : w₁ ∉ ({w₂} : Finset V) := by simp [hw12]
    rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_singleton]
  calc 3 = ({v, w₁, w₂} : Finset V).card := hcard3.symm
    _ ≤ _ := card_le_card hsub

/-- Every loopless 3-edge-connected cubic multigraph on 4 vertices (`K₄`) satisfies `C0` with exact equality! -/
theorem satisfiesC0_of_card_eq_four {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (H : Multigraph V E)
    (hV : Fintype.card V = 4) (hC : H.Cubic) (h3 : H.KEdgeConnected 3) :
    H.SatisfiesC0 := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hS : H.Simple := H.simple_of_cubic_3ec hC h3 (by omega)
  have hE : Fintype.card E = 6 := by have := H.cubic_edge_count hC; omega
  have hconn : H.Connected := H.connected_of_kEdgeConnected (by omega) h3
  have hCcard : H.cycleSpace.card = 8 := by
    have h := H.card_cycleSpace_mul_pow hconn
    rw [hV, hE] at h
    norm_num at h
    omega
  -- Every nonempty `A ∈ H.cycleSpace` has `H.cPlus A = 1`:
  -- each nonempty component has ≥ 3 vertices, so 2 nonempty components would need ≥ 6 > 4 vertices!
  have hcPlus_ne : ∀ A ∈ H.cycleSpace, A ≠ ∅ → H.cPlus A = 1 := by
    intro A hA hAne
    obtain ⟨e, heA⟩ := Finset.ne_empty_iff_nonempty.mp hAne
    have hpos : 1 ≤ H.cPlus A :=
      card_pos.mpr ⟨Quotient.mk (H.compSetoid A) (H.a e), mem_filter.mpr ⟨mem_univ _, e, heA, rfl⟩⟩
    have hle1 : H.cPlus A ≤ 1 := by
      have hfib_sum : 3 * H.cPlus A ≤ Fintype.card V := by
        let fib (c : H.Comp A) : Finset V :=
          Finset.univ.filter fun v => Quotient.mk (H.compSetoid A) v = c
        have hdisj : Set.PairwiseDisjoint (H.nonemptyComps A : Set (H.Comp A)) fib := by
          intro c₁ _ c₂ _ hne
          change Disjoint (fib c₁) (fib c₂)
          rw [Finset.disjoint_left]
          intro v h1 h2
          exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        calc 3 * H.cPlus A = ∑ _c ∈ H.nonemptyComps A, 3 := by simp [cPlus, mul_comm]
          _ ≤ ∑ c ∈ H.nonemptyComps A, (fib c).card :=
              sum_le_sum fun c hc => three_le_card_nonemptyComp_of_simple H hS (mem_filter.mp hA).2 c hc
          _ = ((H.nonemptyComps A).biUnion fib).card := (card_biUnion hdisj).symm
          _ ≤ Fintype.card V := card_le_univ _
      omega
    omega
  have hsum : ∑ A ∈ H.cycleSpace, H.cPlus A = 7 := by
    rw [← add_sum_erase _ _ H.empty_mem_cycleSpace, H.cPlus_empty, zero_add]
    calc ∑ A ∈ H.cycleSpace.erase ∅, H.cPlus A
        = ∑ _A ∈ H.cycleSpace.erase ∅, 1 :=
          sum_congr rfl fun A hA => hcPlus_ne A (mem_erase.mp hA).2 (mem_erase.mp hA).1
      _ = (H.cycleSpace.erase ∅).card := by simp
      _ = 7 := by rw [card_erase_of_mem H.empty_mem_cycleSpace, hCcard]
  unfold SatisfiesC0
  rw [hsum, hV, hCcard]

theorem K4_satisfiesC0 : K4.SatisfiesC0 :=
  satisfiesC0_of_card_eq_four K4 (by simp) K4_cubic K4_threeEdgeConnected

end BaseCases

/-! ## Exact 3-Cut Splicing Recurrence (`C(H) = C(H₁) + C(H₂) - 3/4`) -/

section ThreeCutSplice

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : Multigraph V E)

/-- Contraction map capping the complement of shore `S` into a single vertex `none`. -/
def capMap (S : Finset V) (v : V) : Option {x : V // x ∈ S} :=
  if h : v ∈ S then some ⟨v, h⟩ else none

/-- The capped graph on shore `S` obtained by contracting `Sᶜ` to a single cap vertex `none`. -/
def capShore (S : Finset V) : Multigraph (Option {x : V // x ∈ S}) (H.Crossing (capMap S)) :=
  H.quotient (capMap S)

/-- Every shore of a 3-cut in a 3-edge-connected multigraph is connected! -/
lemma shore_connected_of_three_cut (h3 : H.KEdgeConnected 3) {S : Finset V}
    (hcut3 : (H.cut S).card = 3) :
    ∀ u ∈ S, ∀ v ∈ S, H.reach (H.inside S) u v := by
  intro u hu v hv
  by_contra hnr
  let X : Finset V := S.filter fun w => H.reach (H.inside S) u w
  let Y : Finset V := S \ X
  have hXne : X.Nonempty := ⟨u, mem_filter.mpr ⟨hu, H.reach_refl _ u⟩⟩
  have hYne : Y.Nonempty := ⟨v, mem_sdiff.mpr ⟨hv, fun h => hnr (mem_filter.mp h).2⟩⟩
  have hXprop : Proper X := ⟨hXne, fun hall => (mem_sdiff.mp hYne.choose_spec).2 (hall ▸ mem_univ _)⟩
  have hYprop : Proper Y := ⟨hYne, fun hall =>
    (mem_sdiff.mp (hall ▸ mem_univ u)).2 (mem_filter.mpr ⟨hu, H.reach_refl _ u⟩)⟩
  -- Every edge in `H.cut X` goes to `Sᶜ` (cannot go to `Y`, otherwise `Y` would be reachable from `u` in `inside S`!).
  have hcutX_sub : H.cut X ⊆ H.cut S := by
    intro e he
    have hc := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hsame
    -- Both endpoints are in `S` or both outside `S`. Since one is in `X ⊆ S`, both are in `S`!
    have hbothS : H.a e ∈ S ∧ H.b e ∈ S := by
      have ha_or_hb : H.a e ∈ X ∨ H.b e ∈ X := by tauto
      rcases ha_or_hb with haX | hbX
      · have haS : H.a e ∈ S := (mem_filter.mp haX).1
        exact ⟨haS, hsame.mp haS⟩
      · have hbS : H.b e ∈ S := (mem_filter.mp hbX).1
        exact ⟨hsame.mpr hbS, hbS⟩
    have hins : e ∈ H.inside S := mem_filter.mpr ⟨mem_univ _, hbothS⟩
    apply hc
    constructor
    · intro haX
      exact mem_filter.mpr ⟨hbothS.2,
        H.reach_trans (mem_filter.mp haX).2 (Relation.ReflTransGen.single ⟨e, hins, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · intro hbX
      exact mem_filter.mpr ⟨hbothS.1,
        H.reach_trans (mem_filter.mp hbX).2 (Relation.ReflTransGen.single ⟨e, hins, Or.inr ⟨rfl, rfl⟩⟩)⟩
  have hcutY_sub : H.cut Y ⊆ H.cut S := by
    intro e he
    have hc := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hsame
    have hbothS : H.a e ∈ S ∧ H.b e ∈ S := by
      have ha_or_hb : H.a e ∈ Y ∨ H.b e ∈ Y := by tauto
      rcases ha_or_hb with haY | hbY
      · have haS : H.a e ∈ S := (mem_sdiff.mp haY).1
        exact ⟨haS, hsame.mp haS⟩
      · have hbS : H.b e ∈ S := (mem_sdiff.mp hbY).1
        exact ⟨hsame.mpr hbS, hbS⟩
    have hins : e ∈ H.inside S := mem_filter.mpr ⟨mem_univ _, hbothS⟩
    apply hc
    constructor
    · intro haY
      refine mem_sdiff.mpr ⟨hbothS.2, fun hbX => (mem_sdiff.mp haY).2 ?_⟩
      exact mem_filter.mpr ⟨hbothS.1,
        H.reach_trans (mem_filter.mp hbX).2 (Relation.ReflTransGen.single ⟨e, hins, Or.inr ⟨rfl, rfl⟩⟩)⟩
    · intro hbY
      refine mem_sdiff.mpr ⟨hbothS.1, fun haX => (mem_sdiff.mp hbY).2 ?_⟩
      exact mem_filter.mpr ⟨hbothS.2,
        H.reach_trans (mem_filter.mp haX).2 (Relation.ReflTransGen.single ⟨e, hins, Or.inl ⟨rfl, rfl⟩⟩)⟩
  have hdisj : Disjoint (H.cut X) (H.cut Y) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hcutS := (mem_filter.mp (hcutX_sub h1)).2
    have hc1 := (mem_filter.mp h1).2
    have hc2 := (mem_filter.mp h2).2
    by_cases haS : H.a e ∈ S
    · have hbS : H.b e ∉ S := fun hb => hcutS (iff_of_true haS hb)
      have hbX : H.b e ∉ X := fun h => hbS (mem_filter.mp h).1
      have hbY : H.b e ∉ Y := fun h => hbS (mem_sdiff.mp h).1
      have haX : H.a e ∈ X := by tauto
      have haY : H.a e ∈ Y := by tauto
      exact (mem_sdiff.mp haY).2 haX
    · have hbS : H.b e ∈ S := by tauto
      have haX : H.a e ∉ X := fun h => haS (mem_filter.mp h).1
      have haY : H.a e ∉ Y := fun h => haS (mem_sdiff.mp h).1
      have hbX : H.b e ∈ X := by tauto
      have hbY : H.b e ∈ Y := by tauto
      exact (mem_sdiff.mp hbY).2 hbX
  have hle : (H.cut X).card + (H.cut Y).card ≤ (H.cut S).card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hcutX_sub hcutY_sub)
  have hX3 := h3 X hXprop
  have hY3 := h3 Y hYprop
  omega

lemma capMap_connectedParts (h3 : H.KEdgeConnected 3) {S : Finset V}
    (hS : Proper S) (hcut3 : (H.cut S).card = 3) :
    H.ConnectedParts (capMap S) := by
  have hSc_ne : Sᶜ.Nonempty := by
    by_contra h
    have h0 : Sᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    exact hS.2 (by simpa using congrArg Compl.compl h0)
  refine ⟨fun o => ?_, fun o u hu v hv => ?_⟩
  · cases o with
    | none =>
      obtain ⟨w, hw⟩ := hSc_ne
      exact ⟨w, by simp [capMap, mem_compl.mp hw]⟩
    | some x => exact ⟨x.1, by simp [capMap, x.2]⟩
  · cases o with
    | none =>
      have hfib : H.fiber (capMap S) none = Sᶜ := by
        ext x
        rw [fiber, mem_filter]
        simp only [mem_univ, true_and, mem_compl, capMap]
        split_ifs with hx <;> simp [hx]
      rw [hfib] at hu hv ⊢
      exact H.shore_connected_of_three_cut h3 (by rwa [H.cut_compl]) u hu v hv
    | some x =>
      have hfib : H.fiber (capMap S) (some x) = {x.1} := by
        ext y
        rw [fiber, mem_filter]
        simp only [mem_univ, true_and, mem_singleton, capMap]
        split_ifs with hy
        · simp [Subtype.ext_iff]
        · exact ⟨fun h => (by cases h), fun h => absurd (h ▸ x.2) hy⟩
      rw [hfib] at hu hv
      rw [mem_singleton.mp hu, mem_singleton.mp hv]
      exact H.reach_refl _ _

lemma capShore_cubic (hC : H.Cubic) {S : Finset V} (hcut3 : (H.cut S).card = 3) :
    (H.capShore S).Cubic := by
  intro o
  unfold deg starAt capShore
  rw [H.cut_quotient_card (capMap S) {o}]
  cases o with
  | none =>
    have hfilt : (Finset.univ.filter fun v : V => capMap S v ∈ ({none} : Finset _)) = Sᶜ := by
      ext v
      rw [mem_filter]
      simp only [mem_univ, true_and, mem_singleton, mem_compl, capMap]
      split_ifs with hv <;> simp [hv]
    rw [hfilt, H.cut_compl, hcut3]
  | some x =>
    have hfilt : (Finset.univ.filter fun v : V => capMap S v ∈ ({some x} : Finset _)) = {x.1} := by
      ext v
      rw [mem_filter]
      simp only [mem_univ, true_and, mem_singleton, capMap]
      split_ifs with hv
      · simp [Subtype.ext_iff]
      · exact ⟨fun h => (by cases h), fun h => absurd (h ▸ x.2) hv⟩
    rw [hfilt]; exact hC x.1

lemma capShore_threeEdgeConnected (h3 : H.KEdgeConnected 3) {S : Finset V}
    (hS : Proper S) (hcut3 : (H.cut S).card = 3) :
    (H.capShore S).KEdgeConnected 3 :=
  H.quotient_kEdgeConnected (H.capMap_connectedParts h3 hS hcut3).surj h3

/-- Helper: `κ` of a disjoint union of two edge-disconnected shores `S` and `Sᶜ` equals the sum of their `κ`'s! -/
lemma κ_split_disjoint_shores (S : Finset V) {A : Finset E} (hno : H.cut S ∩ A = ∅) :
    H.κ A =
      ((H.capShore S).deleteCap none).κ ((H.capShore S).innerEdges none (H.proj (capMap S) A)) +
      ((H.capShore Sᶜ).deleteCap none).κ ((H.capShore Sᶜ).innerEdges none (H.proj (capMap Sᶜ) A)) := by
  let H₁ := H.capShore S
  let H₂ := H.capShore Sᶜ
  let A₁ := H.proj (capMap S) A
  let A₂ := H.proj (capMap Sᶜ) A
  let G₁ := H₁.deleteCap none
  let G₂ := H₂.deleteCap none
  let B₁ := H₁.innerEdges none A₁
  let B₂ := H₂.innerEdges none A₂
  -- Every vertex `v : V` maps to `Sum.inl ⟨some ⟨v, hv⟩, _⟩` if `v ∈ S`, else `Sum.inr ⟨some ⟨v, hv⟩, _⟩`.
  let emb₁ (x : {v : V // v ∈ S}) : InnerV (none : Option {v : V // v ∈ S}) := ⟨some x, by simp⟩
  let emb₂ (x : {v : V // v ∈ Sᶜ}) : InnerV (none : Option {v : V // v ∈ Sᶜ}) := ⟨some x, by simp⟩
  -- Check that no edge of `A` crosses `S`.
  have hstay : ∀ {u v : V}, H.reach A u v → (u ∈ S ↔ v ∈ S) := by
    intro u v h
    induction h with
    | refl => rfl
    | @tail y z _ hyz ih =>
      rw [ih]
      rcases hyz with ⟨e, heA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · by_contra hne
        have : e ∈ H.cut S ∩ A := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne⟩, heA⟩
        rw [hno] at this; exact notMem_empty e this
      · by_contra hne
        have : e ∈ H.cut S ∩ A := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun h => hne h.symm⟩, heA⟩
        rw [hno] at this; exact notMem_empty e this
  -- Equivalence of reachability inside `S` with `G₁.reach B₁` (and inside `Sᶜ` with `G₂.reach B₂`).
  have hreach_in : ∀ (T : Finset V) (hnoT : H.cut T ∩ A = ∅) (x y : {v : V // v ∈ T}),
      H.reach A x.1 y.1 ↔
        ((H.capShore T).deleteCap none).reach
          ((H.capShore T).innerEdges none (H.proj (capMap T) A))
          ⟨some x, by simp⟩ ⟨some y, by simp⟩ := by
    intro T hnoT x y
    have hstayT : ∀ {u v : V}, H.reach A u v → (u ∈ T ↔ v ∈ T) := by
      intro u v h
      induction h with
      | refl => rfl
      | @tail y z _ hyz ih =>
        rw [ih]
        rcases hyz with ⟨e, heA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · by_contra hne
          have : e ∈ H.cut T ∩ A := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne⟩, heA⟩
          rw [hnoT] at this; exact notMem_empty e this
        · by_contra hne
          have : e ∈ H.cut T ∩ A := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun h => hne h.symm⟩, heA⟩
          rw [hnoT] at this; exact notMem_empty e this
    have hadjT : ∀ (u w : {v : V // v ∈ T}),
        H.adjIn A u.1 w.1 ↔
          ((H.capShore T).deleteCap none).adjIn
            ((H.capShore T).innerEdges none (H.proj (capMap T) A))
            ⟨some u, by simp⟩ ⟨some w, by simp⟩ := by
      intro u w
      constructor
      · rintro ⟨e, heA, hpair⟩
        have hcross : capMap T (H.a e) ≠ capMap T (H.b e) := by
          rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · simp only [capMap, ha, hb, u.2, w.2, ↓reduceDIte, ne_eq, Option.some.injEq, Subtype.mk.injEq]
            exact fun h => H.loopless e (ha.trans (h.trans hb.symm))
          · simp only [capMap, ha, hb, u.2, w.2, ↓reduceDIte, ne_eq, Option.some.injEq, Subtype.mk.injEq]
            exact fun h => H.loopless e (ha.trans (h.trans hb.symm))
        have hnotstar : (⟨e, hcross⟩ : H.Crossing (capMap T)) ∉ (H.capShore T).starAt none := by
          rw [(H.capShore T).mem_starAt]
          rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            simp [capShore, quotient, capMap, ha, hb, u.2, w.2]
        refine ⟨⟨⟨e, hcross⟩, hnotstar⟩,
          mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, heA⟩⟩, ?_⟩
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;>
            simp [deleteCap, capShore, quotient, capMap, ha, hb, u.2, w.2]
        · right; refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;>
            simp [deleteCap, capShore, quotient, capMap, ha, hb, u.2, w.2]
      · rintro ⟨e, he, hpair⟩
        have heA : e.1.1 ∈ A := (mem_filter.mp (mem_filter.mp he).2).2
        have hnotstar := e.2
        have haT : H.a e.1.1 ∈ T := by
          by_contra hna
          apply hnotstar
          rw [(H.capShore T).mem_starAt]
          left; simp [capShore, quotient, capMap, hna]
        have hbT : H.b e.1.1 ∈ T := by
          by_contra hnb
          apply hnotstar
          rw [(H.capShore T).mem_starAt]
          right; simp [capShore, quotient, capMap, hnb]
        refine ⟨e.1.1, heA, ?_⟩
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have h1' := congrArg Subtype.val h1
          have h2' := congrArg Subtype.val h2
          simp [deleteCap, capShore, quotient, capMap, haT, hbT] at h1' h2'
          exact ⟨congrArg Subtype.val h1', congrArg Subtype.val h2'⟩
        · right
          have h1' := congrArg Subtype.val h1
          have h2' := congrArg Subtype.val h2
          simp [deleteCap, capShore, quotient, capMap, haT, hbT] at h1' h2'
          exact ⟨congrArg Subtype.val h1', congrArg Subtype.val h2'⟩
    constructor
    · intro h
      suffices ∀ z : V, H.reach A x.1 z → ∀ hz : z ∈ T,
          ((H.capShore T).deleteCap none).reach
            ((H.capShore T).innerEdges none (H.proj (capMap T) A))
            ⟨some x, by simp⟩ ⟨some ⟨z, hz⟩, by simp⟩ from this y.1 h y.2
      intro z hrz
      induction hrz with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail p q hpq hqp ih =>
        intro hqT
        have hpT : p ∈ T := (hstayT hpq).mp x.2
        exact Relation.ReflTransGen.trans (ih hpT)
          (Relation.ReflTransGen.single ((hadjT ⟨p, hpT⟩ ⟨q, hqT⟩).mp hqp))
    · intro h
      suffices ∀ {a b : InnerV (none : Option {v : V // v ∈ T})},
          ((H.capShore T).deleteCap none).reach
            ((H.capShore T).innerEdges none (H.proj (capMap T) A)) a b →
          ∀ u w : {v : V // v ∈ T}, (⟨some u, by simp⟩ : InnerV _) = a →
            (⟨some w, by simp⟩ : InnerV _) = b → H.reach A u.1 w.1 from
        this h x y rfl rfl
      intro a b hab
      induction hab with
      | refl =>
        intro u w hu hw
        have huw : u = w := Option.some.inj (congrArg Subtype.val (hu.trans hw.symm))
        rw [huw]; exact H.reach_refl A _
      | @tail c d _ hcd ih =>
        intro u w hu hw
        rcases c with ⟨oc, hoc⟩
        cases oc with
        | none => exact absurd rfl hoc
        | some z =>
          exact H.reach_trans (ih u z hu rfl)
            (Relation.ReflTransGen.single ((hadjT z w).mpr (hw ▸ hcd)))
  -- Bijection `H.Comp A ≃ G₁.Comp B₁ ⊕ G₂.Comp B₂`!
  let φ : G₁.Comp B₁ ⊕ G₂.Comp B₂ → H.Comp A := fun s =>
    match s with
    | Sum.inl c => Quotient.lift
        (fun a => match a with
          | ⟨none, ha⟩ => absurd rfl ha
          | ⟨some x, _⟩ => Quotient.mk (H.compSetoid A) x.1)
        (fun a b hab => by
          rcases a with ⟨oa, hoa⟩; rcases b with ⟨ob, hob⟩
          cases oa with
          | none => exact absurd rfl hoa
          | some x =>
            cases ob with
            | none => exact absurd rfl hob
            | some y => exact Quotient.sound ((hreach_in S hno x y).mpr hab)) c
    | Sum.inr c => Quotient.lift
        (fun a => match a with
          | ⟨none, ha⟩ => absurd rfl ha
          | ⟨some x, _⟩ => Quotient.mk (H.compSetoid A) x.1)
        (fun a b hab => by
          rcases a with ⟨oa, hoa⟩; rcases b with ⟨ob, hob⟩
          cases oa with
          | none => exact absurd rfl hoa
          | some x =>
            cases ob with
            | none => exact absurd rfl hob
            | some y => exact Quotient.sound ((hreach_in Sᶜ (by rwa [H.cut_compl]) x y).mpr hab)) c
  have hbij : Function.Bijective φ := by
    constructor
    · intro s₁ s₂ h
      cases s₁ with
      | inl c₁ =>
        obtain ⟨⟨o₁, ho₁⟩, rfl⟩ := Quotient.exists_rep c₁
        cases o₁ with
        | none => exact absurd rfl ho₁
        | some x₁ =>
          cases s₂ with
          | inl c₂ =>
            obtain ⟨⟨o₂, ho₂⟩, rfl⟩ := Quotient.exists_rep c₂
            cases o₂ with
            | none => exact absurd rfl ho₂
            | some x₂ =>
              exact congrArg Sum.inl (Quotient.sound ((hreach_in S hno x₁ x₂).mp (Quotient.exact h)))
          | inr c₂ =>
            obtain ⟨⟨o₂, ho₂⟩, rfl⟩ := Quotient.exists_rep c₂
            cases o₂ with
            | none => exact absurd rfl ho₂
            | some x₂ =>
              have hmem := (hstay (Quotient.exact h)).mp x₁.2
              exact absurd hmem (mem_compl.mp x₂.2)
      | inr c₁ =>
        obtain ⟨⟨o₁, ho₁⟩, rfl⟩ := Quotient.exists_rep c₁
        cases o₁ with
        | none => exact absurd rfl ho₁
        | some x₁ =>
          cases s₂ with
          | inl c₂ =>
            obtain ⟨⟨o₂, ho₂⟩, rfl⟩ := Quotient.exists_rep c₂
            cases o₂ with
            | none => exact absurd rfl ho₂
            | some x₂ =>
              have hmem := (hstay (Quotient.exact h)).mpr x₂.2
              exact absurd hmem (mem_compl.mp x₁.2)
          | inr c₂ =>
            obtain ⟨⟨o₂, ho₂⟩, rfl⟩ := Quotient.exists_rep c₂
            cases o₂ with
            | none => exact absurd rfl ho₂
            | some x₂ =>
              exact congrArg Sum.inr
                (Quotient.sound ((hreach_in Sᶜ (by rwa [H.cut_compl]) x₁ x₂).mp (Quotient.exact h)))
    · intro d
      obtain ⟨v, rfl⟩ := Quotient.exists_rep d
      by_cases hv : v ∈ S
      · exact ⟨Sum.inl (Quotient.mk _ ⟨some ⟨v, hv⟩, by simp⟩), rfl⟩
      · exact ⟨Sum.inr (Quotient.mk _ ⟨some ⟨v, mem_compl.mpr hv⟩, by simp⟩), rfl⟩
  unfold κ
  rw [← Fintype.card_of_bijective hbij, Fintype.card_sum]

/-- **Pointwise 3-Cut Splicing Identity**:
For EVERY even subgraph `A ∈ H.cycleSpace` and ANY 3-cut `S` of a 3-edge-connected cubic `H`:
  `H.cPlus A + (if H.cut S ∩ A = ∅ then 0 else 1) = (H.capShore S).cPlus A₁ + (H.capShore Sᶜ).cPlus A₂`. -/
theorem cPlus_three_cut_pointwise (hC : H.Cubic) (_h3 : H.KEdgeConnected 3)
    {S : Finset V} (hS : Proper S) (hcut3 : (H.cut S).card = 3)
    {A : Finset E} (hA : H.EvenSubgraph A) :
    H.cPlus A + (if H.cut S ∩ A = ∅ then 0 else 1) =
      (H.capShore S).cPlus (H.proj (capMap S) A) +
      (H.capShore Sᶜ).cPlus (H.proj (capMap Sᶜ) A) := by
  let H₁ := H.capShore S
  let H₂ := H.capShore Sᶜ
  let A₁ := H.proj (capMap S) A
  let A₂ := H.proj (capMap Sᶜ) A
  have hA₁ : H₁.EvenSubgraph A₁ := H.proj_evenSubgraph (capMap S) hA
  have hA₂ : H₂.EvenSubgraph A₂ := H.proj_evenSubgraph (capMap Sᶜ) hA
  have hC₁ : H₁.Cubic := H.capShore_cubic hC hcut3
  have hC₂ : H₂.Cubic := H.capShore_cubic hC (by rwa [H.cut_compl])
  -- Helper: star at `some x` in `H₁` has exact same intersection cardinality with `A₁` as in `H`.
  have hstar_some : ∀ (T : Finset V) (x : {v : V // v ∈ T}),
      ((H.capShore T).starAt (some x) ∩ H.proj (capMap T) A).card = (H.starAt x.1 ∩ A).card := by
    intro T x
    have hfib : H.fiber (capMap T) (some x) = {x.1} := by
      ext y
      rw [fiber, mem_filter]
      simp only [mem_univ, true_and, mem_singleton, capMap]
      split_ifs with hy
      · simp [Subtype.ext_iff]
      · exact ⟨fun h => (by cases h), fun h => absurd (h ▸ x.2) hy⟩
    unfold capShore
    rw [H.proj_starAt_card (capMap T) (some x) A, hfib]; rfl
  have hstar_none : ∀ (T : Finset V),
      ((H.capShore T).starAt none ∩ H.proj (capMap T) A).card = (H.cut T ∩ A).card := by
    intro T
    have hfib : H.fiber (capMap T) none = Tᶜ := by
      ext y
      rw [fiber, mem_filter]
      simp only [mem_univ, true_and, mem_compl, capMap]
      split_ifs with hy <;> simp [hy]
    unfold capShore
    rw [H.proj_starAt_card (capMap T) none A, hfib, H.cut_compl]
  -- Count isolated vertices: `H₁.isoCount A₁ + H₂.isoCount A₂ = H.isoCount A + (if cut S ∩ A = ∅ then 2 else 0)`.
  have hiso_rel : H₁.isoCount A₁ + H₂.isoCount A₂ =
      H.isoCount A + (if H.cut S ∩ A = ∅ then 2 else 0) := by
    have hiso_side : ∀ (T : Finset V),
        ((H.capShore T).isoSet (H.proj (capMap T) A)).card =
          (T.filter fun v => H.starAt v ∩ A = ∅).card + (if H.cut T ∩ A = ∅ then 1 else 0) := by
      intro T
      let I_T := (H.capShore T).isoSet (H.proj (capMap T) A)
      have hcard_er : (I_T.erase none).card = (T.filter fun v => H.starAt v ∩ A = ∅).card := by
        refine Finset.card_bij (fun o ho => match o with
          | none => absurd rfl (mem_erase.mp ho).1
          | some x => x.1) ?_ ?_ ?_
        · intro o ho
          cases o with
          | none => exact absurd rfl (mem_erase.mp ho).1
          | some x =>
            have h0 : ((H.capShore T).starAt (some x) ∩ H.proj (capMap T) A).card = 0 :=
              card_eq_zero.mpr (mem_filter.mp (mem_erase.mp ho).2).2
            rw [hstar_some T x, card_eq_zero] at h0
            exact mem_filter.mpr ⟨x.2, h0⟩
        · intro o₁ ho₁ o₂ ho₂ heq
          cases o₁ with
          | none => exact absurd rfl (mem_erase.mp ho₁).1
          | some x₁ =>
            cases o₂ with
            | none => exact absurd rfl (mem_erase.mp ho₂).1
            | some x₂ => exact congrArg some (Subtype.ext heq)
        · intro v hv
          obtain ⟨hvT, hv0⟩ := mem_filter.mp hv
          refine ⟨some ⟨v, hvT⟩, mem_erase.mpr ⟨by simp, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, rfl⟩
          rw [← card_eq_zero, hstar_some T ⟨v, hvT⟩, card_eq_zero]
          exact hv0
      have hnone_mem : none ∈ I_T ↔ H.cut T ∩ A = ∅ := by
        simp only [I_T, isoSet, mem_filter, mem_univ, true_and, ← card_eq_zero, hstar_none T]
      by_cases h0 : H.cut T ∩ A = ∅
      · have hmem : none ∈ I_T := hnone_mem.mpr h0
        have her := card_erase_of_mem hmem
        have hpos : 0 < I_T.card := card_pos.mpr ⟨none, hmem⟩
        change I_T.card = _
        simp only [h0, ↓reduceIte]; omega
      · have hnmem : none ∉ I_T := mt hnone_mem.mp h0
        rw [erase_eq_of_notMem hnmem] at hcard_er
        change I_T.card = _
        simp only [h0, ↓reduceIte, add_zero]; exact hcard_er
    have hsplit_V : (S.filter fun v => H.starAt v ∩ A = ∅).card +
        (Sᶜ.filter fun v => H.starAt v ∩ A = ∅).card = H.isoCount A := by
      have hd : Disjoint (S.filter fun v => H.starAt v ∩ A = ∅) (Sᶜ.filter fun v => H.starAt v ∩ A = ∅) := by
        rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_compl.mp (mem_filter.mp h2).1) (mem_filter.mp h1).1
      have hu : (S.filter fun v => H.starAt v ∩ A = ∅) ∪ (Sᶜ.filter fun v => H.starAt v ∩ A = ∅) = H.isoSet A := by
        ext v; simp only [mem_union, mem_filter, mem_compl, isoSet, mem_univ, true_and]; tauto
      rw [← card_union_of_disjoint hd, hu]; rfl
    have h1 := hiso_side S
    have h2 := hiso_side Sᶜ
    rw [H.cut_compl] at h2
    change ((H.capShore S).isoSet (H.proj (capMap S) A)).card +
           ((H.capShore Sᶜ).isoSet (H.proj (capMap Sᶜ) A)).card =
           H.isoCount A + (if H.cut S ∩ A = ∅ then 2 else 0)
    by_cases h0 : H.cut S ∩ A = ∅ <;> simp only [h0, ↓reduceIte] at h1 h2 ⊢ <;> omega
  -- Since `(H.cut S ∩ A).card ≤ 3` and is even, it is either `0` or `2`!
  have hle3 : (H.cut S ∩ A).card ≤ 3 := by
    calc (H.cut S ∩ A).card ≤ (H.cut S).card := card_le_card inter_subset_left
      _ = 3 := hcut3
  have hev : Even (H.cut S ∩ A).card := H.even_cut_of_evenSubgraph hA S
  have hcases : (H.cut S ∩ A).card = 0 ∨ (H.cut S ∩ A).card = 2 := by
    rcases hev with ⟨k, hk⟩; omega
  have hκH := H.κ_eq_cPlus_add_isoCount A
  have hκ₁ := H₁.κ_eq_cPlus_add_isoCount A₁
  have hκ₂ := H₂.κ_eq_cPlus_add_isoCount A₂
  rcases hcases with h0 | h2
  · -- Case 0: `H.cut S ∩ A = ∅`.
    have hempty : H.cut S ∩ A = ∅ := card_eq_zero.mp h0
    simp only [hempty, ↓reduceIte, add_zero] at hiso_rel ⊢
    -- Both `H₁` and `H₂` have `none` isolated, so `H₁.κ A₁ = (H₁.deleteCap none).κ + 1`!
    -- Even better: reuse `CapGluing.cap_gluing_identity` with `π_in = id`!
    haveI : Nonempty {x : V // x ∈ S} := ⟨⟨hS.1.choose, hS.1.choose_spec⟩⟩
    have hSc_ne : Sᶜ.Nonempty := by
      by_contra h; exact hS.2 (by simpa using congrArg Compl.compl (Finset.not_nonempty_iff_eq_empty.mp h))
    haveI : Nonempty {x : V // x ∈ Sᶜ} := ⟨⟨hSc_ne.choose, hSc_ne.choose_spec⟩⟩
    have hcap_κ_zero : ∀ (T : Finset V) (hTne : T.Nonempty) (hcutT : (H.cut T).card = 3)
        (hnoT : H.cut T ∩ A = ∅),
        (H.capShore T).κ (H.proj (capMap T) A) =
          ((H.capShore T).deleteCap none).κ ((H.capShore T).innerEdges none (H.proj (capMap T) A)) + 1 := by
      intro T hTne hcutT hnoT
      haveI : Nonempty (InnerV (none : Option {x : V // x ∈ T})) := ⟨⟨some ⟨hTne.choose, hTne.choose_spec⟩, by simp⟩⟩
      let HT := H.capShore T
      let AT := H.proj (capMap T) A
      have hdeg3 : HT.deg none = 3 := H.capShore_cubic hC hcutT none
      have hid := HT.cap_gluing_identity none hdeg3 (id : InnerV none → InnerV none) (H.proj_evenSubgraph (capMap T) hA)
      -- Wait: even simpler! In `HT`, `none` is isolated in `AT`, so `HT.κ AT = (HT.deleteCap none).κ + 1` directly!
      have hnone0 : HT.starAt none ∩ AT = ∅ := card_eq_zero.mp ((hstar_none T).trans (card_eq_zero.mpr hnoT))
      -- Use `HT.quotient (extendCap none id)` vs `HT` and `(HT.deleteCap none).quotient id` vs `HT.deleteCap none`!
      -- Wait: `HT` with `id` is directly isomorphic, or just build the 10-line bijection `Option ((HT.deleteCap none).Comp _) ≃ HT.Comp AT`!
      have hreach_in : ∀ (a b : InnerV (none : Option {x : V // x ∈ T})),
          HT.reach AT a.1 b.1 ↔ (HT.deleteCap none).reach (HT.innerEdges none AT) a b := by
        intro a b
        constructor
        · intro h
          suffices ∀ z : Option {x : V // x ∈ T}, HT.reach AT a.1 z →
              ∀ hz : z ≠ none, (HT.deleteCap none).reach (HT.innerEdges none AT) a ⟨z, hz⟩ from
            this b.1 h b.2
          intro z hrz
          induction hrz with
          | refl => intro _; exact Relation.ReflTransGen.refl
          | @tail y z _ hzy ih =>
            intro hz
            rcases hzy with ⟨e, heAT, hpair⟩
            have he_ns : e ∉ HT.starAt none := fun hs =>
              notMem_empty e (hnone0 ▸ mem_inter.mpr ⟨hs, heAT⟩)
            have hy_ne : y ≠ none := by
              intro hy0; subst hy0
              rcases hpair with ⟨ha, _⟩ | ⟨_, hb⟩
              · exact he_ns ((HT.mem_starAt none e).mpr (Or.inl ha))
              · exact he_ns ((HT.mem_starAt none e).mpr (Or.inr hb))
            refine Relation.ReflTransGen.trans (ih hy_ne) (Relation.ReflTransGen.single ?_)
            refine ⟨⟨e, he_ns⟩, mem_filter.mpr ⟨mem_univ _, heAT⟩, ?_⟩
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
            · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        · intro h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | @tail y z _ hzy ih =>
            refine Relation.ReflTransGen.trans ih ?_
            rcases hzy with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact Relation.ReflTransGen.single
                ⟨e.1, (mem_filter.mp he).2, Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
            · exact Relation.ReflTransGen.single
                ⟨e.1, (mem_filter.mp he).2, Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
      let φ : Option ((HT.deleteCap none).Comp (HT.innerEdges none AT)) → HT.Comp AT := fun o =>
        match o with
        | none => Quotient.mk (HT.compSetoid AT) none
        | some c => Quotient.lift (fun a => Quotient.mk (HT.compSetoid AT) a.1)
            (fun _ _ h => Quotient.sound ((hreach_in _ _).mpr h)) c
      have hnone_iso : (none : Option {x : V // x ∈ T}) ∈ HT.isoSet AT :=
        mem_filter.mpr ⟨mem_univ _, hnone0⟩
      have hbij : Function.Bijective φ := by
        constructor
        · intro o₁ o₂ h
          cases o₁ with
          | none =>
            cases o₂ with
            | none => rfl
            | some c₂ =>
              obtain ⟨a₂, rfl⟩ := Quotient.exists_rep c₂
              exact absurd (HT.reach_eq_of_mem_isoSet hnone_iso (Quotient.exact h)) a₂.2.symm
          | some c₁ =>
            cases o₂ with
            | none =>
              obtain ⟨a₁, rfl⟩ := Quotient.exists_rep c₁
              exact absurd (HT.reach_eq_of_mem_isoSet hnone_iso (HT.reach_symm (Quotient.exact h))) a₁.2.symm
            | some c₂ =>
              obtain ⟨a₁, rfl⟩ := Quotient.exists_rep c₁
              obtain ⟨a₂, rfl⟩ := Quotient.exists_rep c₂
              exact congrArg some (Quotient.sound ((hreach_in a₁ a₂).mp (Quotient.exact h)))
        · intro d
          obtain ⟨o, rfl⟩ := Quotient.exists_rep d
          by_cases ho : o = none
          · subst ho; exact ⟨none, rfl⟩
          · exact ⟨some (Quotient.mk _ ⟨o, ho⟩), rfl⟩
      unfold κ
      rw [← Fintype.card_of_bijective hbij, Fintype.card_option]
    have h1 := hcap_κ_zero S hS.1 hcut3 hempty
    have h2 := hcap_κ_zero Sᶜ hSc_ne (by rwa [H.cut_compl]) (by rwa [H.cut_compl])
    have hsplit := H.κ_split_disjoint_shores S hempty
    change H.cPlus A = H₁.cPlus A₁ + H₂.cPlus A₂
    change H₁.κ A₁ = _ at h1
    change H₂.κ A₂ = _ at h2
    omega
  · -- Case 2: `(H.cut S ∩ A).card = 2`.
    have hne : H.cut S ∩ A ≠ ∅ := by intro h; rw [h, card_empty] at h2; omega
    simp only [hne, ↓reduceIte] at hiso_rel ⊢
    obtain ⟨e₁, e₂, he12, hpair⟩ := Finset.card_eq_two.mp h2
    let A0 := A \ H.cut S
    have hA0_no : H.cut S ∩ A0 = ∅ := by ext e; simp [A0]
    have he1_mem : e₁ ∈ H.cut S ∩ A := hpair ▸ mem_insert_self e₁ {e₂}
    have he2_mem : e₂ ∈ H.cut S ∩ A := hpair ▸ mem_insert_of_mem (mem_singleton_self e₂)
    have hA_eq : A = insert e₂ (insert e₁ A0) := by
      ext e
      simp only [A0, mem_insert, mem_sdiff]
      constructor
      · intro heA
        by_cases hc : e ∈ H.cut S
        · have : e ∈ ({e₁, e₂} : Finset E) := hpair ▸ mem_inter.mpr ⟨hc, heA⟩
          rcases mem_insert.mp this with rfl | h2'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (mem_singleton.mp h2')
        · exact Or.inr (Or.inr ⟨heA, hc⟩)
      · rintro (rfl | rfl | ⟨heA, _⟩)
        · exact (mem_inter.mp he2_mem).2
        · exact (mem_inter.mp he1_mem).2
        · exact heA
    -- First: `H.κ A0 = (H₁.deleteCap none).κ B₁ + (H₂.deleteCap none).κ B₂` (since `B₁ = innerEdges none (proj A0)`!).
    have hB_eq : ∀ (T : Finset V) (hcutT : H.cut T = H.cut S),
        (H.capShore T).innerEdges none (H.proj (capMap T) A) =
          (H.capShore T).innerEdges none (H.proj (capMap T) A0) := by
      intro T hcutT
      ext e
      simp only [innerEdges, proj, A0, mem_filter, mem_univ, true_and, mem_sdiff]
      have hnotcut : e.1.1 ∉ H.cut T := by
        intro hc
        apply e.2
        rw [(H.capShore T).mem_starAt]
        have hct := (mem_filter.mp hc).2
        by_cases ha : H.a e.1.1 ∈ T
        · have hb : H.b e.1.1 ∉ T := fun hb => hct (iff_of_true ha hb)
          right; simp [capShore, quotient, capMap, hb]
        · left; simp [capShore, quotient, capMap, ha]
      rw [hcutT] at hnotcut
      exact ⟨fun h => ⟨h, hnotcut⟩, fun h => h.1⟩
    -- Second: in `H₁` and `H₂`, `none` has degree 2, so deleting `none` PRESERVES `κ`!
    have hcap_κ_two : ∀ (T : Finset V), (H.cut T ∩ A).card = 2 →
        (H.capShore T).κ (H.proj (capMap T) A) =
          ((H.capShore T).deleteCap none).κ ((H.capShore T).innerEdges none (H.proj (capMap T) A)) := by
      intro T hT2
      let HT := H.capShore T
      let AT := H.proj (capMap T) A
      have hdeg2 : (HT.starAt none ∩ AT).card = 2 := (hstar_none T).trans hT2
      have hEvT : HT.EvenSubgraph AT := H.proj_evenSubgraph (capMap T) hA
      have hnone_adj : ∃ a₀ : InnerV (none : Option {x : V // x ∈ T}), HT.reach AT none a₀.1 := by
        obtain ⟨e, he⟩ := card_pos.mp (show 0 < (HT.starAt none ∩ AT).card by omega)
        obtain ⟨hstar, heAT⟩ := mem_inter.mp he
        rcases (HT.mem_starAt none e).mp hstar with ha | hb
        · exact ⟨⟨HT.b e, fun h => HT.loopless e (ha.trans h.symm)⟩,
            Relation.ReflTransGen.single ⟨e, heAT, Or.inl ⟨ha, rfl⟩⟩⟩
        · exact ⟨⟨HT.a e, fun h => HT.loopless e (h.trans hb.symm)⟩,
            Relation.ReflTransGen.single ⟨e, heAT, Or.inr ⟨rfl, hb⟩⟩⟩
      let φ : (HT.deleteCap none).Comp (HT.innerEdges none AT) → HT.Comp AT :=
        Quotient.lift (fun a => Quotient.mk (HT.compSetoid AT) a.1)
          (fun a b h => Quotient.sound ((HT.reach_deleteCap_iff_of_deg_two none hEvT hdeg2 a b).mp h))
      have hbij : Function.Bijective φ := by
        constructor
        · intro c₁ c₂ h
          obtain ⟨a₁, rfl⟩ := Quotient.exists_rep c₁
          obtain ⟨a₂, rfl⟩ := Quotient.exists_rep c₂
          exact Quotient.sound ((HT.reach_deleteCap_iff_of_deg_two none hEvT hdeg2 a₁ a₂).mpr (Quotient.exact h))
        · intro d
          obtain ⟨o, rfl⟩ := Quotient.exists_rep d
          by_cases ho : o = none
          · subst ho
            obtain ⟨a₀, ha₀⟩ := hnone_adj
            exact ⟨Quotient.mk _ a₀, Quotient.sound (HT.reach_symm ha₀)⟩
          · exact ⟨Quotient.mk _ ⟨o, ho⟩, rfl⟩
      unfold κ
      exact (Fintype.card_of_bijective hbij).symm
    have hκA0 : H.κ A0 = H₁.κ A₁ + H₂.κ A₂ := by
      rw [H.κ_split_disjoint_shores S hA0_no,
        ← hB_eq S rfl, ← hB_eq Sᶜ (H.cut_compl S),
        ← hcap_κ_two S h2, ← hcap_κ_two Sᶜ (by rwa [H.cut_compl])]
    -- Third: adding `e₁` to `A0` drops `κ` by 1 (endpoints on opposite sides of `S`!).
    have he1_not_reach : ¬ H.reach A0 (H.a e₁) (H.b e₁) := by
      intro hr
      have hstay : ∀ {u v : V}, H.reach A0 u v → (u ∈ S ↔ v ∈ S) := by
        intro u v h
        induction h with
        | refl => rfl
        | @tail y z _ hyz ih =>
          rw [ih]
          rcases hyz with ⟨e, he0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · by_contra hne
            have : e ∈ H.cut S ∩ A0 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne⟩, he0⟩
            rw [hA0_no] at this; exact notMem_empty e this
          · by_contra hne
            have : e ∈ H.cut S ∩ A0 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun h => hne h.symm⟩, he0⟩
            rw [hA0_no] at this; exact notMem_empty e this
      exact (mem_filter.mp (mem_inter.mp he1_mem).1).2 (hstay hr)
    have hκ_step1 : H.κ (insert e₁ A0) + 1 = H.κ A0 :=
      H.κ_insert_add_one_of_not_reach he1_not_reach
    -- Fourth: adding `e₂` to `insert e₁ A0` DOES NOT CHANGE `κ`!
    -- Because in `H₁`, `e₁` and `e₂` both hit `none`, so their `S`-endpoints are connected in `H₁ - none` (= inside `A0`!),
    -- and symmetrically their `Sᶜ`-endpoints are connected in `H₂ - none` (= inside `A0`!).
    have hsame_shore_reach : ∀ (T : Finset V) (hcutT : H.cut T = H.cut S)
        (x y : V) (hx : x ∈ T) (hy : y ∈ T)
        (hx_e1 : H.a e₁ = x ∨ H.b e₁ = x) (hy_e2 : H.a e₂ = y ∨ H.b e₂ = y),
        H.reach A0 x y := by
      intro T hcutT x y hx hy hx_e1 hy_e2
      let HT := H.capShore T
      let AT := H.proj (capMap T) A
      have hEvT : HT.EvenSubgraph AT := H.proj_evenSubgraph (capMap T) hA
      have hdeg2 : (HT.starAt none ∩ AT).card = 2 := by
        rw [hstar_none T, hcutT]; exact h2
      -- Both `some ⟨x, hx⟩` and `some ⟨y, hy⟩` are adjacent to `none` in `(HT, AT)`, hence reachable in `HT`!
      have he1_cross : capMap T (H.a e₁) ≠ capMap T (H.b e₁) := by
        have hc := (mem_filter.mp (hcutT ▸ (mem_inter.mp he1_mem).1)).2
        by_cases ha : H.a e₁ ∈ T
        · have hb : H.b e₁ ∉ T := fun hb => hc (iff_of_true ha hb)
          simp [capMap, ha, hb]
        · have hb : H.b e₁ ∈ T := by tauto
          simp [capMap, ha, hb]
      have he2_cross : capMap T (H.a e₂) ≠ capMap T (H.b e₂) := by
        have hc := (mem_filter.mp (hcutT ▸ (mem_inter.mp he2_mem).1)).2
        by_cases ha : H.a e₂ ∈ T
        · have hb : H.b e₂ ∉ T := fun hb => hc (iff_of_true ha hb)
          simp [capMap, ha, hb]
        · have hb : H.b e₂ ∈ T := by tauto
          simp [capMap, ha, hb]
      have hreach_x_none : HT.reach AT (some ⟨x, hx⟩) none := by
        have hc := (mem_filter.mp (hcutT ▸ (mem_inter.mp he1_mem).1)).2
        rcases hx_e1 with ha | hb
        · have hnb : H.b e₁ ∉ T := fun hbT => hc (iff_of_true (ha ▸ hx) hbT)
          exact Relation.ReflTransGen.single
            ⟨⟨e₁, he1_cross⟩, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp he1_mem).2⟩,
              Or.inl ⟨by simp [HT, capShore, quotient, capMap, ha, hx],
                      by simp [HT, capShore, quotient, capMap, hnb]⟩⟩
        · have hna : H.a e₁ ∉ T := fun haT => hc (iff_of_true haT (hb ▸ hx))
          exact Relation.ReflTransGen.single
            ⟨⟨e₁, he1_cross⟩, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp he1_mem).2⟩,
              Or.inr ⟨by simp [HT, capShore, quotient, capMap, hna],
                      by simp [HT, capShore, quotient, capMap, hb, hx]⟩⟩
      have hreach_none_y : HT.reach AT none (some ⟨y, hy⟩) := by
        have hc := (mem_filter.mp (hcutT ▸ (mem_inter.mp he2_mem).1)).2
        rcases hy_e2 with ha | hb
        · have hnb : H.b e₂ ∉ T := fun hbT => hc (iff_of_true (ha ▸ hy) hbT)
          exact Relation.ReflTransGen.single
            ⟨⟨e₂, he2_cross⟩, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp he2_mem).2⟩,
              Or.inr ⟨by simp [HT, capShore, quotient, capMap, ha, hy],
                      by simp [HT, capShore, quotient, capMap, hnb]⟩⟩
        · have hna : H.a e₂ ∉ T := fun haT => hc (iff_of_true haT (hb ▸ hy))
          exact Relation.ReflTransGen.single
            ⟨⟨e₂, he2_cross⟩, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp he2_mem).2⟩,
              Or.inl ⟨by simp [HT, capShore, quotient, capMap, hna],
                      by simp [HT, capShore, quotient, capMap, hb, hy]⟩⟩
      have hreach_del : (HT.deleteCap none).reach (HT.innerEdges none AT)
          ⟨some ⟨x, hx⟩, by simp⟩ ⟨some ⟨y, hy⟩, by simp⟩ :=
        (HT.reach_deleteCap_iff_of_deg_two none hEvT hdeg2 _ _).mpr
          (HT.reach_trans hreach_x_none hreach_none_y)
      rw [hB_eq T hcutT] at hreach_del
      -- Lift walk in `(HT.deleteCap none, innerEdges none (proj A0))` back to `H.reach A0 x y`!
      suffices ∀ {a b : InnerV (none : Option {v : V // v ∈ T})},
          (HT.deleteCap none).reach (HT.innerEdges none (H.proj (capMap T) A0)) a b →
          ∀ u w : {v : V // v ∈ T}, (⟨some u, by simp⟩ : InnerV _) = a →
            (⟨some w, by simp⟩ : InnerV _) = b → H.reach A0 u.1 w.1 from
        this hreach_del ⟨x, hx⟩ ⟨y, hy⟩ rfl rfl
      intro a b hab
      induction hab with
      | refl =>
        intro u w hu hw
        have huw : u = w := Option.some.inj (congrArg Subtype.val (hu.trans hw.symm))
        rw [huw]; exact H.reach_refl A0 _
      | @tail c d _ hcd ih =>
        intro u w hu hw
        rcases c with ⟨oc, hoc⟩
        cases oc with
        | none => exact absurd rfl hoc
        | some z =>
          refine H.reach_trans (ih u z hu rfl) (Relation.ReflTransGen.single ?_)
          rcases hcd with ⟨e, he, hpair_e⟩
          have heA0 : e.1.1 ∈ A0 := (mem_filter.mp (mem_filter.mp he).2).2
          have haT : H.a e.1.1 ∈ T := by
            by_contra hna; apply e.2; rw [HT.mem_starAt]; left; simp [HT, capShore, quotient, capMap, hna]
          have hbT : H.b e.1.1 ∈ T := by
            by_contra hnb; apply e.2; rw [HT.mem_starAt]; right; simp [HT, capShore, quotient, capMap, hnb]
          refine ⟨e.1.1, heA0, ?_⟩
          rcases hpair_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            have h1' := congrArg Subtype.val h1
            have h2' := congrArg Subtype.val (h2.trans hw.symm)
            simp [HT, deleteCap, capShore, quotient, capMap, haT, hbT] at h1' h2'
            exact ⟨congrArg Subtype.val h1', congrArg Subtype.val h2'⟩
          · right
            have h1' := congrArg Subtype.val (h1.trans hw.symm)
            have h2' := congrArg Subtype.val h2
            simp [HT, deleteCap, capShore, quotient, capMap, haT, hbT] at h1' h2'
            exact ⟨congrArg Subtype.val h1', congrArg Subtype.val h2'⟩
    have he2_reach : H.reach (insert e₁ A0) (H.a e₂) (H.b e₂) := by
      have hc1 := (mem_filter.mp (mem_inter.mp he1_mem).1).2
      have hc2 := (mem_filter.mp (mem_inter.mp he2_mem).1).2
      by_cases ha1 : H.a e₁ ∈ S <;> by_cases ha2 : H.a e₂ ∈ S
      · have hb1 : H.b e₁ ∉ S := fun hb => hc1 (iff_of_true ha1 hb)
        have hb2 : H.b e₂ ∉ S := fun hb => hc2 (iff_of_true ha2 hb)
        have hS_path := hsame_shore_reach S rfl (H.a e₁) (H.a e₂) ha1 ha2 (Or.inl rfl) (Or.inl rfl)
        have hSc_path := hsame_shore_reach Sᶜ (H.cut_compl S) (H.b e₁) (H.b e₂)
          (mem_compl.mpr hb1) (mem_compl.mpr hb2) (Or.inr rfl) (Or.inr rfl)
        exact H.reach_trans (H.reach_mono (subset_insert e₁ A0) (H.reach_symm hS_path))
          (H.reach_trans (Relation.ReflTransGen.single ⟨e₁, mem_insert_self e₁ A0, Or.inl ⟨rfl, rfl⟩⟩)
            (H.reach_mono (subset_insert e₁ A0) hSc_path))
      · have hb1 : H.b e₁ ∉ S := fun hb => hc1 (iff_of_true ha1 hb)
        have hb2 : H.b e₂ ∈ S := by tauto
        have hS_path := hsame_shore_reach S rfl (H.a e₁) (H.b e₂) ha1 hb2 (Or.inl rfl) (Or.inr rfl)
        have hSc_path := hsame_shore_reach Sᶜ (H.cut_compl S) (H.b e₁) (H.a e₂)
          (mem_compl.mpr hb1) (mem_compl.mpr ha2) (Or.inr rfl) (Or.inl rfl)
        exact H.reach_trans (H.reach_mono (subset_insert e₁ A0) (H.reach_symm hSc_path))
          (H.reach_trans (Relation.ReflTransGen.single ⟨e₁, mem_insert_self e₁ A0, Or.inr ⟨rfl, rfl⟩⟩)
            (H.reach_mono (subset_insert e₁ A0) hS_path))
      · have hb1 : H.b e₁ ∈ S := by tauto
        have hb2 : H.b e₂ ∉ S := fun hb => hc2 (iff_of_true ha2 hb)
        have hS_path := hsame_shore_reach S rfl (H.b e₁) (H.a e₂) hb1 ha2 (Or.inr rfl) (Or.inl rfl)
        have hSc_path := hsame_shore_reach Sᶜ (H.cut_compl S) (H.a e₁) (H.b e₂)
          (mem_compl.mpr ha1) (mem_compl.mpr hb2) (Or.inl rfl) (Or.inr rfl)
        exact H.reach_trans (H.reach_mono (subset_insert e₁ A0) (H.reach_symm hS_path))
          (H.reach_trans (Relation.ReflTransGen.single ⟨e₁, mem_insert_self e₁ A0, Or.inr ⟨rfl, rfl⟩⟩)
            (H.reach_mono (subset_insert e₁ A0) hSc_path))
      · have hb1 : H.b e₁ ∈ S := by tauto
        have hb2 : H.b e₂ ∈ S := by tauto
        have hS_path := hsame_shore_reach S rfl (H.b e₁) (H.b e₂) hb1 hb2 (Or.inr rfl) (Or.inr rfl)
        have hSc_path := hsame_shore_reach Sᶜ (H.cut_compl S) (H.a e₁) (H.a e₂)
          (mem_compl.mpr ha1) (mem_compl.mpr ha2) (Or.inl rfl) (Or.inl rfl)
        exact H.reach_trans (H.reach_mono (subset_insert e₁ A0) (H.reach_symm hSc_path))
          (H.reach_trans (Relation.ReflTransGen.single ⟨e₁, mem_insert_self e₁ A0, Or.inl ⟨rfl, rfl⟩⟩)
            (H.reach_mono (subset_insert e₁ A0) hS_path))
    have hκ_step2 : H.κ A = H.κ (insert e₁ A0) := by
      rw [hA_eq]; exact H.κ_insert_eq_of_reach he2_reach
    change H.cPlus A + 1 = H₁.cPlus A₁ + H₂.cPlus A₂
    omega

/-- **Exact 3-Cut Splicing Recurrence (Lemma 3.2, 3-cut splicing)**:
For any 3-edge-connected cubic multigraph `H` with a proper 3-cut `S`:
  `E_H[c_+] = E_{H₁}[c_+] + E_{H₂}[c_+] - 3 / 4`. -/
theorem cPlus_three_cut_splice (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    {S : Finset V} (hS : Proper S) (hcut3 : (H.cut S).card = 3) :
    (Law.uniform H.cycleSpace H.cycleSpace_nonempty).avg (fun A => (H.cPlus A : ℝ)) =
      (Law.uniform (H.capShore S).cycleSpace (H.capShore S).cycleSpace_nonempty).avg
        (fun A₁ => ((H.capShore S).cPlus A₁ : ℝ)) +
      (Law.uniform (H.capShore Sᶜ).cycleSpace (H.capShore Sᶜ).cycleSpace_nonempty).avg
        (fun A₂ => ((H.capShore Sᶜ).cPlus A₂ : ℝ)) - 3 / 4 := by
  let H₁ := H.capShore S
  let H₂ := H.capShore Sᶜ
  let μ := Law.uniform H.cycleSpace H.cycleSpace_nonempty
  have hcp₁ := H.capMap_connectedParts h3 hS hcut3
  have hSc_prop : Proper Sᶜ := by
    refine ⟨?_, fun hall => hS.1.ne_empty (by simpa using congrArg Compl.compl hall)⟩
    by_contra h; exact hS.2 (by simpa using congrArg Compl.compl (Finset.not_nonempty_iff_eq_empty.mp h))
  have hcp₂ := H.capMap_connectedParts h3 hSc_prop (by rwa [H.cut_compl])
  -- Take expectation of the pointwise identity!
  have havg_eq :
      μ.avg (fun A => (H.cPlus A : ℝ)) +
        μ.avg (fun A => if H.cut S ∩ A = ∅ then (0 : ℝ) else 1) =
      (Law.uniform H₁.cycleSpace H₁.cycleSpace_nonempty).avg (fun A₁ => (H₁.cPlus A₁ : ℝ)) +
      (Law.uniform H₂.cycleSpace H₂.cycleSpace_nonempty).avg (fun A₂ => (H₂.cPlus A₂ : ℝ)) := by
    rw [← μ.avg_add]
    dsimp only [μ, H₁, H₂, capShore]
    rw [← H.uniform_proj_avg hcp₁ (fun A₁ => ((H.quotient (capMap S)).cPlus A₁ : ℝ)),
        ← H.uniform_proj_avg hcp₂ (fun A₂ => ((H.quotient (capMap Sᶜ)).cPlus A₂ : ℝ)),
        ← Law.avg_add]
    refine Finset.sum_congr rfl fun A hA => ?_
    congr 1
    have hpt := H.cPlus_three_cut_pointwise hC h3 hS hcut3 (mem_filter.mp hA).2
    have hR : ((H.cPlus A + (if H.cut S ∩ A = ∅ then 0 else 1) : ℕ) : ℝ) =
        ((H₁.cPlus (H.proj (capMap S) A) + H₂.cPlus (H.proj (capMap Sᶜ) A) : ℕ) : ℝ) := by
      exact_mod_cast hpt
    by_cases h0 : H.cut S ∩ A = ∅ <;>
      (simp only [h0, ↓reduceIte, Nat.cast_add, Nat.cast_zero, Nat.cast_one] at hR ⊢
       dsimp only [H₁, H₂, capShore] at hR
       linarith)
  -- Compute `μ.avg (fun A => if H.cut S ∩ A = ∅ then 0 else 1) = 3 / 4`!
  -- Because `H.cut S ∩ A = ∅ ↔ H₁.starAt none ∩ proj (capMap S) A = ∅`,
  -- and in `H₁`, `deg(none) = 3` and `H₁ - none` is connected (since `S` is connected!), so `Pr(none isolated) = 1 / 4`!
  have hprob : μ.avg (fun A => if H.cut S ∩ A = ∅ then (0 : ℝ) else 1) = 3 / 4 := by
    have hiff : ∀ A : Finset E, H.cut S ∩ A = ∅ ↔ H₁.starAt none ∩ H.proj (capMap S) A = ∅ := by
      intro A
      have hfib : H.fiber (capMap S) none = Sᶜ := by
        ext v
        rw [fiber, mem_filter]
        simp only [mem_univ, true_and, mem_compl, capMap]
        split_ifs with hv <;> simp [hv]
      have hc := H.proj_starAt_card (capMap S) none A
      rw [hfib, H.cut_compl] at hc
      change H.cut S ∩ A = ∅ ↔ (H.quotient (capMap S)).starAt none ∩ H.proj (capMap S) A = ∅
      rw [← card_eq_zero, ← card_eq_zero, hc]
    have hrew : μ.avg (fun A => if H.cut S ∩ A = ∅ then (0 : ℝ) else 1) =
        (Law.uniform H₁.cycleSpace H₁.cycleSpace_nonempty).avg
          (fun B => if H₁.starAt none ∩ B = ∅ then (0 : ℝ) else 1) := by
      calc μ.avg (fun A => if H.cut S ∩ A = ∅ then (0 : ℝ) else 1)
          = μ.avg (fun A => if H₁.starAt none ∩ H.proj (capMap S) A = ∅ then (0 : ℝ) else 1) := by
              refine Finset.sum_congr rfl fun A _ => ?_
              congr 1; simp [hiff A]
        _ = (Law.uniform H₁.cycleSpace H₁.cycleSpace_nonempty).avg
              (fun B => if H₁.starAt none ∩ B = ∅ then (0 : ℝ) else 1) :=
              H.uniform_proj_avg hcp₁ (fun B => if H₁.starAt none ∩ B = ∅ then (0 : ℝ) else 1)
    rw [hrew]
    -- Show `H₁.κ (univ \ H₁.starAt none) = 2` (so `j = 1` and `d - j = 3 - 1 = 2`, hence `Pr(none isolated) = 1/4`).
    have hconn₁ : H₁.Connected :=
      H₁.connected_of_kEdgeConnected (by omega) (H.capShore_threeEdgeConnected h3 hS hcut3)
    have hdeg3 : H₁.deg none = 3 := H.capShore_cubic hC hcut3 none
    have hdel_κ : H₁.κ (Finset.univ \ H₁.starAt none) = 2 := by
      -- Since `S` is connected in `H.inside S`, all `some x` vertices lie in ONE component of `univ \ H₁.starAt none`,
      -- and `none` is its own isolated component!
      have hSconn := H.shore_connected_of_three_cut h3 hcut3
      let F := Finset.univ \ H₁.starAt none
      have hnone_iso : (none : Option {x : V // x ∈ S}) ∈ H₁.isoSet F := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        ext e; simp [F]
      have hsome_conn : ∀ x y : {v : V // v ∈ S}, H₁.reach F (some x) (some y) := by
        intro x y
        have hr := hSconn x.1 x.2 y.1 y.2
        suffices ∀ z : V, H.reach (H.inside S) x.1 z → ∀ hz : z ∈ S,
            H₁.reach F (some x) (some ⟨z, hz⟩) from this y.1 hr y.2
        intro z hrz
        induction hrz with
        | refl => intro _; exact Relation.ReflTransGen.refl
        | @tail p q hpq hqp ih =>
          intro hqS
          rcases hqp with ⟨e, heS, hpair⟩
          have hboth := (mem_filter.mp heS).2
          have hpS : p ∈ S := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hboth.1; exact hboth.2]
          have hcross : capMap S (H.a e) ≠ capMap S (H.b e) := by
            simp only [capMap, hboth.1, hboth.2, ↓reduceDIte, ne_eq, Option.some.injEq, Subtype.mk.injEq]
            exact H.loopless e
          have heF : (⟨e, hcross⟩ : H.Crossing (capMap S)) ∈ F := by
            refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
            rw [H₁.mem_starAt]
            simp [H₁, capShore, quotient, capMap, hboth.1, hboth.2]
          refine Relation.ReflTransGen.trans (ih hpS) (Relation.ReflTransGen.single ⟨⟨e, hcross⟩, heF, ?_⟩)
          rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; exact ⟨by simp [H₁, capShore, quotient, capMap, ha, hpS],
                         by simp [H₁, capShore, quotient, capMap, hb, hqS]⟩
          · right; exact ⟨by simp [H₁, capShore, quotient, capMap, ha, hqS],
                          by simp [H₁, capShore, quotient, capMap, hb, hpS]⟩
      obtain ⟨v₀, hv₀⟩ := hS.1
      let c0 : H₁.Comp F := Quotient.mk (H₁.compSetoid F) none
      let c1 : H₁.Comp F := Quotient.mk (H₁.compSetoid F) (some ⟨v₀, hv₀⟩)
      have hc01 : c0 ≠ c1 := fun h => by
        cases (H₁.reach_eq_of_mem_isoSet hnone_iso (Quotient.exact h))
      have hall : (Finset.univ : Finset (H₁.Comp F)) = {c0, c1} := by
        ext c
        simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        obtain ⟨o, rfl⟩ := Quotient.exists_rep c
        cases o with
        | none => exact Or.inl rfl
        | some x => exact Or.inr (Quotient.sound (hsome_conn x ⟨v₀, hv₀⟩))
      unfold κ
      change (Finset.univ : Finset (H₁.Comp F)).card = 2
      rw [hall, card_pair hc01]
    have hiso_card := H₁.card_iso_mul_pow hconn₁ none
    rw [hdeg3, hdel_κ] at hiso_card
    norm_num at hiso_card
    -- Now compute the average!
    rw [Law.uniform_avg]
    have hsplit : ∑ B ∈ H₁.cycleSpace, (if H₁.starAt none ∩ B = ∅ then (0 : ℝ) else 1) =
        ((H₁.cycleSpace.card : ℝ) - ((H₁.cycleSpace.filter fun B => H₁.starAt none ∩ B = ∅).card : ℝ)) := by
      have h1 : ∑ B ∈ H₁.cycleSpace, (if H₁.starAt none ∩ B = ∅ then (1 : ℝ) else 0) =
          ((H₁.cycleSpace.filter fun B => H₁.starAt none ∩ B = ∅).card : ℝ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ B ∈ H₁.cycleSpace,
          ((if H₁.starAt none ∩ B = ∅ then (0 : ℝ) else 1) +
           (if H₁.starAt none ∩ B = ∅ then (1 : ℝ) else 0)) = (H₁.cycleSpace.card : ℝ) := by
        calc ∑ B ∈ H₁.cycleSpace, _ = ∑ _B ∈ H₁.cycleSpace, (1 : ℝ) :=
              sum_congr rfl fun B _ => by split_ifs <;> ring
          _ = (H₁.cycleSpace.card : ℝ) := by simp
      rw [sum_add_distrib, h1] at h2
      linarith
    rw [hsplit]
    have hiso_R : ((H₁.cycleSpace.filter fun B => H₁.starAt none ∩ B = ∅).card : ℝ) * 4 =
        (H₁.cycleSpace.card : ℝ) := by exact_mod_cast hiso_card
    have hpos : (H₁.cycleSpace.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr H₁.cycleSpace_nonempty.card_pos.ne'
    field_simp [hpos]
    linarith
  linarith

/-- If both capped shores of a proper 3-cut satisfy `C0`, then `H` satisfies `C0`! -/
theorem satisfiesC0_of_proper_three_cut (hC : H.Cubic) (h3 : H.KEdgeConnected 3)
    {S : Finset V} (hS : Proper S) (hcut3 : (H.cut S).card = 3)
    (h1 : (H.capShore S).SatisfiesC0) (h2 : (H.capShore Sᶜ).SatisfiesC0) :
    H.SatisfiesC0 := by
  rw [satisfiesC0_iff_avg] at h1 h2 ⊢
  rw [H.cPlus_three_cut_splice hC h3 hS hcut3]
  have hc1 : Fintype.card (Option {x : V // x ∈ S}) = S.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
  have hc2 : Fintype.card (Option {x : V // x ∈ Sᶜ}) = Sᶜ.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
  have hsumV : S.card + Sᶜ.card = Fintype.card V := card_add_card_compl S
  rw [hc1] at h1
  rw [hc2] at h2
  have hsumR : (S.card : ℝ) + (Sᶜ.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hsumV
  push_cast at h1 h2
  linarith

end ThreeCutSplice

/-! ## Theorem: Cubic `11/8 - 3/(4n)` from Lemma `C0` (Theorem 3.1) -/

section CubicElevenEighths

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Cubic `11/8 - 3/(4n)` Uniform Tour Cover Theorem (conditional on `CubicC0Universal`)**:
For every loopless 3-edge-connected cubic multigraph `G` on `n` vertices (`Nonempty V`),
assuming Lemma `C0`, there exists a single finitely supported law on bounded tours
(`W_e ∈ {0, 1, 2}`) with
  `E[W_e] ≤ 11 / 12 - 1 / (2 * n)`
simultaneously for every edge `e : E`!
Against `x = (2/3) 1`, this gives the tour ratio `11 / 8 - 3 / (4 * n)`. -/
theorem cubic_eleven_eighths_of_C0 (hC0 : CubicC0Universal)
    (G : Multigraph V E) [Nonempty V] (hC : G.Cubic) (h3 : G.KEdgeConnected 3) :
    ∃ ν : Law {W : E → ℕ // G.TourBounded W},
      ∀ e : E, ν.avg (fun W => (W.1 e : ℝ)) ≤
        11 / 12 - 1 / (2 * (Fintype.card V : ℝ)) := by
  have hV_ge2 : 2 ≤ Fintype.card V := by
    have hE := G.cubic_edge_count hC
    have hev := G.even_card_of_cubic hC
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    rcases hev with ⟨k, hk⟩; omega
  have hconn : G.Connected := G.connected_of_kEdgeConnected (by omega) h3
  have h2ec : G.KEdgeConnected 2 := fun S hS => le_trans (by omega) (h3 S hS)
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_ge2 : (2 : ℝ) ≤ n := by show (2 : ℝ) ≤ (Fintype.card V : ℝ); exact_mod_cast hV_ge2
  have hn_pos : (0 : ℝ) < n := by linarith
  let b : ℝ := 5 / 24 - 1 / (4 * n)
  have hb_nn : 0 ≤ b := by
    dsimp only [b]
    have h1 : 1 / (4 * n) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  let μ := Law.uniform G.cycleSpace G.cycleSpace_nonempty
  -- Verify the partition deficiency bound for EVERY connected-parts partition `π : V → Q`!
  have hpart : ∀ {Q : Type _} [Fintype Q] [DecidableEq Q] (π : V → Q),
      G.ConnectedParts π →
      μ.avg (fun A => (((G.quotient π).κ (G.proj π A) - 1 : ℕ) : ℝ)) ≤
        ∑ _e : G.Crossing π, b := by
    intro Q _ _ π hπ
    let J := G.quotient π
    haveI : Nonempty Q := Nonempty.map π ‹Nonempty V›
    dsimp only [μ]
    rw [G.uniform_proj_avg hπ (fun B => (((G.quotient π).κ B - 1 : ℕ) : ℝ))]
    let μJ := Law.uniform J.cycleSpace J.cycleSpace_nonempty
    let p : ℕ := Fintype.card Q
    let m : ℕ := Fintype.card (G.Crossing π)
    have hsum_b : ∑ _e : G.Crossing π, b = (m : ℝ) * b := by simp [m]
    rw [hsum_b]
    by_cases hp1 : p = 1
    · -- Trivial 1-part partition: `κ = 1`, LHS = `0 ≤ m * b`!
      have hκ1 : ∀ B : Finset (G.Crossing π), J.κ B = 1 := fun B =>
        (J.κ_eq_one_iff B).mpr fun q₁ q₂ => by
          have : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp hp1.le
          rw [Subsingleton.elim q₁ q₂]; exact J.reach_refl B _
      have h0 : μJ.avg (fun B => ((J.κ B - 1 : ℕ) : ℝ)) = 0 := by
        simp [hκ1]
      rw [h0]
      exact mul_nonneg (Nat.cast_nonneg _) hb_nn
    · -- Nontrivial partition `p ≥ 2`!
      have hp_ge2 : 2 ≤ p := by have : 0 < p := Fintype.card_pos; omega
      have hJ3 : J.KEdgeConnected 3 := G.quotient_kEdgeConnected hπ.surj h3
      have hJ_deg : ∀ q : Q, 3 ≤ J.deg q := by
        intro q
        apply hJ3 {q}
        refine ⟨singleton_nonempty q, fun hall => ?_⟩
        have := congrArg Finset.card hall
        rw [card_singleton, card_univ] at this
        change 1 = p at this
        omega
      have h3p_le_2m : 3 * p ≤ 2 * m := by
        have htot := J.total_deg_nat
        have hsum : 3 * p ≤ ∑ q : Q, J.deg q := by
          calc 3 * p = ∑ _q : Q, 3 := by simp [p, mul_comm]
            _ ≤ ∑ q : Q, J.deg q := sum_le_sum fun q _ => hJ_deg q
        change ∑ q : Q, J.deg q = 2 * m at htot
        omega
      have hm_le_E : m ≤ Fintype.card E := Fintype.card_subtype_le _
      have h2m_le_3n : 2 * m ≤ 3 * Fintype.card V := by
        have := G.cubic_edge_count hC; omega
      -- Decompose `κ - 1 = cPlus + isoCount - 1`.
      have hdecomp : μJ.avg (fun B => ((J.κ B - 1 : ℕ) : ℝ)) =
          μJ.avg (fun B => (J.cPlus B : ℝ)) + μJ.avg (fun B => (J.isoCount B : ℝ)) - 1 := by
        rw [← μJ.avg_const 1, ← μJ.avg_add, ← μJ.avg_sub]
        refine Finset.sum_congr rfl fun B _ => ?_
        congr 1
        have h1 := J.one_le_κ B
        have h2 := J.κ_eq_cPlus_add_isoCount B
        have hR : ((J.κ B - 1 : ℕ) : ℝ) = (J.κ B : ℝ) - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
        dsimp only
        rw [hR, h2, Nat.cast_add]
      rw [hdecomp]
      -- Bound 1: `E_J[isoCount] ≤ p / 4` (by `card_iso_bound` with `k = 3`).
      have hiso_bound : μJ.avg (fun B => (J.isoCount B : ℝ)) ≤ (p : ℝ) / 4 := by
        have hsum_iso : ∀ B : Finset (G.Crossing π),
            (J.isoCount B : ℝ) = ∑ q : Q, if J.starAt q ∩ B = ∅ then (1 : ℝ) else 0 := by
          intro B
          unfold isoCount isoSet
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        simp_rw [hsum_iso]
        rw [μJ.avg_sum]
        have hq_le : ∀ q : Q,
            μJ.avg (fun B => if J.starAt q ∩ B = ∅ then (1 : ℝ) else 0) ≤ 1 / 4 := by
          intro q
          rw [Law.uniform_avg]
          have hnum : ∑ B ∈ J.cycleSpace, (if J.starAt q ∩ B = ∅ then (1 : ℝ) else 0) =
              ((J.cycleSpace.filter fun B => J.starAt q ∩ B = ∅).card : ℝ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          rw [hnum]
          have hcb := J.card_iso_bound (by omega : 1 ≤ 3) hJ3 q
          have hdq : 3 ≤ J.deg q := hJ_deg q
          have hexp : 2 ≤ J.deg q - J.deg q / 3 := by omega
          have h4_le : 4 ≤ 2 ^ (J.deg q - J.deg q / 3) :=
            le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hexp)
          have hmul4 : (J.cycleSpace.filter fun B => J.starAt q ∩ B = ∅).card * 4 ≤ J.cycleSpace.card :=
            (Nat.mul_le_mul_left _ h4_le).trans hcb
          have hmul4R : ((J.cycleSpace.filter fun B => J.starAt q ∩ B = ∅).card : ℝ) * 4 ≤
              (J.cycleSpace.card : ℝ) := by exact_mod_cast hmul4
          have hposC : (0 : ℝ) < (J.cycleSpace.card : ℝ) :=
            Nat.cast_pos.mpr J.cycleSpace_nonempty.card_pos
          rw [div_le_div_iff₀ hposC (by norm_num)]
          linarith
        calc ∑ q : Q, μJ.avg (fun B => if J.starAt q ∩ B = ∅ then (1 : ℝ) else 0)
            ≤ ∑ _q : Q, (1 / 4 : ℝ) := sum_le_sum fun q _ => hq_le q
          _ = (p : ℝ) / 4 := by simp [p, div_eq_mul_inv]
      -- Bound 2: `E_J[cPlus] ≤ (2(m - p) + 10) / 16` via `exists_cubic_expansion` + `hC0`!
      have hcPlus_bound : μJ.avg (fun B => (J.cPlus B : ℝ)) ≤
          ((2 * (m - p) : ℕ) + 10 : ℝ) / 16 := by
        obtain ⟨H, hHC, hH3, hle⟩ := J.exists_cubic_expansion hp_ge2 hJ3
        have hN_ge2 : 2 ≤ 2 * (m - p) := by omega
        have hHC0 := hC0 (2 * (m - p)) (3 * (m - p)) H hN_ge2 hHC hH3
        rw [satisfiesC0_iff_avg, Fintype.card_fin] at hHC0
        exact hle.trans (by simpa [m, p] using hHC0)
      -- Combine algebraically:
      have hm_ge_p : p ≤ m := by omega
      have hmpR : ((2 * (m - p) : ℕ) : ℝ) = 2 * (m : ℝ) - 2 * (p : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hm_ge_p]; push_cast; ring
      have h3pR : (3 : ℝ) * (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h3p_le_2m
      have h2mR : (2 : ℝ) * (m : ℝ) ≤ 3 * n := by
        show (2 : ℝ) * (m : ℝ) ≤ 3 * (Fintype.card V : ℝ)
        exact_mod_cast h2m_le_3n
      have hstep1 : μJ.avg (fun B => (J.cPlus B : ℝ)) + μJ.avg (fun B => (J.isoCount B : ℝ)) - 1 ≤
          5 / 24 * (m : ℝ) - 3 / 8 := by
        rw [hmpR] at hcPlus_bound
        linarith
      have hstep2 : 5 / 24 * (m : ℝ) - 3 / 8 ≤ (m : ℝ) * b := by
        dsimp only [b]
        have h38 : (m : ℝ) / (4 * n) ≤ 3 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have heq : (m : ℝ) * (5 / 24 - 1 / (4 * n)) = 5 / 24 * (m : ℝ) - (m : ℝ) / (4 * n) := by ring
        linarith
      exact hstep1.trans hstep2
  -- Apply Joint Completion (`joint_tour_law_of_partition_bound`) + `nonBridge_fairness`!
  obtain ⟨ν, hν⟩ := G.joint_tour_law_of_partition_bound hconn μ
    (fun A hA => (mem_filter.mp hA).2) (fun _ => b) (fun _ => hb_nn) hpart
  refine ⟨ν, fun e => ?_⟩
  have hfair : μ.avg (fun A => if e ∈ A then (1 : ℝ) else 0) = 1 / 2 :=
    G.uniform_edge_marginal_eq_half (G.nonBridge_of_twoEdgeConnected h2ec e)
  have hle := hν e
  rw [hfair] at hle
  dsimp only [b, n] at hle
  have heq : (1 / 2 : ℝ) + 2 * (5 / 24 - 1 / (4 * (Fintype.card V : ℝ))) =
      11 / 12 - 1 / (2 * (Fintype.card V : ℝ)) := by ring
  linarith

/-- Cost-ratio corollary of `cubic_eleven_eighths_of_C0`: for any nonnegative prices `c : E → ℝ`,
expected tour cost is at most `(11/8 - 3/(4n)) * ∑ e, (2/3) * c e`. -/
theorem cubic_eleven_eighths_cost_of_C0 (hC0 : CubicC0Universal)
    (G : Multigraph V E) [Nonempty V] (hC : G.Cubic) (h3 : G.KEdgeConnected 3) :
    ∃ ν : Law {W : E → ℕ // G.TourBounded W},
      ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
        ν.avg (fun W => ∑ e : E, c e * (W.1 e : ℝ)) ≤
          (11 / 8 - 3 / (4 * (Fintype.card V : ℝ))) * ∑ e : E, (2 / 3 : ℝ) * c e := by
  obtain ⟨ν, hν⟩ := cubic_eleven_eighths_of_C0 hC0 G hC h3
  refine ⟨ν, fun c hc => ?_⟩
  rw [ν.avg_sum]
  calc ∑ e : E, ν.avg (fun W => c e * (W.1 e : ℝ))
      = ∑ e : E, c e * ν.avg (fun W => (W.1 e : ℝ)) :=
        sum_congr rfl fun e _ => ν.avg_mul (c e) _
    _ ≤ ∑ e : E, c e * (11 / 12 - 1 / (2 * (Fintype.card V : ℝ))) :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hν e) (hc e)
    _ = (11 / 8 - 3 / (4 * (Fintype.card V : ℝ))) * ∑ e : E, (2 / 3 : ℝ) * c e := by
        rw [mul_sum]
        refine sum_congr rfl fun e _ => by ring

end CubicElevenEighths

/-! ## Theorem: Quartic `11/8 - 5/(8n)` from the Quartic Quotient Bound `Q0` (Theorem 1.2 & Theorem 4.1) -/

section QuarticElevenEighths

universe uQ vQ
variable {V : Type uQ} {E : Type vQ} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A simple quartic atom: 4-regular, 4-edge-connected, and every cut with `≥ 2` vertices on
each side has size `≥ 6`. -/
structure QuarticAtom (G : Multigraph V E) : Prop where
  quartic : G.Quartic
  fourEC : G.KEdgeConnected 4
  sixCut : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → 6 ≤ (G.cut S).card

/-- The quartic quotient component count bound (Theorem 4.1):
for any connected-parts quotient `J` on `p ≥ 3` vertices,
  `E_J[c_+] ≤ (s + ∑_{deg q ≥ 6} deg(q)/2 + 11) / 16`
where `s` counts degree-4 vertices of `J`. -/
def QuarticQ0For (G : Multigraph V E) : Prop :=
  ∀ {Q : Type uQ} [Fintype Q] [DecidableEq Q] (π : V → Q),
    G.ConnectedParts π → 3 ≤ Fintype.card Q →
    let J := G.quotient π
    (Law.uniform J.cycleSpace J.cycleSpace_nonempty).avg (fun B => (J.cPlus B : ℝ)) ≤
      (((Finset.univ.filter fun q : Q => J.deg q = 4).card : ℝ) +
       (∑ q ∈ Finset.univ.filter (fun q : Q => 6 ≤ J.deg q), (J.deg q : ℝ) / 2) + 11) / 16

/-- **Quartic `11/8 - 5/(8n)` Uniform Tour Cover Theorem (Theorem 1.2, from Theorem 4.1 `Q0`)**:
For every quartic atom `G` on `n ≥ 5` vertices satisfying `QuarticQ0For G`, there exists a
single finitely supported tour law on `{W // G.TourBounded W}` with
  `E[W_e] ≤ 11 / 16 - 5 / (16 * n)`
simultaneously for every edge `e : E` (ratio `11 / 8 - 5 / (8 * n)` against `x = 1/2`). -/
theorem quartic_eleven_eighths_of_Q0 (G : Multigraph V E) [Nonempty V]
    (hQ : G.QuarticAtom) (hV : 5 ≤ Fintype.card V) (hQ0 : G.QuarticQ0For) :
    ∃ ν : Law {W : E → ℕ // G.TourBounded W},
      ∀ e : E, ν.avg (fun W => (W.1 e : ℝ)) ≤
        11 / 16 - 5 / (16 * (Fintype.card V : ℝ)) := by
  have hconn : G.Connected := G.connected_of_kEdgeConnected (by omega) hQ.fourEC
  have h2ec : G.KEdgeConnected 2 := fun S hS => le_trans (by omega) (hQ.fourEC S hS)
  have hE : Fintype.card E = 2 * Fintype.card V := by
    have h := G.total_deg_nat
    have hsum : ∑ v : V, G.deg v = 4 * Fintype.card V := by
      calc ∑ v : V, G.deg v = ∑ _v : V, 4 := sum_congr rfl fun v _ => hQ.quartic v
        _ = 4 * Fintype.card V := by simp [mul_comm]
    omega
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_ge5 : (5 : ℝ) ≤ n := by show (5 : ℝ) ≤ (Fintype.card V : ℝ); exact_mod_cast hV
  let b : ℝ := 3 / 32 - 5 / (32 * n)
  have hb_nn : 0 ≤ b := by
    dsimp only [b]
    have : 5 / (32 * n) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let μ := Law.uniform G.cycleSpace G.cycleSpace_nonempty
  have hpart : ∀ {Q : Type uQ} [Fintype Q] [DecidableEq Q] (π : V → Q),
      G.ConnectedParts π →
      μ.avg (fun A => (((G.quotient π).κ (G.proj π A) - 1 : ℕ) : ℝ)) ≤
        ∑ _e : G.Crossing π, b := by
    intro Q _ _ π hπ
    let J := G.quotient π
    haveI : Nonempty Q := Nonempty.map π ‹Nonempty V›
    dsimp only [μ]
    rw [G.uniform_proj_avg hπ (fun B => (((G.quotient π).κ B - 1 : ℕ) : ℝ))]
    let μJ := Law.uniform J.cycleSpace J.cycleSpace_nonempty
    let p : ℕ := Fintype.card Q
    let m : ℕ := Fintype.card (G.Crossing π)
    have hsum_b : ∑ _e : G.Crossing π, b = (m : ℝ) * b := by simp [m]
    rw [hsum_b]
    have hm_le_2n : m ≤ 2 * Fintype.card V := (Fintype.card_subtype_le _).trans hE.le
    by_cases hp1 : p = 1
    · have hκ1 : ∀ B : Finset (G.Crossing π), J.κ B = 1 := fun B =>
        (J.κ_eq_one_iff B).mpr fun q₁ q₂ => by
          have : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp hp1.le
          rw [Subsingleton.elim q₁ q₂]; exact J.reach_refl B _
      have h0 : μJ.avg (fun B => ((J.κ B - 1 : ℕ) : ℝ)) = 0 := by simp [hκ1]
      rw [h0]
      exact mul_nonneg (Nat.cast_nonneg _) hb_nn
    · have hp_ge2 : 2 ≤ p := by have : 0 < p := Fintype.card_pos; omega
      have hJ4 : J.KEdgeConnected 4 := G.quotient_kEdgeConnected hπ.surj hQ.fourEC
      have hJ_even_deg : ∀ q : Q, Even (J.deg q) := by
        intro q
        unfold deg starAt J
        rw [G.cut_quotient_card π {q}]
        let Fq := Finset.univ.filter fun v : V => π v ∈ ({q} : Finset Q)
        have hh := G.handshake_nat Fq (fun _ => 1)
        simp only [sum_const, smul_eq_mul, mul_one] at hh
        have h4 : ∑ v ∈ Fq, (G.starAt v).card = 4 * Fq.card := by
          calc ∑ v ∈ Fq, (G.starAt v).card = ∑ _v ∈ Fq, 4 := sum_congr rfl fun v _ => hQ.quartic v
            _ = 4 * Fq.card := by simp [mul_comm]
        change Even (G.cut Fq).card
        exact ⟨2 * Fq.card - (G.inside Fq).card, by omega⟩
      have hJ_deg_ge4 : ∀ q : Q, 4 ≤ J.deg q := by
        intro q
        apply hJ4 {q}
        refine ⟨singleton_nonempty q, fun hall => ?_⟩
        have := congrArg Finset.card hall; rw [card_singleton, card_univ] at this
        change 1 = p at this; omega
      by_cases hp2 : p = 2
      · -- `p = 2`: `m ≥ 4`, every nonempty even subgraph has `κ = 1`, `∅` has `κ = 2`,
        -- so `E[κ - 1] = 1 / |C(J)| ≤ 1 / 8 ≤ 4 * (2 / 32) ≤ m * b`!
        have hm_ge4 : 4 ≤ m := by
          have htot := J.total_deg_nat
          have hsum : 4 * p ≤ ∑ q : Q, J.deg q := by
            calc 4 * p = ∑ _q : Q, 4 := by simp [p, mul_comm]
              _ ≤ ∑ q : Q, J.deg q := sum_le_sum fun q _ => hJ_deg_ge4 q
          change ∑ q : Q, J.deg q = 2 * m at htot
          omega
        have hC_ge8 : 8 ≤ J.cycleSpace.card := by
          have h := J.card_cycleSpace_mul_pow (J.connected_of_kEdgeConnected (by omega) hJ4)
          change J.cycleSpace.card * 2 ^ (p - 1) = 2 ^ m at h
          rw [hp2] at h
          have hpow : 16 ≤ 2 ^ m := le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hm_ge4)
          omega
        have hκ_le : ∀ B ∈ J.cycleSpace, (J.κ B - 1 : ℕ) = if B = ∅ then 1 else 0 := by
          intro B _
          by_cases hB0 : B = ∅
          · subst hB0; rw [J.κ_empty]; change p - 1 = 1; omega
          · simp only [hB0, ↓reduceIte]
            obtain ⟨e, heB⟩ := Finset.ne_empty_iff_nonempty.mp hB0
            have hconnB : J.ConnectedSubgraph B := by
              intro u v
              have hpair : ({J.a e, J.b e} : Finset Q) = Finset.univ :=
                eq_univ_of_card _ (by rw [card_pair (J.loopless e)]; exact hp2.symm)
              have hu : u = J.a e ∨ u = J.b e := by
                have : u ∈ ({J.a e, J.b e} : Finset Q) := hpair ▸ mem_univ u
                simpa using this
              have hv : v = J.a e ∨ v = J.b e := by
                have : v ∈ ({J.a e, J.b e} : Finset Q) := hpair ▸ mem_univ v
                simpa using this
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact J.reach_refl B _
              · exact Relation.ReflTransGen.single ⟨e, heB, Or.inl ⟨rfl, rfl⟩⟩
              · exact Relation.ReflTransGen.single ⟨e, heB, Or.inr ⟨rfl, rfl⟩⟩
              · exact J.reach_refl B _
            rw [(J.κ_eq_one_iff B).mpr hconnB]
        have havg_eq : μJ.avg (fun B => ((J.κ B - 1 : ℕ) : ℝ)) = 1 / (J.cycleSpace.card : ℝ) := by
          rw [Law.uniform_avg]
          congr 1
          calc ∑ B ∈ J.cycleSpace, ((J.κ B - 1 : ℕ) : ℝ)
              = ∑ B ∈ J.cycleSpace, (if B = ∅ then (1 : ℝ) else 0) :=
                sum_congr rfl fun B hB => by rw [hκ_le B hB]; split_ifs <;> simp
            _ = 1 := by simp [J.empty_mem_cycleSpace]
        rw [havg_eq]
        have hle18 : 1 / (J.cycleSpace.card : ℝ) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr J.cycleSpace_nonempty.card_pos) (by norm_num)]
          have : (8 : ℝ) ≤ (J.cycleSpace.card : ℝ) := by exact_mod_cast hC_ge8
          linarith
        have hmb_ge : (1 / 8 : ℝ) ≤ (m : ℝ) * b := by
          have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
          have hb_ge : (1 / 16 : ℝ) ≤ b := by
            dsimp only [b]
            have : 5 / (32 * n) ≤ 1 / 32 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          nlinarith
        exact hle18.trans hmb_ge
      · -- `p ≥ 3`: use `hQ0` + isolation bounds (`1/8` at `deg = 4`, `1/32` at `deg ≥ 6`)!
        have hp_ge3 : 3 ≤ p := by omega
        have hdecomp : μJ.avg (fun B => ((J.κ B - 1 : ℕ) : ℝ)) =
            μJ.avg (fun B => (J.cPlus B : ℝ)) + μJ.avg (fun B => (J.isoCount B : ℝ)) - 1 := by
          rw [← μJ.avg_const 1, ← μJ.avg_add, ← μJ.avg_sub]
          refine Finset.sum_congr rfl fun B _ => ?_
          congr 1
          dsimp only
          rw [Nat.cast_sub (J.one_le_κ B), J.κ_eq_cPlus_add_isoCount B, Nat.cast_add, Nat.cast_one]
        rw [hdecomp]
        let S4 := Finset.univ.filter fun q : Q => J.deg q = 4
        let S6 := Finset.univ.filter fun q : Q => 6 ≤ J.deg q
        have hpartQ : S4 ∪ S6 = Finset.univ := by
          ext q; simp only [S4, S6, mem_union, mem_filter, mem_univ, true_and, iff_true]
          have h4 := hJ_deg_ge4 q
          rcases hJ_even_deg q with ⟨k, hk⟩; omega
        have hdisjQ : Disjoint S4 S6 := by
          rw [Finset.disjoint_left]; intro q h4 h6
          have := (mem_filter.mp h4).2; have := (mem_filter.mp h6).2; omega
        have hcPlus_le := hQ0 π hπ hp_ge3
        -- Isolation bound: `≤ S4.card / 8 + S6.card / 32`.
        have hiso_le : μJ.avg (fun B => (J.isoCount B : ℝ)) ≤
            (S4.card : ℝ) / 8 + (S6.card : ℝ) / 32 := by
          have hsum_iso : ∀ B : Finset (G.Crossing π),
              (J.isoCount B : ℝ) = ∑ q : Q, if J.starAt q ∩ B = ∅ then (1 : ℝ) else 0 := by
            intro B; unfold isoCount isoSet; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          simp_rw [hsum_iso]
          rw [μJ.avg_sum, ← hpartQ, sum_union hdisjQ]
          have hq4 : ∀ q ∈ S4, μJ.avg (fun B => if J.starAt q ∩ B = ∅ then (1 : ℝ) else 0) ≤ 1 / 8 := by
            intro q hq
            rw [Law.uniform_avg]
            have hnum : ∑ B ∈ J.cycleSpace, (if J.starAt q ∩ B = ∅ then (1 : ℝ) else 0) =
                ((J.cycleSpace.filter fun B => J.starAt q ∩ B = ∅).card : ℝ) := by
              rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
            rw [hnum]
            have hcb := J.card_iso_bound (by omega : 1 ≤ 4) hJ4 q
            have hd4 : J.deg q = 4 := (mem_filter.mp hq).2
            rw [hd4] at hcb; norm_num at hcb
            have hR : ((J.cycleSpace.filter fun B => J.starAt q ∩ B = ∅).card : ℝ) * 8 ≤
                (J.cycleSpace.card : ℝ) := by exact_mod_cast hcb
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr J.cycleSpace_nonempty.card_pos) (by norm_num)]
            linarith
          have hq6 : ∀ q ∈ S6, μJ.avg (fun B => if J.starAt q ∩ B = ∅ then (1 : ℝ) else 0) ≤ 1 / 32 := by
            intro q hq
            rw [Law.uniform_avg]
            have hnum : ∑ B ∈ J.cycleSpace, (if J.starAt q ∩ B = ∅ then (1 : ℝ) else 0) =
                ((J.cycleSpace.filter fun B => J.starAt q ∩ B = ∅).card : ℝ) := by
              rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
            rw [hnum]
            have hcb := J.card_iso_bound (by omega : 1 ≤ 4) hJ4 q
            have hd6 : 6 ≤ J.deg q := (mem_filter.mp hq).2
            have hexp : 5 ≤ J.deg q - J.deg q / 4 := by omega
            have h32 : 32 ≤ 2 ^ (J.deg q - J.deg q / 4) :=
              le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) hexp)
            have hmul : (J.cycleSpace.filter fun B => J.starAt q ∩ B = ∅).card * 32 ≤ J.cycleSpace.card :=
              (Nat.mul_le_mul_left _ h32).trans hcb
            have hR : ((J.cycleSpace.filter fun B => J.starAt q ∩ B = ∅).card : ℝ) * 32 ≤
                (J.cycleSpace.card : ℝ) := by exact_mod_cast hmul
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr J.cycleSpace_nonempty.card_pos) (by norm_num)]
            linarith
          have h1 : ∑ q ∈ S4, μJ.avg (fun B => if J.starAt q ∩ B = ∅ then (1 : ℝ) else 0) ≤ (S4.card : ℝ) / 8 := by
            calc _ ≤ ∑ _q ∈ S4, (1 / 8 : ℝ) := sum_le_sum hq4
              _ = (S4.card : ℝ) / 8 := by simp [div_eq_mul_inv]
          have h2 : ∑ q ∈ S6, μJ.avg (fun B => if J.starAt q ∩ B = ∅ then (1 : ℝ) else 0) ≤ (S6.card : ℝ) / 32 := by
            calc _ ≤ ∑ _q ∈ S6, (1 / 32 : ℝ) := sum_le_sum hq6
              _ = (S6.card : ℝ) / 32 := by simp [div_eq_mul_inv]
          linarith
        -- Sum degrees: `4 * S4.card + ∑_{q ∈ S6} deg q = 2 * m`!
        have hdeg_sum : (4 : ℝ) * (S4.card : ℝ) + ∑ q ∈ S6, (J.deg q : ℝ) = 2 * (m : ℝ) := by
          have htot : ∑ q : Q, (J.deg q : ℝ) = 2 * (m : ℝ) := by exact_mod_cast J.total_deg_nat
          rw [← hpartQ, sum_union hdisjQ] at htot
          have hS4_sum : ∑ q ∈ S4, (J.deg q : ℝ) = 4 * (S4.card : ℝ) := by
            calc ∑ q ∈ S4, (J.deg q : ℝ) = ∑ _q ∈ S4, (4 : ℝ) :=
                  sum_congr rfl fun q hq => by exact_mod_cast (mem_filter.mp hq).2
              _ = 4 * (S4.card : ℝ) := by simp [mul_comm]
          linarith
        have hS6_bound : (S6.card : ℝ) ≤ (∑ q ∈ S6, (J.deg q : ℝ)) / 6 := by
          have h : (6 : ℝ) * (S6.card : ℝ) ≤ ∑ q ∈ S6, (J.deg q : ℝ) := by
            calc (6 : ℝ) * (S6.card : ℝ) = ∑ _q ∈ S6, (6 : ℝ) := by simp [mul_comm]
              _ ≤ ∑ q ∈ S6, (J.deg q : ℝ) := sum_le_sum fun q hq => by exact_mod_cast (mem_filter.mp hq).2
          linarith
        have hsum_half : ∑ q ∈ S6, (J.deg q : ℝ) / 2 = (∑ q ∈ S6, (J.deg q : ℝ)) / 2 := by
          rw [← sum_div]
        have hmain : μJ.avg (fun B => (J.cPlus B : ℝ)) + μJ.avg (fun B => (J.isoCount B : ℝ)) - 1 ≤
            3 / 32 * (m : ℝ) - 5 / 16 := by
          change μJ.avg (fun B => (J.cPlus B : ℝ)) ≤
            ((S4.card : ℝ) + (∑ q ∈ S6, (J.deg q : ℝ) / 2) + 11) / 16 at hcPlus_le
          rw [hsum_half] at hcPlus_le
          linarith
        have hmR : (m : ℝ) ≤ 2 * n := by
          show (m : ℝ) ≤ 2 * (Fintype.card V : ℝ)
          exact_mod_cast hm_le_2n
        have hfin : 3 / 32 * (m : ℝ) - 5 / 16 ≤ (m : ℝ) * b := by
          dsimp only [b]
          have h5 : (5 : ℝ) * (m : ℝ) / (32 * n) ≤ 5 / 16 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have heq : (m : ℝ) * (3 / 32 - 5 / (32 * n)) = 3 / 32 * (m : ℝ) - 5 * (m : ℝ) / (32 * n) := by ring
          linarith
        exact hmain.trans hfin
  obtain ⟨ν, hν⟩ := G.joint_tour_law_of_partition_bound hconn μ
    (fun A hA => (mem_filter.mp hA).2) (fun _ => b) (fun _ => hb_nn) hpart
  refine ⟨ν, fun e => ?_⟩
  have hfair : μ.avg (fun A => if e ∈ A then (1 : ℝ) else 0) = 1 / 2 :=
    G.uniform_edge_marginal_eq_half (G.nonBridge_of_twoEdgeConnected h2ec e)
  have hle := hν e
  rw [hfair] at hle
  dsimp only [b, n] at hle
  have heq : (1 / 2 : ℝ) + 2 * (3 / 32 - 5 / (32 * (Fintype.card V : ℝ))) =
      11 / 16 - 5 / (16 * (Fintype.card V : ℝ)) := by ring
  linarith

end QuarticElevenEighths

end CubicTSP.Multigraph
