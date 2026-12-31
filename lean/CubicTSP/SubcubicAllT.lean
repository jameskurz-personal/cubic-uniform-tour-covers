module
public import CubicTSP.PottsAndExactRationalLedger

@[expose] public section

/-!
# All-Even-`T` Subcubic Coset Domination (Lemma 3.4)

This module proves the universal all-even-`T` coset domination theorem (Lemma 3.4) for finite
connected undirected loopless labelled multigraphs of maximum degree at most 3:

1. `cosetIn_empty_card_eq_two_pow_nullity`:
   Exact cycle-space cardinality `|J_∅(A)| = 2 ^ d(A)` where `d(A) = |A| + κ(V, A) - |V|`.
2. `nullity_le_circuitsIn_card`:
   For every edge subset `A ⊆ E` in any multigraph, `d(A) ≤ N_cyc(A)`, where `N_cyc(A)`
   counts minimal nonempty even subgraphs (simple circuits) contained in `A`.
3. `circuitsIn_card_eq_nullity_of_subcubic`:
   For any subcubic multigraph (`∀ v, deg_G(v) ≤ 3`) and any even subgraph `A ∈ J_∅`,
   distinct minimal even subgraphs inside `A` are pairwise disjoint and freely generate
   `J_∅(A)`, giving the exact equality `N_cyc(A) = d(A)`.
4. `sum_card_coset_empty_le`:
   For every connected multigraph `G` and every even `T ⊆ V`,
   `∑ A ∈ J_∅, |A| ≤ ∑ A ∈ J_T, |A|`.
5. `subcubic_all_T_coset_gap_identity` & `subcubic_all_T_coset_domination`:
   For every connected subcubic multigraph `G` and EVERY even `T ⊆ V` (no bound on `|T|`),
   `∑ A ∈ J_T, κ(V, A) ≤ ∑ A ∈ J_∅, κ(V, A)`, with the exact nonnegative circuit-surplus
   circuit-surplus gap decomposition.
-/

open Finset

namespace CubicTSP.Coset

namespace Multigraph

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### 1. Edge Insertion, Connected Components, and Cycle-Space Nullity -/

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma reachable_mono (G : Multigraph V E) {A B : Finset E} (hAB : A ⊆ B) {x y : V}
    (h : (G.toSimpleGraph A).Reachable x y) : (G.toSimpleGraph B).Reachable x y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj p ih =>
    rcases hadj with ⟨e, heA, huv⟩
    have hadj' : (G.toSimpleGraph B).Adj a b := ⟨e, hAB heA, huv⟩
    exact hadj'.reachable.trans ih

omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma reachable_insert_of_reachable (G : Multigraph V E) (A : Finset E) (e : E)
    (huv : (G.toSimpleGraph A).Reachable (G.u e) (G.v e)) (x y : V) :
    (G.toSimpleGraph (insert e A)).Reachable x y ↔ (G.toSimpleGraph A).Reachable x y := by
  constructor
  · intro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj p ih =>
      rcases hadj with ⟨e', he', hab⟩
      rw [mem_insert] at he'
      rcases he' with rfl | heA
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv.trans ih
        · exact huv.symm.trans ih
      · have hadj' : (G.toSimpleGraph A).Adj a b := ⟨e', heA, hab⟩
        exact hadj'.reachable.trans ih
  · exact G.reachable_mono (Finset.subset_insert e A)

omit [Fintype E] [DecidableEq V] in
lemma kappa_insert_of_reachable (G : Multigraph V E) (A : Finset E) (e : E)
    (huv : (G.toSimpleGraph A).Reachable (G.u e) (G.v e)) :
    G.kappa (insert e A) = G.kappa A := by
  unfold kappa
  apply Fintype.card_congr
  refine
    { toFun := Quot.lift (fun v => (G.toSimpleGraph A).connectedComponentMk v)
        (fun x y hr => SimpleGraph.ConnectedComponent.eq.mpr
          ((G.reachable_insert_of_reachable A e huv x y).mp hr))
      invFun := Quot.lift (fun v => (G.toSimpleGraph (insert e A)).connectedComponentMk v)
        (fun x y hr => SimpleGraph.ConnectedComponent.eq.mpr
          ((G.reachable_insert_of_reachable A e huv x y).mpr hr))
      left_inv := fun c => by obtain ⟨v, rfl⟩ := c.exists_rep; rfl
      right_inv := fun c => by obtain ⟨v, rfl⟩ := c.exists_rep; rfl }

omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma reachable_insert_iff (G : Multigraph V E) (A : Finset E) (e : E) (x y : V) :
    (G.toSimpleGraph (insert e A)).Reachable x y ↔
      (G.toSimpleGraph A).Reachable x y ∨
        ((G.toSimpleGraph A).Reachable x (G.u e) ∨ (G.toSimpleGraph A).Reachable x (G.v e)) ∧
        ((G.toSimpleGraph A).Reachable y (G.u e) ∨ (G.toSimpleGraph A).Reachable y (G.v e)) := by
  constructor
  · intro ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hadj p ih =>
      rcases hadj with ⟨e', he', hab⟩
      rcases mem_insert.mp he' with heq | heA
      · subst heq
        have ha : (G.toSimpleGraph A).Reachable a (G.u e') ∨
            (G.toSimpleGraph A).Reachable a (G.v e') := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (SimpleGraph.Reachable.refl _)
          · exact Or.inr (SimpleGraph.Reachable.refl _)
        have hb : (G.toSimpleGraph A).Reachable b (G.u e') ∨
            (G.toSimpleGraph A).Reachable b (G.v e') := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (SimpleGraph.Reachable.refl _)
          · exact Or.inl (SimpleGraph.Reachable.refl _)
        rcases ih with hbc | ⟨_, hc⟩
        · exact Or.inr ⟨ha, hb.imp (fun h => hbc.symm.trans h) (fun h => hbc.symm.trans h)⟩
        · exact Or.inr ⟨ha, hc⟩
      · have hab' : (G.toSimpleGraph A).Reachable a b :=
          SimpleGraph.Adj.reachable ⟨e', heA, hab⟩
        rcases ih with hbc | ⟨hb, hc⟩
        · exact Or.inl (hab'.trans hbc)
        · exact Or.inr ⟨hb.imp (fun h => hab'.trans h) (fun h => hab'.trans h), hc⟩
  · rintro (h | ⟨hx, hy⟩)
    · exact G.reachable_mono (Finset.subset_insert e A) h
    · have huv : (G.toSimpleGraph (insert e A)).Reachable (G.u e) (G.v e) :=
        SimpleGraph.Adj.reachable ⟨e, Finset.mem_insert_self e A, Or.inl ⟨rfl, rfl⟩⟩
      have hsub := Finset.subset_insert e A
      rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
      · exact (G.reachable_mono hsub hxu).trans (G.reachable_mono hsub hyu).symm
      · exact (G.reachable_mono hsub hxu).trans (huv.trans (G.reachable_mono hsub hyv).symm)
      · exact (G.reachable_mono hsub hxv).trans (huv.symm.trans (G.reachable_mono hsub hyu).symm)
      · exact (G.reachable_mono hsub hxv).trans (G.reachable_mono hsub hyv).symm

omit [Fintype E] [DecidableEq V] in
lemma kappa_insert_of_not_reachable (G : Multigraph V E) (A : Finset E) (e : E)
    (huv : ¬ (G.toSimpleGraph A).Reachable (G.u e) (G.v e)) :
    G.kappa (insert e A) + 1 = G.kappa A := by
  let cv : (G.toSimpleGraph A).ConnectedComponent := (G.toSimpleGraph A).connectedComponentMk (G.v e)
  let cu : (G.toSimpleGraph A).ConnectedComponent := (G.toSimpleGraph A).connectedComponentMk (G.u e)
  have hcuv : cu ≠ cv := fun h => huv (SimpleGraph.ConnectedComponent.exact h)
  let q : (G.toSimpleGraph A).ConnectedComponent → (G.toSimpleGraph (insert e A)).ConnectedComponent :=
    Quot.lift (fun x => (G.toSimpleGraph (insert e A)).connectedComponentMk x)
      (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr
        (G.reachable_mono (Finset.subset_insert e A) hr))
  have hcard_eq : (Finset.univ : Finset (G.toSimpleGraph (insert e A)).ConnectedComponent).card =
      ((Finset.univ : Finset (G.toSimpleGraph A).ConnectedComponent).erase cv).card := by
    symm
    apply Finset.card_bij (fun c _ => q c)
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ hc₁ c₂ hc₂ hq
      have hc₁_ne : c₁ ≠ cv := (Finset.mem_erase.mp hc₁).1
      have hc₂_ne : c₂ ≠ cv := (Finset.mem_erase.mp hc₂).1
      obtain ⟨x₁, rfl⟩ := c₁.exists_rep
      obtain ⟨x₂, rfl⟩ := c₂.exists_rep
      have hreach : (G.toSimpleGraph (insert e A)).Reachable x₁ x₂ :=
        SimpleGraph.ConnectedComponent.exact hq
      rw [G.reachable_insert_iff A e] at hreach
      rcases hreach with hr | ⟨hx₁, hx₂⟩
      · exact SimpleGraph.ConnectedComponent.eq.mpr hr
      · have hx₁u : (G.toSimpleGraph A).Reachable x₁ (G.u e) := by
          rcases hx₁ with h | h
          · exact h
          · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr h) hc₁_ne
        have hx₂u : (G.toSimpleGraph A).Reachable x₂ (G.u e) := by
          rcases hx₂ with h | h
          · exact h
          · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr h) hc₂_ne
        exact SimpleGraph.ConnectedComponent.eq.mpr (hx₁u.trans hx₂u.symm)
    · intro c' _
      obtain ⟨x, rfl⟩ := c'.exists_rep
      by_cases hx : (G.toSimpleGraph A).connectedComponentMk x = cv
      · refine ⟨cu, Finset.mem_erase.mpr ⟨hcuv, Finset.mem_univ _⟩, ?_⟩
        have hxv : (G.toSimpleGraph A).Reachable x (G.v e) :=
          SimpleGraph.ConnectedComponent.exact hx
        have huv' : (G.toSimpleGraph (insert e A)).Reachable (G.u e) (G.v e) :=
          SimpleGraph.Adj.reachable ⟨e, Finset.mem_insert_self e A, Or.inl ⟨rfl, rfl⟩⟩
        exact SimpleGraph.ConnectedComponent.eq.mpr
          (huv'.trans (G.reachable_mono (Finset.subset_insert e A) hxv).symm)
      · exact ⟨(G.toSimpleGraph A).connectedComponentMk x,
          Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
  unfold kappa
  rw [← Finset.card_univ, ← Finset.card_univ, hcard_eq,
      Finset.card_erase_add_one (Finset.mem_univ cv)]

omit [Fintype E] [DecidableEq V] in
lemma card_le_card_add_kappa (G : Multigraph V E) (A : Finset E) :
    Fintype.card V ≤ A.card + G.kappa A := by
  induction A using Finset.induction_on with
  | empty =>
    rw [card_empty, zero_add, G.kappa_empty]
  | insert e A he ih =>
    rw [Finset.card_insert_of_notMem he]
    by_cases h : (G.toSimpleGraph A).Reachable (G.u e) (G.v e)
    · rw [G.kappa_insert_of_reachable A e h]; omega
    · have hk := G.kappa_insert_of_not_reachable A e h; omega

/-- Cycle-space dimension (nullity / circuit rank) of an edge subset `A ⊆ E`:
`d(A) = |A| + κ(V, A) - |V|`. -/
noncomputable def nullity (G : Multigraph V E) (A : Finset E) : ℕ :=
  A.card + G.kappa A - Fintype.card V

omit [Fintype E] [DecidableEq V] in
lemma kappa_add_card_eq_card_add_nullity (G : Multigraph V E) (A : Finset E) :
    G.kappa A + A.card = Fintype.card V + G.nullity A := by
  have h := G.card_le_card_add_kappa A
  unfold nullity
  omega

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma nullity_empty (G : Multigraph V E) : G.nullity ∅ = 0 := by
  unfold nullity
  rw [card_empty, zero_add, G.kappa_empty, Nat.sub_self]

omit [Fintype E] [DecidableEq V] in
lemma nullity_insert_of_reachable (G : Multigraph V E) {A : Finset E} {e : E} (he : e ∉ A)
    (huv : (G.toSimpleGraph A).Reachable (G.u e) (G.v e)) :
    G.nullity (insert e A) = G.nullity A + 1 := by
  have h1 := G.kappa_add_card_eq_card_add_nullity A
  have h2 := G.kappa_add_card_eq_card_add_nullity (insert e A)
  rw [G.kappa_insert_of_reachable A e huv, Finset.card_insert_of_notMem he] at h2
  omega

omit [Fintype E] [DecidableEq V] in
lemma nullity_insert_of_not_reachable (G : Multigraph V E) {A : Finset E} {e : E} (he : e ∉ A)
    (huv : ¬ (G.toSimpleGraph A).Reachable (G.u e) (G.v e)) :
    G.nullity (insert e A) = G.nullity A := by
  have h1 := G.kappa_add_card_eq_card_add_nullity A
  have h2 := G.kappa_add_card_eq_card_add_nullity (insert e A)
  have hk := G.kappa_insert_of_not_reachable A e huv
  rw [Finset.card_insert_of_notMem he] at h2
  omega

/-- Exact cycle-space cardinality: for EVERY multigraph `G` and EVERY edge subset `A ⊆ E`,
`|(G.cosetIn A ∅)| = 2 ^ G.nullity A`. -/
theorem cosetIn_empty_card_eq_two_pow_nullity (G : Multigraph V E) (A : Finset E) :
    (G.cosetIn A ∅).card = 2 ^ G.nullity A := by
  induction A using Finset.induction_on with
  | empty =>
    rw [G.nullity_empty, pow_zero]
    have h1 : G.cosetIn ∅ ∅ = {∅} := by
      ext B
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and, subset_empty, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨G.boundary_empty, rfl⟩
    rw [h1, card_singleton]
  | insert e A he ih =>
    by_cases huv : (G.toSimpleGraph A).Reachable (G.u e) (G.v e)
    · rw [G.nullity_insert_of_reachable he huv, pow_succ, mul_two]
      have hsplit : (G.cosetIn (insert e A) ∅).card =
          ((G.cosetIn (insert e A) ∅).filter fun B => e ∈ B).card +
          ((G.cosetIn (insert e A) ∅).filter fun B => e ∉ B).card := by
        rw [Finset.card_filter_add_card_filter_not]
      have hnot : ((G.cosetIn (insert e A) ∅).filter fun B => e ∉ B) = G.cosetIn A ∅ := by
        ext B
        simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨hbd, hsub⟩, hne⟩
          refine ⟨hbd, fun e' he' => ?_⟩
          rcases mem_insert.mp (hsub he') with rfl | hA
          · exact absurd he' hne
          · exact hA
        · rintro ⟨hbd, hsub⟩
          exact ⟨⟨hbd, hsub.trans (Finset.subset_insert e A)⟩, fun h => he (hsub h)⟩
      have hmem : ((G.cosetIn (insert e A) ∅).filter fun B => e ∈ B).card =
          (G.cosetIn A {G.u e, G.v e}).card := by
        apply Finset.card_bij (fun B _ => B.erase e)
        · intro B hB
          simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hB ⊢
          rcases hB with ⟨⟨hbd, hsub⟩, heB⟩
          refine ⟨?_, fun e' he' => ?_⟩
          · have hsd : B.erase e = symmDiff {e} B := by
              ext x; by_cases hx : x = e <;> simp [mem_symmDiff, hx, heB]
            rw [hsd, G.boundary_symmDiff, G.boundary_singleton, hbd,
                ← Finset.bot_eq_empty, symmDiff_bot]
          · rcases mem_erase.mp he' with ⟨hne, he'B⟩
            rcases mem_insert.mp (hsub he'B) with rfl | hA
            · exact absurd rfl hne
            · exact hA
        · intro B₁ hB₁ B₂ hB₂ heq
          simp only [mem_filter] at hB₁ hB₂
          rw [← Finset.insert_erase hB₁.2, ← Finset.insert_erase hB₂.2, heq]
        · intro B' hB'
          simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hB'
          have hneB' : e ∉ B' := fun h => he (hB'.2 h)
          refine ⟨insert e B', ?_, Finset.erase_insert hneB'⟩
          simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
          refine ⟨⟨?_, Finset.insert_subset_insert e hB'.2⟩, Finset.mem_insert_self e B'⟩
          have hins : insert e B' = symmDiff {e} B' := by
            ext x; by_cases hx : x = e <;> simp [mem_symmDiff, hx, hneB']
          rw [hins, G.boundary_symmDiff, G.boundary_singleton, hB'.1, symmDiff_self,
              Finset.bot_eq_empty]
      have hpair_ne : (G.cosetIn A {G.u e, G.v e}).Nonempty := by
        obtain ⟨P, hPA, hPbd⟩ := G.exists_boundary_symmDiff_pair huv
        refine ⟨P, ?_⟩
        simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
        refine ⟨?_, hPA⟩
        rw [hPbd]
        ext x
        have hne : G.u e ≠ G.v e := G.loopless e
        simp only [mem_symmDiff, mem_singleton, mem_insert]
        by_cases hxu : x = G.u e <;> by_cases hxv : x = G.v e <;> simp [hxu, hxv]
        · exact absurd (hxu.symm.trans hxv) hne
        · subst hxu; exact hne
        · subst hxv; exact hne.symm
      obtain ⟨P₀, hP₀⟩ := hpair_ne
      rw [hsplit, hnot, hmem, G.cosetIn_card_eq_of_mem hP₀, ih]
    · rw [G.nullity_insert_of_not_reachable he huv, ← ih]
      congr 1
      ext B
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hbd, hsub⟩
        refine ⟨hbd, fun e' he' => ?_⟩
        rcases mem_insert.mp (hsub he') with heq | hA
        · exfalso
          have heB : e ∈ B := heq ▸ he'
          have hBe : B.erase e ∈ G.cosetIn A {G.u e, G.v e} := by
            simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
            refine ⟨?_, fun x hx => ?_⟩
            · have hsd : B.erase e = symmDiff {e} B := by
                ext z; by_cases hz : z = e <;> simp [mem_symmDiff, hz, heB]
              rw [hsd, G.boundary_symmDiff, G.boundary_singleton, hbd,
                  ← Finset.bot_eq_empty, symmDiff_bot]
            · rcases mem_erase.mp hx with ⟨hne, hxB⟩
              rcases mem_insert.mp (hsub hxB) with hx_eq | hA
              · exact absurd hx_eq hne
              · exact hA
          have hcomp := (G.exists_mem_cosetIn_iff A {G.u e, G.v e}).mp ⟨B.erase e, hBe⟩
            ((G.toSimpleGraph A).connectedComponentMk (G.u e))
          have hfilt : ({G.u e, G.v e} : Finset V).filter
              (fun v => (G.toSimpleGraph A).connectedComponentMk v =
                (G.toSimpleGraph A).connectedComponentMk (G.u e)) = {G.u e} := by
            ext v
            simp only [mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hmk⟩
              · rfl
              · exact absurd (SimpleGraph.ConnectedComponent.exact hmk).symm huv
            · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
          rw [hfilt, card_singleton] at hcomp
          exact absurd hcomp (by decide)
        · exact hA
      · rintro ⟨hbd, hsub⟩
        exact ⟨hbd, hsub.trans (Finset.subset_insert e A)⟩

omit [DecidableEq V] [DecidableEq E] in
lemma kappa_univ_eq_one_of_connected (G : Multigraph V E) (hconn : G.Connected) [Nonempty V] :
    G.kappa Finset.univ = 1 := by
  unfold kappa
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [Fintype.card_eq_one_iff]
  refine ⟨(G.toSimpleGraph Finset.univ).connectedComponentMk v₀, fun c => ?_⟩
  obtain ⟨v, rfl⟩ := c.exists_rep
  exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v v₀)

/-! ### 2. Minimal Nonempty Even Subgraphs (Circuits) & Universal Lower Bound `d(A) ≤ N_cyc(A)` -/

/-- A circuit (simple cycle, allowing digons on parallel edges) is a minimal nonempty even
edge subset. -/
def isCircuit (G : Multigraph V E) (C : Finset E) : Prop :=
  C.Nonempty ∧ G.boundary C = ∅ ∧ ∀ C' ⊂ C, C'.Nonempty → G.boundary C' ≠ ∅

/-- All circuits contained in `A ⊆ E`. -/
noncomputable def circuitsIn (G : Multigraph V E) (A : Finset E) : Finset (Finset E) :=
  A.powerset.filter fun C => G.isCircuit C

omit [Fintype E] in
/-- Every even subgraph `B` containing an edge `e` contains a circuit `C ⊆ B` with `e ∈ C`. -/
lemma exists_circuit_mem_of_even (G : Multigraph V E) {B : Finset E} {e : E}
    (hB : G.boundary B = ∅) (heB : e ∈ B) :
    ∃ C ⊆ B, e ∈ C ∧ G.isCircuit C := by
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases hmin : ∀ C' ⊂ B, C'.Nonempty → G.boundary C' ≠ ∅
    · exact ⟨B, Finset.Subset.refl B, heB, ⟨e, heB⟩, hB, hmin⟩
    · push Not at hmin
      obtain ⟨C', hC'sub, hC'ne, hC'bd⟩ := hmin
      by_cases heC' : e ∈ C'
      · have hlt : C'.card < n := hcard ▸ Finset.card_lt_card hC'sub
        obtain ⟨C, hCC', heC, hCcirc⟩ := ih C'.card hlt hC'bd heC' rfl
        exact ⟨C, hCC'.trans hC'sub.1, heC, hCcirc⟩
      · set D := B \ C'
        have hDsub : D ⊆ B := Finset.sdiff_subset
        have heD : e ∈ D := Finset.mem_sdiff.mpr ⟨heB, heC'⟩
        have hDbd : G.boundary D = ∅ := by
          have hsd : D = symmDiff B C' := by
            ext x; simp only [D, mem_sdiff, mem_symmDiff]
            have h1 : x ∈ C' → x ∈ B := fun hx => hC'sub.1 hx
            tauto
          rw [hsd, G.boundary_symmDiff, hB, hC'bd, symmDiff_self, Finset.bot_eq_empty]
        have hlt : D.card < n := by
          have hcard_eq : D.card + C'.card = B.card := Finset.card_sdiff_add_card_eq_card hC'sub.1
          have hpos : 0 < C'.card := Finset.card_pos.mpr hC'ne
          omega
        obtain ⟨C, hCD, heC, hCcirc⟩ := ih D.card hlt hDbd heD rfl
        exact ⟨C, hCD.trans hDsub, heC, hCcirc⟩

omit [Fintype E] in
/-- Universal Circuit-Rank Lower Bound: for EVERY multigraph `G` and EVERY `A ⊆ E`,
`d(A) ≤ N_cyc(A)`. -/
theorem nullity_le_circuitsIn_card (G : Multigraph V E) (A : Finset E) :
    G.nullity A ≤ (G.circuitsIn A).card := by
  induction A using Finset.induction_on with
  | empty =>
    rw [G.nullity_empty]
    exact Nat.zero_le _
  | insert e A he ih =>
    have hsub : G.circuitsIn A ⊆ G.circuitsIn (insert e A) := by
      intro C hC
      simp only [circuitsIn, mem_filter, mem_powerset] at hC ⊢
      exact ⟨hC.1.trans (Finset.subset_insert e A), hC.2⟩
    by_cases huv : (G.toSimpleGraph A).Reachable (G.u e) (G.v e)
    · rw [G.nullity_insert_of_reachable he huv]
      obtain ⟨P, hPA, hPbd⟩ := G.exists_boundary_symmDiff_pair huv
      have heP : e ∉ P := fun h => he (hPA h)
      let B := insert e P
      have hBbd : G.boundary B = ∅ := by
        have hins : B = symmDiff {e} P := by
          ext x; by_cases hx : x = e <;> simp [B, mem_symmDiff, hx, heP]
        rw [hins, G.boundary_symmDiff, G.boundary_singleton, hPbd]
        have hab : ({G.u e, G.v e} : Finset V) = symmDiff {G.u e} {G.v e} := by
          ext x
          have hne : G.u e ≠ G.v e := G.loopless e
          simp only [mem_symmDiff, mem_insert, mem_singleton]
          by_cases hxu : x = G.u e <;> by_cases hxv : x = G.v e <;> simp [hxu, hxv]
          · exact absurd (hxu.symm.trans hxv) hne
          · subst hxu; exact hne
          · subst hxv; exact hne.symm
        rw [hab, symmDiff_self, Finset.bot_eq_empty]
      obtain ⟨C, hCB, heC, hCcirc⟩ :=
        G.exists_circuit_mem_of_even hBbd (Finset.mem_insert_self e P)
      have hC_in : C ∈ G.circuitsIn (insert e A) := by
        simp only [circuitsIn, mem_filter, mem_powerset]
        exact ⟨hCB.trans (Finset.insert_subset_insert e hPA), hCcirc⟩
      have hC_notin : C ∉ G.circuitsIn A := by
        simp only [circuitsIn, mem_filter, mem_powerset, not_and]
        intro hCA _
        exact he (hCA heC)
      have hcard_lt : (G.circuitsIn A).card < (G.circuitsIn (insert e A)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => hC_notin (heq ▸ hC_in)⟩)
      omega
    · rw [G.nullity_insert_of_not_reachable he huv]
      exact ih.trans (Finset.card_le_card hsub)

/-! ### 3. Subcubic Equality: `N_cyc(A) = d(A)` for Every Even `A ∈ J_∅` -/

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma deg_mono (G : Multigraph V E) {A B : Finset E} (hAB : A ⊆ B) (v : V) :
    G.deg A v ≤ G.deg B v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hAB)

/-- In a subcubic multigraph (`∀ v, deg_G(v) ≤ 3`), if `A ∈ J_∅` and `C₁, C₂ ⊆ A` are even,
then `C₁ ∩ C₂` is also even. -/
lemma boundary_inter_eq_empty_of_subcubic (G : Multigraph V E)
    (hsubcubic : ∀ v : V, G.deg Finset.univ v ≤ 3)
    {A C₁ C₂ : Finset E} (hA : G.boundary A = ∅)
    (hC₁A : C₁ ⊆ A) (hC₂A : C₂ ⊆ A)
    (hC₁ : G.boundary C₁ = ∅) (hC₂ : G.boundary C₂ = ∅) :
    G.boundary (C₁ ∩ C₂) = ∅ := by
  ext v
  simp only [mem_boundary, notMem_empty, iff_false, Nat.not_odd_iff_even]
  have hEvenA : Even (G.deg A v) := by
    rw [← Nat.not_odd_iff_even, ← G.mem_boundary A v, hA]; simp
  have hEvenC₁ : Even (G.deg C₁ v) := by
    rw [← Nat.not_odd_iff_even, ← G.mem_boundary C₁ v, hC₁]; simp
  have hEvenC₂ : Even (G.deg C₂ v) := by
    rw [← Nat.not_odd_iff_even, ← G.mem_boundary C₂ v, hC₂]; simp
  have hleA : G.deg A v ≤ 2 := by
    have h3 : G.deg A v ≤ 3 := (G.deg_mono (Finset.subset_univ A) v).trans (hsubcubic v)
    rcases hEvenA with ⟨k, hk⟩; omega
  have hleC₁ : G.deg C₁ v ≤ G.deg A v := G.deg_mono hC₁A v
  rcases hEvenC₁ with ⟨k₁, hk₁⟩
  by_cases hk10 : k₁ = 0
  · have hdeg0 : G.deg C₁ v = 0 := by omega
    have h0 : G.deg (C₁ ∩ C₂) v ≤ G.deg C₁ v := G.deg_mono Finset.inter_subset_left v
    have hdeg_inter : G.deg (C₁ ∩ C₂) v = 0 := by omega
    rw [hdeg_inter]; exact ⟨0, rfl⟩
  · have hdegC₁_eq : G.deg C₁ v = G.deg A v := by omega
    have hinc_eq : C₁.filter (fun e => G.u e = v ∨ G.v e = v) =
        A.filter (fun e => G.u e = v ∨ G.v e = v) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hC₁A) (by unfold deg at hdegC₁_eq; omega)
    have hinc_inter : (C₁ ∩ C₂).filter (fun e => G.u e = v ∨ G.v e = v) =
        C₂.filter (fun e => G.u e = v ∨ G.v e = v) := by
      ext e
      simp only [mem_filter, mem_inter]
      constructor
      · exact fun h => ⟨h.1.2, h.2⟩
      · rintro ⟨heC₂, huv⟩
        have heA : e ∈ A.filter (fun e => G.u e = v ∨ G.v e = v) :=
          mem_filter.mpr ⟨hC₂A heC₂, huv⟩
        rw [← hinc_eq] at heA
        exact ⟨⟨(mem_filter.mp heA).1, heC₂⟩, huv⟩
    change Even ((C₁ ∩ C₂).filter fun e => G.u e = v ∨ G.v e = v).card
    rw [hinc_inter]
    exact hEvenC₂

/-- In a subcubic graph, distinct circuits contained in an even subgraph `A ∈ J_∅` are
pairwise edge-disjoint. -/
lemma circuitsIn_disjoint_of_subcubic (G : Multigraph V E)
    (hsubcubic : ∀ v : V, G.deg Finset.univ v ≤ 3)
    {A : Finset E} (hA : G.boundary A = ∅)
    {C₁ C₂ : Finset E} (h₁ : C₁ ∈ G.circuitsIn A) (h₂ : C₂ ∈ G.circuitsIn A) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  simp only [circuitsIn, mem_filter, mem_powerset] at h₁ h₂
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hinter_ne : (C₁ ∩ C₂).Nonempty := ⟨e, Finset.mem_inter.mpr ⟨he₁, he₂⟩⟩
  have hinter_bd : G.boundary (C₁ ∩ C₂) = ∅ :=
    G.boundary_inter_eq_empty_of_subcubic hsubcubic hA h₁.1 h₂.1 h₁.2.2.1 h₂.2.2.1
  have hsub₁ : C₁ ∩ C₂ = C₁ := by
    by_contra hne1
    exact h₁.2.2.2 (C₁ ∩ C₂) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
      hinter_ne hinter_bd
  have hsub₂ : C₁ ∩ C₂ = C₂ := by
    by_contra hne2
    exact h₂.2.2.2 (C₁ ∩ C₂) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne2⟩)
      hinter_ne hinter_bd
  exact hne (hsub₁.symm.trans hsub₂)

omit [Fintype E] in
lemma boundary_biUnion_eq_empty (G : Multigraph V E) (S : Finset (Finset E))
    (heven : ∀ C ∈ S, G.boundary C = ∅)
    (hdisj : (S : Set (Finset E)).PairwiseDisjoint id) :
    G.boundary (S.biUnion id) = ∅ := by
  induction S using Finset.induction_on with
  | empty => simp [G.boundary_empty]
  | insert C S hCS ih =>
    rw [Finset.biUnion_insert, id_eq]
    have hdisj_CS : Disjoint C (S.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro D hDS
      exact hdisj (Finset.mem_insert_self C S) (Finset.mem_insert_of_mem hDS)
        (fun h => hCS (h ▸ hDS))
    rw [union_eq_symmDiff_of_disjoint hdisj_CS, G.boundary_symmDiff,
        heven C (Finset.mem_insert_self C S)]
    have ih' := ih (fun D hD => heven D (Finset.mem_insert_of_mem hD))
      (hdisj.subset (Finset.subset_insert C S))
    rw [ih', symmDiff_self, Finset.bot_eq_empty]

/-- In a subcubic multigraph, every even subgraph `A ∈ J_∅` has `N_cyc(A) = d(A)`. -/
theorem circuitsIn_card_eq_nullity_of_subcubic (G : Multigraph V E)
    (hsubcubic : ∀ v : V, G.deg Finset.univ v ≤ 3)
    {A : Finset E} (hA : A ∈ G.coset ∅) :
    (G.circuitsIn A).card = G.nullity A := by
  simp only [coset, mem_filter, mem_univ, true_and] at hA
  have hpair : (G.circuitsIn A : Set (Finset E)).PairwiseDisjoint id := fun C₁ h₁ C₂ h₂ hne =>
    G.circuitsIn_disjoint_of_subcubic hsubcubic hA h₁ h₂ hne
  have hbij : (G.cosetIn A ∅).card = 2 ^ (G.circuitsIn A).card := by
    rw [← Finset.card_powerset]
    symm
    apply Finset.card_bij (fun S _ => S.biUnion id)
    · intro S hS
      rw [mem_powerset] at hS
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
      refine ⟨G.boundary_biUnion_eq_empty S (fun C hC => ?_) (hpair.subset hS), ?_⟩
      · have hC' := hS hC
        simp only [circuitsIn, mem_filter, mem_powerset] at hC'
        exact hC'.2.2.1
      · rw [Finset.biUnion_subset]
        intro C hC
        have hC' := hS hC
        simp only [circuitsIn, mem_filter, mem_powerset] at hC'
        exact hC'.1
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [mem_powerset] at hS₁ hS₂
      ext C
      constructor
      · intro hC₁
        have hCcirc := hS₁ hC₁
        simp only [circuitsIn, mem_filter, mem_powerset] at hCcirc
        obtain ⟨e, heC⟩ := hCcirc.2.1
        have heU : e ∈ S₁.biUnion id := Finset.mem_biUnion.mpr ⟨C, hC₁, heC⟩
        rw [heq, Finset.mem_biUnion] at heU
        obtain ⟨C', hC'₂, heC'⟩ := heU
        by_cases hCC' : C = C'
        · exact hCC' ▸ hC'₂
        · exact absurd heC' (Finset.disjoint_left.mp
            (G.circuitsIn_disjoint_of_subcubic hsubcubic hA (hS₁ hC₁) (hS₂ hC'₂) hCC') heC)
      · intro hC₂
        have hCcirc := hS₂ hC₂
        simp only [circuitsIn, mem_filter, mem_powerset] at hCcirc
        obtain ⟨e, heC⟩ := hCcirc.2.1
        have heU : e ∈ S₂.biUnion id := Finset.mem_biUnion.mpr ⟨C, hC₂, heC⟩
        rw [← heq, Finset.mem_biUnion] at heU
        obtain ⟨C', hC'₁, heC'⟩ := heU
        by_cases hCC' : C = C'
        · exact hCC' ▸ hC'₁
        · exact absurd heC' (Finset.disjoint_left.mp
            (G.circuitsIn_disjoint_of_subcubic hsubcubic hA (hS₂ hC₂) (hS₁ hC'₁) hCC') heC)
    · intro B hB
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hB
      rcases hB with ⟨hBbd, hBA⟩
      suffices hdecomp : ∀ (B : Finset E), B ⊆ A → G.boundary B = ∅ →
          ∃ S ∈ (G.circuitsIn A).powerset, S.biUnion id = B by
        obtain ⟨S, hSmem, hSeq⟩ := hdecomp B hBA hBbd
        exact ⟨S, hSmem, hSeq⟩
      intro B₀ hB₀A hB₀bd
      induction hcard : B₀.card using Nat.strong_induction_on generalizing B₀ with
      | ind n ih =>
        by_cases hB₀ : B₀ = ∅
        · exact ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [hB₀]⟩
        · obtain ⟨e, heB₀⟩ := Finset.ne_empty_iff_nonempty.mp hB₀
          obtain ⟨C, hCB₀, heC, hCcirc⟩ := G.exists_circuit_mem_of_even hB₀bd heB₀
          have hC_in : C ∈ G.circuitsIn A := by
            simp only [circuitsIn, mem_filter, mem_powerset]
            exact ⟨hCB₀.trans hB₀A, hCcirc⟩
          set D := B₀ \ C
          have hDbd : G.boundary D = ∅ := by
            have hsd : D = symmDiff B₀ C := by
              ext x; simp only [D, mem_sdiff, mem_symmDiff]
              have h1 : x ∈ C → x ∈ B₀ := fun hx => hCB₀ hx
              tauto
            rw [hsd, G.boundary_symmDiff, hB₀bd, hCcirc.2.1, symmDiff_self, Finset.bot_eq_empty]
          have hlt : D.card < n := by
            have hcard_eq : D.card + C.card = B₀.card := Finset.card_sdiff_add_card_eq_card hCB₀
            have hpos : 0 < C.card := Finset.card_pos.mpr ⟨e, heC⟩
            omega
          obtain ⟨S, hSmem, hSeq⟩ := ih D.card hlt D (Finset.sdiff_subset.trans hB₀A) hDbd rfl
          rw [mem_powerset] at hSmem
          refine ⟨insert C S, Finset.mem_powerset.mpr (Finset.insert_subset hC_in hSmem), ?_⟩
          rw [Finset.biUnion_insert, hSeq]
          exact Finset.union_sdiff_of_subset hCB₀
  rw [G.cosetIn_empty_card_eq_two_pow_nullity A] at hbij
  exact Nat.pow_right_injective (by norm_num : 1 < 2) hbij.symm

/-! ### 4. Edge-Marginal Symmetry & Expected Size Comparison -/

/-- If an edge `e` belongs to some even subgraph `C ∈ J_∅` (i.e., `e` is not a bridge),
then `e` belongs to exactly half of every coset `J_T`. -/
theorem edge_marginal_half_of_even_cover (G : Multigraph V E) {e : E}
    (hcov : ∃ C ∈ G.coset ∅, e ∈ C) (T : Finset V) :
    2 * ((G.coset T).filter fun A => e ∈ A).card = (G.coset T).card := by
  obtain ⟨C, hC, heC⟩ := hcov
  simp only [coset, mem_filter, mem_univ, true_and] at hC
  have hbij : ((G.coset T).filter fun A => e ∈ A).card =
      ((G.coset T).filter fun A => e ∉ A).card := by
    apply Finset.card_bij (fun A _ => symmDiff C A)
    · intro A hA
      simp only [coset, mem_filter, mem_univ, true_and] at hA ⊢
      refine ⟨?_, ?_⟩
      · rw [G.boundary_symmDiff, hC, hA.1, ← Finset.bot_eq_empty, bot_symmDiff]
      · simp [mem_symmDiff, heC, hA.2]
    · intro A₁ _ A₂ _ heq
      have := congrArg (symmDiff C) heq
      simpa [symmDiff_symmDiff_cancel_left] using this
    · intro B hB
      simp only [coset, mem_filter, mem_univ, true_and] at hB
      refine ⟨symmDiff C B, ?_, by simp [symmDiff_symmDiff_cancel_left]⟩
      simp only [coset, mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [G.boundary_symmDiff, hC, hB.1, ← Finset.bot_eq_empty, bot_symmDiff]
      · simp [mem_symmDiff, heC, hB.2]
  have hsplit := Finset.card_filter_add_card_filter_not (s := G.coset T) (p := fun A => e ∈ A)
  omega

/-- Universal Edge-Size Domination: for every connected multigraph `G` and every even `T ⊆ V`,
`∑_{A ∈ J_∅} |A| ≤ ∑_{A ∈ J_T} |A|` (the gap is the total bridge usage in `J_T`). -/
theorem sum_card_coset_empty_le (G : Multigraph V E) (hconn : G.Connected)
    {T : Finset V} (hT : Even T.card) :
    ∑ A ∈ G.coset ∅, A.card ≤ ∑ A ∈ G.coset T, A.card := by
  have hswap : ∀ (T' : Finset V),
      ∑ A ∈ G.coset T', A.card =
        ∑ e : E, ((G.coset T').filter fun A => e ∈ A).card := by
    intro T'
    calc ∑ A ∈ G.coset T', A.card
        = ∑ A ∈ G.coset T', ∑ e : E, if e ∈ A then 1 else 0 := by
          apply Finset.sum_congr rfl; intro A _
          rw [← Finset.card_filter]
          congr 1; ext e; simp
      _ = ∑ e : E, ∑ A ∈ G.coset T', if e ∈ A then 1 else 0 := Finset.sum_comm
      _ = ∑ e : E, ((G.coset T').filter fun A => e ∈ A).card := by
          apply Finset.sum_congr rfl; intro e _; rw [← Finset.card_filter]
  rw [hswap ∅, hswap T]
  apply Finset.sum_le_sum
  intro e _
  by_cases hcov : ∃ C ∈ G.coset ∅, e ∈ C
  · have h1 := G.edge_marginal_half_of_even_cover hcov ∅
    have h2 := G.edge_marginal_half_of_even_cover hcov T
    have hceq := G.coset_card_eq hconn hT
    omega
  · push Not at hcov
    have hzero : ((G.coset ∅).filter fun A => e ∈ A) = ∅ := by
      ext A; simp only [mem_filter, notMem_empty, iff_false, not_and]
      exact hcov A
    rw [hzero, card_empty]
    exact Nat.zero_le _

/-! ### 5. Main Theorem: All-Even-`T` Subcubic Coset Domination (Lemma 3.4) -/

/-- Double-counting swap for total circuit containment across a coset `J_T`. -/
lemma sum_circuitsIn_card_eq (G : Multigraph V E) (T : Finset V) :
    ∑ A ∈ G.coset T, (G.circuitsIn A).card =
      ∑ C ∈ G.circuitsIn Finset.univ, ((G.coset T).filter fun A => C ⊆ A).card := by
  calc ∑ A ∈ G.coset T, (G.circuitsIn A).card
      = ∑ A ∈ G.coset T, ∑ C ∈ G.circuitsIn Finset.univ, if C ⊆ A then 1 else 0 := by
        apply Finset.sum_congr rfl; intro A _
        rw [← Finset.card_filter]
        congr 1; ext C
        simp only [circuitsIn, mem_filter, mem_powerset, Finset.subset_univ, true_and]
        tauto
    _ = ∑ C ∈ G.circuitsIn Finset.univ, ∑ A ∈ G.coset T, if C ⊆ A then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ C ∈ G.circuitsIn Finset.univ, ((G.coset T).filter fun A => C ⊆ A).card := by
        apply Finset.sum_congr rfl; intro C _; rw [← Finset.card_filter]

/-- **Exact Nonnegative Circuit-Surplus Gap Identity (Lemma 3.4):**
For every connected subcubic multigraph `G` and every even `T ⊆ V`, the difference
`∑_{A ∈ J_∅} κ(V, A) - ∑_{A ∈ J_T} κ(V, A)` decomposes into three explicit nonnegative
integer sums: bridge size excess, circuit-surplus `N_cyc(A) - d(A)`, and circuit-containment
domination gap `#{A ∈ J_∅ : C ⊆ A} - #{A ∈ J_T : C ⊆ A}`. -/
theorem subcubic_all_T_coset_gap_identity (G : Multigraph V E) (hconn : G.Connected)
    (hsubcubic : ∀ v : V, G.deg Finset.univ v ≤ 3) {T : Finset V} (hT : Even T.card) :
    (∑ A ∈ G.coset T, G.kappa A) +
      ((∑ A ∈ G.coset T, A.card) - (∑ A ∈ G.coset ∅, A.card)) +
      (∑ A ∈ G.coset T, ((G.circuitsIn A).card - G.nullity A)) +
      (∑ C ∈ G.circuitsIn Finset.univ,
        (((G.coset ∅).filter fun A => C ⊆ A).card -
         ((G.coset T).filter fun A => C ⊆ A).card)) =
    ∑ A ∈ G.coset ∅, G.kappa A := by
  have hcard_eq : (G.coset T).card = (G.coset ∅).card := G.coset_card_eq hconn hT
  have hsize_le : ∑ A ∈ G.coset ∅, A.card ≤ ∑ A ∈ G.coset T, A.card :=
    G.sum_card_coset_empty_le hconn hT
  have heulerT : (∑ A ∈ G.coset T, G.kappa A) + (∑ A ∈ G.coset T, A.card) =
      (G.coset T).card * Fintype.card V + ∑ A ∈ G.coset T, G.nullity A := by
    rw [← Finset.sum_add_distrib]
    calc ∑ A ∈ G.coset T, (G.kappa A + A.card)
        = ∑ A ∈ G.coset T, (Fintype.card V + G.nullity A) :=
          Finset.sum_congr rfl fun A _ => G.kappa_add_card_eq_card_add_nullity A
      _ = (∑ _A ∈ G.coset T, Fintype.card V) + ∑ A ∈ G.coset T, G.nullity A :=
          Finset.sum_add_distrib
      _ = (G.coset T).card * Fintype.card V + ∑ A ∈ G.coset T, G.nullity A := by simp
  have heuler0 : (∑ A ∈ G.coset ∅, G.kappa A) + (∑ A ∈ G.coset ∅, A.card) =
      (G.coset ∅).card * Fintype.card V + ∑ A ∈ G.coset ∅, G.nullity A := by
    rw [← Finset.sum_add_distrib]
    calc ∑ A ∈ G.coset ∅, (G.kappa A + A.card)
        = ∑ A ∈ G.coset ∅, (Fintype.card V + G.nullity A) :=
          Finset.sum_congr rfl fun A _ => G.kappa_add_card_eq_card_add_nullity A
      _ = (∑ _A ∈ G.coset ∅, Fintype.card V) + ∑ A ∈ G.coset ∅, G.nullity A :=
          Finset.sum_add_distrib
      _ = (G.coset ∅).card * Fintype.card V + ∑ A ∈ G.coset ∅, G.nullity A := by simp
  have hsurplus : (∑ A ∈ G.coset T, G.nullity A) +
      (∑ A ∈ G.coset T, ((G.circuitsIn A).card - G.nullity A)) =
      ∑ A ∈ G.coset T, (G.circuitsIn A).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    have := G.nullity_le_circuitsIn_card A
    omega
  have hcyc_gap : (∑ C ∈ G.circuitsIn Finset.univ, ((G.coset T).filter fun A => C ⊆ A).card) +
      (∑ C ∈ G.circuitsIn Finset.univ,
        (((G.coset ∅).filter fun A => C ⊆ A).card -
         ((G.coset T).filter fun A => C ⊆ A).card)) =
      ∑ C ∈ G.circuitsIn Finset.univ, ((G.coset ∅).filter fun A => C ⊆ A).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C hC
    simp only [circuitsIn, mem_filter, mem_powerset] at hC
    have hCeven : C ∈ G.coset ∅ := by
      simp only [coset, mem_filter, mem_univ, true_and]
      exact hC.2.2.1
    have hle := G.cycle_space_containment_domination hCeven T
    omega
  have hsub0 : ∑ A ∈ G.coset ∅, (G.circuitsIn A).card = ∑ A ∈ G.coset ∅, G.nullity A :=
    Finset.sum_congr rfl fun A hA => G.circuitsIn_card_eq_nullity_of_subcubic hsubcubic hA
  rw [← G.sum_circuitsIn_card_eq T, ← G.sum_circuitsIn_card_eq ∅, hsub0] at hcyc_gap
  rw [hcard_eq] at heulerT
  omega

/-- **All-Even-`T` Subcubic Coset Domination (Lemma 3.4):**
For EVERY finite connected undirected loopless labelled multigraph `G` with maximum degree
at most 3 (`∀ v, deg_G(v) ≤ 3`) and EVERY even-cardinality terminal set `T ⊆ V`,
`∑_{A ∈ J_T} κ(V, A) ≤ ∑_{A ∈ J_∅} κ(V, A)`. -/
theorem subcubic_all_T_coset_domination (G : Multigraph V E) (hconn : G.Connected)
    (hsubcubic : ∀ v : V, G.deg Finset.univ v ≤ 3) {T : Finset V} (hT : Even T.card) :
    ∑ A ∈ G.coset T, G.kappa A ≤ ∑ A ∈ G.coset ∅, G.kappa A := by
  have hgap := G.subcubic_all_T_coset_gap_identity hconn hsubcubic hT
  omega

/-- Unified Palomar-ready bundle for Lemma 3.4: equal coset cardinality AND
all-even-`T` component-sum domination for every connected subcubic multigraph. -/
theorem subcubic_all_T_coset_domination_with_card (G : Multigraph V E) (hconn : G.Connected)
    (hsubcubic : ∀ v : V, G.deg Finset.univ v ≤ 3) {T : Finset V} (hT : Even T.card) :
    (G.coset T).card = (G.coset ∅).card ∧
      ∑ A ∈ G.coset T, G.kappa A ≤ ∑ A ∈ G.coset ∅, G.kappa A :=
  ⟨G.coset_card_eq hconn hT, G.subcubic_all_T_coset_domination hconn hsubcubic hT⟩

end Multigraph

end CubicTSP.Coset
