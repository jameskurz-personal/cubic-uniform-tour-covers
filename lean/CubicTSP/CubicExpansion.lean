module
public import CubicTSP.CycleSpace

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators Classical

namespace CubicTSP.Multigraph

/-! # Cubic Expansion of 3-Edge-Connected Multigraphs (Lemma 3.3)

Every finite loopless 3-edge-connected multigraph `J` on `p ≥ 2` vertices with `m` edges
is obtained by contracting connected parts of a loopless 3-edge-connected cubic multigraph
`H` on `N = 2(m - p)` vertices and `M = 3(m - p)` edges. Consequently:
  `E_J[c_+] ≤ E_H[c_+]`.

The proof splits one vertex `v` of degree `d ≥ 4` at a time into `v` and a new degree-3
vertex `v'` joined by a new edge `e_new`, using a 3-case analysis (disconnected `J - v`,
bridgeless `J - v`, or two minimal 1-cut shores in `J - v` via cut submodularity).
-/

section Iso

variable {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [DecidableEq V₁] [DecidableEq E₁]
  [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]

/-- Isomorphism of loopless multigraphs preserving endpoints up to orientation. -/
structure Iso (G₁ : Multigraph V₁ E₁) (G₂ : Multigraph V₂ E₂) where
  vEquiv : V₁ ≃ V₂
  eEquiv : E₁ ≃ E₂
  endpoints : ∀ e : E₁,
    (G₂.a (eEquiv e) = vEquiv (G₁.a e) ∧ G₂.b (eEquiv e) = vEquiv (G₁.b e)) ∨
    (G₂.a (eEquiv e) = vEquiv (G₁.b e) ∧ G₂.b (eEquiv e) = vEquiv (G₁.a e))

namespace Iso

variable {G₁ : Multigraph V₁ E₁} {G₂ : Multigraph V₂ E₂} (φ : Iso G₁ G₂)
include φ

theorem map_cut (S : Finset V₁) :
    G₂.cut (S.map φ.vEquiv.toEmbedding) = (G₁.cut S).map φ.eEquiv.toEmbedding := by
  ext e₂
  obtain ⟨e₁, rfl⟩ := φ.eEquiv.surjective e₂
  simp only [cut, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h
    refine ⟨e₁, ?_, rfl⟩
    rcases φ.endpoints e₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at h
    · simpa [φ.vEquiv.injective.eq_iff] using h
    · simpa [φ.vEquiv.injective.eq_iff, iff_comm] using h
  · rintro ⟨e', he', heq⟩
    have h1 : e' = e₁ := φ.eEquiv.injective heq
    rw [h1] at he'
    rcases φ.endpoints e₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
    · simpa [φ.vEquiv.injective.eq_iff] using he'
    · simpa [φ.vEquiv.injective.eq_iff, iff_comm] using he'

theorem kEdgeConnected_iff (k : ℕ) : G₁.KEdgeConnected k ↔ G₂.KEdgeConnected k := by
  constructor
  · intro h₁ S₂ ⟨⟨v₂, hv₂⟩, hne₂⟩
    let S₁ : Finset V₁ := Finset.univ.filter fun v => φ.vEquiv v ∈ S₂
    have hS₂ : S₂ = S₁.map φ.vEquiv.toEmbedding := by
      ext x
      obtain ⟨v, rfl⟩ := φ.vEquiv.surjective x
      simp [S₁]
    have hprop₁ : Proper S₁ := by
      obtain ⟨v, rfl⟩ := φ.vEquiv.surjective v₂
      refine ⟨⟨v, mem_filter.mpr ⟨mem_univ _, hv₂⟩⟩, fun hall => ?_⟩
      apply hne₂
      ext x
      obtain ⟨u, rfl⟩ := φ.vEquiv.surjective x
      have : u ∈ S₁ := hall ▸ mem_univ u
      simpa using (mem_filter.mp this).2
    rw [hS₂, φ.map_cut S₁, card_map]
    exact h₁ S₁ hprop₁
  · intro h₂ S₁ ⟨⟨v₁, hv₁⟩, hne₁⟩
    let S₂ := S₁.map φ.vEquiv.toEmbedding
    have hprop₂ : Proper S₂ := by
      refine ⟨⟨φ.vEquiv v₁, mem_map.mpr ⟨v₁, hv₁, rfl⟩⟩, fun hall => ?_⟩
      apply hne₁
      ext u
      have : φ.vEquiv u ∈ S₂ := hall ▸ mem_univ _
      rcases mem_map.mp this with ⟨w, hw, hwq⟩
      simpa [φ.vEquiv.injective hwq] using hw
    have hc := h₂ S₂ hprop₂
    rwa [φ.map_cut S₁, card_map] at hc

theorem deg_eq (v : V₁) : G₂.deg (φ.vEquiv v) = G₁.deg v := by
  have hs : ({φ.vEquiv v} : Finset V₂) = ({v} : Finset V₁).map φ.vEquiv.toEmbedding := by
    simp
  unfold deg starAt
  rw [hs, φ.map_cut, card_map]

theorem map_evenSubgraph {A : Finset E₁} :
    G₁.EvenSubgraph A ↔ G₂.EvenSubgraph (A.map φ.eEquiv.toEmbedding) := by
  have hstar : ∀ v : V₁,
      (G₂.starAt (φ.vEquiv v) ∩ A.map φ.eEquiv.toEmbedding).card = (G₁.starAt v ∩ A).card := by
    intro v
    have hs : ({φ.vEquiv v} : Finset V₂) = ({v} : Finset V₁).map φ.vEquiv.toEmbedding := by simp
    unfold starAt
    rw [hs, φ.map_cut, ← map_inter, card_map]
  constructor
  · intro hA v₂
    obtain ⟨v₁, rfl⟩ := φ.vEquiv.surjective v₂
    rw [hstar v₁]; exact hA v₁
  · intro hA v₁
    rw [← hstar v₁]; exact hA (φ.vEquiv v₁)

theorem reach_iff (A : Finset E₁) (u v : V₁) :
    G₁.reach A u v ↔ G₂.reach (A.map φ.eEquiv.toEmbedding) (φ.vEquiv u) (φ.vEquiv v) := by
  have hadj : ∀ x y : V₁,
      G₁.adjIn A x y ↔ G₂.adjIn (A.map φ.eEquiv.toEmbedding) (φ.vEquiv x) (φ.vEquiv y) := by
    intro x y
    constructor
    · rintro ⟨e, heA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨φ.eEquiv e, mem_map.mpr ⟨e, heA, rfl⟩, ?_⟩
        rcases φ.endpoints e with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
      · refine ⟨φ.eEquiv e, mem_map.mpr ⟨e, heA, rfl⟩, ?_⟩
        rcases φ.endpoints e with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inl ⟨ha, hb⟩
    · rintro ⟨e₂, he₂, hxy⟩
      rcases mem_map.mp he₂ with ⟨e, heA, rfl⟩
      refine ⟨e, heA, ?_⟩
      rcases φ.endpoints e with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨φ.vEquiv.injective (ha.symm.trans h1), φ.vEquiv.injective (hb.symm.trans h2)⟩
      · exact Or.inr ⟨φ.vEquiv.injective (ha.symm.trans h1), φ.vEquiv.injective (hb.symm.trans h2)⟩
      · exact Or.inr ⟨φ.vEquiv.injective (hb.symm.trans h2), φ.vEquiv.injective (ha.symm.trans h1)⟩
      · exact Or.inl ⟨φ.vEquiv.injective (hb.symm.trans h2), φ.vEquiv.injective (ha.symm.trans h1)⟩
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
      exact Relation.ReflTransGen.trans ih (Relation.ReflTransGen.single ((hadj y z).mp hyz))
  · intro h
    suffices ∀ {a b : V₂}, G₂.reach (A.map φ.eEquiv.toEmbedding) a b →
        ∀ x y : V₁, φ.vEquiv x = a → φ.vEquiv y = b → G₁.reach A x y from
      this h u v rfl rfl
    intro a b hab
    induction hab with
    | refl =>
      intro x y hx hy
      rw [φ.vEquiv.injective (hx.trans hy.symm)]
      exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih =>
      intro x y hx hy
      obtain ⟨z, rfl⟩ := φ.vEquiv.surjective c
      exact Relation.ReflTransGen.trans (ih x z hx rfl)
        (Relation.ReflTransGen.single ((hadj z y).mpr (hy ▸ hcd)))

theorem cPlus_map (A : Finset E₁) :
    G₂.cPlus (A.map φ.eEquiv.toEmbedding) = G₁.cPlus A := by
  let fComp : G₁.Comp A → G₂.Comp (A.map φ.eEquiv.toEmbedding) :=
    Quotient.lift (fun v => Quotient.mk _ (φ.vEquiv v))
      (fun _ _ h => Quotient.sound ((φ.reach_iff A _ _).mp h))
  have hf_bij : Function.Bijective fComp := by
    constructor
    · intro c₁ c₂ h
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨v, rfl⟩ := Quotient.exists_rep c₂
      exact Quotient.sound ((φ.reach_iff A u v).mpr (Quotient.exact h))
    · intro d
      obtain ⟨v₂, rfl⟩ := Quotient.exists_rep d
      obtain ⟨v₁, rfl⟩ := φ.vEquiv.surjective v₂
      exact ⟨Quotient.mk _ v₁, rfl⟩
  unfold cPlus
  refine (Finset.card_bij (fun c _ => fComp c) ?_ ?_ ?_).symm
  · intro c hc
    rcases (mem_filter.mp hc).2 with ⟨e, heA, rfl⟩
    refine mem_filter.mpr ⟨mem_univ _, φ.eEquiv e, mem_map.mpr ⟨e, heA, rfl⟩, ?_⟩
    rcases φ.endpoints e with ⟨ha, _⟩ | ⟨ha, hb⟩
    · exact Quotient.sound (by rw [ha])
    · rw [ha]
      exact Quotient.sound ((φ.reach_iff A (G₁.b e) (G₁.a e)).mp
        (Relation.ReflTransGen.single ⟨e, heA, Or.inr ⟨rfl, rfl⟩⟩))
  · intro c₁ _ c₂ _ h; exact hf_bij.1 h
  · intro d hd
    rcases (mem_filter.mp hd).2 with ⟨e₂, he₂, rfl⟩
    rcases mem_map.mp he₂ with ⟨e, heA, rfl⟩
    refine ⟨Quotient.mk _ (G₁.a e), mem_filter.mpr ⟨mem_univ _, e, heA, rfl⟩, ?_⟩
    simp only [Equiv.coe_toEmbedding]
    rcases φ.endpoints e with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact Quotient.sound (by rw [ha])
    · change Quotient.mk _ (φ.vEquiv (G₁.a e)) = Quotient.mk _ (G₂.a (φ.eEquiv e))
      rw [ha]
      exact Quotient.sound ((φ.reach_iff A (G₁.a e) (G₁.b e)).mp
        (Relation.ReflTransGen.single ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩))

theorem avg_cPlus_eq :
    (Law.uniform G₁.cycleSpace G₁.cycleSpace_nonempty).avg (fun A => (G₁.cPlus A : ℝ)) =
      (Law.uniform G₂.cycleSpace G₂.cycleSpace_nonempty).avg (fun B => (G₂.cPlus B : ℝ)) := by
  rw [Law.uniform_avg, Law.uniform_avg]
  have hcard : G₁.cycleSpace.card = G₂.cycleSpace.card := by
    refine Finset.card_bij (fun A _ => A.map φ.eEquiv.toEmbedding) ?_ ?_ ?_
    · intro A hA; exact mem_filter.mpr ⟨mem_univ _, φ.map_evenSubgraph.mp (mem_filter.mp hA).2⟩
    · intro A₁ _ A₂ _ h
      ext e
      have := congrArg (fun S => φ.eEquiv e ∈ S) h
      simpa using this
    · intro B hB
      let A : Finset E₁ := Finset.univ.filter fun e => φ.eEquiv e ∈ B
      have hAB : A.map φ.eEquiv.toEmbedding = B := by
        ext e₂; obtain ⟨e₁, rfl⟩ := φ.eEquiv.surjective e₂; simp [A]
      exact ⟨A, mem_filter.mpr ⟨mem_univ _, φ.map_evenSubgraph.mpr (hAB ▸ (mem_filter.mp hB).2)⟩, hAB⟩
  have hsum : ∑ A ∈ G₁.cycleSpace, (G₁.cPlus A : ℝ) = ∑ B ∈ G₂.cycleSpace, (G₂.cPlus B : ℝ) := by
    refine Finset.sum_bij (fun A _ => A.map φ.eEquiv.toEmbedding) ?_ ?_ ?_ ?_
    · intro A hA; exact mem_filter.mpr ⟨mem_univ _, φ.map_evenSubgraph.mp (mem_filter.mp hA).2⟩
    · intro A₁ _ A₂ _ h
      ext e
      have := congrArg (fun S => φ.eEquiv e ∈ S) h
      simpa using this
    · intro B hB
      let A : Finset E₁ := Finset.univ.filter fun e => φ.eEquiv e ∈ B
      have hAB : A.map φ.eEquiv.toEmbedding = B := by
        ext e₂; obtain ⟨e₁, rfl⟩ := φ.eEquiv.surjective e₂; simp [A]
      exact ⟨A, mem_filter.mpr ⟨mem_univ _, φ.map_evenSubgraph.mpr (hAB ▸ (mem_filter.mp hB).2)⟩, hAB⟩
    · intro A _; exact_mod_cast (φ.cPlus_map A).symm
  rw [hcard, hsum]

end Iso

end Iso

/-! ## Cut Submodularity (used to find a 3-edge-connectivity-preserving vertex split) -/

section Submodularity

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E)

theorem cut_submodular (X Y : Finset V) :
    (G.cut (X ∩ Y)).card + (G.cut (X ∪ Y)).card ≤ (G.cut X).card + (G.cut Y).card := by
  have hcard (S : Finset V) : (G.cut S).card = ∑ e : E, if e ∈ G.cut S then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext e; simp
  rw [hcard, hcard, hcard, hcard, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  simp only [cut, mem_filter, mem_univ, true_and, mem_inter, mem_union]
  by_cases haX : G.a e ∈ X <;> by_cases hbX : G.b e ∈ X <;>
    by_cases haY : G.a e ∈ Y <;> by_cases hbY : G.b e ∈ Y <;>
    simp [haX, hbX, haY, hbY]

end Submodularity

/-! ## Single Vertex-Split Step Preserving 3-Edge-Connectivity -/

section Split

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (J : Multigraph V E)

/-- Split vertex `v` into `some v` and a new vertex `none`, joined by a new edge `none`,
moving the two edges `e₁, e₂ ∈ J.starAt v` to attach to `none` instead of `some v`. -/
def splitVertex (v : V) (e₁ e₂ : E) : Multigraph (Option V) (Option E) where
  a e := match e with
    | none => some v
    | some e₀ => if (e₀ = e₁ ∨ e₀ = e₂) ∧ J.a e₀ = v then none else some (J.a e₀)
  b e := match e with
    | none => none
    | some e₀ => if (e₀ = e₁ ∨ e₀ = e₂) ∧ J.b e₀ = v then none else some (J.b e₀)
  loopless e := by
    cases e with
    | none => simp
    | some e₀ =>
      have hl := J.loopless e₀
      dsimp only
      split_ifs with h1 h2 h2
      · exact absurd (h1.2.trans h2.2.symm) hl
      · simp
      · simp
      · exact fun h => hl (Option.some.inj h)

/-- Contraction map from `splitVertex` back to `V`, sending `none ↦ v` and `some x ↦ x`. -/
def unsplitMap (v : V) : Option V → V
  | none => v
  | some x => x

lemma connectedParts_unsplitMap (v : V) (e₁ e₂ : E) :
    (J.splitVertex v e₁ e₂).ConnectedParts (unsplitMap v) := by
  refine ⟨fun x => ⟨some x, rfl⟩, ?_⟩
  intro q x hx y hy
  have hqx : unsplitMap v x = q := (mem_filter.mp hx).2
  have hqy : unsplitMap v y = q := (mem_filter.mp hy).2
  cases x with
  | none =>
    cases y with
    | none => exact Relation.ReflTransGen.refl
    | some y₀ =>
      have hy0 : y₀ = v := hqy.trans hqx.symm
      subst hy0
      exact Relation.ReflTransGen.single ⟨none, mem_filter.mpr ⟨mem_univ _, ⟨hy, hx⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
  | some x₀ =>
    cases y with
    | none =>
      have hx0 : x₀ = v := hqx.trans hqy.symm
      subst hx0
      exact Relation.ReflTransGen.single ⟨none, mem_filter.mpr ⟨mem_univ _, ⟨hx, hy⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
    | some y₀ =>
      have hxy : x₀ = y₀ := hqx.trans hqy.symm
      subst hxy
      exact Relation.ReflTransGen.refl

/-- The quotient of `J.splitVertex v e₁ e₂` along `unsplitMap v` is isomorphic to `J`. -/
def quotientSplitIso (v : V) (e₁ e₂ : E) :
    Iso ((J.splitVertex v e₁ e₂).quotient (unsplitMap v)) J :=
  let eEq : (J.splitVertex v e₁ e₂).Crossing (unsplitMap v) ≃ E :=
    { toFun := fun ⟨e, he⟩ => match e, he with
        | none, he => absurd rfl he
        | some e₀, _ => e₀
      invFun := fun e₀ => ⟨some e₀, by
        have ha : unsplitMap v ((J.splitVertex v e₁ e₂).a (some e₀)) = J.a e₀ := by
          simp only [splitVertex, unsplitMap]; split_ifs with h <;> simp [h]
        have hb : unsplitMap v ((J.splitVertex v e₁ e₂).b (some e₀)) = J.b e₀ := by
          simp only [splitVertex, unsplitMap]; split_ifs with h <;> simp [h]
        rw [ha, hb]; exact J.loopless e₀⟩
      left_inv := fun ⟨e, he⟩ => by
        cases e with
        | none => exact absurd rfl he
        | some e₀ => rfl
      right_inv := fun _ => rfl }
  { vEquiv := Equiv.refl V
    eEquiv := eEq
    endpoints := fun ⟨e, he⟩ => by
      cases e with
      | none => exact absurd rfl he
      | some e₀ =>
        left
        dsimp only [eEq, Equiv.coe_fn_mk, Equiv.refl_apply, quotient]
        constructor
        · simp only [splitVertex, unsplitMap]; split_ifs with h <;> simp [h]
        · simp only [splitVertex, unsplitMap]; split_ifs with h <;> simp [h] }

lemma splitVertex_avg_cPlus_ge (v : V) (e₁ e₂ : E) :
    (Law.uniform J.cycleSpace J.cycleSpace_nonempty).avg (fun B => (J.cPlus B : ℝ)) ≤
      (Law.uniform (J.splitVertex v e₁ e₂).cycleSpace
        (J.splitVertex v e₁ e₂).cycleSpace_nonempty).avg (fun A => ((J.splitVertex v e₁ e₂).cPlus A : ℝ)) := by
  let H := J.splitVertex v e₁ e₂
  rw [← (J.quotientSplitIso v e₁ e₂).avg_cPlus_eq]
  rw [← H.uniform_proj_avg (J.connectedParts_unsplitMap v e₁ e₂)]
  exact Law.avg_mono _ fun A _ => Nat.cast_le.mpr (H.cPlus_proj_le (unsplitMap v) A)

lemma splitVertex_degrees (v : V) {e₁ e₂ : E} (h12 : e₁ ≠ e₂)
    (he1 : e₁ ∈ J.starAt v) (he2 : e₂ ∈ J.starAt v) :
    (J.splitVertex v e₁ e₂).deg none = 3 ∧
    (J.splitVertex v e₁ e₂).deg (some v) = J.deg v - 1 ∧
    ∀ x : V, x ≠ v → (J.splitVertex v e₁ e₂).deg (some x) = J.deg x := by
  let H := J.splitVertex v e₁ e₂
  have hstar_none : H.starAt none = {none, some e₁, some e₂} := by
    ext e
    cases e with
    | none => simp [H, mem_starAt, splitVertex]
    | some e₀ =>
      simp only [mem_starAt, H, splitVertex, mem_insert, mem_singleton, reduceCtorEq,
        Option.some.injEq, false_or]
      constructor
      · intro h
        rcases h with h | h
        · by_cases h' : (e₀ = e₁ ∨ e₀ = e₂) ∧ J.a e₀ = v
          · exact h'.1
          · simp [h'] at h
        · by_cases h' : (e₀ = e₁ ∨ e₀ = e₂) ∧ J.b e₀ = v
          · exact h'.1
          · simp [h'] at h
      · rintro (heq | heq)
        · rw [heq]
          rcases (J.mem_starAt v e₁).mp he1 with ha | hb
          · left; simp [ha]
          · right; simp [hb]
        · rw [heq]
          rcases (J.mem_starAt v e₂).mp he2 with ha | hb
          · left; simp [ha]
          · right; simp [hb]
  have hdeg_none : H.deg none = 3 := by
    unfold deg; rw [hstar_none]
    have h1 : (none : Option E) ∉ ({some e₁, some e₂} : Finset (Option E)) := by simp
    have h2 : (some e₁ : Option E) ∉ ({some e₂} : Finset (Option E)) := by simp [h12]
    rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_singleton]
  have hstar_v : H.starAt (some v) =
      insert none (((J.starAt v).erase e₁).erase e₂ |>.map ⟨some, Option.some_injective E⟩) := by
    ext e
    cases e with
    | none => simp [H, mem_starAt, splitVertex]
    | some e₀ =>
      simp only [mem_starAt, H, splitVertex, mem_insert, reduceCtorEq, mem_map, mem_erase,
        Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right, false_or]
      constructor
      · intro h
        rcases h with h | h
        · by_cases h' : (e₀ = e₁ ∨ e₀ = e₂) ∧ J.a e₀ = v
          · simp [h'] at h
          · simp only [h', ↓reduceIte, Option.some.injEq] at h
            have hne : ¬(e₀ = e₁ ∨ e₀ = e₂) := fun hor => h' ⟨hor, h⟩
            push Not at hne
            exact ⟨hne.2, hne.1, Or.inl h⟩
        · by_cases h' : (e₀ = e₁ ∨ e₀ = e₂) ∧ J.b e₀ = v
          · simp [h'] at h
          · simp only [h', ↓reduceIte, Option.some.injEq] at h
            have hne : ¬(e₀ = e₁ ∨ e₀ = e₂) := fun hor => h' ⟨hor, h⟩
            push Not at hne
            exact ⟨hne.2, hne.1, Or.inr h⟩
      · rintro ⟨hne2, hne1, hs⟩
        rcases hs with ha | hb
        · left; simp [hne1, hne2, ha]
        · right; simp [hne1, hne2, hb]
  have hdeg_v : H.deg (some v) = J.deg v - 1 := by
    unfold deg; rw [hstar_v]
    have hnot : (none : Option E) ∉
        (((J.starAt v).erase e₁).erase e₂ |>.map ⟨some, Option.some_injective E⟩) := by simp
    rw [card_insert_of_notMem hnot, card_map,
      card_erase_of_mem (mem_erase.mpr ⟨h12.symm, he2⟩), card_erase_of_mem he1]
    have hge2 : 2 ≤ (J.starAt v).card := by
      have hsub : ({e₁, e₂} : Finset E) ⊆ J.starAt v := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx; exact he1; exact mem_singleton.mp hx ▸ he2
      calc 2 = ({e₁, e₂} : Finset E).card := (card_pair h12).symm
        _ ≤ (J.starAt v).card := card_le_card hsub
    omega
  have hdeg_other : ∀ x : V, x ≠ v → H.deg (some x) = J.deg x := by
    intro x hxv
    have hstar_x : H.starAt (some x) = (J.starAt x).map ⟨some, Option.some_injective E⟩ := by
      ext e
      cases e with
      | none => simp [H, mem_starAt, splitVertex, hxv.symm]
      | some e₀ =>
        simp only [mem_starAt, H, splitVertex, mem_map, Function.Embedding.coeFn_mk,
          Option.some.injEq, exists_eq_right]
        constructor
        · intro h
          rcases h with h | h
          · by_cases h' : (e₀ = e₁ ∨ e₀ = e₂) ∧ J.a e₀ = v
            · simp [h'] at h
            · simp only [h', ↓reduceIte, Option.some.injEq] at h; exact Or.inl h
          · by_cases h' : (e₀ = e₁ ∨ e₀ = e₂) ∧ J.b e₀ = v
            · simp [h'] at h
            · simp only [h', ↓reduceIte, Option.some.injEq] at h; exact Or.inr h
        · rintro (ha | hb)
          · left; simp [ha, hxv]
          · right; simp [hb, hxv]
    unfold deg; rw [hstar_x, card_map]
  exact ⟨hdeg_none, hdeg_v, hdeg_other⟩

/-- **Existence of a 3-edge-connectivity-preserving vertex split (Lemma 3.3)**:
If `J` is 3-edge-connected and `v` has degree `≥ 4`, there exist two distinct edges
`e₁, e₂ ∈ J.starAt v` such that `J.splitVertex v e₁ e₂` is still 3-edge-connected! -/
theorem exists_splitVertex_threeEdgeConnected (h3 : J.KEdgeConnected 3)
    (v : V) (hd : 4 ≤ J.deg v) :
    ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ e₁ ∈ J.starAt v ∧ e₂ ∈ J.starAt v ∧
      (J.splitVertex v e₁ e₂).KEdgeConnected 3 := by
  -- Helper: endpoint of `e ∈ J.starAt v` other than `v`.
  let other (e : E) : V := if J.a e = v then J.b e else J.a e
  have hother_ne : ∀ e ∈ J.starAt v, other e ≠ v := by
    intro e he
    dsimp only [other]
    split_ifs with ha
    · exact fun hb => J.loopless e (ha.trans hb.symm)
    · exact ha
  have hother_mem : ∀ e ∈ J.starAt v,
      (J.a e = v ∧ J.b e = other e) ∨ (J.b e = v ∧ J.a e = other e) := by
    intro e he
    dsimp only [other]
    split_ifs with ha
    · exact Or.inl ⟨ha, rfl⟩
    · exact Or.inr ⟨((J.mem_starAt v e).mp he).resolve_left ha, rfl⟩
  -- Helper: induced graph `J_del` on `V \ {v}` (edges not in `starAt v`).
  let V' := {x : V // x ≠ v}
  let E' := {e : E // e ∉ J.starAt v}
  let J' : Multigraph V' E' := {
    a := fun e => ⟨J.a e.1, fun h => e.2 ((J.mem_starAt v e.1).mpr (Or.inl h))⟩
    b := fun e => ⟨J.b e.1, fun h => e.2 ((J.mem_starAt v e.1).mpr (Or.inr h))⟩
    loopless := fun e h => J.loopless e.1 (congrArg Subtype.val h)
  }
  -- Helper: relate any cut `S` of `H = J.splitVertex v e₁ e₂` separating `some v` and `none`
  -- to `X := {x : V' | some x.1 ∈ S}` in `J'`.
  have hsplit_3ec : ∀ (e₁ e₂ : E) (_h12 : e₁ ≠ e₂) (he1 : e₁ ∈ J.starAt v) (he2 : e₂ ∈ J.starAt v),
      (∀ X : Finset V', Proper X →
        (J'.cut X).card +
          (if (⟨other e₁, hother_ne e₁ he1⟩ : V') ∈ X then 1 else 0) +
          (if (⟨other e₂, hother_ne e₂ he2⟩ : V') ∈ X then 1 else 0) +
          (((J.starAt v).erase e₁).erase e₂ |>.filter fun e =>
            ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∉ X).card ≥ 2) →
      (J.splitVertex v e₁ e₂).KEdgeConnected 3 := by
    intro e₁ e₂ h12 he1 he2 hcond S hS
    let H := J.splitVertex v e₁ e₂
    have hdegs := J.splitVertex_degrees v h12 he1 he2
    -- WLOG `some v ∈ S` (otherwise replace `S` by `Sᶜ`).
    wlog hvS : some v ∈ S generalizing S
    · rw [← H.cut_compl]
      apply this Sᶜ ⟨?_, ?_⟩ (mem_compl.mpr hvS)
      · exact ⟨some v, mem_compl.mpr hvS⟩
      · intro hc
        have : S = ∅ := by simpa using congrArg Compl.compl hc
        exact hS.1.ne_empty this
    by_cases hnone : none ∈ S
    · -- Both `some v` and `none` are in `S`, so the cut lifts to `J`!
      let S_J : Finset V := Finset.univ.filter fun x => some x ∈ S
      have hSJ_prop : Proper S_J := by
        refine ⟨⟨v, mem_filter.mpr ⟨mem_univ _, hvS⟩⟩, fun hall => ?_⟩
        apply hS.2
        ext y
        cases y with
        | none => simp [hnone]
        | some x =>
          have : x ∈ S_J := hall ▸ mem_univ x
          simpa using (mem_filter.mp this).2
      have hcut_eq : (J.cut S_J).card ≤ (H.cut S).card := by
        refine Finset.card_le_card_of_injOn (fun e => some e) ?_ ?_
        · intro e he
          have hce := (mem_filter.mp he).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have ha : (H.a (some e) ∈ S) ↔ (J.a e ∈ S_J) := by
            simp only [H, splitVertex, S_J, mem_filter, mem_univ, true_and]
            split_ifs with h
            · simp [hnone, h.2, hvS]
            · rfl
          have hb : (H.b (some e) ∈ S) ↔ (J.b e ∈ S_J) := by
            simp only [H, splitVertex, S_J, mem_filter, mem_univ, true_and]
            split_ifs with h
            · simp [hnone, h.2, hvS]
            · rfl
          rw [ha, hb]; exact hce
        · intro x _ y _ h; exact Option.some.inj h
      exact (h3 S_J hSJ_prop).trans hcut_eq
    · -- `some v ∈ S` and `none ∉ S`! So edge `none` crosses `S`.
      let X : Finset V' := Finset.univ.filter fun x => some x.1 ∈ S
      by_cases hX0 : X = ∅
      · -- `S = {some v}`, so cut size is `H.deg (some v) = J.deg v - 1 ≥ 3`!
        have hSeq : S = {some v} := by
          ext y
          cases y with
          | none => simp [hnone]
          | some x =>
            by_cases hxv : x = v
            · subst hxv; simp [hvS]
            · simp only [mem_singleton, Option.some.injEq, hxv, iff_false]
              intro hxS
              have : (⟨x, hxv⟩ : V') ∈ X := mem_filter.mpr ⟨mem_univ _, hxS⟩
              rw [hX0] at this; exact notMem_empty _ this
        rw [hSeq]; change 3 ≤ H.deg (some v); rw [hdegs.2.1]; omega
      · by_cases hXu : X = Finset.univ
        · -- `Sᶜ = {none}`, so cut size is `H.deg none = 3`!
          have hSceq : Sᶜ = {none} := by
            ext y
            cases y with
            | none => simp [hnone]
            | some x =>
              simp only [mem_compl, mem_singleton, reduceCtorEq, iff_false, not_not]
              by_cases hxv : x = v
              · subst hxv; exact hvS
              · have : (⟨x, hxv⟩ : V') ∈ X := hXu ▸ mem_univ _
                exact (mem_filter.mp this).2
          rw [← H.cut_compl, hSceq]; change 3 ≤ H.deg none; rw [hdegs.1]
        · -- `Proper X`: count disjoint crossing edges in `H.cut S`!
          have hXprop : Proper X := ⟨Finset.ne_empty_iff_nonempty.mp hX0, hXu⟩
          have hbound := hcond X hXprop
          -- 4 pairwise disjoint subsets of `H.cut S`:
          -- (1) `{none}` (card 1)
          -- (2) `J'.cut X` mapped via `some ∘ Subtype.val`
          -- (3) `{some e₁}` if `other e₁ ∈ X` and `{some e₂}` if `other e₂ ∈ X`
          -- (4) `((J.starAt v).erase e₁).erase e₂` filtered by `other e ∉ X`, mapped via `some`
          let C0 : Finset (Option E) := {none}
          let C1 : Finset (Option E) := (J'.cut X).image (fun e => some e.1)
          let C2 : Finset (Option E) :=
            ({e₁, e₂} : Finset E).filter (fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ X) |>.image some
          let C3 : Finset (Option E) :=
            (((J.starAt v).erase e₁).erase e₂ |>.filter fun e =>
              ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∉ X).image some
          have hsub0 : C0 ⊆ H.cut S := by
            intro e he
            rw [mem_singleton.mp he]
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            simp [H, splitVertex, hvS, hnone]
          have hsub1 : C1 ⊆ H.cut S := by
            intro e he
            rcases mem_image.mp he with ⟨e', he', rfl⟩
            have hc' := (mem_filter.mp he').2
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            have hne1 : e'.1 ≠ e₁ := fun h => e'.2 (h ▸ he1)
            have hne2 : e'.1 ≠ e₂ := fun h => e'.2 (h ▸ he2)
            simp only [H, splitVertex, hne1, hne2, or_self, false_and, ↓reduceIte]
            simpa [J', X] using hc'
          have hsub2 : C2 ⊆ H.cut S := by
            intro e he
            rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
            obtain ⟨hpair, he₀s, hoth⟩ := mem_filter.mp he₀
            have hothS : some (other e₀) ∈ S := (mem_filter.mp hoth).2
            have hor : e₀ = e₁ ∨ e₀ = e₂ := by
              rcases mem_insert.mp hpair with rfl | h2
              · exact Or.inl rfl
              · exact Or.inr (mem_singleton.mp h2)
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            rcases hother_mem e₀ he₀s with ⟨ha, hb⟩ | ⟨hb, ha⟩
            · simp only [H, splitVertex, hor, ha, true_and, ↓reduceIte, hb,
                hother_ne e₀ he₀s, and_false]
              exact fun h => hnone (h.mpr hothS)
            · simp only [H, splitVertex, hor, hb, true_and, ↓reduceIte, ha,
                hother_ne e₀ he₀s, and_false]
              exact fun h => hnone (h.mp hothS)
          have hsub3 : C3 ⊆ H.cut S := by
            intro e he
            rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
            obtain ⟨her, he₀s, hoth⟩ := mem_filter.mp he₀
            have hne2 : e₀ ≠ e₂ := (mem_erase.mp her).1
            have hne1 : e₀ ≠ e₁ := (mem_erase.mp (mem_erase.mp her).2).1
            have hothNS : some (other e₀) ∉ S := fun hs =>
              hoth (mem_filter.mpr ⟨mem_univ _, hs⟩)
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            simp only [H, splitVertex, hne1, hne2, or_self, false_and, ↓reduceIte]
            rcases hother_mem e₀ he₀s with ⟨ha, hb⟩ | ⟨hb, ha⟩
            · rw [ha, hb]; exact fun h => hothNS (h.mp hvS)
            · rw [ha, hb]; exact fun h => hothNS (h.mpr hvS)
          have hd01 : Disjoint C0 C1 := by
            rw [Finset.disjoint_left]; intro e h0 h1
            rw [mem_singleton.mp h0] at h1; rcases mem_image.mp h1 with ⟨_, _, h⟩; cases h
          have hd02 : Disjoint C0 C2 := by
            rw [Finset.disjoint_left]; intro e h0 h2
            rw [mem_singleton.mp h0] at h2; rcases mem_image.mp h2 with ⟨_, _, h⟩; cases h
          have hd03 : Disjoint C0 C3 := by
            rw [Finset.disjoint_left]; intro e h0 h3
            rw [mem_singleton.mp h0] at h3; rcases mem_image.mp h3 with ⟨_, _, h⟩; cases h
          have hd12 : Disjoint C1 C2 := by
            rw [Finset.disjoint_left]; intro e h1 h2
            rcases mem_image.mp h1 with ⟨e', _, rfl⟩
            rcases mem_image.mp h2 with ⟨e₀, he₀, heq⟩
            have := Option.some.inj heq
            subst this
            exact e'.2 (mem_filter.mp he₀).2.1
          have hd13 : Disjoint C1 C3 := by
            rw [Finset.disjoint_left]; intro e h1 h3
            rcases mem_image.mp h1 with ⟨e', _, rfl⟩
            rcases mem_image.mp h3 with ⟨e₀, he₀, heq⟩
            have := Option.some.inj heq
            subst this
            exact e'.2 (mem_filter.mp he₀).2.1
          have hd23 : Disjoint C2 C3 := by
            rw [Finset.disjoint_left]; intro e h2 h3
            rcases mem_image.mp h2 with ⟨e₀, he₀, rfl⟩
            rcases mem_image.mp h3 with ⟨e₀', he₀', heq⟩
            have := Option.some.inj heq
            subst this
            have hp := (mem_filter.mp he₀).1
            have her := (mem_filter.mp he₀').1
            rcases mem_insert.mp hp with rfl | h2'
            · exact (mem_erase.mp (mem_erase.mp her).2).1 rfl
            · exact (mem_erase.mp her).1 (mem_singleton.mp h2')
          have hc0 : C0.card = 1 := card_singleton none
          have hc1 : C1.card = (J'.cut X).card :=
            card_image_of_injective _ fun x y h => Subtype.ext (Option.some.inj h)
          have hc2 : C2.card =
              (if (⟨other e₁, hother_ne e₁ he1⟩ : V') ∈ X then 1 else 0) +
              (if (⟨other e₂, hother_ne e₂ he2⟩ : V') ∈ X then 1 else 0) := by
            rw [card_image_of_injective _ (Option.some_injective E)]
            have hfilt : (({e₁, e₂} : Finset E).filter fun e =>
                ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ X).card =
                ∑ e ∈ ({e₁, e₂} : Finset E),
                  if (∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ X) then 1 else 0 := by
              rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
            rw [hfilt, sum_pair h12]
            congr 1
            · by_cases h : (⟨other e₁, hother_ne e₁ he1⟩ : V') ∈ X <;> simp [he1, h]
            · by_cases h : (⟨other e₂, hother_ne e₂ he2⟩ : V') ∈ X <;> simp [he2, h]
          have hc3 : C3.card =
              (((J.starAt v).erase e₁).erase e₂ |>.filter fun e =>
                ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∉ X).card :=
            card_image_of_injective _ (Option.some_injective E)
          have hun : C0 ∪ (C1 ∪ (C2 ∪ C3)) ⊆ H.cut S :=
            union_subset hsub0 (union_subset hsub1 (union_subset hsub2 hsub3))
          have hcard_un : (C0 ∪ (C1 ∪ (C2 ∪ C3))).card = C0.card + C1.card + C2.card + C3.card := by
            rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd01, disjoint_union_right.mpr ⟨hd02, hd03⟩⟩),
              card_union_of_disjoint (disjoint_union_right.mpr ⟨hd12, hd13⟩),
              card_union_of_disjoint hd23]
            omega
          have hle := card_le_card hun
          change 3 ≤ (H.cut S).card
          omega
  -- Helper: any nonempty subset `S' ⊆ V'` satisfies `|cut_{J'} S'| + #{e ∈ starAt v | other e ∈ S'} ≥ 3`!
  have hcut_J_lift : ∀ S' : Finset V', S'.Nonempty →
      3 ≤ (J'.cut S').card +
        ((J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ S').card := by
    intro S' hS'ne
    let S_V : Finset V := S'.image Subtype.val
    have hv_not : v ∉ S_V := by
      intro h; rcases mem_image.mp h with ⟨x, _, hx⟩; exact x.2 hx
    have hprop : Proper S_V := ⟨hS'ne.image _, fun hall => hv_not (hall ▸ mem_univ v)⟩
    have hc3 := h3 S_V hprop
    -- Every edge in `J.cut S_V` either avoids `v` (in `J'.cut S'`) or is in `J.starAt v` with `other e ∈ S'`.
    let A1 : Finset E := (J'.cut S').image Subtype.val
    let A2 : Finset E := (J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ S'
    have hsub : J.cut S_V ⊆ A1 ∪ A2 := by
      intro e he
      have hc := (mem_filter.mp he).2
      by_cases hstar : e ∈ J.starAt v
      · apply mem_union_right
        refine mem_filter.mpr ⟨hstar, hstar, ?_⟩
        rcases hother_mem e hstar with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · rw [ha, hb] at hc
          have hbS : other e ∈ S_V := by tauto
          rcases mem_image.mp hbS with ⟨x, hx, hxeq⟩
          have : (⟨other e, hother_ne e hstar⟩ : V') = x := Subtype.ext hxeq.symm
          rwa [this]
        · rw [ha, hb] at hc
          have haS : other e ∈ S_V := by tauto
          rcases mem_image.mp haS with ⟨x, hx, hxeq⟩
          have : (⟨other e, hother_ne e hstar⟩ : V') = x := Subtype.ext hxeq.symm
          rwa [this]
      · apply mem_union_left
        refine mem_image.mpr ⟨⟨e, hstar⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        have ha_iff : (⟨J.a e, fun h => hstar ((J.mem_starAt v e).mpr (Or.inl h))⟩ : V') ∈ S' ↔ J.a e ∈ S_V :=
          ⟨fun h => mem_image.mpr ⟨_, h, rfl⟩,
           fun h => by rcases mem_image.mp h with ⟨x, hxS, hxeq⟩; convert hxS; exact hxeq.symm⟩
        have hb_iff : (⟨J.b e, fun h => hstar ((J.mem_starAt v e).mpr (Or.inr h))⟩ : V') ∈ S' ↔ J.b e ∈ S_V :=
          ⟨fun h => mem_image.mpr ⟨_, h, rfl⟩,
           fun h => by rcases mem_image.mp h with ⟨x, hxS, hxeq⟩; convert hxS; exact hxeq.symm⟩
        simpa [J', ha_iff, hb_iff] using hc
    have hle : (J.cut S_V).card ≤ A1.card + A2.card := (card_le_card hsub).trans (card_union_le A1 A2)
    have hcA1 : A1.card = (J'.cut S').card := card_image_of_injective _ Subtype.val_injective
    rw [hcA1] at hle
    exact hc3.trans hle
  -- Now split into the 3 cases for `J'`!
  by_cases h2ec : J'.KEdgeConnected 2
  · -- Case 2: `J'` is 2-edge-connected (bridgeless): ANY two distinct edges `e₁, e₂ ∈ starAt v` work!
    have hstar_ge4 : 4 ≤ (J.starAt v).card := hd
    obtain ⟨e₁, he1⟩ := card_pos.mp (show 0 < (J.starAt v).card by omega)
    obtain ⟨e₂, he2_er⟩ := card_pos.mp (show 0 < ((J.starAt v).erase e₁).card by
      rw [card_erase_of_mem he1]; omega)
    have h12 : e₁ ≠ e₂ := (mem_erase.mp he2_er).1.symm
    have he2 : e₂ ∈ J.starAt v := (mem_erase.mp he2_er).2
    refine ⟨e₁, e₂, h12, he1, he2, hsplit_3ec e₁ e₂ h12 he1 he2 fun X hX => ?_⟩
    have := h2ec X hX
    omega
  · -- Either `J'` is disconnected (has a 0-cut) OR connected with a 1-cut!
    by_cases hconn' : J'.KEdgeConnected 1
    · -- Case 3: `J'` is connected (`1`-edge-connected) but NOT `2`-edge-connected, so it has a 1-cut!
      have hex1 : ∃ A : Finset V', Proper A ∧ (J'.cut A).card = 1 := by
        unfold KEdgeConnected at h2ec
        push Not at h2ec
        obtain ⟨A, hA, hlt⟩ := h2ec
        have hge := hconn' A hA
        exact ⟨A, hA, by omega⟩
      obtain ⟨A, hAprop, hA1⟩ := hex1
      -- Pick a minimal nonempty `L₁ ⊆ A` with `(J'.cut L₁).card = 1`,
      -- and a minimal nonempty `L₂ ⊆ Aᶜ` with `(J'.cut L₂).card = 1`!
      have hmin_exists : ∀ (B : Finset V'), Proper B → (J'.cut B).card = 1 →
          ∃ L : Finset V', L ⊆ B ∧ L.Nonempty ∧ (J'.cut L).card = 1 ∧
            ∀ Y : Finset V', Y ⊂ L → Y.Nonempty → 2 ≤ (J'.cut Y).card := by
        intro B hB hB1
        let P (n : ℕ) : Prop := ∃ L : Finset V', L ⊆ B ∧ L.Nonempty ∧ (J'.cut L).card = 1 ∧ L.card = n
        have hP : ∃ n, P n := ⟨B.card, B, Subset.refl B, hB.1, hB1, rfl⟩
        let m := Nat.find hP
        obtain ⟨L, hLB, hLne, hL1, hLcard⟩ := Nat.find_spec hP
        refine ⟨L, hLB, hLne, hL1, fun Y hYL hYne => ?_⟩
        have hYprop : Proper Y := ⟨hYne, fun hall => hB.2 (eq_univ_iff_forall.mpr fun x =>
          hLB (hYL.1 (hall ▸ mem_univ x)))⟩
        have hge1 := hconn' Y hYprop
        by_contra hlt2
        have hY1 : (J'.cut Y).card = 1 := by omega
        have hYlt : Y.card < m := by change Y.card < Nat.find hP; rw [← hLcard]; exact card_lt_card hYL
        exact Nat.find_min hP hYlt ⟨Y, hYL.1.trans hLB, hYne, hY1, rfl⟩
      have hAcprop : Proper Aᶜ := by
        refine ⟨?_, ?_⟩
        · by_contra hempty
          have : Aᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
          have hAeq : A = Finset.univ := by simpa using congrArg Compl.compl this
          exact hAprop.2 hAeq
        · intro hall
          have : A = ∅ := by simpa using congrArg Compl.compl hall
          exact hAprop.1.ne_empty this
      obtain ⟨L₁, hL1A, hL1ne, hL1_cut, hL1_min⟩ := hmin_exists A hAprop hA1
      obtain ⟨L₂, hL2Ac, hL2ne, hL2_cut, _⟩ := hmin_exists Aᶜ hAcprop (by rwa [J'.cut_compl])
      have hL12_disj : Disjoint L₁ L₂ :=
        Finset.disjoint_left.mpr fun x h1 h2 => (mem_compl.mp (hL2Ac h2)) (hL1A h1)
      -- Each of `L₁`, `L₂` receives at least `3 - 1 = 2` edges from `v`!
      have hL1_stars : 2 ≤ ((J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ L₁).card := by
        have := hcut_J_lift L₁ hL1ne; omega
      have hL2_stars : 2 ≤ ((J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ L₂).card := by
        have := hcut_J_lift L₂ hL2ne; omega
      obtain ⟨e₁, he1f⟩ := card_pos.mp (show 0 < _ by omega : 0 < ((J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ L₁).card)
      obtain ⟨e₂, he2f⟩ := card_pos.mp (show 0 < _ by omega : 0 < ((J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ L₂).card)
      obtain ⟨he1, _, he1L1⟩ := mem_filter.mp he1f
      obtain ⟨he2, _, he2L2⟩ := mem_filter.mp he2f
      have h12 : e₁ ≠ e₂ := by
        rintro rfl
        exact Finset.disjoint_left.mp hL12_disj he1L1 he2L2
      refine ⟨e₁, e₂, h12, he1, he2, hsplit_3ec e₁ e₂ h12 he1 he2 fun X hX => ?_⟩
      by_cases hX2 : 2 ≤ (J'.cut X).card
      · omega
      · have hX1 : (J'.cut X).card = 1 := by have := hconn' X hX; omega
        -- Prove `L₁ ⊆ X` OR `Disjoint L₁ X` by minimality of `L₁` + submodularity!
        have hL1_unsplit : L₁ ⊆ X ∨ Disjoint L₁ X := by
          by_contra hboth
          push Not at hboth
          obtain ⟨hnsub, hndisj⟩ := hboth
          have hinter_ne : (X ∩ L₁).Nonempty := by
            rw [Finset.not_disjoint_iff] at hndisj
            obtain ⟨x, hxL, hxX⟩ := hndisj
            exact ⟨x, mem_inter.mpr ⟨hxX, hxL⟩⟩
          have hinter_ssub : X ∩ L₁ ⊂ L₁ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨inter_subset_right, fun heq => hnsub ?_⟩
            intro x hx; exact (mem_inter.mp (heq ▸ hx)).1
          have hcut_inter : 2 ≤ (J'.cut (X ∩ L₁)).card := hL1_min (X ∩ L₁) hinter_ssub hinter_ne
          by_cases hun : X ∪ L₁ = Finset.univ
          · -- Then `L₁ \ X = Xᶜ` is a nonempty proper subset of `L₁` with cut 1!
            have hdiff_eq : L₁ \ X = Xᶜ := by
              ext x
              simp only [mem_sdiff, mem_compl]
              constructor
              · exact fun h => h.2
              · intro hx
                have : x ∈ X ∪ L₁ := hun ▸ mem_univ x
                exact ⟨(mem_union.mp this).resolve_left hx, hx⟩
            have hdiff_ne : (L₁ \ X).Nonempty := by
              obtain ⟨x, hxL, hxX⟩ := Finset.not_subset.mp hnsub
              exact ⟨x, mem_sdiff.mpr ⟨hxL, hxX⟩⟩
            have hdiff_ssub : L₁ \ X ⊂ L₁ := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨sdiff_subset, fun heq => ?_⟩
              obtain ⟨x, hx⟩ := hinter_ne
              have hxL : x ∈ L₁ := (mem_inter.mp hx).2
              rw [← heq] at hxL
              exact (mem_sdiff.mp hxL).2 (mem_inter.mp hx).1
            have h2 := hL1_min (L₁ \ X) hdiff_ssub hdiff_ne
            rw [hdiff_eq, J'.cut_compl, hX1] at h2
            omega
          · have hun_prop : Proper (X ∪ L₁) := ⟨hX.1.mono subset_union_left, hun⟩
            have h1 := hconn' (X ∪ L₁) hun_prop
            have hsub := J'.cut_submodular X L₁
            omega
        rcases hL1_unsplit with hsub | hdisj
        · -- `L₁ ⊆ X`: `other e₁ ∈ X`, so term 2 is 1 and `|J'.cut X| = 1`, total ≥ 2!
          have h1 : (⟨other e₁, hother_ne e₁ he1⟩ : V') ∈ X := hsub he1L1
          simp only [h1, ↓reduceIte, hX1]; omega
        · -- `Disjoint L₁ X`: `L₁` has ≥ 2 edges to `v`, only `e₁` is in `{e₁, e₂}` (since `other e₂ ∈ L₂` is disjoint from `L₁`!),
          -- so at least 1 edge in `(starAt v).erase e₁ |>.erase e₂` goes to `L₁` (hence `∉ X`)!
          have hex_extra : ∃ e ∈ ((J.starAt v).erase e₁).erase e₂,
              ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∉ X := by
            let S1 := (J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ L₁
            have hpos : 0 < (S1.erase e₁).card := by
              rw [card_erase_of_mem he1f]; omega
            obtain ⟨e, he⟩ := card_pos.mp hpos
            obtain ⟨hne1, heS1⟩ := mem_erase.mp he
            obtain ⟨hes, _, heL1⟩ := mem_filter.mp heS1
            have hne2 : e ≠ e₂ := by
              rintro rfl
              exact Finset.disjoint_left.mp hL12_disj heL1 he2L2
            refine ⟨e, mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, hes⟩⟩, hes, ?_⟩
            exact Finset.disjoint_left.mp hdisj heL1
          obtain ⟨e, he_er, hes, hnotX⟩ := hex_extra
          have hpos3 : 1 ≤ (((J.starAt v).erase e₁).erase e₂ |>.filter fun e =>
              ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∉ X).card :=
            card_pos.mpr ⟨e, mem_filter.mpr ⟨he_er, hes, hnotX⟩⟩
          omega
    · -- Case 1: `J'` is disconnected (has a proper 0-cut `A`)!
      unfold KEdgeConnected at hconn'
      push Not at hconn'
      obtain ⟨A, hAprop, hA0_lt⟩ := hconn'
      have hA0 : (J'.cut A).card = 0 := by omega
      have hAc_ne : Aᶜ.Nonempty := by
        by_contra h
        have h0 : Aᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        exact hAprop.2 (by simpa using congrArg Compl.compl h0)
      have hA_stars : 3 ≤ ((J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ A).card := by
        have := hcut_J_lift A hAprop.1; omega
      have hAc_stars : 3 ≤ ((J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Aᶜ).card := by
        have := hcut_J_lift Aᶜ hAc_ne; rw [J'.cut_compl, hA0] at this; omega
      obtain ⟨e₁, he1f⟩ := card_pos.mp (show 0 < _ by omega : 0 < ((J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ A).card)
      obtain ⟨e₂, he2f⟩ := card_pos.mp (show 0 < _ by omega : 0 < ((J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Aᶜ).card)
      obtain ⟨he1, _, he1A⟩ := mem_filter.mp he1f
      obtain ⟨he2, _, he2Ac⟩ := mem_filter.mp he2f
      have h12 : e₁ ≠ e₂ := by rintro rfl; exact (mem_compl.mp he2Ac) he1A
      refine ⟨e₁, e₂, h12, he1, he2, hsplit_3ec e₁ e₂ h12 he1 he2 fun X hX => ?_⟩
      -- Both `A` and `Aᶜ` independently contribute at least 1 crossing!
      -- Check `A`: either `A` is split by `X` (giving ≥ 1 in `J'.cut X`), OR `A ⊆ X` (so `other e₁ ∈ X`, contributing 1),
      -- OR `Disjoint A X` (then `A` has ≥ 2 edges to `v` other than `e₁`, none equal to `e₂`, contributing ≥ 2 in term 4!).
      -- Wait: to avoid double counting `J'.cut X` across `A` and `Aᶜ`, notice edges of `J'.cut X` inside `A`
      -- and edges of `J'.cut X` inside `Aᶜ` are DISJOINT (since `J'.cut A = ∅`, EVERY edge of `J'` lies wholly in `A` or wholly in `Aᶜ`!)!
      have hcut_split : (J'.cut X).card = (J'.cut (X ∩ A)).card + (J'.cut (X ∩ Aᶜ)).card := by
        have hdisj : Disjoint (J'.cut (X ∩ A)) (J'.cut (X ∩ Aᶜ)) := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          have hc1 := (mem_filter.mp h1).2
          have hc2 := (mem_filter.mp h2).2
          have hnoA : e ∉ J'.cut A := by
            rw [card_eq_zero.mp hA0]; exact notMem_empty e
          have hsame : J'.a e ∈ A ↔ J'.b e ∈ A := by
            by_contra hne; exact hnoA (mem_filter.mpr ⟨mem_univ _, hne⟩)
          by_cases ha : J'.a e ∈ A
          · have hb : J'.b e ∈ A := hsame.mp ha
            apply hc2; simp [ha, hb]
          · have hb : J'.b e ∉ A := mt hsame.mpr ha
            apply hc1; simp [ha, hb]
        have hun : J'.cut (X ∩ A) ∪ J'.cut (X ∩ Aᶜ) = J'.cut X := by
          ext e
          have hnoA : e ∉ J'.cut A := by
            rw [card_eq_zero.mp hA0]; exact notMem_empty e
          have hsame : J'.a e ∈ A ↔ J'.b e ∈ A := by
            by_contra hne; exact hnoA (mem_filter.mpr ⟨mem_univ _, hne⟩)
          simp only [mem_union, cut, mem_filter, mem_univ, true_and, mem_inter, mem_compl]
          by_cases ha : J'.a e ∈ A
          · have hb : J'.b e ∈ A := hsame.mp ha
            simp [ha, hb]
          · have hb : J'.b e ∉ A := mt hsame.mpr ha
            simp [ha, hb]
        rw [← card_union_of_disjoint hdisj, hun]
      -- Each of `A` and `Aᶜ` contributes ≥ 1 independently!
      have hpartA : 1 ≤ (J'.cut (X ∩ A)).card +
          (if (⟨other e₁, hother_ne e₁ he1⟩ : V') ∈ X then 1 else 0) +
          (((J.starAt v).erase e₁).erase e₂ |>.filter fun e =>
            ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ A ∧
              (⟨other e, hother_ne e he⟩ : V') ∉ X).card := by
        by_cases h1 : (⟨other e₁, hother_ne e₁ he1⟩ : V') ∈ X
        · simp only [h1, ↓reduceIte]; omega
        · by_cases h2 : (X ∩ A).Nonempty
          · -- Wait: `X ∩ A` is nonempty AND `other e₁ ∈ A \ X`, so `J'.cut (X ∩ A)` might be 0 ONLY IF
            -- `X ∩ A` has ≥ 3 edges to `v` (Wait: `X ∩ A` has `|cut_{J'} (X ∩ A)| + #{starAt v → X ∩ A} ≥ 3`!).
            -- WAIT: if `X ∩ A` has 0 cut in `J'`, then `A \ X` is ALSO nonempty (`other e₁ ∈ A \ X`) and has 0 cut in `J'`!
            -- So `A \ X` has `|cut_{J'} (A \ X)| = 0`, hence by `hcut_J_lift (A \ X)`, `A \ X` receives ≥ 3 edges from `v`!
            -- At most 1 of those is `e₁` (and `e₂` goes to `Aᶜ`), so ≥ 2 edges in `((starAt v).erase e₁).erase e₂` go to `A \ X`!!
            by_cases hc : 1 ≤ (J'.cut (X ∩ A)).card
            · omega
            · have hc0 : (J'.cut (X ∩ A)).card = 0 := by omega
              have hAX_cut : (J'.cut (A \ X)).card = 0 := by
                rw [card_eq_zero]
                ext e
                simp only [cut, mem_filter, mem_univ, true_and, mem_sdiff, notMem_empty, iff_false, not_not]
                have hnoA : J'.a e ∈ A ↔ J'.b e ∈ A := by
                  by_contra hne
                  have : e ∈ J'.cut A := mem_filter.mpr ⟨mem_univ _, hne⟩
                  rw [card_eq_zero.mp hA0] at this; exact notMem_empty e this
                have hnoXA : (J'.a e ∈ X ∧ J'.a e ∈ A) ↔ (J'.b e ∈ X ∧ J'.b e ∈ A) := by
                  by_contra hne
                  have : e ∈ J'.cut (X ∩ A) := mem_filter.mpr ⟨mem_univ _, by simpa using hne⟩
                  rw [card_eq_zero.mp hc0] at this; exact notMem_empty e this
                tauto
              have hAX_ne : (A \ X).Nonempty := ⟨⟨other e₁, hother_ne e₁ he1⟩, mem_sdiff.mpr ⟨he1A, h1⟩⟩
              have hAX_stars := hcut_J_lift (A \ X) hAX_ne
              rw [hAX_cut, zero_add] at hAX_stars
              let S_AX := (J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ A \ X
              have hpos : 0 < (S_AX.erase e₁).card := by
                have hge : 3 ≤ S_AX.card := hAX_stars
                have : S_AX.card - 1 ≤ (S_AX.erase e₁).card := by
                  by_cases hm : e₁ ∈ S_AX
                  · rw [card_erase_of_mem hm]
                  · rw [erase_eq_of_notMem hm]; omega
                omega
              obtain ⟨e, he⟩ := card_pos.mp hpos
              obtain ⟨hne1, heS⟩ := mem_erase.mp he
              obtain ⟨hes, _, heAX⟩ := mem_filter.mp heS
              obtain ⟨heA, heNX⟩ := mem_sdiff.mp heAX
              have hne2 : e ≠ e₂ := by rintro rfl; exact (mem_compl.mp he2Ac) heA
              have hmem : e ∈ (((J.starAt v).erase e₁).erase e₂ |>.filter fun e =>
                  ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ A ∧
                    (⟨other e, hother_ne e he⟩ : V') ∉ X) :=
                mem_filter.mpr ⟨mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, hes⟩⟩, hes, heA, heNX⟩
              have hpos' := card_pos.mpr ⟨e, hmem⟩
              omega
          · -- `X ∩ A = ∅`, so `A` is disjoint from `X`, and `A` has ≥ 3 edges from `v`, at least 2 of which ≠ `e₁, e₂`!
            have hdisjA : ∀ x ∈ A, x ∉ X := fun x hxA hxX =>
              h2 ⟨x, mem_inter.mpr ⟨hxX, hxA⟩⟩
            let S_A := (J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ A
            have hpos : 0 < (S_A.erase e₁).card := by rw [card_erase_of_mem he1f]; omega
            obtain ⟨e, he⟩ := card_pos.mp hpos
            obtain ⟨hne1, heS⟩ := mem_erase.mp he
            obtain ⟨hes, _, heA⟩ := mem_filter.mp heS
            have hne2 : e ≠ e₂ := by rintro rfl; exact (mem_compl.mp he2Ac) heA
            have hmem : e ∈ (((J.starAt v).erase e₁).erase e₂ |>.filter fun e =>
                ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ A ∧
                  (⟨other e, hother_ne e he⟩ : V') ∉ X) :=
              mem_filter.mpr ⟨mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, hes⟩⟩, hes, heA, hdisjA _ heA⟩
            have hpos' := card_pos.mpr ⟨e, hmem⟩
            omega
      -- Symmetric bound for `Aᶜ`!
      have hpartAc : 1 ≤ (J'.cut (X ∩ Aᶜ)).card +
          (if (⟨other e₂, hother_ne e₂ he2⟩ : V') ∈ X then 1 else 0) +
          (((J.starAt v).erase e₁).erase e₂ |>.filter fun e =>
            ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Aᶜ ∧
              (⟨other e, hother_ne e he⟩ : V') ∉ X).card := by
        by_cases h2 : (⟨other e₂, hother_ne e₂ he2⟩ : V') ∈ X
        · simp only [h2, ↓reduceIte]; omega
        · by_cases hc : 1 ≤ (J'.cut (X ∩ Aᶜ)).card
          · omega
          · have hc0 : (J'.cut (X ∩ Aᶜ)).card = 0 := by omega
            have hAcX_cut : (J'.cut (Aᶜ \ X)).card = 0 := by
              rw [card_eq_zero]
              ext e
              simp only [cut, mem_filter, mem_univ, true_and, mem_sdiff, mem_compl, notMem_empty,
                iff_false, not_not]
              have hnoA : J'.a e ∈ A ↔ J'.b e ∈ A := by
                by_contra hne
                have : e ∈ J'.cut A := mem_filter.mpr ⟨mem_univ _, hne⟩
                rw [card_eq_zero.mp hA0] at this; exact notMem_empty e this
              have hnoXAc : (J'.a e ∈ X ∧ J'.a e ∉ A) ↔ (J'.b e ∈ X ∧ J'.b e ∉ A) := by
                by_contra hne
                have : e ∈ J'.cut (X ∩ Aᶜ) := mem_filter.mpr ⟨mem_univ _, by simpa using hne⟩
                rw [card_eq_zero.mp hc0] at this; exact notMem_empty e this
              tauto
            have hAcX_ne : (Aᶜ \ X).Nonempty := ⟨⟨other e₂, hother_ne e₂ he2⟩, mem_sdiff.mpr ⟨he2Ac, h2⟩⟩
            have hAcX_stars := hcut_J_lift (Aᶜ \ X) hAcX_ne
            rw [hAcX_cut, zero_add] at hAcX_stars
            let S_AcX := (J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Aᶜ \ X
            have hpos : 0 < (S_AcX.erase e₂).card := by
              have hge : 3 ≤ S_AcX.card := hAcX_stars
              have : S_AcX.card - 1 ≤ (S_AcX.erase e₂).card := by
                by_cases hm : e₂ ∈ S_AcX
                · rw [card_erase_of_mem hm]
                · rw [erase_eq_of_notMem hm]; omega
              omega
            obtain ⟨e, he⟩ := card_pos.mp hpos
            obtain ⟨hne2, heS⟩ := mem_erase.mp he
            obtain ⟨hes, _, heAcX⟩ := mem_filter.mp heS
            obtain ⟨heAc, heNX⟩ := mem_sdiff.mp heAcX
            have hne1 : e ≠ e₁ := by rintro rfl; exact (mem_compl.mp heAc) he1A
            have hmem : e ∈ (((J.starAt v).erase e₁).erase e₂ |>.filter fun e =>
                ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Aᶜ ∧
                  (⟨other e, hother_ne e he⟩ : V') ∉ X) :=
              mem_filter.mpr ⟨mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, hes⟩⟩, hes, heAc, heNX⟩
            have hpos' := card_pos.mpr ⟨e, hmem⟩
            omega
      -- Combine `hpartA` and `hpartAc` (the two filtered subsets of `((starAt v).erase e₁).erase e₂` are disjoint!).
      let F_all := ((J.starAt v).erase e₁).erase e₂ |>.filter fun e =>
        ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∉ X
      let F_A := ((J.starAt v).erase e₁).erase e₂ |>.filter fun e =>
        ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ A ∧ (⟨other e, hother_ne e he⟩ : V') ∉ X
      let F_Ac := ((J.starAt v).erase e₁).erase e₂ |>.filter fun e =>
        ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Aᶜ ∧ (⟨other e, hother_ne e he⟩ : V') ∉ X
      have hF_disj : Disjoint F_A F_Ac := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact (mem_compl.mp (mem_filter.mp h2).2.2.1) (mem_filter.mp h1).2.2.1
      have hF_sub : F_A ∪ F_Ac ⊆ F_all := by
        intro e he
        rcases mem_union.mp he with h1 | h2
        · obtain ⟨her, hes, _, hnx⟩ := mem_filter.mp h1
          exact mem_filter.mpr ⟨her, hes, hnx⟩
        · obtain ⟨her, hes, _, hnx⟩ := mem_filter.mp h2
          exact mem_filter.mpr ⟨her, hes, hnx⟩
      have hF_card : F_A.card + F_Ac.card ≤ F_all.card := by
        rw [← card_union_of_disjoint hF_disj]; exact card_le_card hF_sub
      change 1 ≤ (J'.cut (X ∩ A)).card +
          (if (⟨other e₁, hother_ne e₁ he1⟩ : V') ∈ X then 1 else 0) + F_A.card at hpartA
      change 1 ≤ (J'.cut (X ∩ Aᶜ)).card +
          (if (⟨other e₂, hother_ne e₂ he2⟩ : V') ∈ X then 1 else 0) + F_Ac.card at hpartAc
      change (J'.cut X).card +
          (if (⟨other e₁, hother_ne e₁ he1⟩ : V') ∈ X then 1 else 0) +
          (if (⟨other e₂, hother_ne e₂ he2⟩ : V') ∈ X then 1 else 0) + F_all.card ≥ 2
      omega

end Split

/-! ## Full Cubic Expansion Theorem (Lemma 3.3) -/

/-- Excess degree above 3: `∑ v, (deg v - 3)`. Zero iff every vertex has degree `≤ 3`. -/
def cubicExcess {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (J : Multigraph V E) : ℕ :=
  ∑ v : V, (J.deg v - 3)

/-- Helper: reindex a multigraph along vertex/edge equivalences. -/
def reindex {V₁ E₁ V₂ E₂ : Type*} (G : Multigraph V₁ E₁) (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂) :
    Multigraph V₂ E₂ where
  a e := eV (G.a (eE.symm e))
  b e := eV (G.b (eE.symm e))
  loopless e := fun h => G.loopless (eE.symm e) (eV.injective h)

def reindexIso {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [DecidableEq V₁] [DecidableEq E₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]
    (G : Multigraph V₁ E₁) (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂) :
    Iso G (G.reindex eV eE) where
  vEquiv := eV
  eEquiv := eE
  endpoints := fun e => Or.inl ⟨by simp [reindex], by simp [reindex]⟩

/-- **Lemma 3.3 (Cubic Expansion)**:
For every loopless 3-edge-connected multigraph `J` on `p ≥ 2` vertices and `m` edges,
there exists a loopless 3-edge-connected cubic multigraph `H` on `N = 2(m - p)` vertices
and `M = 3(m - p)` edges such that `E_J[c_+] ≤ E_H[c_+]`. -/
theorem exists_cubic_expansion_fin :
    ∀ (k : ℕ) (p m : ℕ) (J : Multigraph (Fin p) (Fin m)),
      2 ≤ p → J.KEdgeConnected 3 → cubicExcess J = k →
      ∃ H : Multigraph (Fin (2 * (m - p))) (Fin (3 * (m - p))),
        H.Cubic ∧ H.KEdgeConnected 3 ∧
        (Law.uniform J.cycleSpace J.cycleSpace_nonempty).avg (fun B => (J.cPlus B : ℝ)) ≤
          (Law.uniform H.cycleSpace H.cycleSpace_nonempty).avg (fun A => (H.cPlus A : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro p m J hp h3 hex
    have hdeg_ge3 : ∀ v : Fin p, 3 ≤ J.deg v := by
      intro v
      have hprop : Proper ({v} : Finset (Fin p)) := by
        refine ⟨singleton_nonempty v, fun hall => ?_⟩
        have := congrArg Finset.card hall
        rw [card_singleton, card_univ, Fintype.card_fin] at this
        omega
      exact h3 {v} hprop
    have hdeg_le3 : ∀ v : Fin p, J.deg v ≤ 3 := by
      intro v
      have h0 : J.deg v - 3 = 0 := by
        have := Finset.single_le_sum (f := fun x => J.deg x - 3) (fun _ _ => Nat.zero_le _) (mem_univ v)
        unfold cubicExcess at hex; omega
      omega
    have hC : J.Cubic := fun v => by have := hdeg_ge3 v; have := hdeg_le3 v; omega
    have hcnt := J.cubic_edge_count hC
    simp only [Fintype.card_fin] at hcnt
    have hN : 2 * (m - p) = p := by omega
    have hM : 3 * (m - p) = m := by omega
    let eV : Fin p ≃ Fin (2 * (m - p)) := finCongr hN.symm
    let eE : Fin m ≃ Fin (3 * (m - p)) := finCongr hM.symm
    let H := J.reindex eV eE
    let φ := J.reindexIso eV eE
    refine ⟨H, fun v => ?_, (φ.kEdgeConnected_iff 3).mp h3, le_of_eq φ.avg_cPlus_eq⟩
    obtain ⟨u, rfl⟩ := eV.surjective v
    change (J.reindex eV eE).deg (φ.vEquiv u) = 3
    rw [φ.deg_eq u]; exact hC u
  | succ k ih =>
    intro p m J hp h3 hex
    -- Since `cubicExcess J = k + 1 > 0`, some vertex `v` has `deg v ≥ 4`!
    have hex_v : ∃ v : Fin p, 4 ≤ J.deg v := by
      by_contra! hle
      have h0 : cubicExcess J = 0 := by
        unfold cubicExcess
        exact Finset.sum_eq_zero fun v _ => by have := hle v; omega
      omega
    obtain ⟨v, hdv⟩ := hex_v
    obtain ⟨e₁, e₂, h12, he1, he2, h3'⟩ := J.exists_splitVertex_threeEdgeConnected h3 v hdv
    let Jsplit := J.splitVertex v e₁ e₂
    let eV : Option (Fin p) ≃ Fin (p + 1) := Fintype.equivFinOfCardEq (by simp)
    let eE : Option (Fin m) ≃ Fin (m + 1) := Fintype.equivFinOfCardEq (by simp)
    let J' := Jsplit.reindex eV eE
    let φ := Jsplit.reindexIso eV eE
    have h3J' : J'.KEdgeConnected 3 := (φ.kEdgeConnected_iff 3).mp h3'
    have hdegs := J.splitVertex_degrees v h12 he1 he2
    have hex' : cubicExcess J' = k := by
      have h1 : cubicExcess J' = cubicExcess Jsplit := by
        unfold cubicExcess
        refine Fintype.sum_equiv eV.symm _ _ fun x => ?_
        have hdeg := φ.deg_eq (eV.symm x)
        dsimp only [φ, reindexIso] at hdeg
        rw [Equiv.apply_symm_apply] at hdeg
        change (Jsplit.reindex eV eE).deg x - 3 = Jsplit.deg (eV.symm x) - 3
        rw [hdeg]
      rw [h1]
      unfold cubicExcess
      rw [Fintype.sum_option, hdegs.1]
      have hsum_some : ∑ x : Fin p, (Jsplit.deg (some x) - 3) =
          (J.deg v - 1 - 3) + ∑ x ∈ Finset.univ.erase v, (J.deg x - 3) := by
        rw [← add_sum_erase _ _ (mem_univ v), hdegs.2.1]
        congr 1
        refine sum_congr rfl fun x hx => ?_
        rw [hdegs.2.2 x (mem_erase.mp hx).1]
      have hsum_orig : ∑ x : Fin p, (J.deg x - 3) =
          (J.deg v - 3) + ∑ x ∈ Finset.univ.erase v, (J.deg x - 3) :=
        (add_sum_erase _ _ (mem_univ v)).symm
      rw [hsum_some]
      unfold cubicExcess at hex
      omega
    obtain ⟨H, hHC, hH3, hHavg⟩ := ih (p + 1) (m + 1) J' (by omega) h3J' hex'
    have hmp : m + 1 - (p + 1) = m - p := by omega
    let H' := H.reindex (finCongr (congrArg (2 * ·) hmp)) (finCongr (congrArg (3 * ·) hmp))
    let ψ := H.reindexIso (finCongr (congrArg (2 * ·) hmp)) (finCongr (congrArg (3 * ·) hmp))
    refine ⟨H', fun x => ?_, (ψ.kEdgeConnected_iff 3).mp hH3, ?_⟩
    · obtain ⟨y, rfl⟩ := ψ.vEquiv.surjective x
      rw [ψ.deg_eq y]; exact hHC y
    · calc (Law.uniform J.cycleSpace J.cycleSpace_nonempty).avg (fun B => (J.cPlus B : ℝ))
          ≤ (Law.uniform Jsplit.cycleSpace Jsplit.cycleSpace_nonempty).avg (fun A => (Jsplit.cPlus A : ℝ)) :=
            J.splitVertex_avg_cPlus_ge v e₁ e₂
        _ = (Law.uniform J'.cycleSpace J'.cycleSpace_nonempty).avg (fun A => (J'.cPlus A : ℝ)) :=
            φ.avg_cPlus_eq
        _ ≤ (Law.uniform H.cycleSpace H.cycleSpace_nonempty).avg (fun A => (H.cPlus A : ℝ)) :=
            hHavg
        _ = (Law.uniform H'.cycleSpace H'.cycleSpace_nonempty).avg (fun A => (H'.cPlus A : ℝ)) :=
            ψ.avg_cPlus_eq

/-- Type-polymorphic wrapper for `exists_cubic_expansion_fin`:
for ANY finite loopless 3-edge-connected multigraph `J` with `2 ≤ |V|`, there exists a
loopless 3-edge-connected cubic multigraph `H` on `2(|E| - |V|)` vertices with `E_J[c_+] ≤ E_H[c_+]`. -/
theorem exists_cubic_expansion {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (J : Multigraph V E) (hp : 2 ≤ Fintype.card V) (h3 : J.KEdgeConnected 3) :
    ∃ H : Multigraph (Fin (2 * (Fintype.card E - Fintype.card V)))
                     (Fin (3 * (Fintype.card E - Fintype.card V))),
      H.Cubic ∧ H.KEdgeConnected 3 ∧
      (Law.uniform J.cycleSpace J.cycleSpace_nonempty).avg (fun B => (J.cPlus B : ℝ)) ≤
        (Law.uniform H.cycleSpace H.cycleSpace_nonempty).avg (fun A => (H.cPlus A : ℝ)) := by
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  let Jfin := J.reindex eV eE
  let φ := J.reindexIso eV eE
  obtain ⟨H, hC, hH3, havg⟩ :=
    exists_cubic_expansion_fin (cubicExcess Jfin) (Fintype.card V) (Fintype.card E) Jfin
      hp ((φ.kEdgeConnected_iff 3).mp h3) rfl
  exact ⟨H, hC, hH3, φ.avg_cPlus_eq.le.trans havg⟩

end CubicTSP.Multigraph
