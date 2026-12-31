module
public import CubicTSP.FourTerminalCoset
public import CubicTSP.SmallBaseCasesAndK23
public import CubicTSP.EdgeDeletionAndSplice
public import Mathlib.Tactic

@[expose] public section

/-!
# Quartic Atoms: Smoothing Lemma and Nonempty Component Bound

This module formalizes finite simple quartic atoms (`IsQuarticAtom`), proves the
Smoothing Lemma, the exceptional `K_{2,3}`-to-triangle replacement bound, and the
unconditional nonempty connected-component expectation bounds for every quartic atom `H`
of order `n ≥ 5`:

1. `quartic_atom_deleteEdge_cPlus_bound` / `quartic_atom_deleteEdge_C_bound`:
   `C(H - e) ≤ n / 16 + 21 / 32` for every edge `e` of `H`.
2. `quartic_atom_cPlus_bound` / `quartic_atom_C_bound`:
   `16 * ∑ A ∈ H.coset ∅, H.cPlus A ≤ (n + 11) * (H.coset ∅).card`,
   i.e., `C(H) ≤ n / 16 + 11 / 16`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators

namespace CubicTSP.Coset

namespace Multigraph

/-- Hamming distance on `Bool × Bool × Bool`. -/
def hamming3 (a b : Bool × Bool × Bool) : ℕ :=
  (if a.1 ≠ b.1 then 1 else 0) + (if a.2.1 ≠ b.2.1 then 1 else 0) + (if a.2.2 ≠ b.2.2 then 1 else 0)

lemma hamming3_comm (a b : Bool × Bool × Bool) : hamming3 a b = hamming3 b a := by
  unfold hamming3
  congr 1; congr 1
  · by_cases h : a.1 = b.1 <;> simp [h, eq_comm]
  · by_cases h : a.2.1 = b.2.1 <;> simp [h, eq_comm]
  · by_cases h : a.2.2 = b.2.2 <;> simp [h, eq_comm]

/-- Even-weight predicate on `Bool × Bool × Bool`. -/
def isEvenLabel (s : Bool × Bool × Bool) : Bool :=
  !(xor (xor s.1 s.2.1) s.2.2)

/-- Bitwise complement of a 3-bit label. -/
def compLabel (s : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (!s.1, !s.2.1, !s.2.2)

private lemma hamming3_case_bounds (a b : Bool × Bool × Bool) :
    (isEvenLabel a = true → isEvenLabel b = true → a ≠ b → hamming3 a b = 2) ∧
    (isEvenLabel a = true → isEvenLabel b = false → 1 ≤ hamming3 a b) ∧
    (isEvenLabel a = true → isEvenLabel b = false → hamming3 a b = 1 → a ≠ compLabel b) ∧
    (isEvenLabel a = false → isEvenLabel b = false → a ≠ b → 0 < hamming3 a b) := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [isEvenLabel, hamming3, compLabel]

private lemma card_evenLabs_eq_four :
    (Finset.univ.filter fun σ : Bool × Bool × Bool => isEvenLabel σ = true).card = 4 := by
  decide

private lemma K5_minus_edge_isSimple : K5_minus_edge.IsSimple := by
  unfold IsSimple; decide

private lemma K5_minus_edge_no_34 (k : Fin 9) :
    ¬ ((K5_minus_edge.u k = 3 ∧ K5_minus_edge.v k = 4) ∨
       (K5_minus_edge.u k = 4 ∧ K5_minus_edge.v k = 3)) := by
  revert k; decide

private lemma sum_bad_evenPortPatterns :
    (∑ P ∈ evenPortPatterns,
      if portOrbit P = .o110 ∨ portOrbit P = .o211 then (0 : ℕ) else 1) = 8 := by
  decide

private lemma gadgetK23_isSimple : gadgetK23.IsSimple := by
  unfold IsSimple; decide

open scoped Classical

lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-! ### Section 1: Multigraph Isomorphism & Basic Cut / Handshaking Lemmas -/

section IsoAndHandshaking

variable {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [DecidableEq V₁] [DecidableEq E₁]
  [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]

/-- Isomorphism of loopless labelled multigraphs preserving unordered endpoints. -/
structure Iso (G₁ : Multigraph V₁ E₁) (G₂ : Multigraph V₂ E₂) where
  vEquiv : V₁ ≃ V₂
  eEquiv : E₁ ≃ E₂
  endpoints : ∀ e : E₁,
    (G₂.u (eEquiv e) = vEquiv (G₁.u e) ∧ G₂.v (eEquiv e) = vEquiv (G₁.v e)) ∨
    (G₂.u (eEquiv e) = vEquiv (G₁.v e) ∧ G₂.v (eEquiv e) = vEquiv (G₁.u e))

namespace Iso

variable {G₁ : Multigraph V₁ E₁} {G₂ : Multigraph V₂ E₂} (φ : Iso G₁ G₂)
include φ

def symm : Iso G₂ G₁ where
  vEquiv := φ.vEquiv.symm
  eEquiv := φ.eEquiv.symm
  endpoints e₂ := by
    have h := φ.endpoints (φ.eEquiv.symm e₂)
    rw [Equiv.apply_symm_apply] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by rw [h1, Equiv.symm_apply_apply], by rw [h2, Equiv.symm_apply_apply]⟩
    · right; exact ⟨by rw [h2, Equiv.symm_apply_apply], by rw [h1, Equiv.symm_apply_apply]⟩

lemma incident_iff (e : E₁) (x : V₁) :
    (G₂.u (φ.eEquiv e) = φ.vEquiv x ∨ G₂.v (φ.eEquiv e) = φ.vEquiv x) ↔
      (G₁.u e = x ∨ G₁.v e = x) := by
  rcases φ.endpoints e with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu, hv, φ.vEquiv.injective.eq_iff, φ.vEquiv.injective.eq_iff]
  · rw [hu, hv, φ.vEquiv.injective.eq_iff, φ.vEquiv.injective.eq_iff, or_comm]

lemma deg_map (A : Finset E₁) (x : V₁) :
    G₂.deg (A.map φ.eEquiv.toEmbedding) (φ.vEquiv x) = G₁.deg A x := by
  unfold deg
  symm
  apply Finset.card_bij (fun e _ => φ.eEquiv e)
  · intro e he
    rw [mem_filter] at he ⊢
    exact ⟨mem_map.mpr ⟨e, he.1, rfl⟩, (φ.incident_iff e x).mpr he.2⟩
  · intro e₁ _ e₂ _ h; exact φ.eEquiv.injective h
  · intro e₂ he₂
    rw [mem_filter] at he₂
    rcases mem_map.mp he₂.1 with ⟨e₁, he₁, rfl⟩
    exact ⟨e₁, mem_filter.mpr ⟨he₁, (φ.incident_iff e₁ x).mp he₂.2⟩, rfl⟩

lemma deg_univ_eq (x : V₁) : G₂.deg Finset.univ (φ.vEquiv x) = G₁.deg Finset.univ x := by
  have huniv : (Finset.univ : Finset E₁).map φ.eEquiv.toEmbedding = Finset.univ := by
    ext e₂; obtain ⟨e₁, rfl⟩ := φ.eEquiv.surjective e₂; simp
  rw [← huniv, φ.deg_map]

lemma edgesCut_map (X : Finset V₁) :
    G₂.edgesCut (X.map φ.vEquiv.toEmbedding) = (G₁.edgesCut X).map φ.eEquiv.toEmbedding := by
  ext e₂
  obtain ⟨e₁, rfl⟩ := φ.eEquiv.surjective e₂
  simp only [edgesCut, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h
    refine ⟨e₁, ?_, rfl⟩
    rcases φ.endpoints e₁ with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] at h <;>
      simp only [φ.vEquiv.injective.eq_iff, exists_eq_right] at h
    · exact h
    · tauto
  · rintro ⟨e', he', heq⟩
    have h1 : e' = e₁ := φ.eEquiv.injective heq
    rw [h1] at he'
    rcases φ.endpoints e₁ with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] <;>
      simp only [φ.vEquiv.injective.eq_iff, exists_eq_right]
    · exact he'
    · tauto

lemma isSimple_iff : G₁.IsSimple ↔ G₂.IsSimple := by
  constructor
  · intro h1 e₂a e₂b h
    obtain ⟨ea, rfl⟩ := φ.eEquiv.surjective e₂a
    obtain ⟨eb, rfl⟩ := φ.eEquiv.surjective e₂b
    congr 1
    apply h1 ea eb
    rcases φ.endpoints ea with ⟨hua, hva⟩ | ⟨hua, hva⟩ <;>
      rcases φ.endpoints eb with ⟨hub, hvb⟩ | ⟨hub, hvb⟩ <;>
      rw [hua, hva, hub, hvb] at h <;>
      simp only [φ.vEquiv.injective.eq_iff] at h <;>
      tauto
  · intro h2 ea eb h
    apply φ.eEquiv.injective
    apply h2 (φ.eEquiv ea) (φ.eEquiv eb)
    rcases φ.endpoints ea with ⟨hua, hva⟩ | ⟨hua, hva⟩ <;>
      rcases φ.endpoints eb with ⟨hub, hvb⟩ | ⟨hub, hvb⟩ <;>
      rw [hua, hva, hub, hvb] <;>
      rcases h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;>
      simp [h1, h2']

lemma mem_coset_empty_map_iff (A : Finset E₁) :
    A.map φ.eEquiv.toEmbedding ∈ G₂.coset ∅ ↔ A ∈ G₁.coset ∅ := by
  simp only [coset, mem_filter, mem_univ, true_and, Finset.eq_empty_iff_forall_notMem,
    mem_boundary]
  constructor
  · intro h x; have hx := h (φ.vEquiv x); rwa [φ.deg_map] at hx
  · intro h y; obtain ⟨x, rfl⟩ := φ.vEquiv.surjective y; rw [φ.deg_map]; exact h x

lemma adj_map_iff (A : Finset E₁) (x y : V₁) :
    (G₂.toSimpleGraph (A.map φ.eEquiv.toEmbedding)).Adj (φ.vEquiv x) (φ.vEquiv y) ↔
      (G₁.toSimpleGraph A).Adj x y := by
  simp only [toSimpleGraph, mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, h⟩
    refine ⟨e, he, ?_⟩
    rcases φ.endpoints e with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] at h <;>
      simp only [φ.vEquiv.injective.eq_iff] at h <;> tauto
  · rintro ⟨e, he, h⟩
    refine ⟨φ.eEquiv e, ⟨e, he, rfl⟩, ?_⟩
    rcases φ.endpoints e with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

lemma reachable_map_iff (A : Finset E₁) (x y : V₁) :
    (G₂.toSimpleGraph (A.map φ.eEquiv.toEmbedding)).Reachable (φ.vEquiv x) (φ.vEquiv y) ↔
      (G₁.toSimpleGraph A).Reachable x y := by
  constructor
  · intro ⟨w⟩
    suffices ∀ {a b : V₂}, (G₂.toSimpleGraph (A.map φ.eEquiv.toEmbedding)).Walk a b →
        ∀ x y : V₁, φ.vEquiv x = a → φ.vEquiv y = b → (G₁.toSimpleGraph A).Reachable x y from
      this w x y rfl rfl
    intro a b p
    induction p with
    | nil => intro x y hx hy; rw [φ.vEquiv.injective (hx.trans hy.symm)]
    | @cons a c b hac _ ih =>
      intro x y hx hy
      obtain ⟨z, rfl⟩ := φ.vEquiv.surjective c
      have hxz : (G₁.toSimpleGraph A).Adj x z := (φ.adj_map_iff A x z).mp (hx.symm ▸ hac)
      exact hxz.reachable.trans (ih z y rfl hy)
  · intro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact ((φ.adj_map_iff A _ _).mpr hadj).reachable.trans ih

lemma cPlus_map (A : Finset E₁) :
    G₂.cPlus (A.map φ.eEquiv.toEmbedding) = G₁.cPlus A := by
  rw [G₂.cPlus_eq_card_nonemptyComps, G₁.cPlus_eq_card_nonemptyComps]
  let f : (G₁.toSimpleGraph A).ConnectedComponent →
      (G₂.toSimpleGraph (A.map φ.eEquiv.toEmbedding)).ConnectedComponent :=
    Quot.lift (fun x => (G₂.toSimpleGraph (A.map φ.eEquiv.toEmbedding)).connectedComponentMk (φ.vEquiv x))
      (fun _ _ h => SimpleGraph.ConnectedComponent.eq.mpr ((φ.reachable_map_iff A _ _).mpr h))
  symm
  apply Finset.card_bij (fun c _ => f c)
  · intro c hc
    simp only [nonemptyComps, mem_filter, mem_univ, true_and] at hc ⊢
    obtain ⟨v, rfl, hpos⟩ := hc
    exact ⟨φ.vEquiv v, rfl, by rwa [φ.deg_map]⟩
  · intro c₁ _ c₂ _ h
    obtain ⟨x, rfl⟩ := c₁.exists_rep
    obtain ⟨y, rfl⟩ := c₂.exists_rep
    exact SimpleGraph.ConnectedComponent.eq.mpr
      ((φ.reachable_map_iff A x y).mp (SimpleGraph.ConnectedComponent.exact h))
  · intro d hd
    simp only [nonemptyComps, mem_filter, mem_univ, true_and] at hd
    obtain ⟨w, rfl, hpos⟩ := hd
    obtain ⟨x, rfl⟩ := φ.vEquiv.surjective w
    refine ⟨(G₁.toSimpleGraph A).connectedComponentMk x, ?_, rfl⟩
    simp only [nonemptyComps, mem_filter, mem_univ, true_and]
    exact ⟨x, rfl, by rwa [φ.deg_map] at hpos⟩

lemma coset_empty_card_eq : (G₂.coset ∅).card = (G₁.coset ∅).card := by
  symm
  apply Finset.card_bij (fun A _ => A.map φ.eEquiv.toEmbedding)
  · intro A hA; exact (φ.mem_coset_empty_map_iff A).mpr hA
  · intro A₁ _ A₂ _ h
    ext e
    have := congrArg (fun S => φ.eEquiv e ∈ S) h
    simpa using this
  · intro B hB
    let A : Finset E₁ := Finset.univ.filter fun e => φ.eEquiv e ∈ B
    have hAB : A.map φ.eEquiv.toEmbedding = B := by
      ext e₂; obtain ⟨e₁, rfl⟩ := φ.eEquiv.surjective e₂; simp [A]
    exact ⟨A, (φ.mem_coset_empty_map_iff A).mp (hAB ▸ hB), hAB⟩

lemma sum_cPlus_eq :
    ∑ B ∈ G₂.coset ∅, G₂.cPlus B = ∑ A ∈ G₁.coset ∅, G₁.cPlus A := by
  symm
  apply Finset.sum_bij (fun A _ => A.map φ.eEquiv.toEmbedding)
  · intro A hA; exact (φ.mem_coset_empty_map_iff A).mpr hA
  · intro A₁ _ A₂ _ h
    ext e
    have := congrArg (fun S => φ.eEquiv e ∈ S) h
    simpa using this
  · intro B hB
    let A : Finset E₁ := Finset.univ.filter fun e => φ.eEquiv e ∈ B
    have hAB : A.map φ.eEquiv.toEmbedding = B := by
      ext e₂; obtain ⟨e₁, rfl⟩ := φ.eEquiv.surjective e₂; simp [A]
    exact ⟨A, (φ.mem_coset_empty_map_iff A).mp (hAB ▸ hB), hAB⟩
  · intro A _; exact (φ.cPlus_map A).symm

/-- Deleting corresponding edges preserves isomorphism. -/
def deleteEdgeIso (e₀ : E₁) : Iso (G₁.deleteEdge e₀) (G₂.deleteEdge (φ.eEquiv e₀)) where
  vEquiv := φ.vEquiv
  eEquiv :=
    { toFun := fun e => ⟨φ.eEquiv e.1, fun h => e.2 (φ.eEquiv.injective h)⟩
      invFun := fun e => ⟨φ.eEquiv.symm e.1, fun h => e.2 ((φ.eEquiv.symm_apply_eq).mp h)⟩
      left_inv := fun ⟨e, _⟩ => Subtype.ext (φ.eEquiv.symm_apply_apply e)
      right_inv := fun ⟨e, _⟩ => Subtype.ext (φ.eEquiv.apply_symm_apply e) }
  endpoints := fun ⟨e, _⟩ => φ.endpoints e

end Iso

/-- Transport any multigraph `G` to a canonical `Type 0` copy on `Fin |V|` and `Fin |E|`. -/
noncomputable def toFinIso {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) :
    Σ' (G' : Multigraph (Fin (Fintype.card V)) (Fin (Fintype.card E))), Iso G G' :=
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  let G' : Multigraph (Fin (Fintype.card V)) (Fin (Fintype.card E)) :=
    { u := fun e => eV (G.u (eE.symm e))
      v := fun e => eV (G.v (eE.symm e))
      loopless := fun e h => G.loopless (eE.symm e) (eV.injective h) }
  ⟨G', { vEquiv := eV, eEquiv := eE, endpoints := fun e => Or.inl ⟨by simp [G'], by simp [G']⟩ }⟩

section BasicCuts

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Handshaking identity on any vertex subset `X`:
`∑ v ∈ X, deg_A(v) = 2 * |A ∩ edgesIn X| + |A ∩ edgesCut X|`. -/
lemma handshake_subset (G : Multigraph V E) (A : Finset E) (X : Finset V) :
    ∑ v ∈ X, G.deg A v = 2 * (A ∩ G.edgesIn X).card + (A ∩ G.edgesCut X).card := by
  have hdeg : ∀ v ∈ X, G.deg A v =
      ∑ e ∈ A, ((if G.u e = v then 1 else 0) + (if G.v e = v then 1 else 0)) := by
    intro v _
    unfold deg
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    have hne := G.loopless e
    by_cases hu : G.u e = v <;> by_cases hv : G.v e = v
    · exact absurd (hu.trans hv.symm) hne
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  calc ∑ v ∈ X, G.deg A v
      = ∑ v ∈ X, ∑ e ∈ A, ((if G.u e = v then 1 else 0) + (if G.v e = v then 1 else 0)) :=
        Finset.sum_congr rfl hdeg
    _ = ∑ e ∈ A, ∑ v ∈ X, ((if G.u e = v then 1 else 0) + (if G.v e = v then 1 else 0)) :=
        Finset.sum_comm
    _ = ∑ e ∈ A, ((if G.u e ∈ X then 1 else 0) + (if G.v e ∈ X then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
    _ = ∑ e ∈ A, (2 * (if e ∈ G.edgesIn X then 1 else 0) + (if e ∈ G.edgesCut X then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [edgesIn, edgesCut, mem_filter, mem_univ, true_and]
        by_cases hu : G.u e ∈ X <;> by_cases hv : G.v e ∈ X <;> simp [hu, hv]
    _ = 2 * (A ∩ G.edgesIn X).card + (A ∩ G.edgesCut X).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : ∑ e ∈ A, (if e ∈ G.edgesIn X then 1 else 0) = (A ∩ G.edgesIn X).card := by
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
        have h2 : ∑ e ∈ A, (if e ∈ G.edgesCut X then 1 else 0) = (A ∩ G.edgesCut X).card := by
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
        rw [h1, h2]

lemma handshake_univ (G : Multigraph V E) (X : Finset V) :
    ∑ v ∈ X, G.deg Finset.univ v = 2 * (G.edgesIn X).card + (G.edgesCut X).card := by
  simpa using G.handshake_subset Finset.univ X

lemma handshake_all (G : Multigraph V E) :
    ∑ v : V, G.deg Finset.univ v = 2 * Fintype.card E := by
  have h := G.handshake_univ Finset.univ
  have hin : G.edgesIn Finset.univ = Finset.univ := by ext e; simp [edgesIn]
  have hcut : G.edgesCut Finset.univ = ∅ := by ext e; simp [edgesCut]
  rw [hin, hcut, card_univ, card_empty, add_zero] at h
  exact h

lemma even_edgesCut_of_even_deg (G : Multigraph V E)
    (hev : ∀ v : V, Even (G.deg Finset.univ v)) (X : Finset V) :
    Even (G.edgesCut X).card := by
  have hsum : Even (∑ v ∈ X, G.deg Finset.univ v) := by
    induction X using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact (hev x).add ih
  have h := G.handshake_univ X
  rcases hsum with ⟨k, hk⟩
  refine ⟨k - (G.edgesIn X).card, ?_⟩
  omega

lemma edgesCut_singleton (G : Multigraph V E) (v : V) :
    (G.edgesCut {v}).card = G.deg Finset.univ v := by
  unfold edgesCut deg
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  have hne := G.loopless e
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact Or.inl h; exact Or.inr h]
  · rintro (h | h)
    · left; exact ⟨h, fun hv => hne (h.trans hv.symm)⟩
    · right; exact ⟨fun hu => hne (hu.trans h.symm), h⟩

lemma edgesCut_sdiff_univ (G : Multigraph V E) (X : Finset V) :
    G.edgesCut (Finset.univ \ X) = G.edgesCut X := by
  ext e; simp only [edgesCut, mem_filter, mem_univ, true_and, mem_sdiff]; tauto

lemma edgesCut_eq_empty_of_no_edge {G : Multigraph V E} {X : Finset V}
    (hconn : ∀ x ∈ X, ∀ y ∉ X, ¬ (G.toSimpleGraph Finset.univ).Adj x y) :
    G.edgesCut X = ∅ := by
  ext e
  simp only [edgesCut, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
  · exact hconn (G.u e) hu (G.v e) hv ⟨e, mem_univ e, Or.inl ⟨rfl, rfl⟩⟩
  · exact hconn (G.v e) hv (G.u e) hu ⟨e, mem_univ e, Or.inr ⟨rfl, rfl⟩⟩

/-- Connectedness from positive cut sizes. -/
lemma connected_of_pos_cuts (G : Multigraph V E)
    (hcut : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 0 < (G.edgesCut X).card) :
    G.Connected := by
  intro x y
  by_contra hnr
  let X : Finset V := Finset.univ.filter fun z => (G.toSimpleGraph Finset.univ).Reachable x z
  have hxX : x ∈ X := by simp [X]
  have hyX : y ∉ X := by simp [X, hnr]
  have hne : X ≠ Finset.univ := fun h => hyX (h ▸ mem_univ y)
  have hpos := hcut X ⟨x, hxX⟩ hne
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  simp only [edgesCut, X, mem_filter, mem_univ, true_and] at he
  have hadj : (G.toSimpleGraph Finset.univ).Adj (G.u e) (G.v e) :=
    ⟨e, mem_univ e, Or.inl ⟨rfl, rfl⟩⟩
  rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hv (hu.trans hadj.reachable)
  · exact hu (hv.trans hadj.symm.reachable)

/-- Subgraph induced on `S ⊆ V` is connected if every nonempty proper subset `A ⊂ S` has
an edge of `edgesIn S` leaving `A`. -/
lemma induced_connected_of_cut (G : Multigraph V E) (S : Finset V)
    (hcut : ∀ A : Finset V, A.Nonempty → A ⊂ S →
      (G.edgesIn S ∩ G.edgesCut A).Nonempty) :
    ∀ x ∈ S, ∀ y ∈ S, (G.toSimpleGraph (G.edgesIn S)).Reachable x y := by
  intro x hx y hy
  by_contra hnr
  let A : Finset V := S.filter fun z => (G.toSimpleGraph (G.edgesIn S)).Reachable x z
  have hxA : x ∈ A := mem_filter.mpr ⟨hx, SimpleGraph.Reachable.refl x⟩
  have hyA : y ∉ A := by simp [A, hnr]
  have hsub : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ S, fun h => hyA (h ▸ hy)⟩
  obtain ⟨e, he⟩ := hcut A ⟨x, hxA⟩ hsub
  simp only [mem_inter, edgesIn, edgesCut, mem_filter, mem_univ, true_and] at he
  have heIn : e ∈ G.edgesIn S := by simp [edgesIn, he.1.1, he.1.2]
  have hadj : (G.toSimpleGraph (G.edgesIn S)).Adj (G.u e) (G.v e) :=
    ⟨e, heIn, Or.inl ⟨rfl, rfl⟩⟩
  rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hru : (G.toSimpleGraph (G.edgesIn S)).Reachable x (G.u e) := (mem_filter.mp hu).2
    exact hv (mem_filter.mpr ⟨he.1.2, hru.trans hadj.reachable⟩)
  · have hrv : (G.toSimpleGraph (G.edgesIn S)).Reachable x (G.v e) := (mem_filter.mp hv).2
    exact hu (mem_filter.mpr ⟨he.1.1, hrv.trans hadj.symm.reachable⟩)

end BasicCuts

end IsoAndHandshaking

/-! ### Section 2: Quartic Atoms and Structural Properties -/

section QuarticAtomDefs

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A finite simple 4-regular 4-edge-connected graph of order at least 5 in which every
proper cut (both shores of size at least 2) has at least 6 edges. -/
structure IsQuarticAtom (H : Multigraph V E) : Prop where
  card_ge_five : 5 ≤ Fintype.card V
  simple : H.IsSimple
  reg4 : ∀ v : V, H.deg Finset.univ v = 4
  four_ec : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 4 ≤ (H.edgesCut X).card
  proper_cut_ge_six : ∀ X : Finset V,
    2 ≤ X.card → 2 ≤ (Finset.univ \ X).card → 6 ≤ (H.edgesCut X).card

/-- Characterization constructor: a 4-regular multigraph of order ≥ 5 whose proper cuts
all have size ≥ 6 is automatically simple, 4-edge-connected, and a quartic atom. -/
lemma IsQuarticAtom.mk_of_proper_cut {H : Multigraph V E}
    (h5 : 5 ≤ Fintype.card V)
    (hreg : ∀ v : V, H.deg Finset.univ v = 4)
    (hprop : ∀ X : Finset V, 2 ≤ X.card → 2 ≤ (Finset.univ \ X).card → 6 ≤ (H.edgesCut X).card) :
    H.IsQuarticAtom where
  card_ge_five := h5
  reg4 := hreg
  proper_cut_ge_six := hprop
  simple := by
    intro e₁ e₂ hsame
    by_contra hne
    let X : Finset V := {H.u e₁, H.v e₁}
    have hXcard : X.card = 2 := Finset.card_pair (H.loopless e₁)
    have hcompl : (Finset.univ \ X).card = Fintype.card V - 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hXcard]
    have hcut6 := hprop X (by omega) (by omega)
    have hhand := H.handshake_univ X
    have hsum : ∑ v ∈ X, H.deg Finset.univ v = 8 := by
      rw [Finset.sum_pair (H.loopless e₁), hreg, hreg]
    have hpair : ({e₁, e₂} : Finset E) ⊆ H.edgesIn X := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      simp only [edgesIn, X, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rcases he with rfl | rfl
      · exact ⟨Or.inl rfl, Or.inr rfl⟩
      · rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inl h1.symm, Or.inr h2.symm⟩
        · exact ⟨Or.inr h2.symm, Or.inl h1.symm⟩
    have hin2 : 2 ≤ (H.edgesIn X).card := by
      have := Finset.card_le_card hpair
      rwa [Finset.card_pair hne] at this
    omega
  four_ec := by
    intro X hXne hXuniv
    have hXc : 1 ≤ X.card := Finset.card_pos.mpr hXne
    have hCc : 1 ≤ (Finset.univ \ X).card := by
      have hcard_lt : X.card < Fintype.card V := by
        have hle := Finset.card_le_univ X
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact absurd (Finset.eq_univ_of_card X heq) hXuniv
        · exact hlt
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    by_cases h1 : X.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      rw [H.edgesCut_singleton v, hreg v]
    · by_cases h2 : (Finset.univ \ X).card = 1
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h2
        rw [← H.edgesCut_sdiff_univ X, hv, H.edgesCut_singleton v, hreg v]
      · exact le_trans (by omega) (hprop X (by omega) (by omega))

lemma Iso.isQuarticAtom_mp {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁]
    [DecidableEq V₁] [DecidableEq E₁] [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]
    {G₁ : Multigraph V₁ E₁} {G₂ : Multigraph V₂ E₂} (φ : Iso G₁ G₂)
    (hH : G₁.IsQuarticAtom) : G₂.IsQuarticAtom := by
  apply IsQuarticAtom.mk_of_proper_cut
  · rw [← Fintype.card_congr φ.vEquiv]; exact hH.card_ge_five
  · intro w; obtain ⟨v, rfl⟩ := φ.vEquiv.surjective w; rw [φ.deg_univ_eq]; exact hH.reg4 v
  · intro Y hY1 hY2
    let X : Finset V₁ := Finset.univ.filter fun v => φ.vEquiv v ∈ Y
    have hYeq : Y = X.map φ.vEquiv.toEmbedding := by
      ext w; obtain ⟨v, rfl⟩ := φ.vEquiv.surjective w; simp [X]
    have hXcard : X.card = Y.card := by rw [hYeq, Finset.card_map]
    have hCcard : (Finset.univ \ X).card = (Finset.univ \ Y).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          hXcard, Fintype.card_congr φ.vEquiv]
    rw [hYeq, φ.edgesCut_map, Finset.card_map]
    exact hH.proper_cut_ge_six X (by omega) (by omega)

lemma Iso.isQuarticAtom_iff {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁]
    [DecidableEq V₁] [DecidableEq E₁] [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]
    {G₁ : Multigraph V₁ E₁} {G₂ : Multigraph V₂ E₂} (φ : Iso G₁ G₂) :
    G₁.IsQuarticAtom ↔ G₂.IsQuarticAtom :=
  ⟨φ.isQuarticAtom_mp, φ.symm.isQuarticAtom_mp⟩

lemma IsQuarticAtom.connected {H : Multigraph V E} (hH : H.IsQuarticAtom) : H.Connected :=
  H.connected_of_pos_cuts fun X hne huniv => lt_of_lt_of_le (by omega) (hH.four_ec X hne huniv)

lemma IsQuarticAtom.even_deg {H : Multigraph V E} (hH : H.IsQuarticAtom) (v : V) :
    Even (H.deg Finset.univ v) := by
  rw [hH.reg4 v]; exact ⟨2, rfl⟩

lemma IsQuarticAtom.even_cut {H : Multigraph V E} (hH : H.IsQuarticAtom) (X : Finset V) :
    Even (H.edgesCut X).card :=
  H.even_edgesCut_of_even_deg hH.even_deg X

lemma IsQuarticAtom.card_edges {H : Multigraph V E} (hH : H.IsQuarticAtom) :
    Fintype.card E = 2 * Fintype.card V := by
  have h := H.handshake_all
  have hsum : ∑ v : V, H.deg Finset.univ v = 4 * Fintype.card V := by
    simp [hH.reg4, mul_comm]
  omega

/-- Deleting the two endpoints of any edge `e₀` of a quartic atom leaves a connected graph. -/
lemma IsQuarticAtom.deletePair_connected {H : Multigraph V E} (hH : H.IsQuarticAtom) (e₀ : E) :
    let R := (Finset.univ.erase (H.u e₀)).erase (H.v e₀)
    ∀ r₁ ∈ R, ∀ r₂ ∈ R, (H.toSimpleGraph (H.edgesIn R)).Reachable r₁ r₂ := by
  intro R
  apply H.induced_connected_of_cut R
  intro A hAne hAssub
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  let B : Finset V := R \ A
  have hBne : B.Nonempty := by
    obtain ⟨w, hwR, hwA⟩ := Finset.exists_of_ssubset hAssub
    exact ⟨w, Finset.mem_sdiff.mpr ⟨hwR, hwA⟩⟩
  have hAsub : A ⊆ R := hAssub.subset
  have hAuniv : A ≠ Finset.univ := fun h => by
    have : H.u e₀ ∈ R := hAsub (h ▸ mem_univ _)
    simp [R] at this
  have hBuniv : B ≠ Finset.univ := fun h => by
    have huB : H.u e₀ ∈ B := h ▸ mem_univ _
    have : H.u e₀ ∈ R := Finset.sdiff_subset huB
    simp [R] at this
  have hcutA := hH.four_ec A hAne hAuniv
  have hcutB := hH.four_ec B hBne hBuniv
  -- Every edge in `edgesCut A` or `edgesCut B` must lie in `edgesCut {u e₀, v e₀}`, and they are disjoint!
  let P : Finset V := {H.u e₀, H.v e₀}
  have hRP : ∀ w : V, w ∈ R ↔ w ∉ P := by
    intro w; simp [R, P, mem_erase, mem_insert, mem_singleton]; tauto
  have hA_sub_cutP : H.edgesCut A ⊆ H.edgesCut P := by
    intro e he
    simp only [edgesCut, mem_filter, mem_univ, true_and] at he ⊢
    rcases he with ⟨huA, hvA⟩ | ⟨huA, hvA⟩
    · have huR : H.u e ∈ R := hAsub huA
      have hvP : H.v e ∈ P := by
        by_contra hnvP
        have hvR : H.v e ∈ R := (hRP _).mpr hnvP
        have : e ∈ H.edgesIn R ∩ H.edgesCut A :=
          mem_inter.mpr ⟨by simp [edgesIn, huR, hvR], by simp [edgesCut, huA, hvA]⟩
        rw [hempty] at this; exact notMem_empty e this
      exact Or.inr ⟨(hRP _).mp huR, hvP⟩
    · have hvR : H.v e ∈ R := hAsub hvA
      have huP : H.u e ∈ P := by
        by_contra hnuP
        have huR : H.u e ∈ R := (hRP _).mpr hnuP
        have : e ∈ H.edgesIn R ∩ H.edgesCut A :=
          mem_inter.mpr ⟨by simp [edgesIn, huR, hvR], by simp [edgesCut, huA, hvA]⟩
        rw [hempty] at this; exact notMem_empty e this
      exact Or.inl ⟨huP, (hRP _).mp hvR⟩
  have hB_sub_cutP : H.edgesCut B ⊆ H.edgesCut P := by
    intro e he
    simp only [edgesCut, mem_filter, mem_univ, true_and] at he ⊢
    rcases he with ⟨huB, hvB⟩ | ⟨huB, hvB⟩
    · have huR : H.u e ∈ R := (mem_sdiff.mp huB).1
      have huA : H.u e ∉ A := (mem_sdiff.mp huB).2
      have hvP : H.v e ∈ P := by
        by_contra hnvP
        have hvR : H.v e ∈ R := (hRP _).mpr hnvP
        have hvA : H.v e ∈ A := by
          by_contra hnvA; exact hvB (mem_sdiff.mpr ⟨hvR, hnvA⟩)
        have : e ∈ H.edgesIn R ∩ H.edgesCut A :=
          mem_inter.mpr ⟨by simp [edgesIn, huR, hvR], by simp [edgesCut, huA, hvA]⟩
        rw [hempty] at this; exact notMem_empty e this
      exact Or.inr ⟨(hRP _).mp huR, hvP⟩
    · have hvR : H.v e ∈ R := (mem_sdiff.mp hvB).1
      have hvA : H.v e ∉ A := (mem_sdiff.mp hvB).2
      have huP : H.u e ∈ P := by
        by_contra hnuP
        have huR : H.u e ∈ R := (hRP _).mpr hnuP
        have huA : H.u e ∈ A := by
          by_contra hnuA; exact huB (mem_sdiff.mpr ⟨huR, hnuA⟩)
        have : e ∈ H.edgesIn R ∩ H.edgesCut A :=
          mem_inter.mpr ⟨by simp [edgesIn, huR, hvR], by simp [edgesCut, huA, hvA]⟩
        rw [hempty] at this; exact notMem_empty e this
      exact Or.inl ⟨huP, (hRP _).mp hvR⟩
  have hdisjAB : Disjoint (H.edgesCut A) (H.edgesCut B) := by
    rw [Finset.disjoint_left]
    intro e heA heB
    have heP : e ∈ H.edgesCut P := hA_sub_cutP heA
    simp only [edgesCut, mem_filter, mem_univ, true_and] at heA heB heP
    rcases heP with ⟨huP, hvP⟩ | ⟨huP, hvP⟩
    · have huR : H.u e ∉ R := fun h => ((hRP _).mp h) huP
      have huA : H.u e ∉ A := fun h => huR (hAsub h)
      have huB : H.u e ∉ B := fun h => huR (mem_sdiff.mp h).1
      have hvA : H.v e ∈ A := heA.resolve_left (fun h => huA h.1) |>.2
      have hvB : H.v e ∈ B := heB.resolve_left (fun h => huB h.1) |>.2
      exact (mem_sdiff.mp hvB).2 hvA
    · have hvR : H.v e ∉ R := fun h => ((hRP _).mp h) hvP
      have hvA : H.v e ∉ A := fun h => hvR (hAsub h)
      have hvB : H.v e ∉ B := fun h => hvR (mem_sdiff.mp h).1
      have huA : H.u e ∈ A := heA.resolve_right (fun h => hvA h.2) |>.1
      have huB : H.u e ∈ B := heB.resolve_right (fun h => hvB h.2) |>.1
      exact (mem_sdiff.mp huB).2 huA
  have hcutP_ge8 : 8 ≤ (H.edgesCut P).card := by
    calc 8 ≤ (H.edgesCut A).card + (H.edgesCut B).card := by omega
      _ = (H.edgesCut A ∪ H.edgesCut B).card := (Finset.card_union_of_disjoint hdisjAB).symm
      _ ≤ (H.edgesCut P).card := Finset.card_le_card (Finset.union_subset hA_sub_cutP hB_sub_cutP)
  have hhand := H.handshake_univ P
  have hsumP : ∑ v ∈ P, H.deg Finset.univ v = 8 := by
    rw [Finset.sum_pair (H.loopless e₀), hH.reg4, hH.reg4]
  have he0in : e₀ ∈ H.edgesIn P := by simp [edgesIn, P]
  have hinP : 1 ≤ (H.edgesIn P).card := Finset.card_pos.mpr ⟨e₀, he0in⟩
  omega

/-- Direct application of `edge_deletion_cPlus_bound` with `a = b = 3` to any quartic atom. -/
lemma IsQuarticAtom.edge_deletion_step {H : Multigraph V E} (hH : H.IsQuarticAtom) (e₀ : E) :
    (H.coset ∅).card = 2 * ((H.deleteEdge e₀).coset ∅).card ∧
    0 < ((H.deleteEdge e₀).coset ∅).card ∧
    16 * (∑ A ∈ H.coset ∅, H.cPlus A) ≤
      32 * (∑ Z ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus Z) +
        ((H.deleteEdge e₀).coset ∅).card := by
  have hnopar : ∀ e : E, ((H.u e = H.u e₀ ∧ H.v e = H.v e₀) ∨
      (H.u e = H.v e₀ ∧ H.v e = H.u e₀)) → e = e₀ := fun e h => hH.simple e e₀ h
  obtain ⟨hcard, hpos, hineq⟩ :=
    H.edge_deletion_cPlus_bound (a := 3) (b := 3) e₀ (by omega) (by omega) hnopar
      (hH.deletePair_connected e₀) (hH.reg4 (H.u e₀)) (hH.reg4 (H.v e₀))
  have hcard_del := H.card_deleteEdge_coset_eq_cosetIn e₀ ∅
  have hsum_del : (∑ Z ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus Z) =
      ∑ Z ∈ H.cosetIn (Finset.univ.erase e₀) ∅, H.cPlus Z := by
    calc ∑ Z ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus Z
        = ∑ Z ∈ (H.deleteEdge e₀).coset ∅, H.cPlus (embDeleteEdge e₀ Z) :=
          Finset.sum_congr rfl fun Z _ => H.cPlus_deleteEdge e₀ Z
      _ = ∑ Z ∈ H.cosetIn (Finset.univ.erase e₀) ∅, H.cPlus Z :=
          H.sum_deleteEdge_coset_eq_cosetIn e₀ ∅ H.cPlus
  rw [hcard_del, hsum_del]
  refine ⟨hcard, hpos, ?_⟩
  simpa using hineq

/-- Adjacency predicate in the full multigraph `H`. -/
def Adj (G : Multigraph V E) (x y : V) : Prop :=
  (G.toSimpleGraph Finset.univ).Adj x y

/-- Neighbor set of vertex `v` in `G`. -/
noncomputable def neighbors (G : Multigraph V E) (v : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj v w

/-- Closed neighborhood `N[v] = {v} ∪ neighbors v`. -/
noncomputable def closedNeighbors (G : Multigraph V E) (v : V) : Finset V :=
  insert v (G.neighbors v)

/-- Incident edges at `v`. -/
def starAt (G : Multigraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e => G.u e = v ∨ G.v e = v

lemma card_starAt (G : Multigraph V E) (v : V) : (G.starAt v).card = G.deg Finset.univ v := rfl

lemma card_neighbors_of_simple (G : Multigraph V E) (hsimp : G.IsSimple) (v : V) :
    (G.neighbors v).card = G.deg Finset.univ v := by
  unfold neighbors deg
  symm
  apply Finset.card_bij (fun e _ => G.otherEnd v e)
  · intro e he
    rw [mem_filter] at he
    exact mem_filter.mpr ⟨mem_univ _, G.adj_otherEnd he.1 he.2⟩
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_filter] at he₁ he₂
    exact G.otherEnd_inj_of_simple hsimp he₁.2 he₂.2 heq
  · intro w hw
    rw [mem_filter] at hw
    obtain ⟨e, _, huv⟩ := hw.2
    refine ⟨e, mem_filter.mpr ⟨mem_univ e, ?_⟩, ?_⟩
    · rcases huv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
    · unfold otherEnd
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · have hne : G.u e ≠ v := fun hu => G.loopless e (hu.trans h2.symm)
        rw [if_neg hne, h1]

lemma not_mem_neighbors (G : Multigraph V E) (v : V) : v ∉ G.neighbors v := by
  intro hv
  exact SimpleGraph.irrefl _ (mem_filter.mp hv).2

lemma mem_neighbors_comm (G : Multigraph V E) (x y : V) :
    y ∈ G.neighbors x ↔ x ∈ G.neighbors y := by
  unfold neighbors Adj
  simp only [mem_filter, mem_univ, true_and]
  exact (G.toSimpleGraph Finset.univ).adj_comm x y

/-- A quartic atom of order at least 6 contains no `K_4`. -/
lemma IsQuarticAtom.no_K4 {H : Multigraph V E} (hH : H.IsQuarticAtom)
    (h6 : 6 ≤ Fintype.card V) (S : Finset V) (hS : S.card = 4) :
    ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) := by
  intro hclique
  have hC : 2 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS]; omega
  have hcut6 := hH.proper_cut_ge_six S (by omega) hC
  -- Every vertex in `S` has 3 neighbors in `S`, so at least 3 edges inside `S` per vertex:
  -- `2 * |edgesIn S| ≥ 3 * 4 = 12`, forcing `|edgesCut S| ≤ 4`, contradiction.
  have hdegIn : ∀ x ∈ S, 3 ≤ H.deg (H.edgesIn S) x := by
    intro x hx
    have hsub : S.erase x ⊆ (H.edgesIn S |>.filter fun e => H.u e = x ∨ H.v e = x).image (H.otherEnd x) := by
      intro y hy
      rw [mem_erase] at hy
      obtain ⟨e, _, huv⟩ := hclique x hx y hy.2 hy.1.symm
      rw [mem_image]
      refine ⟨e, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · simp only [edgesIn, mem_filter, mem_univ, true_and]
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hx, h2 ▸ hy.2⟩
        · exact ⟨h1 ▸ hy.2, h2 ▸ hx⟩
      · rcases huv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
      · unfold otherEnd
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · have hne : H.u e ≠ x := fun hu => H.loopless e (hu.trans h2.symm)
          rw [if_neg hne, h1]
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem hx, hS] at hle
    exact hle
  have hhand_in := H.handshake_subset (H.edgesIn S) S
  have hinter_in : H.edgesIn S ∩ H.edgesIn S = H.edgesIn S := Finset.inter_self _
  have hinter_cut : H.edgesIn S ∩ H.edgesCut S = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (H.disjoint_edgesIn_edgesCut S)
  rw [hinter_in, hinter_cut, card_empty, add_zero] at hhand_in
  have hsum_in : 12 ≤ ∑ x ∈ S, H.deg (H.edgesIn S) x := by
    calc 12 = ∑ _x ∈ S, 3 := by simp [hS]
      _ ≤ ∑ x ∈ S, H.deg (H.edgesIn S) x := Finset.sum_le_sum hdegIn
  have hhand := H.handshake_univ S
  have hsum_all : ∑ x ∈ S, H.deg Finset.univ x = 16 := by simp [hH.reg4, hS]
  omega

end QuarticAtomDefs

/-! ### Section 3: Base Case `n = 5` (`H - e ≅ K_5 - e`) -/

section BaseCaseFive

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- In a quartic atom of order 5, every pair of distinct vertices is adjacent. -/
lemma IsQuarticAtom.adj_of_card_five {H : Multigraph V E} (hH : H.IsQuarticAtom)
    (h5 : Fintype.card V = 5) {x y : V} (hxy : x ≠ y) : H.Adj x y := by
  have hsub : H.neighbors x ⊆ Finset.univ.erase x := by
    intro w hw
    exact mem_erase.mpr ⟨fun h => H.not_mem_neighbors x (h ▸ hw), mem_univ w⟩
  have hcard : (H.neighbors x).card = (Finset.univ.erase x).card := by
    rw [H.card_neighbors_of_simple hH.simple x, hH.reg4 x,
        Finset.card_erase_of_mem (mem_univ x), Finset.card_univ, h5]
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hy : y ∈ H.neighbors x := by rw [heq]; exact mem_erase.mpr ⟨hxy.symm, mem_univ y⟩
  exact (mem_filter.mp hy).2

/-- Base case `n = 5`: every quartic atom of order 5 minus an edge is isomorphic to
`K5_minus_edge`, so `32 * ∑ c_+ = 31 * |J_∅|`. -/
theorem quartic_atom_card_five_deleteEdge_cPlus {H : Multigraph V E} (hH : H.IsQuarticAtom)
    (h5 : Fintype.card V = 5) (e₀ : E) :
    ((H.deleteEdge e₀).coset ∅).card = 32 ∧
    (∑ A ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus A) = 31 ∧
    32 * (∑ A ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus A) =
      (2 * 5 + 21) * ((H.deleteEdge e₀).coset ∅).card := by
  -- Build a bijection `vEq : V ≃ Fin 5` mapping `H.u e₀ ↦ 3` and `H.v e₀ ↦ 4`.
  have hxy : H.u e₀ ≠ H.v e₀ := H.loopless e₀
  let rest : Finset V := (Finset.univ.erase (H.u e₀)).erase (H.v e₀)
  have hrest_card : rest.card = 3 := by
    rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_univ _⟩),
        Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, h5]
  obtain ⟨v0, v1, v2, h01, h02, h12, hrest_eq⟩ := Finset.card_eq_three.mp hrest_card
  have hv_mem : ∀ w ∈ ({v0, v1, v2} : Finset V), w ≠ H.u e₀ ∧ w ≠ H.v e₀ := by
    intro w hw
    rw [← hrest_eq] at hw
    simp only [rest, mem_erase] at hw
    exact ⟨hw.2.1, hw.1⟩
  have h0u := (hv_mem v0 (by simp)).1; have h0v := (hv_mem v0 (by simp)).2
  have h1u := (hv_mem v1 (by simp)).1; have h1v := (hv_mem v1 (by simp)).2
  have h2u := (hv_mem v2 (by simp)).1; have h2v := (hv_mem v2 (by simp)).2
  let f : Fin 5 → V := ![v0, v1, v2, H.u e₀, H.v e₀]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f, Matrix.cons_val] at hij ⊢
    all_goals first
      | rfl
      | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h0u | exact absurd hij h0v
      | exact absurd hij h01.symm | exact absurd hij h12 | exact absurd hij h1u | exact absurd hij h1v
      | exact absurd hij h02.symm | exact absurd hij h12.symm | exact absurd hij h2u | exact absurd hij h2v
      | exact absurd hij h0u.symm | exact absurd hij h1u.symm | exact absurd hij h2u.symm | exact absurd hij hxy
      | exact absurd hij h0v.symm | exact absurd hij h1v.symm | exact absurd hij h2v.symm | exact absurd hij hxy.symm
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, h5]⟩
  let vEq : V ≃ Fin 5 := (Equiv.ofBijective f hf_bij).symm
  have hvEq_symm : ∀ i : Fin 5, vEq.symm i = f i := fun _ => rfl
  have hvEq_u : vEq (H.u e₀) = 3 := vEq.apply_eq_iff_eq_symm_apply.mpr rfl
  have hvEq_v : vEq (H.v e₀) = 4 := vEq.apply_eq_iff_eq_symm_apply.mpr rfl
  -- For every edge `k : Fin 9` of `K5_minus_edge`, pick the unique edge of `H - e₀` with those endpoints.
  have hex_edge : ∀ k : Fin 9, ∃ e : {e : E // e ≠ e₀},
      (H.u e.1 = f (K5_minus_edge.u k) ∧ H.v e.1 = f (K5_minus_edge.v k)) ∨
      (H.u e.1 = f (K5_minus_edge.v k) ∧ H.v e.1 = f (K5_minus_edge.u k)) := by
    intro k
    have hne_fin : K5_minus_edge.u k ≠ K5_minus_edge.v k := K5_minus_edge.loopless k
    have hne_V : f (K5_minus_edge.u k) ≠ f (K5_minus_edge.v k) := fun h => hne_fin (hf_inj h)
    obtain ⟨e, _, huv⟩ := hH.adj_of_card_five h5 hne_V
    have he_ne : e ≠ e₀ := by
      intro heq; subst heq
      apply K5_minus_edge_no_34 k
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨hf_inj h1.symm, hf_inj h2.symm⟩
      · right; exact ⟨hf_inj h2.symm, hf_inj h1.symm⟩
    exact ⟨⟨e, he_ne⟩, huv⟩
  choose g hg using hex_edge
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ heq
    have h1 := hg k₁
    have h2 := hg k₂
    rw [heq] at h1
    apply K5_minus_edge_isSimple k₁ k₂
    rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact Or.inl ⟨hf_inj (a1.symm.trans a2), hf_inj (b1.symm.trans b2)⟩
    · exact Or.inr ⟨hf_inj (a1.symm.trans a2), hf_inj (b1.symm.trans b2)⟩
    · exact Or.inr ⟨hf_inj (b1.symm.trans b2), hf_inj (a1.symm.trans a2)⟩
    · exact Or.inl ⟨hf_inj (b1.symm.trans b2), hf_inj (a1.symm.trans a2)⟩
  have hcardE : Fintype.card {e : E // e ≠ e₀} = 9 := by
    have hE := hH.card_edges
    rw [h5] at hE
    rw [card_subtype_ne, hE]
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [Fintype.card_fin, hcardE]⟩
  let eEq : {e : E // e ≠ e₀} ≃ Fin 9 := (Equiv.ofBijective g hg_bij).symm
  let φ : Iso (H.deleteEdge e₀) K5_minus_edge :=
    { vEquiv := vEq
      eEquiv := eEq
      endpoints := fun e => by
        let k := eEq e
        have hgk : g k = e := Equiv.ofBijective_apply_symm_apply _ _ _
        have h := hg k
        rw [hgk] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          exact ⟨(vEq.apply_eq_iff_eq_symm_apply.mpr h1).symm,
                 (vEq.apply_eq_iff_eq_symm_apply.mpr h2).symm⟩
        · right
          exact ⟨(vEq.apply_eq_iff_eq_symm_apply.mpr h2).symm,
                 (vEq.apply_eq_iff_eq_symm_apply.mpr h1).symm⟩ }
  obtain ⟨hc, hs, _⟩ := K5_minus_edge_C
  have hc' : ((H.deleteEdge e₀).coset ∅).card = 32 := by
    rw [← φ.coset_empty_card_eq, hc]
  have hs' : ∑ A ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus A = 31 := by
    rw [← φ.sum_cPlus_eq, hs]
  exact ⟨hc', hs', by omega⟩

end BaseCaseFive

/-! ### Section 4: Vertex Smoothing & The Smoothing Lemma -/

section SmoothingLemma

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Smoothing a quartic atom `H` at vertex `v` by deleting `v` and adding two disjoint new
edges `(a, b)` and `(c, d)` among its four distinct neighbors. -/
def smoothVertex (H : Multigraph V E) (v a b c d : V)
    (ha : a ≠ v) (hb : b ≠ v) (hc : c ≠ v) (hd : d ≠ v)
    (hab : a ≠ b) (hcd : c ≠ d) :
    Multigraph {z : V // z ≠ v} ({e : E // H.u e ≠ v ∧ H.v e ≠ v} ⊕ Fin 2) where
  u e := match e with
    | Sum.inl e₀ => ⟨H.u e₀.1, e₀.2.1⟩
    | Sum.inr 0 => ⟨a, ha⟩
    | Sum.inr 1 => ⟨c, hc⟩
  v e := match e with
    | Sum.inl e₀ => ⟨H.v e₀.1, e₀.2.2⟩
    | Sum.inr 0 => ⟨b, hb⟩
    | Sum.inr 1 => ⟨d, hd⟩
  loopless e := by
    cases e with
    | inl e₀ => intro h; exact H.loopless e₀.1 (congrArg Subtype.val h)
    | inr i =>
      fin_cases i
      · intro h; exact hab (congrArg Subtype.val h)
      · intro h; exact hcd (congrArg Subtype.val h)

lemma smoothVertex_reg4 {H : Multigraph V E} (hH : H.IsQuarticAtom) (v : V)
    (a b c d : V) (ha : a ≠ v) (hb : b ≠ v) (hc : c ≠ v) (hd : d ≠ v)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hN : H.neighbors v = {a, b, c, d}) :
    ∀ z : {z : V // z ≠ v},
      (H.smoothVertex v a b c d ha hb hc hd hab hcd).deg Finset.univ z = 4 := by
  intro z
  let S := H.smoothVertex v a b c d ha hb hc hd hab hcd
  -- Count old edges incident to `z` + new edges incident to `z`.
  let oldE : Finset {e : E // H.u e ≠ v ∧ H.v e ≠ v} :=
    Finset.univ.filter fun e => H.u e.1 = z.1 ∨ H.v e.1 = z.1
  let newE : Finset (Fin 2) :=
    Finset.univ.filter fun i => S.u (Sum.inr i) = z ∨ S.v (Sum.inr i) = z
  have hsplit : S.deg Finset.univ z = oldE.card + newE.card := by
    unfold deg
    have hdisj : Disjoint (oldE.map ⟨Sum.inl, Sum.inl_injective⟩)
        (newE.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases mem_map.mp hx2 with ⟨_, _, h⟩
      simp at h
    have hunion : (Finset.univ.filter fun e => S.u e = z ∨ S.v e = z) =
        oldE.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ newE.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext e
      cases e with
      | inl e₀ =>
        simp [oldE, S, smoothVertex, Subtype.ext_iff]
      | inr i =>
        simp [newE]
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  -- Relate `oldE.card` to `H.deg Finset.univ z.1`: differs by 1 iff `z.1 ∈ H.neighbors v`.
  let incZ := H.starAt z.1
  let toV := incZ.filter fun e => H.u e = v ∨ H.v e = v
  let notToV := incZ.filter fun e => ¬ (H.u e = v ∨ H.v e = v)
  have hpart := Finset.card_filter_add_card_filter_not (s := incZ) (p := fun e => H.u e = v ∨ H.v e = v)
  have hold_eq : oldE.card = notToV.card := by
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he
      simp only [oldE, mem_filter, mem_univ, true_and] at he
      simp only [notToV, incZ, starAt, mem_filter, mem_univ, true_and, not_or]
      exact ⟨he, e.2.1, e.2.2⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      simp only [notToV, incZ, starAt, mem_filter, mem_univ, true_and, not_or] at he
      exact ⟨⟨e, he.2.1, he.2.2⟩, by simp [oldE, he.1], rfl⟩
  have hincZ_card : incZ.card = 4 := hH.reg4 z.1
  by_cases hzN : z.1 ∈ H.neighbors v
  · have hmem4 : z.1 = a ∨ z.1 = b ∨ z.1 = c ∨ z.1 = d := by
      rw [hN] at hzN; simpa [mem_insert, mem_singleton] using hzN
    have htoV1 : toV.card = 1 := by
      obtain ⟨e₀, _, huv⟩ := (mem_filter.mp hzN).2
      have htoV_eq : toV = {e₀} := by
        ext e
        simp only [toV, incZ, starAt, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨hz, hv⟩
          apply hH.simple e e₀
          have hne_zv : z.1 ≠ v := z.2
          rcases hz with huz | hvz <;> rcases hv with huv' | hvv' <;>
            rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (huz.symm.trans huv') hne_zv
          · exact absurd (huz.symm.trans huv') hne_zv
          · exact Or.inr ⟨huz.trans h2.symm, hvv'.trans h1.symm⟩
          · exact Or.inl ⟨huz.trans h1.symm, hvv'.trans h2.symm⟩
          · exact Or.inl ⟨huv'.trans h1.symm, hvz.trans h2.symm⟩
          · exact Or.inr ⟨huv'.trans h2.symm, hvz.trans h1.symm⟩
          · exact absurd (hvz.symm.trans hvv') hne_zv
          · exact absurd (hvz.symm.trans hvv') hne_zv
        · rintro rfl
          rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨Or.inr h2, Or.inl h1⟩
          · exact ⟨Or.inl h1, Or.inr h2⟩
      rw [htoV_eq, Finset.card_singleton]
    have hnew1 : newE.card = 1 := by
      rcases hmem4 with hza | hzb | hzc | hzd
      · have : newE = {0} := by
          ext i; fin_cases i <;> simp [newE, S, smoothVertex, Subtype.ext_iff, hza, hac.symm, had.symm]
        rw [this, Finset.card_singleton]
      · have : newE = {0} := by
          ext i; fin_cases i <;> simp [newE, S, smoothVertex, Subtype.ext_iff, hzb, hbc.symm, hbd.symm]
        rw [this, Finset.card_singleton]
      · have : newE = {1} := by
          ext i; fin_cases i <;> simp [newE, S, smoothVertex, Subtype.ext_iff, hzc, hac, hbc]
        rw [this, Finset.card_singleton]
      · have : newE = {1} := by
          ext i; fin_cases i <;> simp [newE, S, smoothVertex, Subtype.ext_iff, hzd, had, hbd]
        rw [this, Finset.card_singleton]
    rw [hsplit, hold_eq, hnew1]
    change toV.card + notToV.card = incZ.card at hpart
    omega
  · have hnot4 : z.1 ≠ a ∧ z.1 ≠ b ∧ z.1 ≠ c ∧ z.1 ≠ d := by
      rw [hN] at hzN; simpa [mem_insert, mem_singleton, not_or] using hzN
    have htoV0 : toV.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [toV, incZ, starAt, mem_filter, mem_univ, true_and] at he
      apply hzN
      rw [neighbors, mem_filter]
      refine ⟨mem_univ _, e, mem_univ e, ?_⟩
      rcases he.1 with huz | hvz <;> rcases he.2 with huv' | hvv'
      · exact absurd (huz.symm.trans huv') z.2
      · exact Or.inr ⟨huz, hvv'⟩
      · exact Or.inl ⟨huv', hvz⟩
      · exact absurd (hvz.symm.trans hvv') z.2
    have hnew0 : newE.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [newE, mem_filter, mem_univ, true_and, S, smoothVertex, Subtype.ext_iff] at hi
      fin_cases i
      · rcases hi with h | h <;> [exact hnot4.1 h.symm; exact hnot4.2.1 h.symm]
      · rcases hi with h | h <;> [exact hnot4.2.2.1 h.symm; exact hnot4.2.2.2 h.symm]
    rw [hsplit, hold_eq, hnew0]
    change toV.card + notToV.card = incZ.card at hpart
    omega

/-- Number of edges in `R = H - v` crossing `Y ⊆ V \ {v}`. -/
def edgesCutMinus (H : Multigraph V E) (v : V) (Y : Finset {z : V // z ≠ v}) :
    Finset {e : E // H.u e ≠ v ∧ H.v e ≠ v} :=
  Finset.univ.filter fun e =>
    (⟨H.u e.1, e.2.1⟩ ∈ Y ∧ ⟨H.v e.1, e.2.2⟩ ∉ Y) ∨
    (⟨H.u e.1, e.2.1⟩ ∉ Y ∧ ⟨H.v e.1, e.2.2⟩ ∈ Y)

/-- Lift a subset `Y ⊆ V \ {v}` to `Finset V`. -/
def liftVerts (v : V) (Y : Finset {z : V // z ≠ v}) : Finset V :=
  Y.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Relating `H.edgesCut (liftVerts v Y)` to `edgesCutMinus H v Y` plus terminals in `Y`. -/
lemma card_edgesCut_liftVerts {H : Multigraph V E} (hH : H.IsQuarticAtom) (v : V)
    (Y : Finset {z : V // z ≠ v}) :
    (H.edgesCut (liftVerts v Y)).card =
      (H.edgesCutMinus v Y).card + (H.neighbors v ∩ liftVerts v Y).card := by
  let L := liftVerts v Y
  have hvL : v ∉ L := by
    simp only [L, liftVerts, mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro z _ hz; exact z.2 hz
  -- Partition `H.edgesCut L` into edges not incident to `v` and edges incident to `v`.
  let C1 := (H.edgesCut L).filter fun e => H.u e ≠ v ∧ H.v e ≠ v
  let C2 := (H.edgesCut L).filter fun e => ¬ (H.u e ≠ v ∧ H.v e ≠ v)
  have hpart := Finset.card_filter_add_card_filter_not (s := H.edgesCut L)
    (p := fun e => H.u e ≠ v ∧ H.v e ≠ v)
  have hC1 : C1.card = (H.edgesCutMinus v Y).card := by
    symm
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he
      simp only [edgesCutMinus, mem_filter, mem_univ, true_and] at he
      simp only [C1, edgesCut, L, liftVerts, mem_filter, mem_univ, true_and, mem_map,
        Function.Embedding.coeFn_mk]
      refine ⟨?_, e.2.1, e.2.2⟩
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        refine ⟨⟨⟨H.u e.1, e.2.1⟩, h1, rfl⟩, ?_⟩
        rintro ⟨z, hz, hze⟩
        have hz' : z = ⟨H.v e.1, e.2.2⟩ := Subtype.ext hze
        exact h2 (hz' ▸ hz)
      · right
        refine ⟨?_, ⟨⟨H.v e.1, e.2.2⟩, h2, rfl⟩⟩
        rintro ⟨z, hz, hze⟩
        have hz' : z = ⟨H.u e.1, e.2.1⟩ := Subtype.ext hze
        exact h1 (hz' ▸ hz)
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      simp only [C1, edgesCut, L, liftVerts, mem_filter, mem_univ, true_and, mem_map,
        Function.Embedding.coeFn_mk] at he
      refine ⟨⟨e, he.2.1, he.2.2⟩, ?_, rfl⟩
      simp only [edgesCutMinus, mem_filter, mem_univ, true_and]
      rcases he.1 with ⟨⟨z, hz, hze⟩, hnv⟩ | ⟨hnu, ⟨z, hz, hze⟩⟩
      · left
        have hz' : z = ⟨H.u e, he.2.1⟩ := Subtype.ext hze
        refine ⟨hz' ▸ hz, fun hvY => hnv ⟨⟨H.v e, he.2.2⟩, hvY, rfl⟩⟩
      · right
        have hz' : z = ⟨H.v e, he.2.2⟩ := Subtype.ext hze
        refine ⟨fun huY => hnu ⟨⟨H.u e, he.2.1⟩, huY, rfl⟩, hz' ▸ hz⟩
  have hC2 : C2.card = (H.neighbors v ∩ L).card := by
    apply Finset.card_bij (fun e _ => H.otherEnd v e)
    · intro e he
      simp only [C2, edgesCut, mem_filter, mem_univ, true_and, not_and_or, not_not] at he
      rw [mem_inter]
      refine ⟨mem_filter.mpr ⟨mem_univ _, H.adj_otherEnd (mem_univ e) he.2⟩, ?_⟩
      unfold otherEnd
      rcases he.1 with ⟨huL, hvL'⟩ | ⟨huL', hvL'⟩
      · rcases he.2 with huv | hvv
        · exact absurd (huv ▸ huL) hvL
        · have hne : H.u e ≠ v := fun h => H.loopless e (h.trans hvv.symm)
          rw [if_neg hne]; exact huL
      · rcases he.2 with huv | hvv
        · rw [if_pos huv]; exact hvL'
        · exact absurd (hvv ▸ hvL') hvL
    · intro e₁ he₁ e₂ he₂ heq
      simp only [C2, mem_filter, not_and_or, not_not] at he₁ he₂
      exact H.otherEnd_inj_of_simple hH.simple he₁.2 he₂.2 heq
    · intro w hw
      rw [mem_inter] at hw
      obtain ⟨e, _, huv⟩ := (mem_filter.mp hw.1).2
      have hne_wv : w ≠ v := fun h => hvL (h ▸ hw.2)
      refine ⟨e, ?_, ?_⟩
      · simp only [C2, edgesCut, mem_filter, mem_univ, true_and, not_and_or, not_not]
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inr ⟨h1 ▸ hvL, h2 ▸ hw.2⟩, Or.inl h1⟩
        · exact ⟨Or.inl ⟨h1 ▸ hw.2, h2 ▸ hvL⟩, Or.inr h2⟩
      · unfold otherEnd
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · have hne : H.u e ≠ v := fun h => H.loopless e (h.trans h2.symm)
          rw [if_neg hne, h1]
  have hpart' : C1.card + C2.card = (H.edgesCut L).card := hpart
  dsimp only [L] at hpart' hC2
  omega

/-- If a smoothing of a quartic atom `H` (order ≥ 6) at `v` pairing `(t₀, t₁)` and `(t₂, t₃)`
is NOT a quartic atom, there exists a subset `Y ⊆ V \ {v}` with `t₀ ∉ Y`, `t₁ ∉ Y`,
`t₂ ∈ Y`, `t₃ ∈ Y`, and `(H.edgesCutMinus v Y).card = 4`. -/
lemma bad_smoothing_cut {H : Multigraph V E} (hH : H.IsQuarticAtom)
    (h6 : 6 ≤ Fintype.card V) (v t₀ t₁ t₂ t₃ : V)
    (h0 : t₀ ≠ v) (h1 : t₁ ≠ v) (h2 : t₂ ≠ v) (h3 : t₃ ≠ v)
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h03 : t₀ ≠ t₃)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (hN : H.neighbors v = {t₀, t₁, t₂, t₃})
    (hbad : ¬ (H.smoothVertex v t₀ t₁ t₂ t₃ h0 h1 h2 h3 h01 h23).IsQuarticAtom) :
    ∃ Y : Finset {z : V // z ≠ v},
      ⟨t₀, h0⟩ ∉ Y ∧ ⟨t₁, h1⟩ ∉ Y ∧ ⟨t₂, h2⟩ ∈ Y ∧ ⟨t₃, h3⟩ ∈ Y ∧
      (H.edgesCutMinus v Y).card = 4 := by
  let S := H.smoothVertex v t₀ t₁ t₂ t₃ h0 h1 h2 h3 h01 h23
  have hS5 : 5 ≤ Fintype.card {z : V // z ≠ v} := by
    rw [card_subtype_ne]; omega
  have hSreg := smoothVertex_reg4 hH v t₀ t₁ t₂ t₃ h0 h1 h2 h3 h01 h02 h03 h12 h13 h23 hN
  have hnotprop : ¬ (∀ X : Finset {z : V // z ≠ v},
      2 ≤ X.card → 2 ≤ (Finset.univ \ X).card → 6 ≤ (S.edgesCut X).card) := by
    intro hprop
    exact hbad (IsQuarticAtom.mk_of_proper_cut hS5 hSreg hprop)
  push Not at hnotprop
  obtain ⟨Y₀, hY₀1, hY₀2, hY₀lt⟩ := hnotprop
  -- Pick the shore `Y` not containing `⟨t₀, h0⟩`.
  let Y : Finset {z : V // z ≠ v} := if ⟨t₀, h0⟩ ∈ Y₀ then Finset.univ \ Y₀ else Y₀
  have ht0Y : ⟨t₀, h0⟩ ∉ Y := by
    dsimp only [Y]; split_ifs with h <;> simp [h]
  have hY1 : 2 ≤ Y.card := by
    dsimp only [Y]; split_ifs; exact hY₀2; exact hY₀1
  have hY2 : 2 ≤ (Finset.univ \ Y).card := by
    dsimp only [Y]; split_ifs
    · have : Finset.univ \ (Finset.univ \ Y₀) = Y₀ := by ext x; simp
      rw [this]; exact hY₀1
    · exact hY₀2
  have hScut_le4 : (S.edgesCut Y).card ≤ 4 := by
    have hlt6 : (S.edgesCut Y).card < 6 := by
      dsimp only [Y]; split_ifs
      · rwa [S.edgesCut_sdiff_univ]
      · exact hY₀lt
    have hev : Even (S.edgesCut Y).card :=
      S.even_edgesCut_of_even_deg (fun z => by rw [hSreg z]; exact ⟨2, rfl⟩) Y
    rcases hev with ⟨k, hk⟩; omega
  -- Split `S.edgesCut Y` into `edgesCutMinus` and the 2 new edges.
  let newCross : Finset (Fin 2) := Finset.univ.filter fun i =>
    (S.u (Sum.inr i) ∈ Y ∧ S.v (Sum.inr i) ∉ Y) ∨ (S.u (Sum.inr i) ∉ Y ∧ S.v (Sum.inr i) ∈ Y)
  have hScut_split : (S.edgesCut Y).card = (H.edgesCutMinus v Y).card + newCross.card := by
    have hdisj : Disjoint ((H.edgesCutMinus v Y).map ⟨Sum.inl, Sum.inl_injective⟩)
        (newCross.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases mem_map.mp hx2 with ⟨_, _, h⟩
      simp at h
    have hun : S.edgesCut Y = (H.edgesCutMinus v Y).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        newCross.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext e
      cases e with
      | inl e₀ =>
        simp only [edgesCut, edgesCutMinus, mem_filter, mem_univ, true_and, mem_union, mem_map,
          Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
          and_false, exists_false, or_false, S, smoothVertex]
      | inr i =>
        simp only [edgesCut, newCross, mem_filter, mem_univ, true_and, mem_union, mem_map,
          Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, Sum.inr.injEq,
          exists_eq_right, false_or]
    rw [hun, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  -- Apply `proper_cut_ge_six` in `H` to `liftVerts v Y` and `liftVerts v (univ \ Y)`.
  have hL1_card : (liftVerts v Y).card = Y.card := Finset.card_map _
  have hL1_compl : (Finset.univ \ liftVerts v Y).card = (Finset.univ \ Y).card + 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hL1_card,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_subtype_ne]
    have hYle : Y.card ≤ Fintype.card V - 1 := by
      have := Finset.card_le_univ Y
      rwa [card_subtype_ne] at this
    omega
  have hHcut1 := hH.proper_cut_ge_six (liftVerts v Y) (by omega) (by omega)
  rw [card_edgesCut_liftVerts hH v Y] at hHcut1
  let Y' := Finset.univ \ Y
  have hL2_card : (liftVerts v Y').card = Y'.card := Finset.card_map _
  have hL2_compl : (Finset.univ \ liftVerts v Y').card = Y.card + 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hL2_card]
    have hY'card : Y'.card = Fintype.card V - 1 - Y.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_subtype_ne]
    have hYle : Y.card ≤ Fintype.card V - 1 := by
      have := Finset.card_le_univ Y
      rwa [card_subtype_ne] at this
    omega
  have hY'2 : 2 ≤ Y'.card := hY2
  have hHcut2 := hH.proper_cut_ge_six (liftVerts v Y') (by omega) (by omega)
  rw [card_edgesCut_liftVerts hH v Y'] at hHcut2
  have hcutMinus_symm : H.edgesCutMinus v Y' = H.edgesCutMinus v Y := by
    ext e; simp only [edgesCutMinus, Y', mem_filter, mem_univ, true_and, mem_sdiff]; tauto
  rw [hcutMinus_symm] at hHcut2
  have htau_sum : (H.neighbors v ∩ liftVerts v Y).card + (H.neighbors v ∩ liftVerts v Y').card = 4 := by
    have hdisj : Disjoint (H.neighbors v ∩ liftVerts v Y) (H.neighbors v ∩ liftVerts v Y') := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases mem_map.mp (mem_inter.mp hw1).2 with ⟨z1, hz1, rfl⟩
      rcases mem_map.mp (mem_inter.mp hw2).2 with ⟨z2, hz2, hze⟩
      have : z2 = z1 := Subtype.ext hze
      subst this
      exact (mem_sdiff.mp hz2).2 hz1
    have hun : (H.neighbors v ∩ liftVerts v Y) ∪ (H.neighbors v ∩ liftVerts v Y') = H.neighbors v := by
      ext w
      simp only [mem_union, mem_inter, liftVerts, Y', mem_map, Function.Embedding.coeFn_mk,
        mem_sdiff, mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hw
        have hne : w ≠ v := fun h => H.not_mem_neighbors v (h ▸ hw)
        by_cases hmem : (⟨w, hne⟩ : {z : V // z ≠ v}) ∈ Y
        · left; exact ⟨hw, ⟨w, hne⟩, hmem, rfl⟩
        · right; exact ⟨hw, ⟨w, hne⟩, hmem, rfl⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun, H.card_neighbors_of_simple hH.simple v, hH.reg4 v]
  have heR4 : (H.edgesCutMinus v Y).card = 4 := by omega
  have hnew0 : newCross.card = 0 := by omega
  have htau2 : (H.neighbors v ∩ liftVerts v Y).card = 2 := by omega
  -- `0 ∉ newCross` forces `⟨t₁, h1⟩ ∉ Y` (since `⟨t₀, h0⟩ ∉ Y`).
  have ht1Y : ⟨t₁, h1⟩ ∉ Y := by
    intro ht1
    have h0in : (0 : Fin 2) ∈ newCross := by
      simp [newCross, S, smoothVertex, ht0Y, ht1]
    have := Finset.card_pos.mpr ⟨0, h0in⟩
    omega
  -- Since `htau2 = 2` and `t₀, t₁ ∉ liftVerts v Y`, both `t₂, t₃` must be in `Y`!
  have hsub23 : H.neighbors v ∩ liftVerts v Y ⊆ {t₂, t₃} := by
    intro w hw
    rw [mem_inter, hN] at hw
    simp only [mem_insert, mem_singleton] at hw ⊢
    rcases hw.1 with hw0 | hw1 | hw2 | hw3
    · exfalso; rcases mem_map.mp hw.2 with ⟨z, hz, hze⟩
      have hz' : z = ⟨t₀, h0⟩ := Subtype.ext (hze.trans hw0)
      exact ht0Y (hz' ▸ hz)
    · exfalso; rcases mem_map.mp hw.2 with ⟨z, hz, hze⟩
      have hz' : z = ⟨t₁, h1⟩ := Subtype.ext (hze.trans hw1)
      exact ht1Y (hz' ▸ hz)
    · exact Or.inl hw2
    · exact Or.inr hw3
  have heq23 : H.neighbors v ∩ liftVerts v Y = {t₂, t₃} :=
    Finset.eq_of_subset_of_card_le hsub23 (by rw [Finset.card_pair h23, htau2])
  have ht2Y : ⟨t₂, h2⟩ ∈ Y := by
    have : t₂ ∈ liftVerts v Y := (mem_inter.mp (heq23 ▸ (by simp : t₂ ∈ ({t₂, t₃} : Finset V)))).2
    rcases mem_map.mp this with ⟨z, hz, hze⟩
    have hz' : z = ⟨t₂, h2⟩ := Subtype.ext hze
    exact hz' ▸ hz
  have ht3Y : ⟨t₃, h3⟩ ∈ Y := by
    have : t₃ ∈ liftVerts v Y := (mem_inter.mp (heq23 ▸ (by simp : t₃ ∈ ({t₂, t₃} : Finset V)))).2
    rcases mem_map.mp this with ⟨z, hz, hze⟩
    have hz' : z = ⟨t₃, h3⟩ := Subtype.ext hze
    exact hz' ▸ hz
  exact ⟨Y, ht0Y, ht1Y, ht2Y, ht3Y, heR4⟩

set_option maxHeartbeats 800000 in
/-- **The Smoothing Lemma:**
In a quartic atom `H` of order `n ≥ 6`, let `v` have four distinct neighbors `t₀, t₁, t₂, t₃`.
If none of the three smoothings at `v` yields a quartic atom, then one of the four neighbors
of `v` is adjacent to all three other neighbors of `v` (i.e. has the same closed neighborhood as `v`). -/
theorem smoothing_lemma {H : Multigraph V E} (hH : H.IsQuarticAtom)
    (h6 : 6 ≤ Fintype.card V) (v t₀ t₁ t₂ t₃ : V)
    (h0 : t₀ ≠ v) (h1 : t₁ ≠ v) (h2 : t₂ ≠ v) (h3 : t₃ ≠ v)
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h03 : t₀ ≠ t₃)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (hN : H.neighbors v = {t₀, t₁, t₂, t₃})
    (hbad1 : ¬ (H.smoothVertex v t₀ t₁ t₂ t₃ h0 h1 h2 h3 h01 h23).IsQuarticAtom)
    (hbad2 : ¬ (H.smoothVertex v t₀ t₂ t₁ t₃ h0 h2 h1 h3 h02 h13).IsQuarticAtom)
    (hbad3 : ¬ (H.smoothVertex v t₀ t₃ t₁ t₂ h0 h3 h1 h2 h03 h12).IsQuarticAtom) :
    ∃ t ∈ H.neighbors v, H.closedNeighbors t = H.closedNeighbors v := by
  have hN1 : H.neighbors v = {t₀, t₁, t₂, t₃} := hN
  have hN2 : H.neighbors v = {t₀, t₂, t₁, t₃} := by rw [hN]; ext x; simp; tauto
  have hN3 : H.neighbors v = {t₀, t₃, t₁, t₂} := by rw [hN]; ext x; simp; tauto
  obtain ⟨Y₁, h1_0, h1_1, h1_2, h1_3, hc1⟩ :=
    bad_smoothing_cut hH h6 v t₀ t₁ t₂ t₃ h0 h1 h2 h3 h01 h02 h03 h12 h13 h23 hN1 hbad1
  obtain ⟨Y₂, h2_0, h2_2, h2_1, h2_3, hc2⟩ :=
    bad_smoothing_cut hH h6 v t₀ t₂ t₁ t₃ h0 h2 h1 h3 h02 h01 h03 h12.symm h23 h13 hN2 hbad2
  obtain ⟨Y₃, h3_0, h3_3, h3_1, h3_2, hc3⟩ :=
    bad_smoothing_cut hH h6 v t₀ t₃ t₁ t₂ h0 h3 h1 h2 h03 h01 h02 h13.symm h23.symm h12 hN3 hbad3
  -- Label every vertex `z ∈ V \ {v}` by its membership triple in `(Y₁, Y₂, Y₃)`.
  let V' := {z : V // z ≠ v}
  let E' := {e : E // H.u e ≠ v ∧ H.v e ≠ v}
  let lab : V' → Bool × Bool × Bool := fun z => (decide (z ∈ Y₁), decide (z ∈ Y₂), decide (z ∈ Y₃))
  let t0' : V' := ⟨t₀, h0⟩
  let t1' : V' := ⟨t₁, h1⟩
  let t2' : V' := ⟨t₂, h2⟩
  let t3' : V' := ⟨t₃, h3⟩
  have hlab0 : lab t0' = (false, false, false) := by simp [lab, t0', h1_0, h2_0, h3_0]
  have hlab1 : lab t1' = (false, true, true) := by simp [lab, t1', h1_1, h2_1, h3_1]
  have hlab2 : lab t2' = (true, false, true) := by simp [lab, t2', h1_2, h2_2, h3_2]
  have hlab3 : lab t3' = (true, true, false) := by simp [lab, t3', h1_3, h2_3, h3_3]
  -- Total Hamming weight over all edges of `R = H - v` is `4 + 4 + 4 = 12`.
  let eu : E' → V' := fun e => ⟨H.u e.1, e.2.1⟩
  let ev : E' → V' := fun e => ⟨H.v e.1, e.2.2⟩
  have hHam_total : ∑ e : E', hamming3 (lab (eu e)) (lab (ev e)) = 12 := by
    have hbit : ∀ (Y : Finset V'),
        (∑ e : E', if decide (eu e ∈ Y) ≠ decide (ev e ∈ Y) then 1 else 0) =
          (H.edgesCutMinus v Y).card := by
      intro Y
      rw [← Finset.card_filter]
      congr 1; ext e
      simp only [edgesCutMinus, eu, ev, mem_filter, mem_univ, true_and]
      by_cases hu : (⟨H.u e.1, e.2.1⟩ : V') ∈ Y <;> by_cases hv : (⟨H.v e.1, e.2.2⟩ : V') ∈ Y <;>
        simp [hu, hv]
    simp only [hamming3, lab, Finset.sum_add_distrib]
    rw [hbit Y₁, hbit Y₂, hbit Y₃, hc1, hc2, hc3]
  -- Partition `V'` by label `σ`.
  let X : (Bool × Bool × Bool) → Finset V' := fun σ => Finset.univ.filter fun z => lab z = σ
  let evenLabs : Finset (Bool × Bool × Bool) := Finset.univ.filter fun σ => isEvenLabel σ = true
  let oddLabs : Finset (Bool × Bool × Bool) := Finset.univ.filter fun σ => isEvenLabel σ = false
  -- Map each even label to its unique terminal.
  let termOf : (Bool × Bool × Bool) → V' := fun σ =>
    if σ = (false, false, false) then t0'
    else if σ = (false, true, true) then t1'
    else if σ = (true, false, true) then t2'
    else t3'
  have hterm_lab : ∀ σ ∈ evenLabs, lab (termOf σ) = σ := by
    intro σ hσ
    rcases σ with ⟨b1, b2, b3⟩
    simp only [evenLabs, mem_filter, mem_univ, true_and] at hσ
    cases b1 <;> cases b2 <;> cases b3 <;> simp [isEvenLabel] at hσ
    · simp [termOf, hlab0]
    · simp [termOf, hlab1]
    · simp [termOf, hlab2]
    · simp [termOf, hlab3]
  have hterm_in_X : ∀ σ ∈ evenLabs, termOf σ ∈ X σ := fun σ hσ =>
    mem_filter.mpr ⟨mem_univ _, hterm_lab σ hσ⟩
  have hterm_unique : ∀ σ ∈ evenLabs, ∀ w ∈ H.neighbors v,
      w ∈ liftVerts v (X σ) ↔ w = (termOf σ).1 := by
    intro σ hσ w hw
    have hwv : w ≠ v := fun h => H.not_mem_neighbors v (h ▸ hw)
    have hw_mem_iff : w ∈ liftVerts v (X σ) ↔ lab ⟨w, hwv⟩ = σ := by
      simp only [liftVerts, X, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨z, hz, hze⟩
        have hz' : z = ⟨w, hwv⟩ := Subtype.ext hze
        exact hz' ▸ hz
      · intro hlab; exact ⟨⟨w, hwv⟩, hlab, rfl⟩
    rw [hw_mem_iff]
    rw [hN] at hw
    simp only [mem_insert, mem_singleton] at hw
    -- Show `lab` is injective on `{t0', t1', t2', t3'}` and maps them to the 4 even labels.
    have hcases : (⟨w, hwv⟩ : V') = t0' ∨ (⟨w, hwv⟩ : V') = t1' ∨
        (⟨w, hwv⟩ : V') = t2' ∨ (⟨w, hwv⟩ : V') = t3' := by
      rcases hw with h | h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
    constructor
    · intro hlw
      have hterm_eq : ∀ z : V', (z = t0' ∨ z = t1' ∨ z = t2' ∨ z = t3') → lab z = σ → z = termOf σ := by
        intro z hz hlz
        rcases hz with rfl | rfl | rfl | rfl <;> rw [← hlz] <;>
          simp [termOf, hlab0, hlab1, hlab2, hlab3]
      exact congrArg Subtype.val (hterm_eq ⟨w, hwv⟩ hcases hlw)
    · intro hweq
      have hzeq : (⟨w, hwv⟩ : V') = termOf σ := Subtype.ext hweq
      rw [hzeq]
      exact hterm_lab σ hσ
  -- For each even `σ`, `|H.neighbors v ∩ liftVerts v (X σ)| = 1`.
  have hterm_count_even : ∀ σ ∈ evenLabs, (H.neighbors v ∩ liftVerts v (X σ)).card = 1 := by
    intro σ hσ
    have heq : H.neighbors v ∩ liftVerts v (X σ) = {(termOf σ).1} := by
      ext w
      simp only [mem_inter, mem_singleton]
      constructor
      · exact fun ⟨hw1, hw2⟩ => (hterm_unique σ hσ w hw1).mp hw2
      · rintro rfl
        have hmemN : (termOf σ).1 ∈ H.neighbors v := by
          rw [hN]; dsimp only [termOf, t0', t1', t2', t3']
          split_ifs <;> simp
        exact ⟨hmemN, (hterm_unique σ hσ _ hmemN).mpr rfl⟩
    rw [heq, Finset.card_singleton]
  -- For each even `σ`, `e_R(X σ) ≥ 3`, and `e_R(X σ) ≥ 5` if `|X σ| ≥ 2`.
  have heven_cut_ge : ∀ σ ∈ evenLabs,
      3 ≤ (H.edgesCutMinus v (X σ)).card ∧
      (2 ≤ (X σ).card → 5 ≤ (H.edgesCutMinus v (X σ)).card) := by
    intro σ hσ
    have hcard_cut := card_edgesCut_liftVerts hH v (X σ)
    rw [hterm_count_even σ hσ] at hcard_cut
    have hne : (X σ).Nonempty := ⟨termOf σ, hterm_in_X σ hσ⟩
    have hLcard : (liftVerts v (X σ)).card = (X σ).card := Finset.card_map _
    -- `V \ liftVerts v (X σ)` contains at least `v` and the other 3 terminals, so size ≥ 4 ≥ 2!
    have hcompl_ge2 : 2 ≤ (Finset.univ \ liftVerts v (X σ)).card := by
      have hv_not : v ∉ liftVerts v (X σ) := by
        simp only [liftVerts, mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro z _ hz; exact z.2 hz
      -- Find another even label `σ' ≠ σ` so `termOf σ' ∉ liftVerts v (X σ)`.
      have hother : ∃ w ∈ H.neighbors v, w ∉ liftVerts v (X σ) := by
        by_cases h : t₀ = (termOf σ).1
        · refine ⟨t₁, by rw [hN]; simp, fun hm => h01 (h.trans ((hterm_unique σ hσ t₁ (by rw [hN]; simp)).mp hm).symm)⟩
        · refine ⟨t₀, by rw [hN]; simp, fun hm => h ((hterm_unique σ hσ t₀ (by rw [hN]; simp)).mp hm)⟩
      obtain ⟨w, hwN, hwNot⟩ := hother
      have hwv : w ≠ v := fun h => H.not_mem_neighbors v (h ▸ hwN)
      have hpair : ({v, w} : Finset V) ⊆ Finset.univ \ liftVerts v (X σ) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rw [mem_sdiff]; rcases hx with rfl | rfl
        · exact ⟨mem_univ _, hv_not⟩
        · exact ⟨mem_univ _, hwNot⟩
      have := Finset.card_le_card hpair
      rwa [Finset.card_pair hwv.symm] at this
    have hLne : (liftVerts v (X σ)).Nonempty := by
      obtain ⟨z, hz⟩ := hne; exact ⟨z.1, mem_map.mpr ⟨z, hz, rfl⟩⟩
    have hLuniv : liftVerts v (X σ) ≠ Finset.univ := by
      intro h; rw [h, Finset.sdiff_self] at hcompl_ge2; simp at hcompl_ge2
    have hge4 := hH.four_ec (liftVerts v (X σ)) hLne hLuniv
    refine ⟨by omega, fun h2 => ?_⟩
    have hge6 := hH.proper_cut_ge_six (liftVerts v (X σ)) (by omega) hcompl_ge2
    omega
  -- Compare `∑ σ ∈ evenLabs, e_R(X σ)` with `∑ e : E', hamming3 (lab (eu e)) (lab (ev e)) = 12`.
  have hsum_even_eq :
      ∑ σ ∈ evenLabs, (H.edgesCutMinus v (X σ)).card =
      ∑ e : E', ((if isEvenLabel (lab (eu e)) = true ∧ lab (eu e) ≠ lab (ev e) then 1 else 0) +
                 (if isEvenLabel (lab (ev e)) = true ∧ lab (ev e) ≠ lab (eu e) then 1 else 0)) := by
    have h1 : ∀ σ ∈ evenLabs, (H.edgesCutMinus v (X σ)).card =
        ∑ e : E', ((if lab (eu e) = σ ∧ lab (ev e) ≠ σ then 1 else 0) +
                   (if lab (ev e) = σ ∧ lab (eu e) ≠ σ then 1 else 0)) := by
      intro σ _
      have hcard_eq : (H.edgesCutMinus v (X σ)).card =
          ∑ e : E', if (lab (eu e) = σ ∧ lab (ev e) ≠ σ) ∨ (lab (eu e) ≠ σ ∧ lab (ev e) = σ) then 1 else 0 := by
        rw [← Finset.card_filter]
        congr 1; ext e
        simp [edgesCutMinus, X, eu, ev]
      rw [hcard_eq]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hu : lab (eu e) = σ <;> by_cases hv : lab (ev e) = σ <;> simp [hu, hv]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_add_distrib]
    congr 1
    · by_cases h : isEvenLabel (lab (eu e)) = true ∧ lab (eu e) ≠ lab (ev e)
      · rw [if_pos h, Finset.sum_eq_single (lab (eu e))]
        · simp [h.2.symm]
        · intro σ _ hne; simp [hne.symm]
        · intro hmem; exfalso; exact hmem (mem_filter.mpr ⟨mem_univ _, h.1⟩)
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro σ hσ
        simp only [evenLabs, mem_filter, mem_univ, true_and] at hσ
        by_cases h1 : lab (eu e) = σ ∧ lab (ev e) ≠ σ
        · exfalso; exact h ⟨h1.1.symm ▸ hσ, fun heq => h1.2 (heq ▸ h1.1)⟩
        · simp [h1]
    · by_cases h : isEvenLabel (lab (ev e)) = true ∧ lab (ev e) ≠ lab (eu e)
      · rw [if_pos h, Finset.sum_eq_single (lab (ev e))]
        · simp [h.2.symm]
        · intro σ _ hne; simp [hne.symm]
        · intro hmem; exfalso; exact hmem (mem_filter.mpr ⟨mem_univ _, h.1⟩)
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro σ hσ
        simp only [evenLabs, mem_filter, mem_univ, true_and] at hσ
        by_cases h1 : lab (ev e) = σ ∧ lab (eu e) ≠ σ
        · exfalso; exact h ⟨h1.1.symm ▸ hσ, fun heq => h1.2 (heq ▸ h1.1)⟩
        · simp [h1]
  have hedge_le : ∀ e : E',
      ((if isEvenLabel (lab (eu e)) = true ∧ lab (eu e) ≠ lab (ev e) then 1 else 0) +
       (if isEvenLabel (lab (ev e)) = true ∧ lab (ev e) ≠ lab (eu e) then 1 else 0)) ≤
      hamming3 (lab (eu e)) (lab (ev e)) := by
    intro e
    have hb := hamming3_case_bounds (lab (eu e)) (lab (ev e))
    have hb' := hamming3_case_bounds (lab (ev e)) (lab (eu e))
    have hsymm : hamming3 (lab (eu e)) (lab (ev e)) = hamming3 (lab (ev e)) (lab (eu e)) :=
      hamming3_comm _ _
    cases hu : isEvenLabel (lab (eu e)) <;> cases hv : isEvenLabel (lab (ev e))
    · simp
    · by_cases heq : lab (ev e) = lab (eu e)
      · simp [heq]
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte, zero_add, true_and, ne_eq, heq,
          not_false_eq_true]
        rw [hsymm]; exact hb'.2.1 hv hu
    · by_cases heq : lab (eu e) = lab (ev e)
      · simp [heq]
      · simp only [true_and, ne_eq, heq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true,
          false_and, add_zero]
        exact hb.2.1 hu hv
    · by_cases heq : lab (eu e) = lab (ev e)
      · simp [heq]
      · have hne' : lab (ev e) ≠ lab (eu e) := Ne.symm heq
        simp only [true_and, ne_eq, heq, hne', not_false_eq_true, ↓reduceIte]
        have := hb.1 hu hv heq; omega
  have hevenLabs_card : evenLabs.card = 4 := card_evenLabs_eq_four
  have hsum_lo : 12 ≤ ∑ σ ∈ evenLabs, (H.edgesCutMinus v (X σ)).card := by
    calc 12 = ∑ _σ ∈ evenLabs, 3 := by simp [hevenLabs_card]
      _ ≤ ∑ σ ∈ evenLabs, (H.edgesCutMinus v (X σ)).card :=
        Finset.sum_le_sum fun σ hσ => (heven_cut_ge σ hσ).1
  have hsum_hi : ∑ σ ∈ evenLabs, (H.edgesCutMinus v (X σ)).card ≤ 12 := by
    rw [hsum_even_eq, ← hHam_total]
    exact Finset.sum_le_sum fun e _ => hedge_le e
  -- Equality holds everywhere!
  -- (1) Every even `X σ` has `e_R(X σ) = 3`, hence `|X σ| = 1`, so `X σ = {termOf σ}`.
  have heven_eq_3 : ∀ σ ∈ evenLabs, (H.edgesCutMinus v (X σ)).card = 3 := by
    intro σ hσ
    by_contra hne
    have hgt : 4 ≤ (H.edgesCutMinus v (X σ)).card := by
      have := (heven_cut_ge σ hσ).1; omega
    have hsum_gt : 12 < ∑ τ ∈ evenLabs, (H.edgesCutMinus v (X τ)).card := by
      rw [← Finset.add_sum_erase _ _ hσ]
      have hrest : ∑ _τ ∈ evenLabs.erase σ, 3 ≤
          ∑ τ ∈ evenLabs.erase σ, (H.edgesCutMinus v (X τ)).card :=
        Finset.sum_le_sum fun τ hτ => (heven_cut_ge τ (mem_erase.mp hτ).2).1
      simp only [Finset.sum_const, Finset.card_erase_of_mem hσ, hevenLabs_card, smul_eq_mul] at hrest
      omega
    omega
  have heven_singleton : ∀ σ ∈ evenLabs, X σ = {termOf σ} := by
    intro σ hσ
    have hcard_lt2 : (X σ).card < 2 := by
      by_contra hge2; push Not at hge2
      have h5 := (heven_cut_ge σ hσ).2 hge2
      have h3 := heven_eq_3 σ hσ
      omega
    have hcard1 : (X σ).card = 1 := by
      have hpos := Finset.card_pos.mpr ⟨termOf σ, hterm_in_X σ hσ⟩
      omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
    have hmem := hterm_in_X σ hσ
    rw [hz, mem_singleton] at hmem
    rw [hz, hmem]
  -- (2) Every edge achieves equality in `hedge_le`!
  have hedge_eq : ∀ e : E',
      ((if isEvenLabel (lab (eu e)) = true ∧ lab (eu e) ≠ lab (ev e) then 1 else 0) +
       (if isEvenLabel (lab (ev e)) = true ∧ lab (ev e) ≠ lab (eu e) then 1 else 0)) =
      hamming3 (lab (eu e)) (lab (ev e)) := by
    intro e
    by_contra hne
    have hlt : ((if isEvenLabel (lab (eu e)) = true ∧ lab (eu e) ≠ lab (ev e) then 1 else 0) +
        (if isEvenLabel (lab (ev e)) = true ∧ lab (ev e) ≠ lab (eu e) then 1 else 0)) <
        hamming3 (lab (eu e)) (lab (ev e)) := lt_of_le_of_ne (hedge_le e) hne
    have hstrict := Finset.sum_lt_sum (fun e' _ => hedge_le e') ⟨e, mem_univ e, hlt⟩
    rw [← hsum_even_eq, hHam_total] at hstrict
    omega
  -- Consequence (2a): No edge joins two distinct odd labels.
  have hno_odd_odd : ∀ e : E', isEvenLabel (lab (eu e)) = false →
      isEvenLabel (lab (ev e)) = false → lab (eu e) = lab (ev e) := by
    intro e hu hv
    by_contra hne
    have heq := hedge_eq e
    simp only [hu, hv, Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at heq
    have hpos := (hamming3_case_bounds (lab (eu e)) (lab (ev e))).2.2.2 hu hv hne
    omega
  -- Consequence (2b): No edge joins an odd label `σ` to its complementary even label `compLabel σ`.
  have hno_comp : ∀ e : E', isEvenLabel (lab (eu e)) = true →
      isEvenLabel (lab (ev e)) = false → lab (eu e) ≠ compLabel (lab (ev e)) := by
    intro e hu hv
    have hne : lab (eu e) ≠ lab (ev e) := fun h => by rw [h, hv] at hu; exact Bool.noConfusion hu
    have heq := hedge_eq e
    simp only [hu, hv, true_and, Bool.false_eq_true, false_and, ne_eq, hne,
      not_false_eq_true, ↓reduceIte, add_zero] at heq
    exact (hamming3_case_bounds (lab (eu e)) (lab (ev e))).2.2.1 hu hv heq.symm
  have hno_comp' : ∀ e : E', isEvenLabel (lab (eu e)) = false →
      isEvenLabel (lab (ev e)) = true → lab (ev e) ≠ compLabel (lab (eu e)) := by
    intro e hu hv
    have hne : lab (ev e) ≠ lab (eu e) := fun h => by rw [h, hu] at hv; exact Bool.noConfusion hv
    have heq := hedge_eq e
    simp only [hu, hv, true_and, Bool.false_eq_true, false_and, ne_eq, hne,
      not_false_eq_true, ↓reduceIte, zero_add] at heq
    have hsymm : hamming3 (lab (eu e)) (lab (ev e)) = hamming3 (lab (ev e)) (lab (eu e)) :=
      hamming3_comm _ _
    rw [hsymm] at heq
    exact (hamming3_case_bounds (lab (ev e)) (lab (eu e))).2.2.1 hv hu heq.symm
  -- Also `compLabel` maps odd labels to even labels.
  have hcomp_even : ∀ σ ∈ oddLabs, compLabel σ ∈ evenLabs := by
    intro σ hσ; rcases σ with ⟨b1, b2, b3⟩
    simp only [oddLabs, evenLabs, mem_filter, mem_univ, true_and] at hσ ⊢
    cases b1 <;> cases b2 <;> cases b3 <;> simp only [isEvenLabel, compLabel] at hσ ⊢ <;>
      first | rfl | exact Bool.noConfusion hσ
  -- Every vertex in an odd `X σ` is NOT a neighbor of `v`.
  have hodd_not_N : ∀ σ ∈ oddLabs, H.neighbors v ∩ liftVerts v (X σ) = ∅ := by
    intro σ hσ
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_inter, hN] at hw
    rcases mem_map.mp hw.2 with ⟨z, hz, hze⟩
    have hzlab : lab z = σ := (mem_filter.mp hz).2
    have hodd : isEvenLabel σ = false := (mem_filter.mp hσ).2
    simp only [mem_insert, mem_singleton] at hw
    rcases hw.1 with rfl | rfl | rfl | rfl
    · have : z = t0' := Subtype.ext hze; subst this; rw [hlab0] at hzlab; subst hzlab; simp [isEvenLabel] at hodd
    · have : z = t1' := Subtype.ext hze; subst this; rw [hlab1] at hzlab; subst hzlab; simp [isEvenLabel] at hodd
    · have : z = t2' := Subtype.ext hze; subst this; rw [hlab2] at hzlab; subst hzlab; simp [isEvenLabel] at hodd
    · have : z = t3' := Subtype.ext hze; subst this; rw [hlab3] at hzlab; subst hzlab; simp [isEvenLabel] at hodd
  -- For any nonempty odd `X σ`, `|X σ| ≥ 2` and `e_R(X σ) = d_H(X σ) ≥ 6`.
  have hodd_ge6 : ∀ σ ∈ oddLabs, (X σ).Nonempty →
      2 ≤ (X σ).card ∧ 6 ≤ (H.edgesCutMinus v (X σ)).card := by
    intro σ hσ hne
    have hodd_f : isEvenLabel σ = false := (mem_filter.mp hσ).2
    -- Every neighbor in `H` of any `z ∈ X σ` is either in `X σ` or one of the 3 terminals `≠ termOf (compLabel σ)`.
    have hcard_ge2 : 2 ≤ (X σ).card := by
      by_contra hlt2
      have hcard1 : (X σ).card = 1 := by have := Finset.card_pos.mpr hne; omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard1
      have hzX : z ∈ X σ := hz_eq ▸ mem_singleton_self z
      have hzlab : lab z = σ := (mem_filter.mp hzX).2
      -- All 4 neighbors of `z.1` in `H` must be in `{t₀, t₁, t₂, t₃} \ {(termOf (compLabel σ)).1}` (size 3)!
      have hsub3 : H.neighbors z.1 ⊆ (H.neighbors v).erase (termOf (compLabel σ)).1 := by
        intro w hw
        have hadj : H.Adj z.1 w := (mem_filter.mp hw).2
        have hwv : w ≠ v := by
          intro h
          have hzN : z.1 ∈ H.neighbors v := (H.mem_neighbors_comm v z.1).mpr (h ▸ hw)
          have hmem : z.1 ∈ H.neighbors v ∩ liftVerts v (X σ) :=
            mem_inter.mpr ⟨hzN, mem_map.mpr ⟨z, hz_eq ▸ mem_singleton_self z, rfl⟩⟩
          rw [hodd_not_N σ hσ] at hmem; exact notMem_empty _ hmem
        have ⟨e, _, huv⟩ := hadj
        have he_nv : H.u e ≠ v ∧ H.v e ≠ v := by
          rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ z.2, h2 ▸ hwv⟩
          · exact ⟨h1 ▸ hwv, h2 ▸ z.2⟩
        let e' : E' := ⟨e, he_nv⟩
        let w' : V' := ⟨w, hwv⟩
        have hw_ne_z : w' ≠ z := fun h => SimpleGraph.irrefl _ (congrArg Subtype.val h ▸ hadj)
        have hw_not_X : lab w' ≠ σ := fun h => hw_ne_z (mem_singleton.mp (hz_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
        have hw_even : isEvenLabel (lab w') = true := by
          cases hwe : isEvenLabel (lab w')
          · exfalso
            rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have heu : eu e' = z := Subtype.ext h1
              have hev : ev e' = w' := Subtype.ext h2
              exact hw_not_X (by rw [← hev, ← hno_odd_odd e' (heu ▸ hzlab ▸ hodd_f) (hev ▸ hwe), heu, hzlab])
            · have heu : eu e' = w' := Subtype.ext h1
              have hev : ev e' = z := Subtype.ext h2
              exact hw_not_X (by rw [← heu, hno_odd_odd e' (heu ▸ hwe) (hev ▸ hzlab ▸ hodd_f), hev, hzlab])
          · rfl
        have hw_eq_term : w' = termOf (lab w') := by
          have hmem : w' ∈ X (lab w') := mem_filter.mpr ⟨mem_univ _, rfl⟩
          rw [heven_singleton (lab w') (mem_filter.mpr ⟨mem_univ _, hw_even⟩), mem_singleton] at hmem
          exact hmem
        have hw_ne_comp : lab w' ≠ compLabel σ := by
          rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have heu : eu e' = z := Subtype.ext h1
            have hev : ev e' = w' := Subtype.ext h2
            have := hno_comp' e' (heu ▸ hzlab ▸ hodd_f) (hev ▸ hw_even)
            rwa [heu, hev, hzlab] at this
          · have heu : eu e' = w' := Subtype.ext h1
            have hev : ev e' = z := Subtype.ext h2
            have := hno_comp e' (heu ▸ hw_even) (hev ▸ hzlab ▸ hodd_f)
            rwa [heu, hev, hzlab] at this
        rw [mem_erase]
        refine ⟨fun h => hw_ne_comp ?_, ?_⟩
        · have htw : w' = termOf (compLabel σ) := Subtype.ext h
          rw [htw, hterm_lab _ (hcomp_even σ hσ)]
        · rw [show w = (termOf (lab w')).1 from congrArg Subtype.val hw_eq_term, hN]
          dsimp only [termOf, t0', t1', t2', t3']; split_ifs <;> simp
      have hcard4 : (H.neighbors z.1).card = 4 := by
        rw [H.card_neighbors_of_simple hH.simple, hH.reg4]
      have hmem_comp : (termOf (compLabel σ)).1 ∈ H.neighbors v := by
        rw [hN]; dsimp only [termOf, t0', t1', t2', t3']; split_ifs <;> simp
      have hcard3 : ((H.neighbors v).erase (termOf (compLabel σ)).1).card = 3 := by
        rw [Finset.card_erase_of_mem hmem_comp, H.card_neighbors_of_simple hH.simple, hH.reg4]
      have := Finset.card_le_card hsub3
      omega
    have hLcard : (liftVerts v (X σ)).card = (X σ).card := Finset.card_map _
    have hcompl_ge2 : 2 ≤ (Finset.univ \ liftVerts v (X σ)).card := by
      have hv_not : v ∉ liftVerts v (X σ) := by
        simp only [liftVerts, mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro z _ hz; exact z.2 hz
      have ht0_not : t₀ ∉ liftVerts v (X σ) := fun h => by
        have : t₀ ∈ H.neighbors v ∩ liftVerts v (X σ) := mem_inter.mpr ⟨by rw [hN]; simp, h⟩
        rw [hodd_not_N σ hσ] at this; exact notMem_empty _ this
      have hpair : ({v, t₀} : Finset V) ⊆ Finset.univ \ liftVerts v (X σ) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rw [mem_sdiff]; rcases hx with rfl | rfl <;> exact ⟨mem_univ _, by assumption⟩
      have := Finset.card_le_card hpair
      rwa [Finset.card_pair h0.symm] at this
    have hcut6 := hH.proper_cut_ge_six (liftVerts v (X σ)) (by omega) hcompl_ge2
    rw [card_edgesCut_liftVerts hH v (X σ), hodd_not_N σ hσ, card_empty, add_zero] at hcut6
    exact ⟨hcard_ge2, hcut6⟩
  -- Sum `e_R(X σ)` over `oddLabs`: every edge leaving an odd `X σ` goes to an even label!
  -- In fact, `∑ σ ∈ oddLabs, e_R(X σ) + 2 * |edges between terminals| = 12`.
  let termSet : Finset V' := {t0', t1', t2', t3'}
  have hterm_eq_even : ∀ z : V', z ∈ termSet ↔ isEvenLabel (lab z) = true := by
    intro z
    constructor
    · intro hz
      simp only [termSet, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp [hlab0, hlab1, hlab2, hlab3, isEvenLabel]
    · intro hz
      have hmem : z ∈ X (lab z) := mem_filter.mpr ⟨mem_univ _, rfl⟩
      rw [heven_singleton (lab z) (mem_filter.mpr ⟨mem_univ _, hz⟩), mem_singleton] at hmem
      rw [hmem]; dsimp only [termOf, termSet]; split_ifs <;> simp
  let termEdges : Finset E' := Finset.univ.filter fun e => eu e ∈ termSet ∧ ev e ∈ termSet
  have hodd_cut_sum :
      (∑ σ ∈ oddLabs, (H.edgesCutMinus v (X σ)).card) + 2 * termEdges.card = 12 := by
    -- Express both `∑_{even} e_R(X σ) = 12` and `∑_{odd} e_R(X σ)` as edge sums!
    have hodd_eq : ∑ σ ∈ oddLabs, (H.edgesCutMinus v (X σ)).card =
        ∑ e : E', ((if isEvenLabel (lab (eu e)) = false ∧ isEvenLabel (lab (ev e)) = true then 1 else 0) +
                   (if isEvenLabel (lab (ev e)) = false ∧ isEvenLabel (lab (eu e)) = true then 1 else 0)) := by
      have h1 : ∀ σ ∈ oddLabs, (H.edgesCutMinus v (X σ)).card =
          ∑ e : E', ((if lab (eu e) = σ ∧ isEvenLabel (lab (ev e)) = true then 1 else 0) +
                     (if lab (ev e) = σ ∧ isEvenLabel (lab (eu e)) = true then 1 else 0)) := by
        intro σ hσ
        have hodd_f : isEvenLabel σ = false := (mem_filter.mp hσ).2
        have hcard_eq : (H.edgesCutMinus v (X σ)).card =
            ∑ e : E', if (lab (eu e) = σ ∧ lab (ev e) ≠ σ) ∨ (lab (eu e) ≠ σ ∧ lab (ev e) = σ) then 1 else 0 := by
          rw [← Finset.card_filter]; congr 1; ext e; simp [edgesCutMinus, X, eu, ev]
        rw [hcard_eq]
        apply Finset.sum_congr rfl
        intro e _
        by_cases hu : lab (eu e) = σ <;> by_cases hv : lab (ev e) = σ
        · simp [hu, hv, hodd_f]
        · have hev_t : isEvenLabel (lab (ev e)) = true := by
            cases h : isEvenLabel (lab (ev e))
            · exact absurd (hno_odd_odd e (hu ▸ hodd_f) h) (by rw [hu]; exact Ne.symm hv)
            · rfl
          simp [hu, hv, hodd_f, hev_t]
        · have heu_t : isEvenLabel (lab (eu e)) = true := by
            cases h : isEvenLabel (lab (eu e))
            · exact absurd (hno_odd_odd e h (hv ▸ hodd_f)) (by rw [hv]; exact hu)
            · rfl
          simp [hu, hv, hodd_f, heu_t]
        · simp [hu, hv]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_add_distrib]
      congr 1
      · by_cases h : isEvenLabel (lab (eu e)) = false ∧ isEvenLabel (lab (ev e)) = true
        · rw [if_pos h, Finset.sum_eq_single (lab (eu e))]
          · simp [h.2]
          · intro σ _ hne; simp [hne.symm]
          · intro hm; exfalso; exact hm (mem_filter.mpr ⟨mem_univ _, h.1⟩)
        · rw [if_neg h]
          apply Finset.sum_eq_zero
          intro σ hσ
          have hodd_f : isEvenLabel σ = false := (mem_filter.mp hσ).2
          by_cases h1 : lab (eu e) = σ ∧ isEvenLabel (lab (ev e)) = true
          · exfalso; exact h ⟨h1.1.symm ▸ hodd_f, h1.2⟩
          · simp [h1]
      · by_cases h : isEvenLabel (lab (ev e)) = false ∧ isEvenLabel (lab (eu e)) = true
        · rw [if_pos h, Finset.sum_eq_single (lab (ev e))]
          · simp [h.2]
          · intro σ _ hne; simp [hne.symm]
          · intro hm; exfalso; exact hm (mem_filter.mpr ⟨mem_univ _, h.1⟩)
        · rw [if_neg h]
          apply Finset.sum_eq_zero
          intro σ hσ
          have hodd_f : isEvenLabel σ = false := (mem_filter.mp hσ).2
          by_cases h1 : lab (ev e) = σ ∧ isEvenLabel (lab (eu e)) = true
          · exfalso; exact h ⟨h1.1.symm ▸ hodd_f, h1.2⟩
          · simp [h1]
    have hte_eq : 2 * termEdges.card =
        ∑ e : E', if isEvenLabel (lab (eu e)) = true ∧ isEvenLabel (lab (ev e)) = true then 2 else 0 := by
      have hcard_te : termEdges.card =
          ∑ e : E', if isEvenLabel (lab (eu e)) = true ∧ isEvenLabel (lab (ev e)) = true then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext e
        simp [termEdges, hterm_eq_even]
      rw [hcard_te, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _; split_ifs <;> omega
    have hsum12 : ∑ σ ∈ evenLabs, (H.edgesCutMinus v (X σ)).card = 12 := by omega
    rw [← hsum12, hsum_even_eq, hodd_eq, hte_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    -- Note: if both `eu e` and `ev e` have even labels, they are distinct terminals (`X σ = {termOf σ}`), so `lab (eu e) ≠ lab (ev e)`!
    cases hu : isEvenLabel (lab (eu e)) <;> cases hv : isEvenLabel (lab (ev e))
    · simp
    · have hne : lab (ev e) ≠ lab (eu e) := fun h => by rw [h, hu] at hv; exact Bool.noConfusion hv
      simp [hne]
    · have hne : lab (eu e) ≠ lab (ev e) := fun h => by rw [h, hv] at hu; exact Bool.noConfusion hu
      simp [hne]
    · have hne : lab (eu e) ≠ lab (ev e) := by
        intro heq
        have h1 : eu e = termOf (lab (eu e)) :=
          mem_singleton.mp (heven_singleton _ (mem_filter.mpr ⟨mem_univ _, hu⟩) ▸ mem_filter.mpr ⟨mem_univ _, rfl⟩)
        have h2 : ev e = termOf (lab (eu e)) :=
          mem_singleton.mp (heven_singleton _ (mem_filter.mpr ⟨mem_univ _, hu⟩) ▸ mem_filter.mpr ⟨mem_univ _, heq.symm⟩)
        exact H.loopless e.1 (congrArg Subtype.val (h1.trans h2.symm))
      simp [hne, hne.symm]
  -- Count nonempty odd sets `nonemptyOdd`.
  let nonemptyOdd : Finset (Bool × Bool × Bool) := oddLabs.filter fun σ => (X σ).Nonempty
  have h6mul : 6 * nonemptyOdd.card ≤ ∑ σ ∈ oddLabs, (H.edgesCutMinus v (X σ)).card := by
    calc 6 * nonemptyOdd.card = ∑ _σ ∈ nonemptyOdd, 6 := by simp [mul_comm]
      _ ≤ ∑ σ ∈ nonemptyOdd, (H.edgesCutMinus v (X σ)).card :=
        Finset.sum_le_sum fun σ hσ =>
          (hodd_ge6 σ (mem_filter.mp hσ).1 (mem_filter.mp hσ).2).2
      _ ≤ ∑ σ ∈ oddLabs, (H.edgesCutMinus v (X σ)).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- Case 0: `nonemptyOdd.card = 0` contradicts `|V| ≥ 6`.
  have hne0 : nonemptyOdd.card ≠ 0 := by
    intro h0c
    have hall_term : ∀ z : V', z ∈ termSet := by
      intro z
      rw [hterm_eq_even]
      cases h : isEvenLabel (lab z)
      · exfalso
        have hmem : lab z ∈ nonemptyOdd :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, ⟨z, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
        have := Finset.card_pos.mpr ⟨lab z, hmem⟩
        omega
      · rfl
    have hV'le4 : Fintype.card V' ≤ 4 := by
      calc Fintype.card V' = (Finset.univ : Finset V').card := rfl
        _ ≤ termSet.card := Finset.card_le_card fun z _ => hall_term z
        _ ≤ 4 := by
          have : ({t0', t1', t2', t3'} : Finset V').card ≤ 4 :=
            le_trans (Finset.card_insert_le _ _) (by
              have := Finset.card_insert_le t1' {t2', t3'}
              have := Finset.card_insert_le t2' {t3'}
              simp at *; omega)
          exact this
    have hV'5 : 5 ≤ Fintype.card V' := by
      rw [card_subtype_ne]; omega
    omega
  -- Case 2: `nonemptyOdd.card = 2` gives a proper 4-cut `X σ₂ ∪ {t}`, contradiction!
  have hne2 : nonemptyOdd.card ≠ 2 := by
    intro h2c
    obtain ⟨σ₁, σ₂, hσ12, hpair_odd⟩ := Finset.card_eq_two.mp h2c
    have hσ1_mem : σ₁ ∈ nonemptyOdd := by rw [hpair_odd]; simp
    have hσ2_mem : σ₂ ∈ nonemptyOdd := by rw [hpair_odd]; simp
    have hσ1_odd : σ₁ ∈ oddLabs := (mem_filter.mp hσ1_mem).1
    have hσ2_odd : σ₂ ∈ oddLabs := (mem_filter.mp hσ2_mem).1
    have hσ1_ne : (X σ₁).Nonempty := (mem_filter.mp hσ1_mem).2
    have hσ2_ne : (X σ₂).Nonempty := (mem_filter.mp hσ2_mem).2
    have hte0 : termEdges.card = 0 := by omega
    have hsum12_odd : ∑ σ ∈ oddLabs, (H.edgesCutMinus v (X σ)).card = 12 := by omega
    have hcut1_6 : (H.edgesCutMinus v (X σ₁)).card = 6 := by
      have hge1 := (hodd_ge6 σ₁ hσ1_odd hσ1_ne).2
      have hge2 := (hodd_ge6 σ₂ hσ2_odd hσ2_ne).2
      have hsub : ({σ₁, σ₂} : Finset _) ⊆ oddLabs := by
        rw [← hpair_odd]; exact Finset.filter_subset _ _
      have hsum2 := Finset.sum_le_sum_of_subset (f := fun σ => (H.edgesCutMinus v (X σ)).card) hsub
      rw [Finset.sum_pair hσ12] at hsum2
      omega
    have hcut2_6 : (H.edgesCutMinus v (X σ₂)).card = 6 := by
      have hge1 := (hodd_ge6 σ₁ hσ1_odd hσ1_ne).2
      have hge2 := (hodd_ge6 σ₂ hσ2_odd hσ2_ne).2
      have hsub : ({σ₁, σ₂} : Finset _) ⊆ oddLabs := by
        rw [← hpair_odd]; exact Finset.filter_subset _ _
      have hsum2 := Finset.sum_le_sum_of_subset (f := fun σ => (H.edgesCutMinus v (X σ)).card) hsub
      rw [Finset.sum_pair hσ12] at hsum2
      omega
    -- Let `t = termOf (compLabel σ₁)`. It has NO neighbor in `termSet` (`hte0 = 0`) and NO neighbor in `X σ₁` (`hno_comp`),
    -- and no other odd set is nonempty besides `X σ₁, X σ₂`, so ALL 3 of `t`'s neighbors in `R` lie in `X σ₂`!
    let t : V' := termOf (compLabel σ₁)
    have ht_lab : lab t = compLabel σ₁ := hterm_lab _ (hcomp_even σ₁ hσ1_odd)
    have ht_even : isEvenLabel (lab t) = true := by
      rw [ht_lab]; exact (mem_filter.mp (hcomp_even σ₁ hσ1_odd)).2
    have ht_not_X2 : t ∉ X σ₂ := fun h => by
      have h1 : lab t = σ₂ := (mem_filter.mp h).2
      have h2 : isEvenLabel σ₂ = false := (mem_filter.mp hσ2_odd).2
      rw [h1, h2] at ht_even; exact Bool.noConfusion ht_even
    have ht_in_N : t.1 ∈ H.neighbors v := by
      rw [hN]; dsimp only [t, termOf, t0', t1', t2', t3']; split_ifs <;> simp
    -- Every edge in `R` incident to `t` has its other endpoint in `X σ₂`!
    have ht_edges_to_X2 : ∀ e : E', eu e = t → ev e ∈ X σ₂ := by
      intro e heu
      have hev_not_term : isEvenLabel (lab (ev e)) = false := by
        cases h : isEvenLabel (lab (ev e))
        · rfl
        · exfalso
          have hmem : e ∈ termEdges := mem_filter.mpr ⟨mem_univ _,
            (hterm_eq_even _).mpr (heu ▸ ht_even), (hterm_eq_even _).mpr h⟩
          have := Finset.card_pos.mpr ⟨e, hmem⟩; omega
      have hmem_odd : lab (ev e) ∈ nonemptyOdd :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hev_not_term⟩,
          ⟨ev e, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
      rw [hpair_odd, mem_insert, mem_singleton] at hmem_odd
      rcases hmem_odd with h1 | h2
      · exfalso
        have hnc := hno_comp e (heu ▸ ht_even) hev_not_term
        rw [heu, ht_lab, h1] at hnc; exact hnc rfl
      · exact mem_filter.mpr ⟨mem_univ _, h2⟩
    have ht_edges_to_X2' : ∀ e : E', ev e = t → eu e ∈ X σ₂ := by
      intro e hev
      have heu_not_term : isEvenLabel (lab (eu e)) = false := by
        cases h : isEvenLabel (lab (eu e))
        · rfl
        · exfalso
          have hmem : e ∈ termEdges := mem_filter.mpr ⟨mem_univ _,
            (hterm_eq_even _).mpr h, (hterm_eq_even _).mpr (hev ▸ ht_even)⟩
          have := Finset.card_pos.mpr ⟨e, hmem⟩; omega
      have hmem_odd : lab (eu e) ∈ nonemptyOdd :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, heu_not_term⟩,
          ⟨eu e, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
      rw [hpair_odd, mem_insert, mem_singleton] at hmem_odd
      rcases hmem_odd with h1 | h2
      · exfalso
        have hnc := hno_comp' e heu_not_term (hev ▸ ht_even)
        rw [hev, ht_lab, h1] at hnc; exact hnc rfl
      · exact mem_filter.mpr ⟨mem_univ _, h2⟩
    -- Consider the cut `Z = liftVerts v (insert t (X σ₂))` in `H`: it has size 4!
    let Z' : Finset V' := insert t (X σ₂)
    have hZ'_card : 3 ≤ Z'.card := by
      rw [Finset.card_insert_of_notMem ht_not_X2]
      have := (hodd_ge6 σ₂ hσ2_odd hσ2_ne).1; omega
    have hZ'_compl : 3 ≤ (Finset.univ \ liftVerts v Z').card := by
      -- Contains `v` and all of `liftVerts v (X σ₁)` (size ≥ 2)!
      have hdisj : Disjoint (liftVerts v (X σ₁)) (liftVerts v Z') := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rcases mem_map.mp hw1 with ⟨z1, hz1, rfl⟩
        rcases mem_map.mp hw2 with ⟨z2, hz2, hze⟩
        have : z2 = z1 := Subtype.ext hze; subst this
        rw [mem_insert] at hz2
        rcases hz2 with rfl | hz2
        · have h1 : lab t = σ₁ := (mem_filter.mp hz1).2
          have h2 : isEvenLabel σ₁ = false := (mem_filter.mp hσ1_odd).2
          rw [h1, h2] at ht_even; exact Bool.noConfusion ht_even
        · exact hσ12 ((mem_filter.mp hz1).2.symm.trans (mem_filter.mp hz2).2)
      have hv_not : v ∉ liftVerts v Z' := by
        simp only [liftVerts, mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro z _ hz; exact z.2 hz
      have hv_not1 : v ∉ liftVerts v (X σ₁) := by
        simp only [liftVerts, mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro z _ hz; exact z.2 hz
      have hsub : insert v (liftVerts v (X σ₁)) ⊆ Finset.univ \ liftVerts v Z' := by
        intro w hw
        rw [mem_sdiff]; rw [mem_insert] at hw
        rcases hw with rfl | hw
        · exact ⟨mem_univ _, hv_not⟩
        · exact ⟨mem_univ _, Finset.disjoint_left.mp hdisj hw⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not1, liftVerts, Finset.card_map] at hle
      have := (hodd_ge6 σ₁ hσ1_odd hσ1_ne).1; omega
    -- Compute `(H.edgesCut (liftVerts v Z')).card = 4`!
    -- Every edge of `edgesCutMinus v Z'` is in `edgesCutMinus v (X σ₂)` and NOT incident to `t`.
    let incT : Finset E' := Finset.univ.filter fun e => eu e = t ∨ ev e = t
    have hincT_card : incT.card = 3 := by
      have h1 := card_edgesCut_liftVerts hH v {t}
      have hL : liftVerts v {t} = {t.1} := by simp [liftVerts]
      rw [hL, H.edgesCut_singleton t.1, hH.reg4 t.1] at h1
      have hNt : (H.neighbors v ∩ {t.1}).card = 1 := by
        have : H.neighbors v ∩ {t.1} = {t.1} := by
          ext w; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ ht_in_N, h⟩⟩
        rw [this, Finset.card_singleton]
      have hcutT : H.edgesCutMinus v {t} = incT := by
        ext e
        simp only [edgesCutMinus, incT, eu, ev, mem_filter, mem_univ, true_and, mem_singleton]
        have hne : eu e ≠ ev e := fun h => H.loopless e.1 (congrArg Subtype.val h)
        constructor
        · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact Or.inl h; exact Or.inr h]
        · rintro (h | h)
          · left; exact ⟨h, fun hv => hne (h.trans hv.symm)⟩
          · right; exact ⟨fun hu => hne (hu.trans h.symm), h⟩
      rw [hcutT, hNt] at h1; omega
    have hincT_sub : incT ⊆ H.edgesCutMinus v (X σ₂) := by
      intro e he
      simp only [incT, mem_filter, mem_univ, true_and] at he
      simp only [edgesCutMinus, mem_filter, mem_univ, true_and]
      rcases he with hu | hv
      · have hu' : (⟨H.u e.1, e.2.1⟩ : V') = t := hu
        exact Or.inr ⟨hu'.symm ▸ ht_not_X2, ht_edges_to_X2 e hu⟩
      · have hv' : (⟨H.v e.1, e.2.2⟩ : V') = t := hv
        exact Or.inl ⟨ht_edges_to_X2' e hv, hv'.symm ▸ ht_not_X2⟩
    have hcutZ'_eq : H.edgesCutMinus v Z' = H.edgesCutMinus v (X σ₂) \ incT := by
      ext e
      simp only [edgesCutMinus, Z', incT, eu, ev, mem_sdiff, mem_filter, mem_univ, true_and,
        mem_insert, not_or]
      constructor
      · rintro (⟨hu | hu, hv1, hv2⟩ | ⟨⟨hu1, hu2⟩, hv | hv⟩)
        · exfalso; exact hv2 (ht_edges_to_X2 e hu)
        · exact ⟨Or.inl ⟨hu, hv2⟩, fun h => ht_not_X2 (h ▸ hu), hv1⟩
        · exfalso; exact hu2 (ht_edges_to_X2' e hv)
        · exact ⟨Or.inr ⟨hu2, hv⟩, hu1, fun h => ht_not_X2 (h ▸ hv)⟩
      · rintro ⟨⟨hu, hv⟩ | ⟨hu, hv⟩, hnu, hnv⟩
        · exact Or.inl ⟨Or.inr hu, hnv, hv⟩
        · exact Or.inr ⟨⟨hnu, hu⟩, Or.inr hv⟩
    have hcutZ'_card : (H.edgesCutMinus v Z').card = 3 := by
      rw [hcutZ'_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hincT_sub, hcut2_6, hincT_card]
    have hNZ' : (H.neighbors v ∩ liftVerts v Z').card = 1 := by
      have heq : H.neighbors v ∩ liftVerts v Z' = {t.1} := by
        ext w
        simp only [mem_inter, mem_singleton, Z', liftVerts, Finset.map_insert,
          Function.Embedding.coeFn_mk, mem_insert]
        constructor
        · rintro ⟨hwN, rfl | hw2⟩
          · rfl
          · exfalso
            have : w ∈ H.neighbors v ∩ liftVerts v (X σ₂) := mem_inter.mpr ⟨hwN, hw2⟩
            rw [hodd_not_N σ₂ hσ2_odd] at this; exact notMem_empty _ this
        · rintro rfl; exact ⟨ht_in_N, Or.inl rfl⟩
      rw [heq, Finset.card_singleton]
    have hZcut := card_edgesCut_liftVerts hH v Z'
    rw [hcutZ'_card, hNZ'] at hZcut
    have hZprop := hH.proper_cut_ge_six (liftVerts v Z')
      (by rw [liftVerts, Finset.card_map]; omega) (by omega)
    omega
  -- Therefore `nonemptyOdd.card = 1`!
  have hcard1_odd : nonemptyOdd.card = 1 := by omega
  obtain ⟨σ, hσ_eq⟩ := Finset.card_eq_one.mp hcard1_odd
  have hσ_mem : σ ∈ nonemptyOdd := hσ_eq ▸ mem_singleton_self σ
  have hσ_odd : σ ∈ oddLabs := (mem_filter.mp hσ_mem).1
  -- Let `t = termOf (compLabel σ)`. It has NO neighbor in `X σ`, and `V' = termSet ∪ X σ`,
  -- so ALL 4 neighbors of `t` lie in `insert v (H.neighbors v)`!
  let t : V' := termOf (compLabel σ)
  have ht_lab : lab t = compLabel σ := hterm_lab _ (hcomp_even σ hσ_odd)
  have ht_even : isEvenLabel (lab t) = true := by
    rw [ht_lab]; exact (mem_filter.mp (hcomp_even σ hσ_odd)).2
  have ht_in_N : t.1 ∈ H.neighbors v := by
    rw [hN]; dsimp only [t, termOf, t0', t1', t2', t3']; split_ifs <;> simp
  refine ⟨t.1, ht_in_N, ?_⟩
  -- Prove `closedNeighbors t.1 = closedNeighbors v`: both have cardinality 5, so subset suffices!
  have hsub : H.closedNeighbors t.1 ⊆ H.closedNeighbors v := by
    intro w hw
    simp only [closedNeighbors, mem_insert] at hw ⊢
    rcases hw with rfl | hw
    · exact Or.inr ht_in_N
    · by_cases hwv : w = v
      · exact Or.inl hwv
      · right
        obtain ⟨e, _, huv⟩ := (mem_filter.mp hw).2
        have he_nv : H.u e ≠ v ∧ H.v e ≠ v := by
          rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ t.2, h2 ▸ hwv⟩
          · exact ⟨h1 ▸ hwv, h2 ▸ t.2⟩
        let e' : E' := ⟨e, he_nv⟩
        let w' : V' := ⟨w, hwv⟩
        have hw_even : isEvenLabel (lab w') = true := by
          cases h : isEvenLabel (lab w')
          · exfalso
            have hmem : lab w' ∈ nonemptyOdd :=
              mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, ⟨w', mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
            rw [hσ_eq, mem_singleton] at hmem
            rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have heu : eu e' = t := Subtype.ext h1
              have hev : ev e' = w' := Subtype.ext h2
              have hnc := hno_comp e' (heu ▸ ht_even) (hev ▸ h)
              rw [heu, hev, ht_lab, hmem] at hnc; exact hnc rfl
            · have heu : eu e' = w' := Subtype.ext h1
              have hev : ev e' = t := Subtype.ext h2
              have hnc := hno_comp' e' (heu ▸ h) (hev ▸ ht_even)
              rw [heu, hev, ht_lab, hmem] at hnc; exact hnc rfl
          · rfl
        have hw_term : w' ∈ termSet := (hterm_eq_even w').mpr hw_even
        simp only [termSet, mem_insert, mem_singleton] at hw_term
        rw [hN]
        rcases hw_term with h | h | h | h
        · have := congrArg Subtype.val h; simp [w', t0'] at this; simp [this]
        · have := congrArg Subtype.val h; simp [w', t1'] at this; simp [this]
        · have := congrArg Subtype.val h; simp [w', t2'] at this; simp [this]
        · have := congrArg Subtype.val h; simp [w', t3'] at this; simp [this]
  have hcard_eq : (H.closedNeighbors t.1).card = (H.closedNeighbors v).card := by
    unfold closedNeighbors
    rw [Finset.card_insert_of_notMem (H.not_mem_neighbors t.1),
        Finset.card_insert_of_notMem (H.not_mem_neighbors v),
        H.card_neighbors_of_simple hH.simple t.1, H.card_neighbors_of_simple hH.simple v,
        hH.reg4 t.1, hH.reg4 v]
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)

end SmoothingLemma

/-! ### Section 5: Degree-2 Vertex Suppression Preserves `C` -/

section SuppressDeg2

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Suppress a degree-2 vertex `w` whose two incident edges are `e₁ ≠ e₂` with distinct other
endpoints `y ≠ z`. -/
def suppressDeg2 (G : Multigraph V E) (w : V) (e₁ e₂ : E)
    (hinc : ∀ e : E, (G.u e = w ∨ G.v e = w) ↔ (e = e₁ ∨ e = e₂))
    (hyz : G.otherEnd w e₁ ≠ G.otherEnd w e₂) :
    Multigraph {x : V // x ≠ w} (Option {e : E // e ≠ e₁ ∧ e ≠ e₂}) where
  u e := match e with
    | none => ⟨G.otherEnd w e₁, G.otherEnd_ne ((hinc e₁).mpr (Or.inl rfl))⟩
    | some e₀ => ⟨G.u e₀.1, fun h => by
        have := (hinc e₀.1).mp (Or.inl h)
        rcases this with h1 | h2
        · exact e₀.2.1 h1
        · exact e₀.2.2 h2⟩
  v e := match e with
    | none => ⟨G.otherEnd w e₂, G.otherEnd_ne ((hinc e₂).mpr (Or.inr rfl))⟩
    | some e₀ => ⟨G.v e₀.1, fun h => by
        have := (hinc e₀.1).mp (Or.inr h)
        rcases this with h1 | h2
        · exact e₀.2.1 h1
        · exact e₀.2.2 h2⟩
  loopless e := by
    cases e with
    | none => intro h; exact hyz (congrArg Subtype.val h)
    | some e₀ => intro h; exact G.loopless e₀.1 (congrArg Subtype.val h)

set_option maxHeartbeats 800000 in
/-- Suppressing a degree-2 vertex with distinct neighbors preserves both `|J_∅|` and `∑ c_+`. -/
theorem suppressDeg2_cPlus_eq (G : Multigraph V E) (w : V) (e₁ e₂ : E) (hne12 : e₁ ≠ e₂)
    (hinc : ∀ e : E, (G.u e = w ∨ G.v e = w) ↔ (e = e₁ ∨ e = e₂))
    (hyz : G.otherEnd w e₁ ≠ G.otherEnd w e₂) :
    let G' := G.suppressDeg2 w e₁ e₂ hinc hyz
    (G.coset ∅).card = (G'.coset ∅).card ∧
    (∑ A ∈ G.coset ∅, G.cPlus A) = (∑ B ∈ G'.coset ∅, G'.cPlus B) := by
  intro G'
  have he1_inc : G.u e₁ = w ∨ G.v e₁ = w := (hinc e₁).mpr (Or.inl rfl)
  have he2_inc : G.u e₂ = w ∨ G.v e₂ = w := (hinc e₂).mpr (Or.inr rfl)
  let y := G.otherEnd w e₁
  let z := G.otherEnd w e₂
  have hyw : y ≠ w := G.otherEnd_ne he1_inc
  have hzw : z ≠ w := G.otherEnd_ne he2_inc
  -- Bijection `φ : G.coset ∅ → G'.coset ∅` and its inverse `ψ`.
  let φ : Finset E → Finset (Option {e : E // e ≠ e₁ ∧ e ≠ e₂}) := fun A =>
    Finset.univ.filter fun e => match e with
      | none => e₁ ∈ A
      | some e₀ => e₀.1 ∈ A
  let ψ : Finset (Option {e : E // e ≠ e₁ ∧ e ≠ e₂}) → Finset E := fun B =>
    Finset.univ.filter fun e =>
      if h : e ≠ e₁ ∧ e ≠ e₂ then some ⟨e, h⟩ ∈ B else none ∈ B
  -- For `A ∈ G.coset ∅`, `e₁ ∈ A ↔ e₂ ∈ A`.
  have he1_iff_e2 : ∀ A ∈ G.coset ∅, (e₁ ∈ A ↔ e₂ ∈ A) := by
    intro A hA
    have hev := G.even_deg_of_mem_coset_empty hA w
    have hfilt : (A.filter fun e => G.u e = w ∨ G.v e = w) =
        ({e₁, e₂} : Finset E).filter fun e => e ∈ A := by
      ext e; simp only [mem_filter, hinc, mem_insert, mem_singleton]; tauto
    unfold deg at hev
    rw [hfilt] at hev
    by_cases h1 : e₁ ∈ A <;> by_cases h2 : e₂ ∈ A
    · simp [h1, h2]
    · have : (({e₁, e₂} : Finset E).filter fun e => e ∈ A) = {e₁} := by
        ext e; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, he⟩; rfl; exact absurd he h2
        · rintro rfl; exact ⟨Or.inl rfl, h1⟩
      rw [this, card_singleton] at hev; exact absurd hev (by decide)
    · have : (({e₁, e₂} : Finset E).filter fun e => e ∈ A) = {e₂} := by
        ext e; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, he⟩; exact absurd he h1; rfl
        · rintro rfl; exact ⟨Or.inr rfl, h2⟩
      rw [this, card_singleton] at hev; exact absurd hev (by decide)
    · simp [h1, h2]
  -- Degree preservation at every `x : {x : V // x ≠ w}` for `A ∈ G.coset ∅`.
  have hdeg_eq : ∀ A ∈ G.coset ∅, ∀ x : {x : V // x ≠ w}, G'.deg (φ A) x = G.deg A x.1 := by
    intro A hA x
    have h12 := he1_iff_e2 A hA
    have hinc_e1 : (G.u e₁ = x.1 ∨ G.v e₁ = x.1) ↔ x.1 = y := by
      dsimp only [y, otherEnd]
      rcases he1_inc with h | h
      · simp only [h, ↓reduceIte]
        exact ⟨fun hor => (hor.resolve_left (fun hx => x.2 hx.symm)).symm, fun hx => Or.inr hx.symm⟩
      · have hne : G.u e₁ ≠ w := fun hu => G.loopless e₁ (hu.trans h.symm)
        simp only [hne, ↓reduceIte]
        exact ⟨fun hor => (hor.resolve_right (fun hx => x.2 (hx.symm.trans h))).symm, fun hx => Or.inl hx.symm⟩
    have hinc_e2 : (G.u e₂ = x.1 ∨ G.v e₂ = x.1) ↔ x.1 = z := by
      dsimp only [z, otherEnd]
      rcases he2_inc with h | h
      · simp only [h, ↓reduceIte]
        exact ⟨fun hor => (hor.resolve_left (fun hx => x.2 hx.symm)).symm, fun hx => Or.inr hx.symm⟩
      · have hne : G.u e₂ ≠ w := fun hu => G.loopless e₂ (hu.trans h.symm)
        simp only [hne, ↓reduceIte]
        exact ⟨fun hor => (hor.resolve_right (fun hx => x.2 (hx.symm.trans h))).symm, fun hx => Or.inl hx.symm⟩
    unfold deg
    -- Split both sides into `{none}` vs `some _` and `{e₁, e₂}` vs `e ≠ e₁, e₂`.
    have hL : ((φ A).filter fun e => G'.u e = x ∨ G'.v e = x).card =
        (if e₁ ∈ A ∧ (x.1 = y ∨ x.1 = z) then 1 else 0) +
        (Finset.univ.filter fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} =>
          e.1 ∈ A ∧ (G.u e.1 = x.1 ∨ G.v e.1 = x.1)).card := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (φ A).filter fun e => G'.u e = x ∨ G'.v e = x) (p := fun e => e = none)
      have hnone : (((φ A).filter fun e => G'.u e = x ∨ G'.v e = x).filter fun e => e = none).card =
          if e₁ ∈ A ∧ (x.1 = y ∨ x.1 = z) then 1 else 0 := by
        split_ifs with h
        · have : (((φ A).filter fun e => G'.u e = x ∨ G'.v e = x).filter fun e => e = none) = {none} := by
            ext e; cases e
            · simp only [mem_filter, φ, G', suppressDeg2, Subtype.ext_iff, mem_univ, true_and,
                mem_singleton, iff_true, and_true]
              exact ⟨h.1, by rcases h.2 with hxy | hxz <;> [exact Or.inl hxy.symm; exact Or.inr hxz.symm]⟩
            · simp
          rw [this, card_singleton]
        · have : (((φ A).filter fun e => G'.u e = x ∨ G'.v e = x).filter fun e => e = none) = ∅ := by
            ext e; cases e
            · simp only [mem_filter, φ, G', suppressDeg2, Subtype.ext_iff, mem_univ, true_and,
                notMem_empty, iff_false, and_true, not_and]
              intro h1 hor
              exact h ⟨h1, by rcases hor with hxy | hxz <;> [exact Or.inl hxy.symm; exact Or.inr hxz.symm]⟩
            · simp
          rw [this, card_empty]
      have hsome : (((φ A).filter fun e => G'.u e = x ∨ G'.v e = x).filter fun e => ¬ e = none).card =
          (Finset.univ.filter fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} =>
            e.1 ∈ A ∧ (G.u e.1 = x.1 ∨ G.v e.1 = x.1)).card := by
        symm
        apply Finset.card_bij (fun e _ => some e)
        · intro e he
          simp only [mem_filter, mem_univ, true_and] at he
          simp [φ, G', suppressDeg2, Subtype.ext_iff, he]
        · intro _ _ _ _ h; exact Option.some.inj h
        · intro e he
          cases e with
          | none => simp at he
          | some e₀ =>
            simp only [mem_filter, φ, G', suppressDeg2, Subtype.ext_iff, mem_univ, true_and,
              reduceCtorEq, not_false_eq_true, and_true] at he
            exact ⟨e₀, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
      omega
    have hR : (A.filter fun e => G.u e = x.1 ∨ G.v e = x.1).card =
        (if e₁ ∈ A ∧ (x.1 = y ∨ x.1 = z) then 1 else 0) +
        (Finset.univ.filter fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} =>
          e.1 ∈ A ∧ (G.u e.1 = x.1 ∨ G.v e.1 = x.1)).card := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := A.filter fun e => G.u e = x.1 ∨ G.v e = x.1) (p := fun e => e = e₁ ∨ e = e₂)
      have h12_card : ((A.filter fun e => G.u e = x.1 ∨ G.v e = x.1).filter fun e => e = e₁ ∨ e = e₂).card =
          if e₁ ∈ A ∧ (x.1 = y ∨ x.1 = z) then 1 else 0 := by
        split_ifs with h
        · rcases h.2 with hxy | hxz
          · have : ((A.filter fun e => G.u e = x.1 ∨ G.v e = x.1).filter fun e => e = e₁ ∨ e = e₂) = {e₁} := by
              ext e; simp only [mem_filter, mem_singleton]
              constructor
              · rintro ⟨⟨_, hinc'⟩, rfl | rfl⟩
                · rfl
                · exact absurd (hxy.symm.trans (hinc_e2.mp hinc')) hyz
              · rintro rfl; exact ⟨⟨h.1, hinc_e1.mpr hxy⟩, Or.inl rfl⟩
            rw [this, card_singleton]
          · have : ((A.filter fun e => G.u e = x.1 ∨ G.v e = x.1).filter fun e => e = e₁ ∨ e = e₂) = {e₂} := by
              ext e; simp only [mem_filter, mem_singleton]
              constructor
              · rintro ⟨⟨_, hinc'⟩, rfl | rfl⟩
                · exact absurd ((hinc_e1.mp hinc').symm.trans hxz) hyz
                · rfl
              · rintro rfl; exact ⟨⟨h12.mp h.1, hinc_e2.mpr hxz⟩, Or.inr rfl⟩
            rw [this, card_singleton]
        · have : ((A.filter fun e => G.u e = x.1 ∨ G.v e = x.1).filter fun e => e = e₁ ∨ e = e₂) = ∅ := by
            ext e; simp only [mem_filter, notMem_empty, iff_false, not_and]
            rintro ⟨heA, hinc'⟩ (rfl | rfl)
            · exact h ⟨heA, Or.inl (hinc_e1.mp hinc')⟩
            · exact h ⟨h12.mpr heA, Or.inr (hinc_e2.mp hinc')⟩
          rw [this, card_empty]
      have hrest : ((A.filter fun e => G.u e = x.1 ∨ G.v e = x.1).filter fun e => ¬ (e = e₁ ∨ e = e₂)).card =
          (Finset.univ.filter fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} =>
            e.1 ∈ A ∧ (G.u e.1 = x.1 ∨ G.v e.1 = x.1)).card := by
        symm
        apply Finset.card_bij (fun e _ => e.1)
        · intro e he
          simp only [mem_filter, mem_univ, true_and] at he
          simp [mem_filter, not_or, he, e.2]
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro e he
          simp only [mem_filter, not_or] at he
          exact ⟨⟨e, he.2.1, he.2.2⟩, mem_filter.mpr ⟨mem_univ _, he.1⟩, rfl⟩
      omega
    rw [hL, hR]
  -- Same degree preservation for `ψ B` when `B ∈ G'.coset ∅`.
  have hpsi_mem : ∀ B ∈ G'.coset ∅, ψ B ∈ G.coset ∅ := by
    intro B hB
    have hphi_psi : φ (ψ B) = B := by
      ext e; cases e with
      | none => simp [φ, ψ]
      | some e₀ => simp [φ, ψ, e₀.2]
    -- First show `w` has even degree in `ψ B`, and every `x ≠ w` has `deg(ψ B, x) = deg(B, x)`.
    have h12_psi : (e₁ ∈ ψ B ↔ e₂ ∈ ψ B) := by simp [ψ]
    simp only [coset, mem_filter, mem_univ, true_and, Finset.eq_empty_iff_forall_notMem, mem_boundary]
    intro v
    by_cases hvw : v = w
    · rw [hvw]
      have hfilt : ((ψ B).filter fun e => G.u e = w ∨ G.v e = w) =
          if none ∈ B then {e₁, e₂} else ∅ := by
        ext e
        simp only [mem_filter, hinc, ψ, mem_univ, true_and]
        by_cases h12 : e = e₁ ∨ e = e₂
        · have hnot : ¬ (e ≠ e₁ ∧ e ≠ e₂) := by tauto
          rw [dif_neg hnot]
          split_ifs with hB0
          · simp [h12, hB0]
          · simp [hB0]
        · have hne : e ≠ e₁ ∧ e ≠ e₂ := by tauto
          rw [dif_pos hne]
          split_ifs <;> simp [h12, hne.1, hne.2]
      unfold deg; rw [hfilt]
      split_ifs
      · rw [Finset.card_pair hne12]; intro h; rcases h with ⟨k, hk⟩; omega
      · rw [card_empty]; intro h; rcases h with ⟨k, hk⟩; omega
    · -- For `v ≠ w`, `deg(ψ B, v) = deg(B, ⟨v, hvw⟩)` by the exact same split!
      let x : {x : V // x ≠ w} := ⟨v, hvw⟩
      have hevB := G'.even_deg_of_mem_coset_empty hB x
      -- Show `G.deg (ψ B) v = G'.deg B x`.
      have hinc_e1 : (G.u e₁ = x.1 ∨ G.v e₁ = x.1) ↔ x.1 = y := by
        dsimp only [y, otherEnd]
        rcases he1_inc with h | h
        · simp only [h, ↓reduceIte]
          exact ⟨fun hor => (hor.resolve_left (fun hx => x.2 hx.symm)).symm, fun hx => Or.inr hx.symm⟩
        · have hne : G.u e₁ ≠ w := fun hu => G.loopless e₁ (hu.trans h.symm)
          simp only [hne, ↓reduceIte]
          exact ⟨fun hor => (hor.resolve_right (fun hx => x.2 (hx.symm.trans h))).symm, fun hx => Or.inl hx.symm⟩
      have hinc_e2 : (G.u e₂ = x.1 ∨ G.v e₂ = x.1) ↔ x.1 = z := by
        dsimp only [z, otherEnd]
        rcases he2_inc with h | h
        · simp only [h, ↓reduceIte]
          exact ⟨fun hor => (hor.resolve_left (fun hx => x.2 hx.symm)).symm, fun hx => Or.inr hx.symm⟩
        · have hne : G.u e₂ ≠ w := fun hu => G.loopless e₂ (hu.trans h.symm)
          simp only [hne, ↓reduceIte]
          exact ⟨fun hor => (hor.resolve_right (fun hx => x.2 (hx.symm.trans h))).symm, fun hx => Or.inl hx.symm⟩
      have hdeg_psi : G.deg (ψ B) x.1 = G'.deg B x := by
        unfold deg
        have hL : ((ψ B).filter fun e => G.u e = x.1 ∨ G.v e = x.1).card =
            (if none ∈ B ∧ (x.1 = y ∨ x.1 = z) then 1 else 0) +
            (Finset.univ.filter fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} =>
              some e ∈ B ∧ (G.u e.1 = x.1 ∨ G.v e.1 = x.1)).card := by
          have hpart := Finset.card_filter_add_card_filter_not
            (s := (ψ B).filter fun e => G.u e = x.1 ∨ G.v e = x.1) (p := fun e => e = e₁ ∨ e = e₂)
          have h12c : (((ψ B).filter fun e => G.u e = x.1 ∨ G.v e = x.1).filter fun e => e = e₁ ∨ e = e₂).card =
              if none ∈ B ∧ (x.1 = y ∨ x.1 = z) then 1 else 0 := by
            split_ifs with h
            · rcases h.2 with hxy | hxz
              · have : (((ψ B).filter fun e => G.u e = x.1 ∨ G.v e = x.1).filter fun e => e = e₁ ∨ e = e₂) = {e₁} := by
                  ext e; simp only [mem_filter, mem_singleton, ψ, mem_univ, true_and]
                  constructor
                  · rintro ⟨⟨_, hi⟩, rfl | rfl⟩; rfl; exact absurd (hxy.symm.trans (hinc_e2.mp hi)) hyz
                  · rintro rfl; exact ⟨⟨by simp [h.1], hinc_e1.mpr hxy⟩, Or.inl rfl⟩
                rw [this, card_singleton]
              · have : (((ψ B).filter fun e => G.u e = x.1 ∨ G.v e = x.1).filter fun e => e = e₁ ∨ e = e₂) = {e₂} := by
                  ext e; simp only [mem_filter, mem_singleton, ψ, mem_univ, true_and]
                  constructor
                  · rintro ⟨⟨_, hi⟩, rfl | rfl⟩; exact absurd ((hinc_e1.mp hi).symm.trans hxz) hyz; rfl
                  · rintro rfl; exact ⟨⟨by simp [h.1], hinc_e2.mpr hxz⟩, Or.inr rfl⟩
                rw [this, card_singleton]
            · have : (((ψ B).filter fun e => G.u e = x.1 ∨ G.v e = x.1).filter fun e => e = e₁ ∨ e = e₂) = ∅ := by
                ext e; simp only [mem_filter, ψ, mem_univ, true_and, notMem_empty, iff_false, not_and]
                rintro ⟨heB, hi⟩ (rfl | rfl)
                · simp at heB; exact h ⟨heB, Or.inl (hinc_e1.mp hi)⟩
                · simp at heB; exact h ⟨heB, Or.inr (hinc_e2.mp hi)⟩
              rw [this, card_empty]
          have hrest : (((ψ B).filter fun e => G.u e = x.1 ∨ G.v e = x.1).filter fun e => ¬ (e = e₁ ∨ e = e₂)).card =
              (Finset.univ.filter fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} =>
                some e ∈ B ∧ (G.u e.1 = x.1 ∨ G.v e.1 = x.1)).card := by
            symm
            apply Finset.card_bij (fun e _ => e.1)
            · intro e he; simp only [mem_filter, mem_univ, true_and] at he
              simp [ψ, not_or, e.2, he]
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro e he; simp only [mem_filter, not_or, ψ, mem_univ, true_and] at he
              refine ⟨⟨e, he.2.1, he.2.2⟩, mem_filter.mpr ⟨mem_univ _, ?_, he.1.2⟩, rfl⟩
              simpa [he.2.1, he.2.2] using he.1.1
          omega
        have hR : (B.filter fun e => G'.u e = x ∨ G'.v e = x).card =
            (if none ∈ B ∧ (x.1 = y ∨ x.1 = z) then 1 else 0) +
            (Finset.univ.filter fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} =>
              some e ∈ B ∧ (G.u e.1 = x.1 ∨ G.v e.1 = x.1)).card := by
          have hpart := Finset.card_filter_add_card_filter_not
            (s := B.filter fun e => G'.u e = x ∨ G'.v e = x) (p := fun e => e = none)
          have hnone : ((B.filter fun e => G'.u e = x ∨ G'.v e = x).filter fun e => e = none).card =
              if none ∈ B ∧ (x.1 = y ∨ x.1 = z) then 1 else 0 := by
            split_ifs with h
            · have : ((B.filter fun e => G'.u e = x ∨ G'.v e = x).filter fun e => e = none) = {none} := by
                ext e; cases e
                · simp only [mem_filter, G', suppressDeg2, Subtype.ext_iff, mem_singleton, iff_true, and_true]
                  exact ⟨h.1, by rcases h.2 with hxy | hxz <;> [exact Or.inl hxy.symm; exact Or.inr hxz.symm]⟩
                · simp
              rw [this, card_singleton]
            · have : ((B.filter fun e => G'.u e = x ∨ G'.v e = x).filter fun e => e = none) = ∅ := by
                ext e; cases e
                · simp only [mem_filter, G', suppressDeg2, Subtype.ext_iff, notMem_empty, iff_false, and_true, not_and]
                  intro h1 hor
                  exact h ⟨h1, by rcases hor with hxy | hxz <;> [exact Or.inl hxy.symm; exact Or.inr hxz.symm]⟩
                · simp
              rw [this, card_empty]
          have hsome : ((B.filter fun e => G'.u e = x ∨ G'.v e = x).filter fun e => ¬ e = none).card =
              (Finset.univ.filter fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} =>
                some e ∈ B ∧ (G.u e.1 = x.1 ∨ G.v e.1 = x.1)).card := by
            symm
            apply Finset.card_bij (fun e _ => some e)
            · intro e he; simp only [mem_filter, mem_univ, true_and] at he
              simp [G', suppressDeg2, Subtype.ext_iff, he]
            · intro _ _ _ _ h; exact Option.some.inj h
            · intro e he; cases e with
              | none => simp at he
              | some e₀ =>
                simp only [mem_filter, G', suppressDeg2, Subtype.ext_iff, reduceCtorEq,
                  not_false_eq_true, and_true] at he
                exact ⟨e₀, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
          omega
        rw [hL, hR]
      rw [show G.deg (ψ B) v = G'.deg B x from hdeg_psi]
      exact Nat.not_odd_iff_even.mpr hevB
  have hphi_mem : ∀ A ∈ G.coset ∅, φ A ∈ G'.coset ∅ := by
    intro A hA
    simp only [coset, mem_filter, mem_univ, true_and, Finset.eq_empty_iff_forall_notMem, mem_boundary]
    intro x
    rw [hdeg_eq A hA x]
    exact Nat.not_odd_iff_even.mpr (G.even_deg_of_mem_coset_empty hA x.1)
  have hpsi_phi : ∀ A ∈ G.coset ∅, ψ (φ A) = A := by
    intro A hA
    have h12 := he1_iff_e2 A hA
    ext e
    simp only [ψ, φ, mem_filter, mem_univ, true_and]
    by_cases h : e ≠ e₁ ∧ e ≠ e₂
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hor : e = e₁ ∨ e = e₂ := by tauto
      rcases hor with rfl | rfl <;> simp [h12]
  have hphi_psi : ∀ B : Finset (Option {e : E // e ≠ e₁ ∧ e ≠ e₂}), φ (ψ B) = B := by
    intro B; ext e; cases e with
    | none => simp [φ, ψ]
    | some e₀ => simp [φ, ψ, e₀.2]
  -- Reachability equivalence for `A ∈ G.coset ∅` on `{x : V // x ≠ w}`!
  have hreach_iff : ∀ A ∈ G.coset ∅, ∀ x₁ x₂ : {x : V // x ≠ w},
      (G'.toSimpleGraph (φ A)).Reachable x₁ x₂ ↔ (G.toSimpleGraph A).Reachable x₁.1 x₂.1 := by
    intro A hA x₁ x₂
    have h12 := he1_iff_e2 A hA
    constructor
    · intro ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        rcases hab with ⟨e, he, h⟩
        cases e with
        | none =>
          have he1A : e₁ ∈ A := by simpa [φ] using he
          have he2A : e₂ ∈ A := h12.mp he1A
          have hadj1 : (G.toSimpleGraph A).Adj w y := G.adj_otherEnd he1A he1_inc
          have hadj2 : (G.toSimpleGraph A).Adj w z := G.adj_otherEnd he2A he2_inc
          simp only [G', suppressDeg2, Subtype.ext_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; exact hadj1.symm.reachable.trans hadj2.reachable
          · rw [← h1, ← h2]; exact hadj2.symm.reachable.trans hadj1.reachable
        | some e₀ =>
          have heA : e₀.1 ∈ A := by simpa [φ] using he
          simp only [G', suppressDeg2, Subtype.ext_iff] at h
          exact SimpleGraph.Adj.reachable ⟨e₀.1, heA, h⟩
    · intro ⟨p⟩
      -- Strong induction on walk length in `G`, handling 2-step detour `y - w - z`.
      suffices ∀ (k : ℕ) (u v : V) (q : (G.toSimpleGraph A).Walk u v) (hu : u ≠ w) (hv : v ≠ w),
          q.length ≤ k → (G'.toSimpleGraph (φ A)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ from
        this p.length x₁.1 x₂.1 p x₁.2 x₂.2 (le_refl _)
      intro k
      induction k with
      | zero =>
        intro u v q hu hv hlen
        cases q with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro u v q hu hv hlen
        cases q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons _ m _ hum q' =>
          have hq'len : q'.length ≤ k := by
            rw [SimpleGraph.Walk.length_cons] at hlen; omega
          by_cases hmw : m = w
          · -- Next step `m = w` must exit to some `m' ≠ w`!
            subst m
            cases q' with
            | nil => exact absurd rfl hv
            | @cons _ m' _ hwm' q'' =>
              have hq''len : q''.length ≤ k := by
                rw [SimpleGraph.Walk.length_cons] at hq'len; omega
              have hm'w : m' ≠ w := SimpleGraph.Adj.ne' hwm'
              have hstep : (G'.toSimpleGraph (φ A)).Reachable ⟨u, hu⟩ ⟨m', hm'w⟩ := by
                rcases hum with ⟨ea, heaA, hea⟩
                rcases hwm' with ⟨eb, hebA, heb⟩
                have hea_inc : ea = e₁ ∨ ea = e₂ := (hinc ea).mp (by rcases hea with ⟨_, h⟩ | ⟨h, _⟩ <;> tauto)
                have heb_inc : eb = e₁ ∨ eb = e₂ := (hinc eb).mp (by rcases heb with ⟨h, _⟩ | ⟨_, h⟩ <;> tauto)
                have ha_eq : u = G.otherEnd w ea := by
                  unfold otherEnd; rcases hea with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have hne : G.u ea ≠ w := fun h => G.loopless ea (h.trans h2.symm)
                    rw [if_neg hne, h1]
                  · simp [h1, h2]
                have hm'_eq : m' = G.otherEnd w eb := by
                  unfold otherEnd; rcases heb with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · simp [h1, h2]
                  · have hne : G.u eb ≠ w := fun h => G.loopless eb (h.trans h2.symm)
                    rw [if_neg hne, h1]
                rcases hea_inc with rfl | rfl <;> rcases heb_inc with rfl | rfl
                · have : (⟨u, hu⟩ : {x : V // x ≠ w}) = ⟨m', hm'w⟩ := Subtype.ext (ha_eq.trans hm'_eq.symm)
                  rw [this]
                · exact SimpleGraph.Adj.reachable ⟨none, by simpa [φ] using heaA,
                    Or.inl ⟨Subtype.ext ha_eq.symm, Subtype.ext hm'_eq.symm⟩⟩
                · exact SimpleGraph.Adj.reachable ⟨none, by simpa [φ] using hebA,
                    Or.inr ⟨Subtype.ext hm'_eq.symm, Subtype.ext ha_eq.symm⟩⟩
                · have : (⟨u, hu⟩ : {x : V // x ≠ w}) = ⟨m', hm'w⟩ := Subtype.ext (ha_eq.trans hm'_eq.symm)
                  rw [this]
              exact hstep.trans (ih m' v q'' hm'w hv hq''len)
          · -- Direct edge `(u, m)` not touching `w`!
            rcases hum with ⟨e, heA, heuv⟩
            have he_n12 : e ≠ e₁ ∧ e ≠ e₂ := by
              have hni : ¬ (G.u e = w ∨ G.v e = w) := by
                rintro (h | h) <;> rcases heuv with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hu (h1.symm.trans h)
                · exact hmw (h1.symm.trans h)
                · exact hmw (h2.symm.trans h)
                · exact hu (h2.symm.trans h)
              have := mt (hinc e).mpr hni
              tauto
            have hadj' : (G'.toSimpleGraph (φ A)).Adj ⟨u, hu⟩ ⟨m, hmw⟩ :=
              ⟨some ⟨e, he_n12⟩, by simpa [φ] using heA, by
                rcases heuv with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
                · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
            exact hadj'.reachable.trans (ih m v q' hmw hv hq'len)
  -- Pointwise `cPlus` preservation: `G.cPlus A = G'.cPlus (φ A)`.
  have hcPlus_eq : ∀ A ∈ G.coset ∅, G.cPlus A = G'.cPlus (φ A) := by
    intro A hA
    rw [G.cPlus_eq_card_nonemptyComps, G'.cPlus_eq_card_nonemptyComps]
    let f : (G'.toSimpleGraph (φ A)).ConnectedComponent →
        (G.toSimpleGraph A).ConnectedComponent :=
      Quot.lift (fun x => (G.toSimpleGraph A).connectedComponentMk x.1)
        (fun _ _ h => SimpleGraph.ConnectedComponent.eq.mpr ((hreach_iff A hA _ _).mp h))
    symm
    apply Finset.card_bij (fun c _ => f c)
    · intro c hc
      simp only [nonemptyComps, mem_filter, mem_univ, true_and] at hc ⊢
      obtain ⟨x, rfl, hpos⟩ := hc
      exact ⟨x.1, rfl, by rwa [← hdeg_eq A hA x]⟩
    · intro c₁ _ c₂ _ h
      obtain ⟨x₁, rfl⟩ := c₁.exists_rep
      obtain ⟨x₂, rfl⟩ := c₂.exists_rep
      exact SimpleGraph.ConnectedComponent.eq.mpr
        ((hreach_iff A hA x₁ x₂).mpr (SimpleGraph.ConnectedComponent.exact h))
    · intro d hd
      simp only [nonemptyComps, mem_filter, mem_univ, true_and] at hd
      obtain ⟨v, rfl, hpos⟩ := hd
      by_cases hvw : v = w
      · rw [hvw] at hpos ⊢
        -- `deg_A(w) > 0` forces `e₁ ∈ A`, so `w` is adjacent to `y ≠ w`, which also has `deg_A(y) > 0`!
        have he1A : e₁ ∈ A := by
          unfold deg at hpos
          obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
          rw [mem_filter] at he
          rcases (hinc e).mp he.2 with rfl | rfl
          · exact he.1
          · exact (he1_iff_e2 A hA).mpr he.1
        have hadj : (G.toSimpleGraph A).Adj w y := G.adj_otherEnd he1A he1_inc
        have hypos : 0 < G.deg A y := by
          obtain ⟨e, heA, huv⟩ := hadj
          rcases huv with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2 ▸ G.deg_pos_of_mem_edge_right heA
          · exact h1 ▸ G.deg_pos_of_mem_edge_left heA
        refine ⟨(G'.toSimpleGraph (φ A)).connectedComponentMk ⟨y, hyw⟩, ?_,
          SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable⟩
        simp only [nonemptyComps, mem_filter, mem_univ, true_and]
        exact ⟨⟨y, hyw⟩, rfl, by rwa [hdeg_eq A hA ⟨y, hyw⟩]⟩
      · refine ⟨(G'.toSimpleGraph (φ A)).connectedComponentMk ⟨v, hvw⟩, ?_, rfl⟩
        simp only [nonemptyComps, mem_filter, mem_univ, true_and]
        exact ⟨⟨v, hvw⟩, rfl, by rwa [hdeg_eq A hA ⟨v, hvw⟩]⟩
  constructor
  · apply Finset.card_bij (fun A _ => φ A)
    · exact hphi_mem
    · intro A₁ hA₁ A₂ hA₂ h
      rw [← hpsi_phi A₁ hA₁, ← hpsi_phi A₂ hA₂, h]
    · intro B hB; exact ⟨ψ B, hpsi_mem B hB, hphi_psi B⟩
  · apply Finset.sum_bij (fun A _ => φ A)
    · exact hphi_mem
    · intro A₁ hA₁ A₂ hA₂ h
      rw [← hpsi_phi A₁ hA₁, ← hpsi_phi A₂ hA₂, h]
    · intro B hB; exact ⟨ψ B, hpsi_mem B hB, hphi_psi B⟩
    · exact hcPlus_eq

end SuppressDeg2

/-! ### Section 6: Exceptional Edge Replacement (`K_{2,3}` vs `K_3`) -/

section ExceptionalReplacement

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Helper: extract four distinct neighbors of any vertex `v` in a quartic atom. -/
lemma IsQuarticAtom.exists_four_neighbors {H : Multigraph V E} (hH : H.IsQuarticAtom) (v : V) :
    ∃ t₀ t₁ t₂ t₃ : V,
      t₀ ≠ v ∧ t₁ ≠ v ∧ t₂ ≠ v ∧ t₃ ≠ v ∧
      t₀ ≠ t₁ ∧ t₀ ≠ t₂ ∧ t₀ ≠ t₃ ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
      H.neighbors v = {t₀, t₁, t₂, t₃} := by
  have hcard : (H.neighbors v).card = 4 := by
    rw [H.card_neighbors_of_simple hH.simple, hH.reg4]
  have hpos : (H.neighbors v).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t₀, ht₀⟩ := hpos
  have hc3 : ((H.neighbors v).erase t₀).card = 3 := by
    rw [Finset.card_erase_of_mem ht₀, hcard]
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, h3eq⟩ := Finset.card_eq_three.mp hc3
  have ht₀v : t₀ ≠ v := fun h => H.not_mem_neighbors v (h ▸ ht₀)
  have hmem : ∀ w ∈ ({t₁, t₂, t₃} : Finset V), w ≠ t₀ ∧ w ∈ H.neighbors v := by
    intro w hw; rw [← h3eq, mem_erase] at hw; exact hw
  have h01 : t₀ ≠ t₁ := (hmem t₁ (by simp)).1.symm
  have h02 : t₀ ≠ t₂ := (hmem t₂ (by simp)).1.symm
  have h03 : t₀ ≠ t₃ := (hmem t₃ (by simp)).1.symm
  have ht₁v : t₁ ≠ v := fun h => H.not_mem_neighbors v (h ▸ (hmem t₁ (by simp)).2)
  have ht₂v : t₂ ≠ v := fun h => H.not_mem_neighbors v (h ▸ (hmem t₂ (by simp)).2)
  have ht₃v : t₃ ≠ v := fun h => H.not_mem_neighbors v (h ▸ (hmem t₃ (by simp)).2)
  have hN : H.neighbors v = {t₀, t₁, t₂, t₃} := by
    rw [← Finset.insert_erase ht₀, h3eq]
  exact ⟨t₀, t₁, t₂, t₃, ht₀v, ht₁v, ht₂v, ht₃v, h01, h02, h03, h12, h13, h23, hN⟩

/-- Helper: given an adjacent vertex `o ∈ H.neighbors w`, extract the remaining three distinct
neighbors `x, y, z` of `w`. -/
lemma IsQuarticAtom.exists_three_other_neighbors {H : Multigraph V E} (hH : H.IsQuarticAtom)
    {w o : V} (ho : o ∈ H.neighbors w) :
    ∃ x y z : V,
      x ≠ w ∧ y ≠ w ∧ z ≠ w ∧ o ≠ x ∧ o ≠ y ∧ o ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      H.neighbors w = {o, x, y, z} := by
  have hc3 : ((H.neighbors w).erase o).card = 3 := by
    rw [Finset.card_erase_of_mem ho, H.card_neighbors_of_simple hH.simple, hH.reg4]
  obtain ⟨x, y, z, hxy, hxz, hyz, h3eq⟩ := Finset.card_eq_three.mp hc3
  have hmem : ∀ q ∈ ({x, y, z} : Finset V), q ≠ o ∧ q ∈ H.neighbors w := by
    intro q hq; rw [← h3eq, mem_erase] at hq; exact hq
  refine ⟨x, y, z,
    fun h => H.not_mem_neighbors w (h ▸ (hmem x (by simp)).2),
    fun h => H.not_mem_neighbors w (h ▸ (hmem y (by simp)).2),
    fun h => H.not_mem_neighbors w (h ▸ (hmem z (by simp)).2),
    (hmem x (by simp)).1.symm, (hmem y (by simp)).1.symm, (hmem z (by simp)).1.symm,
    hxy, hxz, hyz, ?_⟩
  rw [← Finset.insert_erase ho, h3eq]

/-- Structure of an exceptional edge `e₀ = uv`: if both `u` and `v` have a neighbor sharing
their closed neighborhood (as produced by `smoothing_lemma` when no smoothing is admissible),
then `u` and `v` share three common neighbors `a₀, a₁, a₂`, no two of which are adjacent. -/
lemma exceptional_edge_structure {H : Multigraph V E} (hH : H.IsQuarticAtom)
    (h6 : 6 ≤ Fintype.card V) (e₀ : E)
    (hu_twin : ∃ u' ∈ H.neighbors (H.u e₀), H.closedNeighbors u' = H.closedNeighbors (H.u e₀))
    (hv_twin : ∃ v' ∈ H.neighbors (H.v e₀), H.closedNeighbors v' = H.closedNeighbors (H.v e₀)) :
    let u := H.u e₀
    let v := H.v e₀
    ∃ a₀ a₁ a₂ : V,
      a₀ ≠ u ∧ a₁ ≠ u ∧ a₂ ≠ u ∧ a₀ ≠ v ∧ a₁ ≠ v ∧ a₂ ≠ v ∧
      a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₁ ≠ a₂ ∧
      H.neighbors u = {v, a₀, a₁, a₂} ∧
      H.neighbors v = {u, a₀, a₁, a₂} ∧
      ¬ H.Adj a₀ a₁ ∧ ¬ H.Adj a₀ a₂ ∧ ¬ H.Adj a₁ a₂ := by
  intro u v
  have huv : u ≠ v := H.loopless e₀
  have hadj_uv : H.Adj u v := ⟨e₀, mem_univ e₀, Or.inl ⟨rfl, rfl⟩⟩
  have hv_Nu : v ∈ H.neighbors u := mem_filter.mpr ⟨mem_univ _, hadj_uv⟩
  have hu_Nv : u ∈ H.neighbors v := mem_filter.mpr ⟨mem_univ _, hadj_uv.symm⟩
  obtain ⟨u', hu'N, hu'eq⟩ := hu_twin
  obtain ⟨v', hv'N, hv'eq⟩ := hv_twin
  have hNuv : H.closedNeighbors u = H.closedNeighbors v := by
    by_cases h1 : u' = v
    · rw [← hu'eq, h1]
    · by_cases h2 : v' = u
      · rw [← hv'eq, h2]
      · by_cases h3 : u' = v'
        · rw [← hu'eq, h3, hv'eq]
        · exfalso
          have hu'u : u' ≠ u := fun h => H.not_mem_neighbors (H.u e₀) (by rw [h] at hu'N; exact hu'N)
          have hv'v : v' ≠ v := fun h => H.not_mem_neighbors (H.v e₀) (by rw [h] at hv'N; exact hv'N)
          -- `{u, u', v, v'}` forms a `K_4`, contradicting `hH.no_K4`!
          have hu'v : H.Adj u' v := by
            have : v ∈ H.closedNeighbors u' := by rw [hu'eq]; exact mem_insert_of_mem hv_Nu
            rcases mem_insert.mp this with h | h
            · exact absurd h.symm h1
            · exact (mem_filter.mp h).2
          have hv'u : H.Adj v' u := by
            have : u ∈ H.closedNeighbors v' := by rw [hv'eq]; exact mem_insert_of_mem hu_Nv
            rcases mem_insert.mp this with h | h
            · exact absurd h.symm h2
            · exact (mem_filter.mp h).2
          have hv'u' : H.Adj v' u' := by
            have hu'Nv : u' ∈ H.neighbors v := mem_filter.mpr ⟨mem_univ _, hu'v.symm⟩
            have : u' ∈ H.closedNeighbors v' := by rw [hv'eq]; exact mem_insert_of_mem hu'Nv
            rcases mem_insert.mp this with h | h
            · exact absurd h h3
            · exact (mem_filter.mp h).2
          have huu' : H.Adj u u' := (mem_filter.mp hu'N).2
          have hvv' : H.Adj v v' := (mem_filter.mp hv'N).2
          let S : Finset V := {u, u', v, v'}
          have hScard : S.card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [Ne.symm hu'u, huv, Ne.symm h2]),
                Finset.card_insert_of_notMem (by simp [h1, h3]),
                Finset.card_pair (Ne.symm hv'v)]
          apply hH.no_K4 h6 S hScard
          intro x hx y hy hxy
          simp only [S, mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
          all_goals first
            | exact absurd rfl hxy | exact huu' | exact hadj_uv | exact hv'u.symm
            | exact huu'.symm | exact hu'v | exact hv'u'.symm | exact hadj_uv.symm
            | exact hu'v.symm | exact hvv' | exact hv'u | exact hv'u' | exact hvv'.symm
  obtain ⟨a₀, a₁, a₂, ha0u, ha1u, ha2u, hv0, hv1, hv2, h01, h02, h12, hNu⟩ :=
    hH.exists_three_other_neighbors hv_Nu
  have hNv : H.neighbors v = {u, a₀, a₁, a₂} := by
    ext w
    have hw_closed : w ∈ H.closedNeighbors v ↔ w ∈ H.closedNeighbors u := by rw [hNuv]
    simp only [closedNeighbors, hNu, mem_insert, mem_singleton] at hw_closed ⊢
    by_cases hwv : w = v
    · subst hwv
      simp [H.not_mem_neighbors v, huv.symm, hv0, hv1, hv2]
    · constructor
      · intro hw; have := hw_closed.mp (Or.inr hw); tauto
      · intro hor
        have := hw_closed.mpr (by tauto)
        exact this.resolve_left hwv
  have hno_adj : ∀ x y : V, x ≠ y → x ∈ ({a₀, a₁, a₂} : Finset V) → y ∈ ({a₀, a₁, a₂} : Finset V) →
      ¬ H.Adj x y := by
    intro x y hxy hx hy hadj_xy
    have hxu : x ≠ u := by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hxv : x ≠ v := by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
    have hyu : y ≠ u := by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> assumption
    have hyv : y ≠ v := by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
    have hux_mem : x ∈ H.neighbors u := by rw [hNu]; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    have huy_mem : y ∈ H.neighbors u := by rw [hNu]; simp only [mem_insert, mem_singleton] at hy ⊢; tauto
    have hvx_mem : x ∈ H.neighbors v := by rw [hNv]; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    have hvy_mem : y ∈ H.neighbors v := by rw [hNv]; simp only [mem_insert, mem_singleton] at hy ⊢; tauto
    have hux : H.Adj u x := (mem_filter.mp hux_mem).2
    have huy : H.Adj u y := (mem_filter.mp huy_mem).2
    have hvx : H.Adj v x := (mem_filter.mp hvx_mem).2
    have hvy : H.Adj v y := (mem_filter.mp hvy_mem).2
    let S : Finset V := {u, v, x, y}
    have hScard : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hxu.symm, hyu.symm]),
          Finset.card_insert_of_notMem (by simp [hxv.symm, hyv.symm]),
          Finset.card_pair hxy]
    apply hH.no_K4 h6 S hScard
    intro p hp q hq hpq
    simp only [S, mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hpq | exact hadj_uv | exact hux | exact huy
      | exact hadj_uv.symm | exact hvx | exact hvy | exact hux.symm
      | exact hvx.symm | exact hadj_xy | exact huy.symm | exact hvy.symm | exact hadj_xy.symm
  exact ⟨a₀, a₁, a₂, ha0u, ha1u, ha2u, hv0.symm, hv1.symm, hv2.symm, h01, h02, h12, hNu, hNv,
    hno_adj a₀ a₁ h01 (by simp) (by simp),
    hno_adj a₀ a₂ h02 (by simp) (by simp),
    hno_adj a₁ a₂ h12 (by simp) (by simp)⟩

/-- Abstract exterior + `K_3` gadget graph on vertex type `V'` with edge type `E_M ⊕ Fin 3`. -/
def attachK3 {V' E_M : Type*} (M : Multigraph V' E_M) (a : Fin 3 → V')
    (ha_inj : Function.Injective a) : Multigraph V' (E_M ⊕ Fin 3) where
  u e := match e with
    | Sum.inl em => M.u em
    | Sum.inr k => a (gadgetK3.u k)
  v e := match e with
    | Sum.inl em => M.v em
    | Sum.inr k => a (gadgetK3.v k)
  loopless e := by
    cases e with
    | inl em => exact M.loopless em
    | inr k => intro h; exact gadgetK3.loopless k (ha_inj h)

/-- Helper map embedding `Fin 5` (3 tips + 2 internal vertices) into `V' ⊕ Fin 2`. -/
def embedK23Vert {V' : Type*} (a : Fin 3 → V') (x : Fin 5) : V' ⊕ Fin 2 :=
  if h : x.val < 3 then Sum.inl (a ⟨x.val, h⟩) else Sum.inr ⟨x.val - 3, by omega⟩

lemma embedK23Vert_inj {V' : Type*} {a : Fin 3 → V'} (ha_inj : Function.Injective a) :
    Function.Injective (embedK23Vert a) := by
  intro x y h
  unfold embedK23Vert at h
  by_cases hx : x.val < 3 <;> by_cases hy : y.val < 3
  · rw [dif_pos hx, dif_pos hy] at h
    have h1 := ha_inj (Sum.inl.inj h)
    exact Fin.ext (congrArg (Fin.val (n := 3)) h1)
  · rw [dif_pos hx, dif_neg hy] at h; simp at h
  · rw [dif_neg hx, dif_pos hy] at h; simp at h
  · rw [dif_neg hx, dif_neg hy] at h
    have hsub : x.val - 3 = y.val - 3 := congrArg (Fin.val (n := 2)) (Sum.inr.inj h)
    exact Fin.ext (by omega)

lemma embedK23Vert_eq_inl {V' : Type*} {a : Fin 3 → V'} {p : Fin 5} {x : V'}
    (h : embedK23Vert a p = Sum.inl x) :
    ∃ hp : p.val < 3, x = a ⟨p.val, hp⟩ := by
  unfold embedK23Vert at h
  by_cases hp : p.val < 3
  · rw [dif_pos hp] at h
    exact ⟨hp, (Sum.inl.inj h).symm⟩
  · rw [dif_neg hp] at h
    simp at h

/-- Abstract exterior + `K_{2,3}` gadget graph on vertex type `V' ⊕ Fin 2` with edge type `E_M ⊕ Fin 6`. -/
def attachK23 {V' E_M : Type*} (M : Multigraph V' E_M) (a : Fin 3 → V')
    (ha_inj : Function.Injective a) : Multigraph (V' ⊕ Fin 2) (E_M ⊕ Fin 6) where
  u e := match e with
    | Sum.inl em => Sum.inl (M.u em)
    | Sum.inr k => embedK23Vert a (gadgetK23.u k)
  v e := match e with
    | Sum.inl em => Sum.inl (M.v em)
    | Sum.inr k => embedK23Vert a (gadgetK23.v k)
  loopless e := by
    cases e with
    | inl em => intro h; exact M.loopless em (Sum.inl.inj h)
    | inr k => intro h; exact gadgetK23.loopless k (embedK23Vert_inj ha_inj h)

section AbstractK23Comparison

variable {V' E_M : Type*} [Fintype V'] [Fintype E_M] [DecidableEq V'] [DecidableEq E_M]

/-- Helper: splitting a `Finset (E_M ⊕ E_G)` into its `E_M` and `E_G` parts. -/
private def leftPart {E_G : Type*} [Fintype E_G] [DecidableEq E_G]
    (B : Finset (E_M ⊕ E_G)) : Finset E_M :=
  Finset.univ.filter fun e => Sum.inl e ∈ B

private def rightPart {E_G : Type*} [Fintype E_G] [DecidableEq E_G]
    (B : Finset (E_M ⊕ E_G)) : Finset E_G :=
  Finset.univ.filter fun k => Sum.inr k ∈ B

private def combineSum {E_G : Type*} [DecidableEq E_G]
    (Z : Finset E_M) (J : Finset E_G) : Finset (E_M ⊕ E_G) :=
  Z.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ J.map ⟨Sum.inr, Sum.inr_injective⟩

private lemma leftPart_combineSum {E_G : Type*} [Fintype E_G] [DecidableEq E_G]
    (Z : Finset E_M) (J : Finset E_G) : leftPart (combineSum Z J) = Z := by
  ext e; simp [leftPart, combineSum]

private lemma rightPart_combineSum {E_G : Type*} [Fintype E_G] [DecidableEq E_G]
    (Z : Finset E_M) (J : Finset E_G) : rightPart (combineSum Z J) = J := by
  ext k; simp [rightPart, combineSum]

private lemma combineSum_parts {E_G : Type*} [Fintype E_G] [DecidableEq E_G]
    (B : Finset (E_M ⊕ E_G)) : combineSum (leftPart B) (rightPart B) = B := by
  ext e; cases e <;> simp [combineSum, leftPart, rightPart]

set_option maxHeartbeats 1200000 in
/-- Abstract exterior-gadget comparison theorem (`K_{2,3}` vs `K_3`):
Given an exterior multigraph `M` on `V'` with 3 distinct tips `a 0, a 1, a 2` and 6 distinct
port edges `port : Fin 6 → E_M` (with `port p` joining `a (p / 2)` to `R' = V' \ {a 0, a 1, a 2}`,
no edges between tips, and `M[R']` connected):
1. `|(attachK23 M a).coset ∅| = 2 * |(attachK3 M a).coset ∅|` and `0 < |(attachK3 M a).coset ∅|`;
2. `16 * ∑ A ∈ (attachK23 M a).coset ∅, c_+(A) ≤ 32 * ∑ B ∈ (attachK3 M a).coset ∅, c_+(B) + |(attachK23 M a).coset ∅|`. -/
theorem K23_vs_K3_exterior_bound (M : Multigraph V' E_M) (a : Fin 3 → V')
    (ha_inj : Function.Injective a) (port : Fin 6 → E_M) (hport_inj : Function.Injective port)
    (hport_end : ∀ p : Fin 6,
      (M.u (port p) = a ⟨p.val / 2, by omega⟩ ∧ M.v (port p) ∉ ({a 0, a 1, a 2} : Finset V')) ∨
      (M.v (port p) = a ⟨p.val / 2, by omega⟩ ∧ M.u (port p) ∉ ({a 0, a 1, a 2} : Finset V')))
    (honly_ports : ∀ e : E_M, (M.u e ∈ ({a 0, a 1, a 2} : Finset V') ∨ M.v e ∈ ({a 0, a 1, a 2} : Finset V')) →
      ∃ p : Fin 6, port p = e)
    (hRconn : ∀ r₁ ∈ Finset.univ \ ({a 0, a 1, a 2} : Finset V'),
              ∀ r₂ ∈ Finset.univ \ ({a 0, a 1, a 2} : Finset V'),
              (M.toSimpleGraph (M.edgesIn (Finset.univ \ ({a 0, a 1, a 2} : Finset V')))).Reachable r₁ r₂) :
    let G3 := attachK3 M a ha_inj
    let G23 := attachK23 M a ha_inj
    (G23.coset ∅).card = 2 * (G3.coset ∅).card ∧
    0 < (G3.coset ∅).card ∧
    16 * (∑ A ∈ G23.coset ∅, G23.cPlus A) ≤
      32 * (∑ B ∈ G3.coset ∅, G3.cPlus B) + (G23.coset ∅).card := by
  intro G3 G23
  let tips : Finset V' := {a 0, a 1, a 2}
  have ha_mem_tips : ∀ i : Fin 3, a i ∈ tips := fun i => by fin_cases i <;> simp [tips]
  let R' : Finset V' := Finset.univ \ tips
  let portSet : Finset E_M := Finset.univ.image port
  have ha_mem_tips : ∀ i : Fin 3, a i ∈ tips := fun i => by fin_cases i <;> simp [tips]
  have hmem_tips_iff : ∀ x : V', x ∈ tips ↔ ∃ i : Fin 3, a i = x := by
    intro x; simp only [tips, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  -- Port pattern extracted from `Z : Finset E_M`.
  let portPat : Finset E_M → Finset (Fin 6) := fun Z => Finset.univ.filter fun p => port p ∈ Z
  -- Degree of `a i` in `(M, Z)` equals `portCount (portPat Z) i`!
  have hdegM_tip : ∀ (Z : Finset E_M) (i : Fin 3), M.deg Z (a i) = portCount (portPat Z) i := by
    intro Z i
    unfold deg portCount portPat
    symm
    apply Finset.card_bij (fun p _ => port p)
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine mem_filter.mpr ⟨hp.1, ?_⟩
      have hi : (⟨p.val / 2, by omega⟩ : Fin 3) = i := Fin.ext hp.2
      rcases hport_end p with ⟨hu, _⟩ | ⟨hv, _⟩
      · exact Or.inl (hu.trans (congrArg a hi))
      · exact Or.inr (hv.trans (congrArg a hi))
    · intro _ _ _ _ h; exact hport_inj h
    · intro e he
      rw [mem_filter] at he
      have he_tip : M.u e ∈ tips ∨ M.v e ∈ tips := by
        rcases he.2 with h | h <;> [exact Or.inl (h ▸ ha_mem_tips i); exact Or.inr (h ▸ ha_mem_tips i)]
      obtain ⟨p, rfl⟩ := honly_ports e he_tip
      refine ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he.1⟩, ?_⟩, rfl⟩
      rcases hport_end p with ⟨hu, hv_not⟩ | ⟨hv, hu_not⟩
      · rcases he.2 with h1 | h2
        · exact congrArg Fin.val (ha_inj (hu.symm.trans h1))
        · exact absurd (h2 ▸ ha_mem_tips i) hv_not
      · rcases he.2 with h1 | h2
        · exact absurd (h1 ▸ ha_mem_tips i) hu_not
        · exact congrArg Fin.val (ha_inj (hv.symm.trans h2))
  -- Exterior configurations `SigM`: even degree at every `r ∈ R'`.
  let SigM : Finset (Finset E_M) := Finset.univ.filter fun Z => ∀ r ∈ R', Even (M.deg Z r)
  -- For every `Z ∈ SigM`, `portPat Z ∈ evenPortPatterns`!
  have hpat_even : ∀ Z ∈ SigM, portPat Z ∈ evenPortPatterns := by
    intro Z hZ
    simp only [SigM, mem_filter, mem_univ, true_and] at hZ
    simp only [evenPortPatterns, mem_filter, mem_univ, true_and]
    -- `portPat Z` has cardinality `∑ i : Fin 3, portCount (portPat Z) i = ∑ i, M.deg Z (a i)`.
    -- By handshaking on `M`, `∑ x : V', M.deg Z x` is even, and all `r ∈ R'` have even degree!
    have hsum_all : Even (∑ x : V', M.deg Z x) := by
      have hh := M.handshake_subset Z Finset.univ
      have hcut0 : Z ∩ M.edgesCut Finset.univ = ∅ := by
        ext e; simp [edgesCut]
      rw [hcut0, card_empty, add_zero] at hh
      exact ⟨(Z ∩ M.edgesIn Finset.univ).card, by omega⟩
    have hsplit : ∑ x : V', M.deg Z x = (∑ x ∈ tips, M.deg Z x) + (∑ r ∈ R', M.deg Z r) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff (s := tips) (t := Finset.univ))]
      congr 1; ext x; simp [R']
    have hsum_R : Even (∑ r ∈ R', M.deg Z r) := by
      suffices ∀ s : Finset V', (∀ r ∈ s, Even (M.deg Z r)) → Even (∑ r ∈ s, M.deg Z r) from
        this R' hZ
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert r s hr ih =>
        rw [Finset.sum_insert hr]
        exact (hs r (mem_insert_self r s)).add (ih (fun x hx => hs x (mem_insert_of_mem hx)))
    have hsum_tips : Even (∑ x ∈ tips, M.deg Z x) := by
      rcases hsum_all with ⟨k, hk⟩; rcases hsum_R with ⟨l, hl⟩
      exact ⟨k - l, by omega⟩
    have hcard_eq : (portPat Z).card = ∑ x ∈ tips, M.deg Z x := by
      have htips_eq : ∑ x ∈ tips, M.deg Z x = ∑ i : Fin 3, M.deg Z (a i) := by
        symm
        apply Finset.sum_bij (fun i _ => a i)
        · intro i _; exact ha_mem_tips i
        · intro _ _ _ _ h; exact ha_inj h
        · intro x hx; obtain ⟨i, rfl⟩ := (hmem_tips_iff x).mp hx; exact ⟨i, mem_univ i, rfl⟩
        · intro _ _; rfl
      rw [htips_eq]
      have hpc : ∑ i : Fin 3, M.deg Z (a i) = ∑ i : Fin 3, portCount (portPat Z) i :=
        Finset.sum_congr rfl fun i _ => hdegM_tip Z i
      rw [hpc]
      unfold portCount
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        constructor
        · intro hp; exact ⟨⟨p.val / 2, by omega⟩, hp, rfl⟩
        · rintro ⟨_, hp, _⟩; exact hp
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        exact hij (Fin.ext ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2))
    rwa [hcard_eq]
  -- Fiber uniformity: for every `P ∈ evenPortPatterns`, `|{Z ∈ SigM : portPat Z = P}| = |(M.cosetIn (M.edgesIn R') ∅)|`!
  let E_R : Finset E_M := M.edgesIn R'
  let N_R : ℕ := (M.cosetIn E_R ∅).card
  have hNR_pos : 0 < N_R :=
    Finset.card_pos.mpr ⟨∅, by simp [cosetIn, coset, boundary_empty]⟩
  have hE_M_part : ∀ e : E_M, e ∈ E_R ↔ e ∉ portSet := by
    intro e
    simp only [E_R, edgesIn, R', portSet, mem_filter, mem_univ, true_and, mem_sdiff, mem_image,
      not_exists]
    constructor
    · rintro ⟨hu, hv⟩ p rfl
      rcases hport_end p with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hu (h1 ▸ ha_mem_tips _)
      · exact hv (h2 ▸ ha_mem_tips _)
    · intro hnot
      constructor
      · intro hu; obtain ⟨p, hp⟩ := honly_ports e (Or.inl hu); exact hnot p hp
      · intro hv; obtain ⟨p, hp⟩ := honly_ports e (Or.inr hv); exact hnot p hp
  have hfiber_card : ∀ P ∈ evenPortPatterns,
      (SigM.filter fun Z => portPat Z = P).card = N_R := by
    intro P hP
    let P_edges : Finset E_M := P.image port
    let T_P : Finset V' := M.boundary P_edges ∩ R'
    -- `T_P` has even cardinality because `P` has even cardinality and each `port p` has 1 end in `tips` and 1 end in `R'`!
    have hTP_even : Even T_P.card := by
      have hPev : Even P.card := (mem_filter.mp hP).2
      have hP_card : P_edges.card = P.card := Finset.card_image_of_injective P hport_inj
      have hdeg_R_sum : ∑ r ∈ R', M.deg P_edges r = P.card := by
        have hsum_port : ∀ p ∈ P, ∑ r ∈ R', (if M.u (port p) = r ∨ M.v (port p) = r then 1 else 0) = 1 := by
          intro p _
          rcases hport_end p with ⟨hu, hv_not⟩ | ⟨hv, hu_not⟩
          · have hvR : M.v (port p) ∈ R' := mem_sdiff.mpr ⟨mem_univ _, hv_not⟩
            have huR : M.u (port p) ∉ R' := fun h => (mem_sdiff.mp h).2 (hu ▸ ha_mem_tips _)
            rw [Finset.sum_eq_single (M.v (port p))]
            · simp
            · intro r hr hne
              have : ¬ (M.u (port p) = r ∨ M.v (port p) = r) := by
                rintro (h1 | h2); exact huR (h1 ▸ hr); exact hne h2.symm
              simp [this]
            · intro h; exact absurd hvR h
          · have huR : M.u (port p) ∈ R' := mem_sdiff.mpr ⟨mem_univ _, hu_not⟩
            have hvR : M.v (port p) ∉ R' := fun h => (mem_sdiff.mp h).2 (hv ▸ ha_mem_tips _)
            rw [Finset.sum_eq_single (M.u (port p))]
            · simp
            · intro r hr hne
              have : ¬ (M.u (port p) = r ∨ M.v (port p) = r) := by
                rintro (h1 | h2); exact hne h1.symm; exact hvR (h2 ▸ hr)
              simp [this]
            · intro h; exact absurd huR h
        calc ∑ r ∈ R', M.deg P_edges r
            = ∑ r ∈ R', ∑ e ∈ P_edges, if M.u e = r ∨ M.v e = r then 1 else 0 := by
              apply Finset.sum_congr rfl; intro r _; unfold deg; rw [Finset.card_filter]
          _ = ∑ e ∈ P_edges, ∑ r ∈ R', if M.u e = r ∨ M.v e = r then 1 else 0 := Finset.sum_comm
          _ = ∑ p ∈ P, ∑ r ∈ R', if M.u (port p) = r ∨ M.v (port p) = r then 1 else 0 := by
              rw [Finset.sum_image (fun x _ y _ h => hport_inj h)]
          _ = ∑ _p ∈ P, 1 := Finset.sum_congr rfl hsum_port
          _ = P.card := by simp
      have hTP_mod : T_P.card % 2 = (∑ r ∈ R', M.deg P_edges r) % 2 := by
        rw [Finset.sum_nat_mod]
        have h1 : T_P.card = ∑ r ∈ R', M.deg P_edges r % 2 := by
          have hTfilt : T_P = R'.filter fun r => M.deg P_edges r % 2 = 1 := by
            ext r; simp only [T_P, mem_inter, mem_boundary, Nat.odd_iff, mem_filter]; tauto
          rw [hTfilt, Finset.card_filter]
          apply Finset.sum_congr rfl
          intro r _
          have := Nat.mod_two_eq_zero_or_one (M.deg P_edges r)
          rcases this with h | h <;> simp [h]
        rw [h1]
      rw [Nat.even_iff, hTP_mod, hdeg_R_sum]
      exact Nat.even_iff.mp hPev
    -- Since `M[R']` is connected and `T_P ⊆ R'` has even cardinality, `M.cosetIn E_R T_P` is nonempty!
    have hex_ZR : (M.cosetIn E_R T_P).Nonempty := by
      rw [M.exists_mem_cosetIn_iff E_R T_P]
      intro c
      -- Either `c` meets `R'` (in which case all of `R'` is in `c`, so `T_P ∩ comp(c) = T_P` is even!),
      -- or `c` is disjoint from `R'` (so `T_P ∩ comp(c) = ∅` is even!).
      let Cset : Finset V' := Finset.univ.filter fun v => (M.toSimpleGraph E_R).connectedComponentMk v = c
      by_cases hhit : ∃ r ∈ R', r ∈ Cset
      · obtain ⟨r₀, hr₀R, hr₀C⟩ := hhit
        have hsub : T_P ⊆ Cset := by
          intro r hr
          have hrR : r ∈ R' := (mem_inter.mp hr).2
          have hreach := hRconn r₀ hr₀R r hrR
          simp only [Cset, mem_filter, mem_univ, true_and] at hr₀C ⊢
          exact (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans hr₀C
        have hinter : T_P ∩ Cset = T_P := Finset.inter_eq_left.mpr hsub
        have hfilt : T_P.filter (fun v => (M.toSimpleGraph E_R).connectedComponentMk v = c) = T_P := by
          ext v; simp only [mem_filter]
          exact ⟨fun h => h.1, fun hv => ⟨hv, (mem_filter.mp (hsub hv)).2⟩⟩
        rw [hfilt]; exact hTP_even
      · push Not at hhit
        have hfilt : T_P.filter (fun v => (M.toSimpleGraph E_R).connectedComponentMk v = c) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hv hmk
          exact hhit v (mem_inter.mp hv).2 (mem_filter.mpr ⟨mem_univ _, hmk⟩)
        rw [hfilt, card_empty]; exact ⟨0, rfl⟩
    obtain ⟨ZR₀, hZR₀⟩ := hex_ZR
    have hcard_TP : (M.cosetIn E_R T_P).card = N_R := M.cosetIn_card_eq_of_mem hZR₀
    rw [← hcard_TP]
    -- Biject `{Z ∈ SigM : portPat Z = P}` with `M.cosetIn E_R T_P` via `Z ↦ Z ∩ E_R`!
    apply Finset.card_bij (fun Z _ => Z ∩ E_R)
    · intro Z hZ
      simp only [SigM, mem_filter, mem_univ, true_and] at hZ
      have hZ_split : Z = (Z ∩ E_R) ∪ P_edges := by
        ext e
        simp only [mem_union, mem_inter, P_edges, mem_image]
        by_cases he : e ∈ E_R
        · simp [he]
          intro p _ hpe; exact absurd (hpe ▸ mem_image_of_mem port (mem_univ p)) ((hE_M_part e).mp he)
        · have heP : e ∈ portSet := by have := (hE_M_part e).not.mp he; push Not at this; exact this
          rcases mem_image.mp heP with ⟨p, _, rfl⟩
          simp only [he, and_false, false_or]
          constructor
          · intro hpZ
            refine ⟨p, ?_, rfl⟩
            rw [← hZ.2]; exact mem_filter.mpr ⟨mem_univ _, hpZ⟩
          · rintro ⟨q, hqP, hqp⟩
            rw [← hZ.2] at hqP
            have hqZ := (mem_filter.mp hqP).2
            rwa [hport_inj hqp] at hqZ
      have hdisj : Disjoint (Z ∩ E_R) P_edges := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases mem_image.mp he2 with ⟨p, _, rfl⟩
        exact (hE_M_part (port p)).mp (mem_inter.mp he1).2 (mem_image_of_mem port (mem_univ p))
      have hbd_sub : M.boundary (Z ∩ E_R) ⊆ R' :=
        M.boundary_subset_of_subset_edgesIn Finset.inter_subset_right
      have hbd_eq : M.boundary (Z ∩ E_R) = T_P := by
        have hsd : Z = symmDiff (Z ∩ E_R) P_edges :=
          hZ_split.trans (union_eq_symmDiff_of_disjoint hdisj)
        have hbdZ := M.boundary_symmDiff (Z ∩ E_R) P_edges
        rw [← hsd] at hbdZ
        ext v
        by_cases hv : v ∈ R'
        · have hvZ : v ∉ M.boundary Z := by
            rw [M.mem_boundary]; exact Nat.not_odd_iff_even.mpr (hZ.1 v hv)
          rw [hbdZ, mem_symmDiff] at hvZ
          simp only [T_P, mem_inter, hv, and_true]
          tauto
        · have h1 : v ∉ M.boundary (Z ∩ E_R) := fun h => hv (hbd_sub h)
          have h2 : v ∉ T_P := fun h => hv (mem_inter.mp h).2
          tauto
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hbd_eq⟩, Finset.inter_subset_right⟩
    · intro Z₁ hZ₁ Z₂ hZ₂ heq
      have h1 := (mem_filter.mp hZ₁).2
      have h2 := (mem_filter.mp hZ₂).2
      ext e
      by_cases he : e ∈ E_R
      · have := Finset.ext_iff.mp heq e
        simpa [he] using this
      · have heP : e ∈ portSet := by have := (hE_M_part e).not.mp he; push Not at this; exact this
        rcases mem_image.mp heP with ⟨p, _, rfl⟩
        have hp1 : port p ∈ Z₁ ↔ p ∈ P := by rw [← h1]; simp [portPat]
        have hp2 : port p ∈ Z₂ ↔ p ∈ P := by rw [← h2]; simp [portPat]
        rw [hp1, hp2]
    · intro ZR hZR
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hZR
      have hdisj : Disjoint ZR P_edges := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases mem_image.mp he2 with ⟨p, _, rfl⟩
        exact (hE_M_part (port p)).mp (hZR.2 he1) (mem_image_of_mem port (mem_univ p))
      let Z := ZR ∪ P_edges
      refine ⟨Z, ?_, ?_⟩
      · simp only [SigM, mem_filter, mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro r hr
          have hsd : Z = symmDiff ZR P_edges := union_eq_symmDiff_of_disjoint hdisj
          rw [← Nat.not_odd_iff_even, ← M.mem_boundary, hsd, M.boundary_symmDiff, hZR.1, mem_symmDiff]
          simp [T_P, hr]
        · ext p
          simp only [portPat, Z, P_edges, mem_filter, mem_univ, true_and, mem_union, mem_image]
          constructor
          · rintro (hpZR | ⟨q, hqP, hqp⟩)
            · exact absurd (mem_image_of_mem port (mem_univ p)) ((hE_M_part (port p)).mp (hZR.2 hpZR))
            · rwa [← hport_inj hqp]
          · intro hpP; exact Or.inr ⟨p, hpP, rfl⟩
      · ext e
        simp only [Z, mem_inter, mem_union, P_edges, mem_image]
        constructor
        · rintro ⟨heZR | ⟨p, _, rfl⟩, heER⟩
          · exact heZR
          · exact absurd (mem_image_of_mem port (mem_univ p)) ((hE_M_part (port p)).mp heER)
        · intro heZR; exact ⟨Or.inl heZR, hZR.2 heZR⟩
  -- Total cardinality `|SigM| = 32 * N_R` and `|{Z ∈ SigM : orbit ∉ {o110, o211}}| = 8 * N_R`!
  have hcard_Sig : SigM.card = 32 * N_R := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := portPat) (s := SigM) (t := evenPortPatterns) hpat_even
    rw [hfib, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul,
        evenPortPatterns_orbit_counts.1]
  let badPats : Finset (Finset (Fin 6)) :=
    evenPortPatterns.filter fun P => ¬ (portOrbit P = .o110 ∨ portOrbit P = .o211)
  have hbadPats_card : badPats.card = 8 := by
    have hcard_eq : badPats.card = ∑ P ∈ evenPortPatterns,
        if portOrbit P = .o110 ∨ portOrbit P = .o211 then (0 : ℕ) else 1 := by
      unfold badPats; rw [Finset.card_filter]
      apply Finset.sum_congr rfl; intro P _
      by_cases h : portOrbit P = .o110 ∨ portOrbit P = .o211 <;> simp [h]
    rw [hcard_eq, sum_bad_evenPortPatterns]
  have hsum_bad : (∑ Z ∈ SigM, if portOrbit (portPat Z) = .o110 ∨ portOrbit (portPat Z) = .o211 then 0 else 1) =
      8 * N_R := by
    have h1 : (∑ Z ∈ SigM, if portOrbit (portPat Z) = .o110 ∨ portOrbit (portPat Z) = .o211 then 0 else 1) =
        (SigM.filter fun Z => ¬ (portOrbit (portPat Z) = .o110 ∨ portOrbit (portPat Z) = .o211)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl; intro Z _
      by_cases h : portOrbit (portPat Z) = .o110 ∨ portOrbit (portPat Z) = .o211 <;> simp [h]
    rw [h1]
    have hmaps : ∀ Z ∈ SigM.filter (fun Z => ¬ (portOrbit (portPat Z) = .o110 ∨ portOrbit (portPat Z) = .o211)),
        portPat Z ∈ badPats := by
      intro Z hZ; rw [mem_filter] at hZ
      exact mem_filter.mpr ⟨hpat_even Z hZ.1, hZ.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfeq : ∀ P ∈ badPats,
        ((SigM.filter fun Z => ¬ (portOrbit (portPat Z) = .o110 ∨ portOrbit (portPat Z) = .o211)).filter
          fun Z => portPat Z = P).card = N_R := by
      intro P hP
      have hsub : ((SigM.filter fun Z => ¬ (portOrbit (portPat Z) = .o110 ∨ portOrbit (portPat Z) = .o211)).filter
          fun Z => portPat Z = P) = SigM.filter fun Z => portPat Z = P := by
        ext Z; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.symm ▸ (mem_filter.mp hP).2⟩, h2⟩
      rw [hsub]
      exact hfiber_card P (mem_filter.mp hP).1
    rw [Finset.sum_congr rfl hfeq, Finset.sum_const, smul_eq_mul, hbadPats_card]
  -- Degree splitting for `G3` and `G23` on `combineSum Z J`!
  have hdeg_G3 : ∀ (Z : Finset E_M) (J : Finset (Fin 3)) (x : V'),
      G3.deg (combineSum Z J) x = M.deg Z x +
        (if h : ∃ i : Fin 3, a i = x then gadgetK3.deg J (Classical.choose h) else 0) := by
    intro Z J x
    unfold deg
    have hdisj : Disjoint ((Z.map ⟨Sum.inl, Sum.inl_injective⟩).filter fun e => G3.u e = x ∨ G3.v e = x)
        ((J.map ⟨Sum.inr, Sum.inr_injective⟩).filter fun e => G3.u e = x ∨ G3.v e = x) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases mem_map.mp (mem_filter.mp h1).1 with ⟨_, _, rfl⟩
      rcases mem_map.mp (mem_filter.mp h2).1 with ⟨_, _, h⟩
      simp at h
    rw [combineSum, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
    congr 1
    · symm
      apply Finset.card_bij (fun em _ => Sum.inl em)
      · intro em hem; rw [mem_filter] at hem
        exact mem_filter.mpr ⟨mem_map.mpr ⟨em, hem.1, rfl⟩, hem.2⟩
      · intro _ _ _ _ h; exact Sum.inl.inj h
      · intro e he
        rcases mem_map.mp (mem_filter.mp he).1 with ⟨em, hem, rfl⟩
        exact ⟨em, mem_filter.mpr ⟨hem, (mem_filter.mp he).2⟩, rfl⟩
    · split_ifs with hx
      · let i := Classical.choose hx
        have hi : a i = x := Classical.choose_spec hx
        symm
        apply Finset.card_bij (fun k _ => Sum.inr k)
        · intro k hk
          rw [mem_filter] at hk
          refine mem_filter.mpr ⟨mem_map.mpr ⟨k, hk.1, rfl⟩, ?_⟩
          simp only [G3, attachK3]
          rcases hk.2 with h1 | h2
          · exact Or.inl (by rw [h1, hi])
          · exact Or.inr (by rw [h2, hi])
        · intro _ _ _ _ h; exact Sum.inr.inj h
        · intro e he
          rcases mem_map.mp (mem_filter.mp he).1 with ⟨k, hk, rfl⟩
          have hinc := (mem_filter.mp he).2
          simp only [G3, attachK3] at hinc
          refine ⟨k, mem_filter.mpr ⟨hk, ?_⟩, rfl⟩
          rcases hinc with h1 | h2
          · exact Or.inl (ha_inj (h1.trans hi.symm))
          · exact Or.inr (ha_inj (h2.trans hi.symm))
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases mem_map.mp (mem_filter.mp he).1 with ⟨k, _, rfl⟩
        have hinc := (mem_filter.mp he).2
        simp only [G3, attachK3] at hinc
        rcases hinc with h1 | h2
        · exact hx ⟨gadgetK3.u k, h1⟩
        · exact hx ⟨gadgetK3.v k, h2⟩
  have hdeg_G23_inl : ∀ (Z : Finset E_M) (J : Finset (Fin 6)) (x : V'),
      G23.deg (combineSum Z J) (Sum.inl x) = M.deg Z x +
        (if h : ∃ i : Fin 3, a i = x then gadgetK23.deg J ⟨(Classical.choose h).val, by omega⟩ else 0) := by
    intro Z J x
    unfold deg
    have hdisj : Disjoint ((Z.map ⟨Sum.inl, Sum.inl_injective⟩).filter fun e => G23.u e = Sum.inl x ∨ G23.v e = Sum.inl x)
        ((J.map ⟨Sum.inr, Sum.inr_injective⟩).filter fun e => G23.u e = Sum.inl x ∨ G23.v e = Sum.inl x) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases mem_map.mp (mem_filter.mp h1).1 with ⟨_, _, rfl⟩
      rcases mem_map.mp (mem_filter.mp h2).1 with ⟨_, _, h⟩
      simp at h
    rw [combineSum, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
    congr 1
    · symm
      apply Finset.card_bij (fun em _ => Sum.inl em)
      · intro em hem; rw [mem_filter] at hem
        exact mem_filter.mpr ⟨mem_map.mpr ⟨em, hem.1, rfl⟩, by simp [G23, attachK23, hem.2]⟩
      · intro _ _ _ _ h; exact Sum.inl.inj h
      · intro e he
        rcases mem_map.mp (mem_filter.mp he).1 with ⟨em, hem, rfl⟩
        have hinc : G23.u (Sum.inl em) = Sum.inl x ∨ G23.v (Sum.inl em) = Sum.inl x := (mem_filter.mp he).2
        simp only [G23, attachK23, Sum.inl.injEq] at hinc
        exact ⟨em, mem_filter.mpr ⟨hem, hinc⟩, rfl⟩
    · split_ifs with hx
      · let i := Classical.choose hx
        have hi : a i = x := Classical.choose_spec hx
        let i5 : Fin 5 := ⟨i.val, by omega⟩
        have hemb_i5 : embedK23Vert a i5 = Sum.inl x := by
          simp [embedK23Vert, i5, i.isLt, hi]
        symm
        apply Finset.card_bij (fun k _ => Sum.inr k)
        · intro k hk
          rw [mem_filter] at hk
          refine mem_filter.mpr ⟨mem_map.mpr ⟨k, hk.1, rfl⟩, ?_⟩
          simp only [G23, attachK23]
          rcases hk.2 with h1 | h2
          · exact Or.inl (by rw [h1, hemb_i5])
          · exact Or.inr (by rw [h2, hemb_i5])
        · intro _ _ _ _ h; exact Sum.inr.inj h
        · intro e he
          rcases mem_map.mp (mem_filter.mp he).1 with ⟨k, hk, rfl⟩
          have hinc := (mem_filter.mp he).2
          simp only [G23, attachK23] at hinc
          refine ⟨k, mem_filter.mpr ⟨hk, ?_⟩, rfl⟩
          rcases hinc with h1 | h2
          · exact Or.inl (embedK23Vert_inj ha_inj (h1.trans hemb_i5.symm))
          · exact Or.inr (embedK23Vert_inj ha_inj (h2.trans hemb_i5.symm))
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases mem_map.mp (mem_filter.mp he).1 with ⟨k, _, rfl⟩
        have hinc : embedK23Vert a (gadgetK23.u k) = Sum.inl x ∨ embedK23Vert a (gadgetK23.v k) = Sum.inl x :=
          (mem_filter.mp he).2
        rcases hinc with h1 | h2
        · obtain ⟨_, hx_eq⟩ := embedK23Vert_eq_inl h1; exact hx ⟨_, hx_eq.symm⟩
        · obtain ⟨_, hx_eq⟩ := embedK23Vert_eq_inl h2; exact hx ⟨_, hx_eq.symm⟩
  have hdeg_G23_inr : ∀ (Z : Finset E_M) (J : Finset (Fin 6)) (j : Fin 2),
      G23.deg (combineSum Z J) (Sum.inr j) = gadgetK23.deg J ⟨j.val + 3, by omega⟩ := by
    intro Z J j
    let j5 : Fin 5 := ⟨j.val + 3, by omega⟩
    have hemb_j5 : embedK23Vert a j5 = Sum.inr j := by
      have hnot : ¬ j5.val < 3 := by dsimp [j5]; omega
      simp only [embedK23Vert, hnot, ↓reduceDIte, Sum.inr.injEq]
      exact Fin.ext (by dsimp [j5]; omega)
    unfold deg
    symm
    apply Finset.card_bij (fun k _ => Sum.inr k)
    · intro k hk; rw [mem_filter] at hk
      refine mem_filter.mpr ⟨mem_union_right _ (mem_map.mpr ⟨k, hk.1, rfl⟩), ?_⟩
      simp only [G23, attachK23]
      rcases hk.2 with h1 | h2
      · exact Or.inl (by rw [h1, hemb_j5])
      · exact Or.inr (by rw [h2, hemb_j5])
    · intro _ _ _ _ h; exact Sum.inr.inj h
    · intro e he
      rw [mem_filter] at he
      rcases mem_union.mp he.1 with hL | hR
      · rcases mem_map.mp hL with ⟨em, _, rfl⟩
        simp [G23, attachK23] at he
      · rcases mem_map.mp hR with ⟨k, hk, rfl⟩
        have hinc := he.2
        simp only [G23, attachK23] at hinc
        refine ⟨k, mem_filter.mpr ⟨hk, ?_⟩, rfl⟩
        rcases hinc with h1 | h2
        · exact Or.inl (embedK23Vert_inj ha_inj (h1.trans hemb_j5.symm))
        · exact Or.inr (embedK23Vert_inj ha_inj (h2.trans hemb_j5.symm))
  -- Exact coset membership characterizations for `G3` and `G23`!
  have hcoset_G3_iff : ∀ (Z : Finset E_M) (J : Finset (Fin 3)),
      combineSum Z J ∈ G3.coset ∅ ↔ Z ∈ SigM ∧ J ∈ gadgetK3.coset (oddTips (portPat Z)) := by
    intro Z J
    simp only [coset, SigM, mem_filter, mem_univ, true_and]
    rw [Finset.eq_empty_iff_forall_notMem, Finset.ext_iff]
    simp only [mem_boundary, oddTips, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun r hr => ?_, fun i => ?_⟩
      · have hr_not : ¬ ∃ i : Fin 3, a i = r := fun ⟨i, hi⟩ => (mem_sdiff.mp hr).2 (hi ▸ ha_mem_tips i)
        have h1 := h r
        rw [hdeg_G3 Z J r, dif_neg hr_not, add_zero] at h1
        exact Nat.not_odd_iff_even.mp h1
      · have h1 := h (a i)
        have hex : ∃ j : Fin 3, a j = a i := ⟨i, rfl⟩
        have hch : Classical.choose hex = i := ha_inj (Classical.choose_spec hex)
        rw [hdeg_G3 Z J (a i), dif_pos hex, hch, hdegM_tip Z i, Nat.odd_add, ← Nat.not_odd_iff_even] at h1
        tauto
    · rintro ⟨hZ, hJ⟩ x
      by_cases hx : ∃ i : Fin 3, a i = x
      · obtain ⟨i, rfl⟩ := hx
        have hex : ∃ j : Fin 3, a j = a i := ⟨i, rfl⟩
        have hch : Classical.choose hex = i := ha_inj (Classical.choose_spec hex)
        rw [hdeg_G3 Z J (a i), dif_pos hex, hch, hdegM_tip Z i, Nat.odd_add, ← Nat.not_odd_iff_even]
        have := hJ i
        tauto
      · have hxR : x ∈ R' := mem_sdiff.mpr ⟨mem_univ _, fun ht => hx ((hmem_tips_iff x).mp ht)⟩
        rw [hdeg_G3 Z J x, dif_neg hx, add_zero]
        exact Nat.not_odd_iff_even.mpr (hZ x hxR)
  have hcoset_G23_iff : ∀ (Z : Finset E_M) (J : Finset (Fin 6)),
      combineSum Z J ∈ G23.coset ∅ ↔ Z ∈ SigM ∧ J ∈ gadgetK23.coset (oddTips5 (portPat Z)) := by
    intro Z J
    simp only [coset, SigM, mem_filter, mem_univ, true_and]
    rw [Finset.eq_empty_iff_forall_notMem, Finset.ext_iff]
    simp only [mem_boundary, oddTips5, oddTips, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun r hr => ?_, fun y => ?_⟩
      · have hr_not : ¬ ∃ i : Fin 3, a i = r := fun ⟨i, hi⟩ => (mem_sdiff.mp hr).2 (hi ▸ ha_mem_tips i)
        have h1 := h (Sum.inl r)
        rw [hdeg_G23_inl Z J r, dif_neg hr_not, add_zero] at h1
        exact Nat.not_odd_iff_even.mp h1
      · by_cases hy : y.val < 3
        · let i : Fin 3 := ⟨y.val, hy⟩
          have h1 := h (Sum.inl (a i))
          have hex : ∃ j : Fin 3, a j = a i := ⟨i, rfl⟩
          have hch : Classical.choose hex = i := ha_inj (Classical.choose_spec hex)
          have hy_eq : (⟨(Classical.choose hex).val, by omega⟩ : Fin 5) = y := Fin.ext (by simp [hch, i])
          rw [hdeg_G23_inl Z J (a i), dif_pos hex, hy_eq, hdegM_tip Z i, Nat.odd_add, ← Nat.not_odd_iff_even] at h1
          simp only [hy, exists_true_left]
          tauto
        · let j : Fin 2 := ⟨y.val - 3, by omega⟩
          have h1 := h (Sum.inr j)
          have hy_eq : (⟨j.val + 3, by omega⟩ : Fin 5) = y := Fin.ext (by dsimp [j]; omega)
          rw [hdeg_G23_inr Z J j, hy_eq] at h1
          simp only [hy, exists_false]
          exact ⟨fun ho => absurd ho h1, fun ⟨hf, _⟩ => False.elim hf⟩
    · rintro ⟨hZ, hJ⟩ x
      cases x with
      | inl v =>
        by_cases hv : ∃ i : Fin 3, a i = v
        · obtain ⟨i, rfl⟩ := hv
          have hex : ∃ j : Fin 3, a j = a i := ⟨i, rfl⟩
          have hch : Classical.choose hex = i := ha_inj (Classical.choose_spec hex)
          have hch5 : (⟨(Classical.choose hex).val, by omega⟩ : Fin 5) = ⟨i.val, by omega⟩ :=
            Fin.ext (by simp [hch])
          rw [hdeg_G23_inl Z J (a i), dif_pos hex, hch5, hdegM_tip Z i, Nat.odd_add, ← Nat.not_odd_iff_even]
          have := hJ ⟨i.val, by omega⟩
          simp only [i.isLt, exists_true_left] at this
          tauto
        · have hvR : v ∈ R' := mem_sdiff.mpr ⟨mem_univ _, fun ht => hv ((hmem_tips_iff v).mp ht)⟩
          rw [hdeg_G23_inl Z J v, dif_neg hv, add_zero]
          exact Nat.not_odd_iff_even.mpr (hZ v hvR)
      | inr j =>
        rw [hdeg_G23_inr Z J j]
        have := hJ ⟨j.val + 3, by omega⟩
        have hnot : ¬ (j.val + 3 < 3) := by omega
        simp only [hnot, exists_false] at this
        exact fun ho => (this.mp ho).1
  -- Coset cardinalities: `|G3.coset ∅| = 2 * |SigM|`, `|G23.coset ∅| = 4 * |SigM|`.
  have hsum_G3 : ∀ f : Finset (E_M ⊕ Fin 3) → ℕ,
      ∑ B ∈ G3.coset ∅, f B =
      ∑ Z ∈ SigM, ∑ J ∈ gadgetK3.coset (oddTips (portPat Z)), f (combineSum Z J) := by
    intro f
    symm
    rw [Finset.sum_sigma' SigM (fun Z => gadgetK3.coset (oddTips (portPat Z))) (fun Z J => f (combineSum Z J))]
    apply Finset.sum_bij (fun p _ => combineSum p.1 p.2)
    · intro p hp
      rw [Finset.mem_sigma] at hp
      exact (hcoset_G3_iff p.1 p.2).mpr hp
    · intro ⟨z₁, j₁⟩ _ ⟨z₂, j₂⟩ _ heq
      have h1 : z₁ = z₂ := by rw [← leftPart_combineSum z₁ j₁, ← leftPart_combineSum z₂ j₂, heq]
      have h2 : j₁ = j₂ := by rw [← rightPart_combineSum z₁ j₁, ← rightPart_combineSum z₂ j₂, heq]
      subst h1; subst h2; rfl
    · intro B hB
      have hmem := (hcoset_G3_iff (leftPart B) (rightPart B)).mp (by rwa [combineSum_parts])
      exact ⟨⟨leftPart B, rightPart B⟩, Finset.mem_sigma.mpr hmem, combineSum_parts B⟩
    · intro _ _; rfl
  have hsum_G23 : ∀ f : Finset (E_M ⊕ Fin 6) → ℕ,
      ∑ A ∈ G23.coset ∅, f A =
      ∑ Z ∈ SigM, ∑ J ∈ gadgetK23.coset (oddTips5 (portPat Z)), f (combineSum Z J) := by
    intro f
    symm
    rw [Finset.sum_sigma' SigM (fun Z => gadgetK23.coset (oddTips5 (portPat Z))) (fun Z J => f (combineSum Z J))]
    apply Finset.sum_bij (fun p _ => combineSum p.1 p.2)
    · intro p hp
      rw [Finset.mem_sigma] at hp
      exact (hcoset_G23_iff p.1 p.2).mpr hp
    · intro ⟨z₁, j₁⟩ _ ⟨z₂, j₂⟩ _ heq
      have h1 : z₁ = z₂ := by rw [← leftPart_combineSum z₁ j₁, ← leftPart_combineSum z₂ j₂, heq]
      have h2 : j₁ = j₂ := by rw [← rightPart_combineSum z₁ j₁, ← rightPart_combineSum z₂ j₂, heq]
      subst h1; subst h2; rfl
    · intro A hA
      have hmem := (hcoset_G23_iff (leftPart A) (rightPart A)).mp (by rwa [combineSum_parts])
      exact ⟨⟨leftPart A, rightPart A⟩, Finset.mem_sigma.mpr hmem, combineSum_parts A⟩
    · intro _ _; rfl
  have hcard_G3 : (G3.coset ∅).card = 2 * SigM.card := by
    have h := hsum_G3 (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    rw [h]
    have h2 : ∑ Z ∈ SigM, (gadgetK3.coset (oddTips (portPat Z))).card = ∑ _Z ∈ SigM, 2 :=
      Finset.sum_congr rfl fun Z hZ => (gadget_coset_cards (portPat Z) (hpat_even Z hZ)).1
    rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_G23 : (G23.coset ∅).card = 4 * SigM.card := by
    have h := hsum_G23 (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    rw [h]
    have h4 : ∑ Z ∈ SigM, (gadgetK23.coset (oddTips5 (portPat Z))).card = ∑ _Z ∈ SigM, 4 :=
      Finset.sum_congr rfl fun Z hZ => (gadget_coset_cards (portPat Z) (hpat_even Z hZ)).2
    rw [h4, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Pointwise component comparison for each `Z ∈ SigM`!
  have hpointwise_Z : ∀ Z ∈ SigM,
      (∑ J ∈ gadgetK23.coset (oddTips5 (portPat Z)), G23.cPlus (combineSum Z J)) ≤
      2 * (∑ J ∈ gadgetK3.coset (oddTips (portPat Z)), G3.cPlus (combineSum Z J)) +
        (if portOrbit (portPat Z) = .o110 ∨ portOrbit (portPat Z) = .o211 then 0 else 1) := by
    intro Z hZ
    let P := portPat Z
    have hP : P ∈ evenPortPatterns := hpat_even Z hZ
    -- Define the external component labeling `lab : Fin 3 → Fin 3` for `(M, Z)`.
    let lab : Fin 3 → Fin 3 := fun i =>
      if i = 0 then 0
      else if i = 1 then (if (M.toSimpleGraph Z).Reachable (a 1) (a 0) then 0 else 1)
      else if (M.toSimpleGraph Z).Reachable (a 2) (a 0) then 0
      else if (M.toSimpleGraph Z).Reachable (a 2) (a 1) then 1
      else 2
    have hlab_iff : ∀ i j : Fin 3, lab i = lab j ↔ (M.toSimpleGraph Z).Reachable (a i) (a j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [lab]
      · simp
      · by_cases h10 : (M.toSimpleGraph Z).Reachable (a 1) (a 0)
        · simp [h10, h10.symm]
        · simp [h10]; intro h; exact h10 (SimpleGraph.Reachable.symm h)
      · by_cases h20 : (M.toSimpleGraph Z).Reachable (a 2) (a 0)
        · simp [h20, h20.symm]
        · by_cases h21 : (M.toSimpleGraph Z).Reachable (a 2) (a 1) <;>
            (simp [h20, h21]; intro h; exact h20 (SimpleGraph.Reachable.symm h))
      · by_cases h10 : (M.toSimpleGraph Z).Reachable (a 1) (a 0)
        · simp [h10]
        · simp [h10]
      · simp
      · by_cases h10 : (M.toSimpleGraph Z).Reachable (a 1) (a 0) <;>
          by_cases h20 : (M.toSimpleGraph Z).Reachable (a 2) (a 0) <;>
          by_cases h21 : (M.toSimpleGraph Z).Reachable (a 2) (a 1)
        · simp [h10, h20, h10.trans h20.symm]
        · simp [h10, h20, h10.trans h20.symm]
        · exact absurd (h21.trans h10) h20
        · simp [h10, h20, h21]; intro h; exact h20 ((SimpleGraph.Reachable.symm h).trans h10)
        · exact absurd (h21.symm.trans h20) h10
        · simp [h10, h20, h21]; intro h; exact h10 ((SimpleGraph.Reachable.trans h) h20)
        · simp [h10, h20, h21, h21.symm]
        · simp [h10, h20, h21]; intro h; exact h21 (SimpleGraph.Reachable.symm h)
      · by_cases h20 : (M.toSimpleGraph Z).Reachable (a 2) (a 0)
        · simp [h20]
        · by_cases h21 : (M.toSimpleGraph Z).Reachable (a 2) (a 1) <;> simp [h20, h21]
      · by_cases h10 : (M.toSimpleGraph Z).Reachable (a 1) (a 0) <;>
          by_cases h20 : (M.toSimpleGraph Z).Reachable (a 2) (a 0) <;>
          by_cases h21 : (M.toSimpleGraph Z).Reachable (a 2) (a 1)
        · simp [h10, h20, h20.trans h10.symm]
        · simp [h10, h20, h20.trans h10.symm]
        · exact absurd (h21.trans h10) h20
        · simp [h10, h20, h21]
        · exact absurd (h21.symm.trans h20) h10
        · simp [h10, h20, h21]
        · simp [h10, h20, h21]
        · simp [h10, h20, h21]
      · simp
    -- Prove `ValidExtLab P lab` using `M.even_card_boundary_inter_of_no_cut`!
    have hval : ValidExtLab P lab := by
      intro i hi j hj
      rw [hlab_iff]
      by_cases hij : i = j
      · subst hij; exact SimpleGraph.Reachable.refl _
      · -- `M.boundary Z ⊆ tips`, and `a k ∈ M.boundary Z ↔ k ∈ oddTips P`.
        have hbd_iff : ∀ x : V', x ∈ M.boundary Z ↔ ∃ k : Fin 3, a k = x ∧ k ∈ oddTips P := by
          intro x
          rw [M.mem_boundary]
          by_cases hx : ∃ k : Fin 3, a k = x
          · obtain ⟨k, rfl⟩ := hx
            rw [hdegM_tip Z k]
            simp only [oddTips, mem_filter, mem_univ, true_and]
            exact ⟨fun h => ⟨k, rfl, h⟩, fun ⟨k', hk', h⟩ => by rw [← ha_inj hk']; exact h⟩
          · have hxR : x ∈ R' := mem_sdiff.mpr ⟨mem_univ _, fun ht => hx ((hmem_tips_iff x).mp ht)⟩
            have hev : Even (M.deg Z x) := (mem_filter.mp hZ).2 x hxR
            constructor
            · intro hodd; exact absurd hodd (Nat.not_odd_iff_even.mpr hev)
            · rintro ⟨k, hk, _⟩; exact absurd ⟨k, hk⟩ hx
        -- Since `|M.boundary Z|` is even (`boundary_even_card`), `≤ 3`, and contains distinct `a i, a j`,
        -- we have `M.boundary Z = {a i, a j}`!
        have hbd_eq : M.boundary Z = {a i, a j} := by
          have hsub3 : M.boundary Z ⊆ tips := fun x hx => by
            obtain ⟨k, rfl, _⟩ := (hbd_iff x).mp hx; exact ha_mem_tips k
          have htips_le3 : tips.card ≤ 3 := by
            have h1 := Finset.card_insert_le (a 0) {a 1, a 2}
            have h2 := Finset.card_insert_le (a 1) {a 2}
            rw [Finset.card_singleton] at h2
            change ({a 0, a 1, a 2} : Finset V').card ≤ 3
            omega
          have hle3 : (M.boundary Z).card ≤ 3 := (Finset.card_le_card hsub3).trans htips_le3
          have hpair_sub : ({a i, a j} : Finset V') ⊆ M.boundary Z := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (hbd_iff (a i)).mpr ⟨i, rfl, hi⟩
            · exact (hbd_iff (a j)).mpr ⟨j, rfl, hj⟩
          have hge2 : 2 ≤ (M.boundary Z).card := by
            have := Finset.card_le_card hpair_sub
            rwa [Finset.card_pair (fun h => hij (ha_inj h))] at this
          have hev := M.boundary_even_card Z
          have hcard2 : (M.boundary Z).card = 2 := by rcases hev with ⟨k, hk⟩; omega
          exact (Finset.eq_of_subset_of_card_le hpair_sub
            (by rw [Finset.card_pair (fun h => hij (ha_inj h)), hcard2])).symm
        let S : Finset V' := Finset.univ.filter fun x => (M.toSimpleGraph Z).Reachable (a i) x
        have hnocut : Disjoint Z (M.edgesCut S) := by
          rw [Finset.disjoint_left]
          intro e heZ hecut
          have hadj : (M.toSimpleGraph Z).Adj (M.u e) (M.v e) := ⟨e, heZ, Or.inl ⟨rfl, rfl⟩⟩
          simp only [edgesCut, S, mem_filter, mem_univ, true_and] at hecut
          rcases hecut with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact hv (hu.trans hadj.reachable)
          · exact hu (hv.trans hadj.symm.reachable)
        have hevS := M.even_card_boundary_inter_of_no_cut Z S hnocut
        by_contra hnr
        have hinter : M.boundary Z ∩ S = {a i} := by
          rw [hbd_eq]
          ext x
          simp only [mem_inter, mem_insert, mem_singleton, S, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨rfl | rfl, hrx⟩; rfl; exact absurd hrx hnr
          · rintro rfl; exact ⟨Or.inl rfl, SimpleGraph.Reachable.refl _⟩
        rw [hinter, card_singleton] at hevS
        exact absurd hevS (by decide)
    -- Active-tip property: if `i ≠ j` and `(M.toSimpleGraph Z).Reachable (a i) (a j)`, both `i, j ∈ activeTips P`!
    have hreach_active : ∀ i j : Fin 3, i ≠ j → (M.toSimpleGraph Z).Reachable (a i) (a j) →
        i ∈ activeTips P ∧ j ∈ activeTips P := by
      intro i j hij hr
      have hpos_i : 0 < M.deg Z (a i) := by
        by_contra h0
        have heq := M.eq_of_reachable_of_deg_zero (by omega) hr
        exact hij (ha_inj heq.symm)
      have hpos_j : 0 < M.deg Z (a j) := by
        by_contra h0
        have heq := M.eq_of_reachable_of_deg_zero (by omega) hr.symm
        exact hij (ha_inj heq)
      rw [hdegM_tip Z i] at hpos_i
      rw [hdegM_tip Z j] at hpos_j
      exact ⟨mem_filter.mpr ⟨mem_univ _, hpos_i⟩, mem_filter.mpr ⟨mem_univ _, hpos_j⟩⟩
    -- (A) Exact `G3.cPlus (combineSum Z J) = M.cPlusOut tips Z + cMeetK3 J P lab`!
    have hcPlus_G3 : ∀ J : Finset (Fin 3),
        G3.cPlus (combineSum Z J) = M.cPlusOut tips Z + cMeetK3 J P lab := by
      intro J
      let B := combineSum Z J
      rw [G3.cPlus_eq_cPlusOut_add_cPlusMeet tips B]
      -- Helper: reachability in `(G3, B)` from any `x` to `a i` (and between tips).
      have hM_sub_B : ∀ x y : V', (M.toSimpleGraph Z).Reachable x y →
          (G3.toSimpleGraph B).Reachable x y := by
        intro x y ⟨w⟩
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih =>
          rcases hadj with ⟨e, heZ, huv⟩
          have hadjB : (G3.toSimpleGraph B).Adj _ _ :=
            ⟨Sum.inl e, mem_union_left _ (mem_map.mpr ⟨e, heZ, rfl⟩), huv⟩
          exact hadjB.reachable.trans ih
      have hglued_to_B : ∀ i j : Fin 3, (gluedGraphK3 J P lab).Reachable i j →
          (G3.toSimpleGraph B).Reachable (a i) (a j) := by
        intro i j ⟨w⟩
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih =>
          refine SimpleGraph.Reachable.trans ?_ ih
          rcases hadj with ⟨k, hkJ, huv⟩ | ⟨_, _, _, hlab⟩
          · refine SimpleGraph.Adj.reachable ⟨Sum.inr k, mem_union_right _ (mem_map.mpr ⟨k, hkJ, rfl⟩), ?_⟩
            simp only [G3, attachK3]
            rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
            · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
          · exact hM_sub_B _ _ ((hlab_iff _ _).mp hlab)
      -- Converse walk decomposition: any walk in `(G3, B)` from `x` to `y` either uses only `Z` edges,
      -- or reaches some tip `a i` from `x` in `Z`, reaches `a j` from `i` in `gluedGraphK3`, and reaches `y` from `a j` in `Z`!
      have hwalk_decomp : ∀ x y : V', (G3.toSimpleGraph B).Reachable x y →
          (M.toSimpleGraph Z).Reachable x y ∨
          ∃ i j : Fin 3, (M.toSimpleGraph Z).Reachable x (a i) ∧
            (gluedGraphK3 J P lab).Reachable i j ∧ (M.toSimpleGraph Z).Reachable (a j) y := by
        intro x y ⟨w⟩
        induction w with
        | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons x m y hxm _ ih =>
          rcases hxm with ⟨e, heB, huv⟩
          rcases mem_union.mp heB with heL | heR
          · rcases mem_map.mp heL with ⟨em, hemZ, rfl⟩
            have hxmM : (M.toSimpleGraph Z).Reachable x m :=
              SimpleGraph.Adj.reachable ⟨em, hemZ, huv⟩
            rcases ih with hM | ⟨i, j, h1, h2, h3⟩
            · exact Or.inl (hxmM.trans hM)
            · exact Or.inr ⟨i, j, hxmM.trans h1, h2, h3⟩
          · rcases mem_map.mp heR with ⟨k, hkJ, rfl⟩
            simp only [G3, attachK3] at huv
            -- `x = a i₀` and `m = a i₁` with `(gadgetK3.toSimpleGraph J).Adj i₀ i₁`!
            have hstep : ∃ i₀ i₁ : Fin 3, x = a i₀ ∧ m = a i₁ ∧ (gluedGraphK3 J P lab).Adj i₀ i₁ := by
              rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨gadgetK3.u k, gadgetK3.v k, h1.symm, h2.symm,
                  Or.inl ⟨k, hkJ, Or.inl ⟨rfl, rfl⟩⟩⟩
              · exact ⟨gadgetK3.v k, gadgetK3.u k, h2.symm, h1.symm,
                  Or.inl ⟨k, hkJ, Or.inr ⟨rfl, rfl⟩⟩⟩
            obtain ⟨i₀, i₁, rfl, rfl, hadj_01⟩ := hstep
            rcases ih with hM | ⟨i, j, h1, h2, h3⟩
            · exact Or.inr ⟨i₀, i₁, SimpleGraph.Reachable.refl _, hadj_01.reachable, hM⟩
            · have hr1i : (gluedGraphK3 J P lab).Reachable i₁ i := by
                by_cases heq : i₁ = i
                · subst heq; exact SimpleGraph.Reachable.refl _
                · have hact := hreach_active i₁ i heq h1
                  exact SimpleGraph.Adj.reachable (Or.inr ⟨heq, hact.1, hact.2, (hlab_iff i₁ i).mpr h1⟩)
              exact Or.inr ⟨i₀, j, SimpleGraph.Reachable.refl _, hadj_01.reachable.trans (hr1i.trans h2), h3⟩
      have htip_reach_iff : ∀ i j : Fin 3,
          (G3.toSimpleGraph B).Reachable (a i) (a j) ↔ (gluedGraphK3 J P lab).Reachable i j := by
        intro i j
        constructor
        · intro hr
          rcases hwalk_decomp (a i) (a j) hr with hM | ⟨i', j', h1, h2, h3⟩
          · by_cases hij : i = j
            · subst hij; exact SimpleGraph.Reachable.refl _
            · have hact := hreach_active i j hij hM
              exact SimpleGraph.Adj.reachable (Or.inr ⟨hij, hact.1, hact.2, (hlab_iff i j).mpr hM⟩)
          · have hri : (gluedGraphK3 J P lab).Reachable i i' := by
              by_cases heq : i = i'
              · subst heq; exact SimpleGraph.Reachable.refl _
              · have hact := hreach_active i i' heq h1
                exact SimpleGraph.Adj.reachable (Or.inr ⟨heq, hact.1, hact.2, (hlab_iff i i').mpr h1⟩)
            have hrj : (gluedGraphK3 J P lab).Reachable j' j := by
              by_cases heq : j' = j
              · subst heq; exact SimpleGraph.Reachable.refl _
              · have hact := hreach_active j' j heq h3
                exact SimpleGraph.Adj.reachable (Or.inr ⟨heq, hact.1, hact.2, (hlab_iff j' j).mpr h3⟩)
            exact hri.trans (h2.trans hrj)
        · exact hglued_to_B i j
      -- (A1) `G3.cPlusOut tips B = M.cPlusOut tips Z`
      have hOut_eq : G3.cPlusOut tips B = M.cPlusOut tips Z := by
        unfold cPlusOut nonemptyCompsOut nonemptyComps
        symm
        let f : (M.toSimpleGraph Z).ConnectedComponent → (G3.toSimpleGraph B).ConnectedComponent :=
          Quot.lift (fun x => (G3.toSimpleGraph B).connectedComponentMk x)
            (fun _ _ h => SimpleGraph.ConnectedComponent.eq.mpr (hM_sub_B _ _ h))
        apply Finset.card_bij (fun c _ => f c)
        · intro c hc
          simp only [mem_filter, mem_univ, true_and, mem_image, not_exists, not_and] at hc ⊢
          obtain ⟨⟨v, rfl, hpos⟩, hnotT⟩ := hc
          have hv_not_tips : v ∉ tips := fun ht => hnotT v ht rfl
          have hv_not_ex : ¬ ∃ i : Fin 3, a i = v := fun ⟨i, hi⟩ => hv_not_tips (hi ▸ ha_mem_tips i)
          refine ⟨⟨v, rfl, ?_⟩, ?_⟩
          · rw [hdeg_G3 Z J v, dif_neg hv_not_ex, add_zero]; exact hpos
          · intro w hw hmk
            obtain ⟨i, rfl⟩ := (hmem_tips_iff w).mp hw
            have hr : (G3.toSimpleGraph B).Reachable (a i) v := SimpleGraph.ConnectedComponent.exact hmk
            rcases hwalk_decomp (a i) v hr with hM | ⟨_, j, _, _, hM⟩
            · exact hnotT (a i) (ha_mem_tips i) (SimpleGraph.ConnectedComponent.eq.mpr hM)
            · exact hnotT (a j) (ha_mem_tips j) (SimpleGraph.ConnectedComponent.eq.mpr hM)
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [mem_filter, mem_univ, true_and, mem_image, not_exists, not_and] at hc₁ hc₂
          obtain ⟨v₁, rfl⟩ := c₁.exists_rep
          obtain ⟨v₂, rfl⟩ := c₂.exists_rep
          have hr : (G3.toSimpleGraph B).Reachable v₁ v₂ := SimpleGraph.ConnectedComponent.exact heq
          rcases hwalk_decomp v₁ v₂ hr with hM | ⟨i, _, h1, _, _⟩
          · exact SimpleGraph.ConnectedComponent.eq.mpr hM
          · exfalso; exact hc₁.2 (a i) (ha_mem_tips i) (SimpleGraph.ConnectedComponent.eq.mpr h1.symm)
        · intro d hd
          simp only [mem_filter, mem_univ, true_and, mem_image, not_exists, not_and] at hd
          obtain ⟨⟨v, rfl, hpos⟩, hnotT⟩ := hd
          have hv_not_tips : v ∉ tips := fun ht => hnotT v ht rfl
          have hv_not_ex : ¬ ∃ i : Fin 3, a i = v := fun ⟨i, hi⟩ => hv_not_tips (hi ▸ ha_mem_tips i)
          rw [hdeg_G3 Z J v, dif_neg hv_not_ex, add_zero] at hpos
          refine ⟨(M.toSimpleGraph Z).connectedComponentMk v, ?_, rfl⟩
          simp only [mem_filter, mem_univ, true_and, mem_image, not_exists, not_and]
          exact ⟨⟨v, rfl, hpos⟩, fun w hw hmk =>
            hnotT w hw (SimpleGraph.ConnectedComponent.eq.mpr (hM_sub_B _ _ (SimpleGraph.ConnectedComponent.exact hmk)))⟩
      -- (A2) `G3.cPlusMeet tips B = cMeetK3 J P lab`
      have hMeet_eq : G3.cPlusMeet tips B = cMeetK3 J P lab := by
        unfold cPlusMeet nonemptyCompsMeet nonemptyComps cMeetK3
        let g : (gluedGraphK3 J P lab).ConnectedComponent → (G3.toSimpleGraph B).ConnectedComponent :=
          Quot.lift (fun i => (G3.toSimpleGraph B).connectedComponentMk (a i))
            (fun _ _ h => SimpleGraph.ConnectedComponent.eq.mpr (hglued_to_B _ _ h))
        symm
        apply Finset.card_bij (fun c _ => g c)
        · intro c hc
          simp only [mem_filter, mem_univ, true_and, mem_image] at hc ⊢
          obtain ⟨i, rfl, hpos⟩ := hc
          have hdeg_pos : 0 < G3.deg B (a i) := by
            have hex : ∃ j : Fin 3, a j = a i := ⟨i, rfl⟩
            have hch : Classical.choose hex = i := ha_inj (Classical.choose_spec hex)
            rw [show B = combineSum Z J from rfl, hdeg_G3 Z J (a i), dif_pos hex, hch, hdegM_tip Z i]
            rcases hpos with h1 | h2
            · omega
            · have hpc : 0 < portCount P i := (mem_filter.mp h2).2
              dsimp only [P] at hpc; omega
          exact ⟨⟨a i, rfl, hdeg_pos⟩, ⟨a i, ha_mem_tips i, rfl⟩⟩
        · intro c₁ _ c₂ _ heq
          obtain ⟨i₁, rfl⟩ := c₁.exists_rep
          obtain ⟨i₂, rfl⟩ := c₂.exists_rep
          exact SimpleGraph.ConnectedComponent.eq.mpr
            ((htip_reach_iff i₁ i₂).mp (SimpleGraph.ConnectedComponent.exact heq))
        · intro d hd
          simp only [mem_filter, mem_univ, true_and, mem_image] at hd
          obtain ⟨⟨v, hvd, hpos⟩, ⟨w, hw, hwd⟩⟩ := hd
          obtain ⟨i, rfl⟩ := (hmem_tips_iff w).mp hw
          have hdeg_ai : 0 < G3.deg B (a i) := by
            by_contra h0
            have hr : (G3.toSimpleGraph B).Reachable (a i) v :=
              SimpleGraph.ConnectedComponent.exact (hwd.trans hvd.symm)
            have heq := G3.eq_of_reachable_of_deg_zero (by omega) hr
            rw [heq] at hpos; omega
          have hex : ∃ j : Fin 3, a j = a i := ⟨i, rfl⟩
          have hch : Classical.choose hex = i := ha_inj (Classical.choose_spec hex)
          rw [show B = combineSum Z J from rfl, hdeg_G3 Z J (a i), dif_pos hex, hch, hdegM_tip Z i] at hdeg_ai
          refine ⟨(gluedGraphK3 J P lab).connectedComponentMk i, ?_, hwd⟩
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨i, rfl, ?_⟩
          by_cases hJpos : 0 < gadgetK3.deg J i
          · exact Or.inl hJpos
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, by dsimp only [P]; omega⟩)
      rw [hOut_eq, hMeet_eq]
    -- (B) Exact `G23.cPlus (combineSum Z J) = M.cPlusOut tips Z + cMeetK23 J P lab`!
    have hcPlus_G23 : ∀ J : Finset (Fin 6),
        G23.cPlus (combineSum Z J) = M.cPlusOut tips Z + cMeetK23 J P lab := by
      intro J
      let A := combineSum Z J
      let tips5 : Finset (V' ⊕ Fin 2) := Finset.univ.image (embedK23Vert a)
      rw [G23.cPlus_eq_cPlusOut_add_cPlusMeet tips5 A]
      have hM_sub_A : ∀ x y : V', (M.toSimpleGraph Z).Reachable x y →
          (G23.toSimpleGraph A).Reachable (Sum.inl x) (Sum.inl y) := by
        intro x y ⟨w⟩
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih =>
          rcases hadj with ⟨e, heZ, huv⟩
          have hadjA : (G23.toSimpleGraph A).Adj _ _ :=
            ⟨Sum.inl e, mem_union_left _ (mem_map.mpr ⟨e, heZ, rfl⟩), by
              simp only [G23, attachK23]
              rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨congrArg Sum.inl h1, congrArg Sum.inl h2⟩;
                exact Or.inr ⟨congrArg Sum.inl h1, congrArg Sum.inl h2⟩]⟩
          exact hadjA.reachable.trans ih
      have hglued_to_A : ∀ x y : Fin 5, (gluedGraphK23 J P lab).Reachable x y →
          (G23.toSimpleGraph A).Reachable (embedK23Vert a x) (embedK23Vert a y) := by
        intro x y ⟨w⟩
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih =>
          refine SimpleGraph.Reachable.trans ?_ ih
          rcases hadj with ⟨k, hkJ, huv⟩ | ⟨_, hx, hy, _, _, hlab⟩
          · refine SimpleGraph.Adj.reachable ⟨Sum.inr k, mem_union_right _ (mem_map.mpr ⟨k, hkJ, rfl⟩), ?_⟩
            simp only [G23, attachK23]
            rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
            · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
          · simp only [embedK23Vert, hx, hy, ↓reduceDIte]
            exact hM_sub_A _ _ ((hlab_iff _ _).mp hlab)
      -- Helper: lift any `(M, Z)` path between tips to `gluedGraphK23`.
      have hM_tip_glued : ∀ (i j : Fin 3), (M.toSimpleGraph Z).Reachable (a i) (a j) →
          (gluedGraphK23 J P lab).Reachable ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
        intro i j hM
        by_cases hij : i = j
        · subst hij; exact SimpleGraph.Reachable.refl _
        · have hact := hreach_active i j hij hM
          refine SimpleGraph.Adj.reachable (Or.inr ⟨fun h => hij (Fin.ext (congrArg (Fin.val (n := 5)) h)),
            i.isLt, j.isLt, ?_, ?_, ?_⟩)
          · simpa using hact.1
          · simpa using hact.2
          · simpa using (hlab_iff i j).mpr hM
      -- Walk decomposition in `(G23, A)`:
      -- (1) Between `Sum.inl x` and `Sum.inl y`: either in `(M, Z)` directly, or via `embedK23Vert` and `gluedGraphK23`.
      -- (2) From any `w : V' ⊕ Fin 2` to `embedK23Vert a y`: either `w = embedK23Vert a x` and `gluedGraphK23.Reachable x y`,
      --     or `w = Sum.inl v` and `∃ i : Fin 3, (M, Z).Reachable v (a i) ∧ gluedGraphK23.Reachable ⟨i, _⟩ y`!
      have hwalk_A : ∀ w₁ w₂ : V' ⊕ Fin 2, (G23.toSimpleGraph A).Reachable w₁ w₂ →
          (∃ x₁ x₂ : V', w₁ = Sum.inl x₁ ∧ w₂ = Sum.inl x₂ ∧ (M.toSimpleGraph Z).Reachable x₁ x₂) ∨
          (∃ p₁ p₂ : Fin 5,
            (w₁ = embedK23Vert a p₁ ∨ ∃ (x₁ : V') (h₁ : p₁.val < 3), w₁ = Sum.inl x₁ ∧ (M.toSimpleGraph Z).Reachable x₁ (a ⟨p₁.val, h₁⟩)) ∧
            (gluedGraphK23 J P lab).Reachable p₁ p₂ ∧
            (w₂ = embedK23Vert a p₂ ∨ ∃ (x₂ : V') (h₂ : p₂.val < 3), w₂ = Sum.inl x₂ ∧ (M.toSimpleGraph Z).Reachable (a ⟨p₂.val, h₂⟩) x₂)) := by
        intro w₁ w₂ ⟨w⟩
        induction w with
        | @nil w₀ =>
          cases w₀ with
          | inl x => exact Or.inl ⟨x, x, rfl, rfl, SimpleGraph.Reachable.refl _⟩
          | inr j =>
            let p : Fin 5 := ⟨j.val + 3, by omega⟩
            have hp : embedK23Vert a p = Sum.inr j := by
              have hnot : ¬ p.val < 3 := by dsimp [p]; omega
              simp only [embedK23Vert, hnot, ↓reduceDIte, Sum.inr.injEq]
              exact Fin.ext (by dsimp [p]; omega)
            exact Or.inr ⟨p, p, Or.inl hp.symm, SimpleGraph.Reachable.refl _, Or.inl hp.symm⟩
        | @cons u m t hum _ ih =>
          rcases hum with ⟨e, heA, huv⟩
          rcases mem_union.mp heA with heL | heR
          · rcases mem_map.mp heL with ⟨em, hemZ, rfl⟩
            simp only [G23, attachK23] at huv
            have hstepM : ∃ x₁ x₂ : V', u = Sum.inl x₁ ∧ m = Sum.inl x₂ ∧ (M.toSimpleGraph Z).Reachable x₁ x₂ := by
              rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨M.u em, M.v em, h1.symm, h2.symm, SimpleGraph.Adj.reachable ⟨em, hemZ, Or.inl ⟨rfl, rfl⟩⟩⟩
              · exact ⟨M.v em, M.u em, h2.symm, h1.symm, SimpleGraph.Adj.reachable ⟨em, hemZ, Or.inr ⟨rfl, rfl⟩⟩⟩
            obtain ⟨x₁, x₂, rfl, rfl, h12⟩ := hstepM
            rcases ih with ⟨y₁, y₂, hmy1, hty2, hM⟩ | ⟨p₁, p₂, hp1, hg, hp2⟩
            · have := Sum.inl.inj hmy1; subst this
              exact Or.inl ⟨x₁, y₂, rfl, hty2, h12.trans hM⟩
            · refine Or.inr ⟨p₁, p₂, ?_, hg, hp2⟩
              rcases hp1 with hm_emb | ⟨y₁, h₁, hmy1, hM⟩
              · obtain ⟨hp1_lt, hx2_eq⟩ := embedK23Vert_eq_inl hm_emb.symm
                exact Or.inr ⟨x₁, hp1_lt, rfl, hx2_eq ▸ h12⟩
              · have := Sum.inl.inj hmy1; subst this
                exact Or.inr ⟨x₁, h₁, rfl, h12.trans hM⟩
          · rcases mem_map.mp heR with ⟨k, hkJ, rfl⟩
            simp only [G23, attachK23] at huv
            have hstepJ : ∃ q₀ q₁ : Fin 5, u = embedK23Vert a q₀ ∧ m = embedK23Vert a q₁ ∧
                (gluedGraphK23 J P lab).Adj q₀ q₁ := by
              rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨gadgetK23.u k, gadgetK23.v k, h1.symm, h2.symm,
                  Or.inl ⟨k, hkJ, Or.inl ⟨rfl, rfl⟩⟩⟩
              · exact ⟨gadgetK23.v k, gadgetK23.u k, h2.symm, h1.symm,
                  Or.inl ⟨k, hkJ, Or.inr ⟨rfl, rfl⟩⟩⟩
            obtain ⟨q₀, q₁, rfl, rfl, hadj_q⟩ := hstepJ
            rcases ih with ⟨y₁, y₂, hmy1, hty2, hM⟩ | ⟨p₁, p₂, hp1, hg, hp2⟩
            · obtain ⟨hq1_lt, hy1_eq⟩ := embedK23Vert_eq_inl hmy1
              exact Or.inr ⟨q₀, q₁, Or.inl rfl, hadj_q.reachable, Or.inr ⟨y₂, hq1_lt, hty2, hy1_eq ▸ hM⟩⟩
            · have hq1_p1 : (gluedGraphK23 J P lab).Reachable q₁ p₁ := by
                rcases hp1 with heq | ⟨y₁, h₁, hmy1, hM⟩
                · rw [embedK23Vert_inj ha_inj heq]
                · obtain ⟨hq1_lt, hy1_eq⟩ := embedK23Vert_eq_inl hmy1
                  have hr := hM_tip_glued ⟨q₁.val, hq1_lt⟩ ⟨p₁.val, h₁⟩ (hy1_eq ▸ hM)
                  have hq1_eq : (⟨(⟨q₁.val, hq1_lt⟩ : Fin 3).val, by omega⟩ : Fin 5) = q₁ := Fin.ext rfl
                  have hp1_eq : (⟨(⟨p₁.val, h₁⟩ : Fin 3).val, by omega⟩ : Fin 5) = p₁ := Fin.ext rfl
                  rwa [hq1_eq, hp1_eq] at hr
              exact Or.inr ⟨q₀, p₂, Or.inl rfl, hadj_q.reachable.trans (hq1_p1.trans hg), hp2⟩
      have htip5_reach_iff : ∀ p₁ p₂ : Fin 5,
          (G23.toSimpleGraph A).Reachable (embedK23Vert a p₁) (embedK23Vert a p₂) ↔
          (gluedGraphK23 J P lab).Reachable p₁ p₂ := by
        intro p₁ p₂
        constructor
        · intro hr
          rcases hwalk_A _ _ hr with ⟨x₁, x₂, he1, he2, hM⟩ | ⟨q₁, q₂, hq1, hg, hq2⟩
          · obtain ⟨hp1_lt, hx1⟩ := embedK23Vert_eq_inl he1
            obtain ⟨hp2_lt, hx2⟩ := embedK23Vert_eq_inl he2
            have h := hM_tip_glued ⟨p₁.val, hp1_lt⟩ ⟨p₂.val, hp2_lt⟩ (hx1 ▸ hx2 ▸ hM)
            simpa using h
          · have h1 : (gluedGraphK23 J P lab).Reachable p₁ q₁ := by
              rcases hq1 with heq | ⟨x₁, hq1_lt, he1, hM⟩
              · rw [embedK23Vert_inj ha_inj heq]
              · obtain ⟨hp1_lt, hx1⟩ := embedK23Vert_eq_inl he1
                simpa using hM_tip_glued ⟨p₁.val, hp1_lt⟩ ⟨q₁.val, hq1_lt⟩ (hx1 ▸ hM)
            have h2 : (gluedGraphK23 J P lab).Reachable q₂ p₂ := by
              rcases hq2 with heq | ⟨x₂, hq2_lt, he2, hM⟩
              · rw [embedK23Vert_inj ha_inj heq]
              · obtain ⟨hp2_lt, hx2⟩ := embedK23Vert_eq_inl he2
                simpa using hM_tip_glued ⟨q₂.val, hq2_lt⟩ ⟨p₂.val, hp2_lt⟩ (hx2 ▸ hM)
            exact h1.trans (hg.trans h2)
        · exact hglued_to_A p₁ p₂
      -- (B1) `G23.cPlusOut tips5 A = M.cPlusOut tips Z`
      have hOut23_eq : G23.cPlusOut tips5 A = M.cPlusOut tips Z := by
        unfold cPlusOut nonemptyCompsOut nonemptyComps
        symm
        let f : (M.toSimpleGraph Z).ConnectedComponent → (G23.toSimpleGraph A).ConnectedComponent :=
          Quot.lift (fun x => (G23.toSimpleGraph A).connectedComponentMk (Sum.inl x))
            (fun _ _ h => SimpleGraph.ConnectedComponent.eq.mpr (hM_sub_A _ _ h))
        apply Finset.card_bij (fun c _ => f c)
        · intro c hc
          simp only [mem_filter, mem_univ, true_and, mem_image, not_exists, not_and] at hc ⊢
          obtain ⟨⟨v, rfl, hpos⟩, hnotT⟩ := hc
          have hv_not_tips : v ∉ tips := fun ht => hnotT v ht rfl
          have hv_not_ex : ¬ ∃ i : Fin 3, a i = v := fun ⟨i, hi⟩ => hv_not_tips (hi ▸ ha_mem_tips i)
          refine ⟨⟨Sum.inl v, rfl, ?_⟩, ?_⟩
          · rw [show A = combineSum Z J from rfl, hdeg_G23_inl Z J v, dif_neg hv_not_ex, add_zero]; exact hpos
          · intro w hw hmk
            rcases mem_image.mp hw with ⟨p, _, rfl⟩
            have hr := SimpleGraph.ConnectedComponent.exact hmk
            rcases hwalk_A _ _ hr with ⟨x₁, x₂, he1, he2, hM⟩ | ⟨_, q₂, _, _, hq2⟩
            · obtain ⟨hp_lt, hx1⟩ := embedK23Vert_eq_inl he1
              have hx2 : x₂ = v := Sum.inl.inj he2.symm
              exact hnotT (a ⟨p.val, hp_lt⟩) (ha_mem_tips _)
                (SimpleGraph.ConnectedComponent.eq.mpr (hx1 ▸ hx2 ▸ hM))
            · rcases hq2 with heq | ⟨x₂, hq2_lt, he2, hM⟩
              · obtain ⟨hq2_lt, hv_eq⟩ := embedK23Vert_eq_inl heq.symm
                exact hv_not_tips (hv_eq ▸ ha_mem_tips _)
              · have hx2 : x₂ = v := Sum.inl.inj he2.symm
                exact hnotT (a ⟨q₂.val, hq2_lt⟩) (ha_mem_tips _)
                  (SimpleGraph.ConnectedComponent.eq.mpr (hx2 ▸ hM))
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [mem_filter, mem_univ, true_and, mem_image, not_exists, not_and] at hc₁ hc₂
          obtain ⟨v₁, rfl⟩ := c₁.exists_rep
          obtain ⟨v₂, rfl⟩ := c₂.exists_rep
          have hr := SimpleGraph.ConnectedComponent.exact heq
          rcases hwalk_A _ _ hr with ⟨x₁, x₂, he1, he2, hM⟩ | ⟨q₁, _, hq1, _, _⟩
          · have h1 := Sum.inl.inj he1; have h2 := Sum.inl.inj he2
            exact SimpleGraph.ConnectedComponent.eq.mpr (h1 ▸ h2 ▸ hM)
          · exfalso
            rcases hq1 with heq1 | ⟨x₁, hq1_lt, he1, hM⟩
            · obtain ⟨hq1_lt, hv1⟩ := embedK23Vert_eq_inl heq1.symm
              exact hc₁.2 (a ⟨q₁.val, hq1_lt⟩) (ha_mem_tips _) (congrArg _ hv1.symm)
            · have hx1 := Sum.inl.inj he1
              exact hc₁.2 (a ⟨q₁.val, hq1_lt⟩) (ha_mem_tips _)
                (SimpleGraph.ConnectedComponent.eq.mpr (hx1 ▸ hM).symm)
        · intro d hd
          simp only [mem_filter, mem_univ, true_and, mem_image, not_exists, not_and] at hd
          obtain ⟨⟨w, rfl, hpos⟩, hnotT⟩ := hd
          cases w with
          | inr j =>
            exfalso
            let p : Fin 5 := ⟨j.val + 3, by omega⟩
            have hp : embedK23Vert a p = Sum.inr j := by
              have hnot : ¬ p.val < 3 := by dsimp [p]; omega
              simp only [embedK23Vert, hnot, ↓reduceDIte, Sum.inr.injEq]
              exact Fin.ext (by dsimp [p]; omega)
            exact hnotT (Sum.inr j) (mem_image.mpr ⟨p, mem_univ _, hp⟩) rfl
          | inl v =>
            have hv_not_ex : ¬ ∃ i : Fin 3, a i = v := by
              rintro ⟨i, rfl⟩
              have hi5 : embedK23Vert a ⟨i.val, by omega⟩ = Sum.inl (a i) := by
                simp [embedK23Vert, i.isLt]
              exact hnotT (Sum.inl (a i)) (mem_image.mpr ⟨⟨i.val, by omega⟩, mem_univ _, hi5⟩) rfl
            rw [show A = combineSum Z J from rfl, hdeg_G23_inl Z J v, dif_neg hv_not_ex, add_zero] at hpos
            refine ⟨(M.toSimpleGraph Z).connectedComponentMk v, ?_, rfl⟩
            simp only [mem_filter, mem_univ, true_and, mem_image, not_exists, not_and]
            refine ⟨⟨v, rfl, hpos⟩, fun x hx hmk => ?_⟩
            obtain ⟨i, rfl⟩ := (hmem_tips_iff x).mp hx
            have hi5 : embedK23Vert a ⟨i.val, by omega⟩ = Sum.inl (a i) := by simp [embedK23Vert, i.isLt]
            exact hnotT (Sum.inl (a i)) (mem_image.mpr ⟨⟨i.val, by omega⟩, mem_univ _, hi5⟩)
              (SimpleGraph.ConnectedComponent.eq.mpr (hM_sub_A _ _ (SimpleGraph.ConnectedComponent.exact hmk)))
      -- (B2) `G23.cPlusMeet tips5 A = cMeetK23 J P lab`
      have hMeet23_eq : G23.cPlusMeet tips5 A = cMeetK23 J P lab := by
        unfold cPlusMeet nonemptyCompsMeet nonemptyComps cMeetK23
        let g : (gluedGraphK23 J P lab).ConnectedComponent → (G23.toSimpleGraph A).ConnectedComponent :=
          Quot.lift (fun p => (G23.toSimpleGraph A).connectedComponentMk (embedK23Vert a p))
            (fun _ _ h => SimpleGraph.ConnectedComponent.eq.mpr (hglued_to_A _ _ h))
        symm
        apply Finset.card_bij (fun c _ => g c)
        · intro c hc
          simp only [mem_filter, mem_univ, true_and, mem_image] at hc ⊢
          obtain ⟨p, rfl, hpos⟩ := hc
          have hdeg_pos : 0 < G23.deg A (embedK23Vert a p) := by
            by_cases hp : p.val < 3
            · let i : Fin 3 := ⟨p.val, hp⟩
              have hemb : embedK23Vert a p = Sum.inl (a i) := by simp [embedK23Vert, hp, i]
              have hex : ∃ j : Fin 3, a j = a i := ⟨i, rfl⟩
              have hch : Classical.choose hex = i := ha_inj (Classical.choose_spec hex)
              have hp_eq : (⟨(Classical.choose hex).val, by omega⟩ : Fin 5) = p := Fin.ext (by simp [hch, i])
              rw [hemb, show A = combineSum Z J from rfl, hdeg_G23_inl Z J (a i), dif_pos hex, hp_eq, hdegM_tip Z i]
              rcases hpos with h1 | ⟨_, h2⟩
              · omega
              · have hpc : 0 < portCount P i := (mem_filter.mp h2).2
                dsimp only [P] at hpc; omega
            · let j : Fin 2 := ⟨p.val - 3, by omega⟩
              have hemb : embedK23Vert a p = Sum.inr j := by
                simp only [embedK23Vert, hp, ↓reduceDIte, Sum.inr.injEq]; exact Fin.ext rfl
              have hp_eq : (⟨j.val + 3, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp [j]; omega)
              rw [hemb, hdeg_G23_inr Z J j, hp_eq]
              rcases hpos with h1 | ⟨hlt, _⟩
              · exact h1
              · exact absurd hlt hp
          exact ⟨⟨embedK23Vert a p, rfl, hdeg_pos⟩,
            ⟨embedK23Vert a p, mem_image.mpr ⟨p, mem_univ _, rfl⟩, rfl⟩⟩
        · intro c₁ _ c₂ _ heq
          obtain ⟨p₁, rfl⟩ := c₁.exists_rep
          obtain ⟨p₂, rfl⟩ := c₂.exists_rep
          exact SimpleGraph.ConnectedComponent.eq.mpr
            ((htip5_reach_iff p₁ p₂).mp (SimpleGraph.ConnectedComponent.exact heq))
        · intro d hd
          simp only [mem_filter, mem_univ, true_and, mem_image] at hd
          obtain ⟨⟨v, hvd, hpos⟩, ⟨w, hw, hwd⟩⟩ := hd
          rcases mem_image.mp hw with ⟨p, _, rfl⟩
          have hdeg_p : 0 < G23.deg A (embedK23Vert a p) := by
            by_contra h0
            have hr := SimpleGraph.ConnectedComponent.exact (hwd.trans hvd.symm)
            have heq := G23.eq_of_reachable_of_deg_zero (by omega) hr
            rw [heq] at hpos; omega
          refine ⟨(gluedGraphK23 J P lab).connectedComponentMk p, ?_, hwd⟩
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨p, rfl, ?_⟩
          by_cases hp : p.val < 3
          · let i : Fin 3 := ⟨p.val, hp⟩
            have hemb : embedK23Vert a p = Sum.inl (a i) := by simp [embedK23Vert, hp, i]
            have hex : ∃ j : Fin 3, a j = a i := ⟨i, rfl⟩
            have hch : Classical.choose hex = i := ha_inj (Classical.choose_spec hex)
            have hp_eq : (⟨(Classical.choose hex).val, by omega⟩ : Fin 5) = p := Fin.ext (by simp [hch, i])
            rw [hemb, show A = combineSum Z J from rfl, hdeg_G23_inl Z J (a i), dif_pos hex, hp_eq, hdegM_tip Z i] at hdeg_p
            by_cases hJpos : 0 < gadgetK23.deg J p
            · exact Or.inl hJpos
            · exact Or.inr ⟨hp, mem_filter.mpr ⟨mem_univ _, by dsimp only [P, i] at hdeg_p ⊢; omega⟩⟩
          · let j : Fin 2 := ⟨p.val - 3, by omega⟩
            have hemb : embedK23Vert a p = Sum.inr j := by
              simp only [embedK23Vert, hp, ↓reduceDIte, Sum.inr.injEq]; exact Fin.ext rfl
            have hp_eq : (⟨j.val + 3, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp [j]; omega)
            rw [hemb, hdeg_G23_inr Z J j, hp_eq] at hdeg_p
            exact Or.inl hdeg_p
      rw [hOut23_eq, hMeet23_eq]
    -- Combine (A), (B), `gadget_coset_cards`, and `K23_vs_triangle_pointwise`!
    have hcards := gadget_coset_cards P hP
    have hpt := K23_vs_triangle_pointwise P hP lab hval
    have hsum_L : ∑ J ∈ gadgetK23.coset (oddTips5 P), G23.cPlus (combineSum Z J) =
        4 * M.cPlusOut tips Z + ∑ J ∈ gadgetK23.coset (oddTips5 P), cMeetK23 J P lab := by
      rw [Finset.sum_congr rfl fun J _ => hcPlus_G23 J, Finset.sum_add_distrib, Finset.sum_const,
          hcards.2, smul_eq_mul]
    have hsum_R : ∑ J ∈ gadgetK3.coset (oddTips P), G3.cPlus (combineSum Z J) =
        2 * M.cPlusOut tips Z + ∑ J ∈ gadgetK3.coset (oddTips P), cMeetK3 J P lab := by
      rw [Finset.sum_congr rfl fun J _ => hcPlus_G3 J, Finset.sum_add_distrib, Finset.sum_const,
          hcards.1, smul_eq_mul]
    rw [hsum_L, hsum_R]
    cases ho : portOrbit P with
    | o110 => have := hpt.1 (Or.inl ho); simp [this]; omega
    | o211 => have := hpt.1 (Or.inr ho); simp [this]; omega
    | o000 => have := hpt.2 (Or.inl ho); simp; omega
    | o200 => have := hpt.2 (Or.inr (Or.inl ho)); simp; omega
    | o220 => have := hpt.2 (Or.inr (Or.inr (Or.inl ho))); simp; omega
    | o222 => have := hpt.2 (Or.inr (Or.inr (Or.inr ho))); simp; omega
  -- Sum `hpointwise_Z` over all `Z ∈ SigM`!
  have htot : ∑ A ∈ G23.coset ∅, G23.cPlus A ≤
      2 * (∑ B ∈ G3.coset ∅, G3.cPlus B) + 8 * N_R := by
    rw [hsum_G23, hsum_G3]
    calc ∑ Z ∈ SigM, ∑ J ∈ gadgetK23.coset (oddTips5 (portPat Z)), G23.cPlus (combineSum Z J)
        ≤ ∑ Z ∈ SigM, (2 * (∑ J ∈ gadgetK3.coset (oddTips (portPat Z)), G3.cPlus (combineSum Z J)) +
            (if portOrbit (portPat Z) = .o110 ∨ portOrbit (portPat Z) = .o211 then 0 else 1)) :=
          Finset.sum_le_sum hpointwise_Z
      _ = 2 * (∑ Z ∈ SigM, ∑ J ∈ gadgetK3.coset (oddTips (portPat Z)), G3.cPlus (combineSum Z J)) +
            (∑ Z ∈ SigM, if portOrbit (portPat Z) = .o110 ∨ portOrbit (portPat Z) = .o211 then 0 else 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * (∑ Z ∈ SigM, ∑ J ∈ gadgetK3.coset (oddTips (portPat Z)), G3.cPlus (combineSum Z J)) + 8 * N_R := by
          rw [hsum_bad]
  refine ⟨by omega, by omega, ?_⟩
  -- `|G23.coset ∅| = 4 * 32 * N_R = 128 * N_R = 16 * (8 * N_R)`!
  omega

end AbstractK23Comparison

set_option maxHeartbeats 1000000 in
/-- **Exceptional Edge Replacement Theorem:**
If `e₀ = uv` is an edge of a quartic atom `H` of order `n ≥ 6` such that both `u` and `v` have
a neighbor with the same closed neighborhood (which occurs whenever no smoothing at `u` or `v` is
admissible), then deleting `{u, v}` and adding the triangle on their three common neighbors
produces a quartic atom `H'` of order `n - 2 ≥ 5` with `C(H - e₀) ≤ C(H') + 1 / 16`! -/
theorem exceptional_edge_replacement {H : Multigraph V E} (hH : H.IsQuarticAtom)
    (h6 : 6 ≤ Fintype.card V) (e₀ : E)
    (hu_twin : ∃ u' ∈ H.neighbors (H.u e₀), H.closedNeighbors u' = H.closedNeighbors (H.u e₀))
    (hv_twin : ∃ v' ∈ H.neighbors (H.v e₀), H.closedNeighbors v' = H.closedNeighbors (H.v e₀)) :
    let V' := {x : V // x ≠ H.u e₀ ∧ x ≠ H.v e₀}
    let E_M := {e : E // H.u e ≠ H.u e₀ ∧ H.v e ≠ H.u e₀ ∧ H.u e ≠ H.v e₀ ∧ H.v e ≠ H.v e₀}
    ∃ H' : Multigraph V' (E_M ⊕ Fin 3),
      Fintype.card V' = Fintype.card V - 2 ∧
      H'.IsQuarticAtom ∧
      ((H.deleteEdge e₀).coset ∅).card = 2 * (H'.coset ∅).card ∧
      0 < (H'.coset ∅).card ∧
      16 * (∑ A ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus A) ≤
        32 * (∑ B ∈ H'.coset ∅, H'.cPlus B) + ((H.deleteEdge e₀).coset ∅).card := by
  intro V' E_M
  let u := H.u e₀
  let v := H.v e₀
  have huv : u ≠ v := H.loopless e₀
  obtain ⟨a₀, a₁, a₂, ha0u, ha1u, ha2u, ha0v, ha1v, ha2v, h01, h02, h12, hNu, hNv,
      hna01, hna02, hna12⟩ := exceptional_edge_structure hH h6 e₀ hu_twin hv_twin
  have hcardV' : Fintype.card V' = Fintype.card V - 2 := by
    have hbij : Fintype.card V' = ((Finset.univ.erase u).erase v).card := by
      rw [← Finset.card_univ]
      apply Finset.card_bij (fun x _ => x.1)
      · intro x _; exact mem_erase.mpr ⟨x.2.2, mem_erase.mpr ⟨x.2.1, mem_univ _⟩⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro x hx; rw [mem_erase, mem_erase] at hx
        exact ⟨⟨x, hx.2.1, hx.1⟩, mem_univ _, rfl⟩
    rw [hbij, Finset.card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_univ _⟩),
        Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
    omega
  let a : Fin 3 → V' := ![⟨a₀, ha0u, ha0v⟩, ⟨a₁, ha1u, ha1v⟩, ⟨a₂, ha2u, ha2v⟩]
  have ha_inj : Function.Injective a := by
    intro i j h
    have hval := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> simp only [a] at hval ⊢
    all_goals first | rfl | exact absurd hval h01 | exact absurd hval h02 | exact absurd hval h01.symm | exact absurd hval h12 | exact absurd hval h02.symm | exact absurd hval h12.symm
  let M : Multigraph V' E_M :=
    { u := fun e => ⟨H.u e.1, e.2.1, e.2.2.right.1⟩
      v := fun e => ⟨H.v e.1, e.2.2.1, e.2.2.right.2⟩
      loopless := fun e h => H.loopless e.1 (congrArg Subtype.val h) }
  let H' : Multigraph V' (E_M ⊕ Fin 3) := attachK3 M a ha_inj
  let G23 : Multigraph (V' ⊕ Fin 2) (E_M ⊕ Fin 6) := attachK23 M a ha_inj
  let tips : Finset V' := {a 0, a 1, a 2}
  have ha_mem_tips : ∀ i : Fin 3, a i ∈ tips := fun i => by fin_cases i <;> simp [tips]
  let R' : Finset V' := Finset.univ \ tips
  let R : Finset V := Finset.univ \ ({u, v, a₀, a₁, a₂} : Finset V)
  have h5card : ({u, v, a₀, a₁, a₂} : Finset V).card = 5 := by
    have hu0 : u ≠ a₀ := Ne.symm ha0u
    have hu1 : u ≠ a₁ := Ne.symm ha1u
    have hu2 : u ≠ a₂ := Ne.symm ha2u
    have hv0 : v ≠ a₀ := Ne.symm ha0v
    have hv1 : v ≠ a₁ := Ne.symm ha1v
    have hv2 : v ≠ a₂ := Ne.symm ha2v
    rw [Finset.card_insert_of_notMem (by simp [huv, hu0, hu1, hu2]),
        Finset.card_insert_of_notMem (by simp [hv0, hv1, hv2]),
        Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_pair h12]
  -- Every edge of `M` has endpoints in `V'`. No edge of `M` joins two tips!
  have hno_tip_edge : ∀ e : E_M, ¬ (M.u e ∈ tips ∧ M.v e ∈ tips) := by
    rintro e ⟨huT, hvT⟩
    have hadj : H.Adj (M.u e).1 (M.v e).1 := ⟨e.1, mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    have hne : (M.u e).1 ≠ (M.v e).1 := H.loopless e.1
    simp only [tips, mem_insert, mem_singleton, a, Subtype.ext_iff] at huT hvT
    rcases huT with h1 | h1 | h1 <;> rcases hvT with h2 | h2 | h2 <;>
      rw [h1, h2] at hadj hne
    all_goals first | exact hne rfl | exact hna01 hadj | exact hna02 hadj | exact hna12 hadj | exact hna01 hadj.symm | exact hna02 hadj.symm | exact hna12 hadj.symm
  -- Each `a i` has degree 2 in `M`, and every `r ∈ R'` has degree 4 in `M`!
  have hdegM : ∀ x : V', M.deg Finset.univ x = if x ∈ tips then 2 else 4 := by
    intro x
    -- `M.deg univ x` = `H.deg univ x.1` minus edges between `x.1` and `{u, v}`.
    let incX := H.starAt x.1
    let toUV := incX.filter fun e => H.u e = u ∨ H.v e = u ∨ H.u e = v ∨ H.v e = v
    let notToUV := incX.filter fun e => ¬ (H.u e = u ∨ H.v e = u ∨ H.u e = v ∨ H.v e = v)
    have hpart := Finset.card_filter_add_card_filter_not (s := incX)
      (p := fun e => H.u e = u ∨ H.v e = u ∨ H.u e = v ∨ H.v e = v)
    have hM_eq : M.deg Finset.univ x = notToUV.card := by
      unfold deg
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he
        simp only [mem_filter, mem_univ, true_and, M] at he
        simp only [notToUV, incX, starAt, mem_filter, mem_univ, true_and, not_or]
        refine ⟨?_, e.2.1, e.2.2.1, e.2.2.right.1, e.2.2.right.2⟩
        rcases he with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro e he
        simp only [notToUV, incX, starAt, mem_filter, mem_univ, true_and, not_or] at he
        refine ⟨⟨e, he.2.1, he.2.2.1, he.2.2.right.1, he.2.2.right.2⟩, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and, M]
        rcases he.1 with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
    have hinc4 : incX.card = 4 := hH.reg4 x.1
    -- Map `toUV` bijectively to `{u, v} ∩ H.neighbors x.1` via `H.otherEnd x.1`!
    have htoUV_eq : toUV.card = (({u, v} : Finset V) ∩ H.neighbors x.1).card := by
      apply Finset.card_bij (fun e _ => H.otherEnd x.1 e)
      · intro e he
        simp only [toUV, incX, starAt, mem_filter, mem_univ, true_and] at he
        rw [mem_inter]
        refine ⟨?_, mem_filter.mpr ⟨mem_univ _, H.adj_otherEnd (mem_univ e) he.1⟩⟩
        simp only [mem_insert, mem_singleton, otherEnd]
        have hx1 : x.1 ≠ u := x.2.1; have hx2 : x.1 ≠ v := x.2.2
        rcases he.1 with h | h
        · rw [if_pos h]
          rcases he.2 with h' | h' | h' | h'
          · exact absurd (h.symm.trans h') hx1
          · exact Or.inl h'
          · exact absurd (h.symm.trans h') hx2
          · exact Or.inr h'
        · have hne : H.u e ≠ x.1 := fun hu' => H.loopless e (hu'.trans h.symm)
          rw [if_neg hne]
          rcases he.2 with h' | h' | h' | h'
          · exact Or.inl h'
          · exact absurd (h.symm.trans h') hx1
          · exact Or.inr h'
          · exact absurd (h.symm.trans h') hx2
      · intro e₁ he₁ e₂ he₂ heq
        exact H.otherEnd_inj_of_simple hH.simple
          (mem_filter.mp (mem_filter.mp he₁).1).2 (mem_filter.mp (mem_filter.mp he₂).1).2 heq
      · intro w hw
        rw [mem_inter] at hw
        obtain ⟨e, _, huv'⟩ := (mem_filter.mp hw.2).2
        simp only [mem_insert, mem_singleton] at hw
        refine ⟨e, ?_, ?_⟩
        · simp only [toUV, incX, starAt, mem_filter, mem_univ, true_and]
          rcases huv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨Or.inl h1, by rcases hw.1 with rfl | rfl <;> tauto⟩
          · exact ⟨Or.inr h2, by rcases hw.1 with rfl | rfl <;> tauto⟩
        · unfold otherEnd
          rcases huv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · have hne : H.u e ≠ x.1 := fun hu' => H.loopless e (hu'.trans h2.symm)
            rw [if_neg hne, h1]
    split_ifs with hxT
    · have hu_in : u ∈ H.neighbors x.1 := by
        rw [H.mem_neighbors_comm, hNu]
        simp only [tips, a, mem_insert, mem_singleton, Subtype.ext_iff] at hxT
        rcases hxT with h | h | h <;> rw [h] <;> simp
      have hv_in : v ∈ H.neighbors x.1 := by
        rw [H.mem_neighbors_comm, hNv]
        simp only [tips, a, mem_insert, mem_singleton, Subtype.ext_iff] at hxT
        rcases hxT with h | h | h <;> rw [h] <;> simp
      have hinter : ({u, v} : Finset V) ∩ H.neighbors x.1 = {u, v} := by
        ext w; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
      rw [hinter, Finset.card_pair huv] at htoUV_eq
      change toUV.card + notToUV.card = incX.card at hpart
      omega
    · have hx_ne_tips : x.1 ≠ a₀ ∧ x.1 ≠ a₁ ∧ x.1 ≠ a₂ := by
        refine ⟨?_, ?_, ?_⟩
        · intro h; exact hxT (by simp only [tips, mem_insert, mem_singleton]; left; exact Subtype.ext h)
        · intro h; exact hxT (by simp only [tips, mem_insert, mem_singleton]; right; left; exact Subtype.ext h)
        · intro h; exact hxT (by simp only [tips, mem_insert, mem_singleton]; right; right; exact Subtype.ext h)
      have hu_not : u ∉ H.neighbors x.1 := by
        rw [H.mem_neighbors_comm, hNu]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨x.2.2, hx_ne_tips.1, hx_ne_tips.2.1, hx_ne_tips.2.2⟩
      have hv_not : v ∉ H.neighbors x.1 := by
        rw [H.mem_neighbors_comm, hNv]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨x.2.1, hx_ne_tips.1, hx_ne_tips.2.1, hx_ne_tips.2.2⟩
      have hinter : ({u, v} : Finset V) ∩ H.neighbors x.1 = ∅ := by
        ext w; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> assumption
      rw [hinter, card_empty] at htoUV_eq
      change toUV.card + notToUV.card = incX.card at hpart
      omega
  -- Check `|H.edgesCut R| = 6`, so `|R| ≥ 2`, `|V'| ≥ 5`, and `H[R]` (hence `M[R']`) is connected!
  have hcutR_card : (H.edgesCut R).card = 6 := by
    -- Every edge in `H.edgesCut R` has one endpoint in `R` and the other in `{a₀, a₁, a₂}` (since `u, v` have all neighbors in `{u, v, a₀, a₁, a₂}`),
    -- so `H.edgesCut R` bijects with the 6 edges of `M` incident to `tips`!
    have hbij : (H.edgesCut R).card = (Finset.univ.filter fun e : E_M => M.u e ∈ tips ∨ M.v e ∈ tips).card := by
      symm
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he
        simp only [mem_filter, mem_univ, true_and] at he
        have hnotboth := hno_tip_edge e
        simp only [edgesCut, R, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, not_or]
        rcases he with huT | hvT
        · have hv_not : M.v e ∉ tips := fun h => hnotboth ⟨huT, h⟩
          right
          refine ⟨fun h => ?_, e.2.2.1, e.2.2.right.2, ?_, ?_, ?_⟩
          · simp only [tips, a, mem_insert, mem_singleton] at huT
            rcases huT with h1 | h1 | h1
            · exact h.2.2.1 (congrArg Subtype.val h1)
            · exact h.2.2.right.1 (congrArg Subtype.val h1)
            · exact h.2.2.right.2 (congrArg Subtype.val h1)
          · intro h; exact hv_not (by simp only [tips, mem_insert, mem_singleton]; left; exact Subtype.ext h)
          · intro h; exact hv_not (by simp only [tips, mem_insert, mem_singleton]; right; left; exact Subtype.ext h)
          · intro h; exact hv_not (by simp only [tips, mem_insert, mem_singleton]; right; right; exact Subtype.ext h)
        · have hu_not : M.u e ∉ tips := fun h => hnotboth ⟨h, hvT⟩
          left
          refine ⟨⟨e.2.1, e.2.2.right.1, ?_, ?_, ?_⟩, fun h => ?_⟩
          · intro h; exact hu_not (by simp only [tips, mem_insert, mem_singleton]; left; exact Subtype.ext h)
          · intro h; exact hu_not (by simp only [tips, mem_insert, mem_singleton]; right; left; exact Subtype.ext h)
          · intro h; exact hu_not (by simp only [tips, mem_insert, mem_singleton]; right; right; exact Subtype.ext h)
          · simp only [tips, a, mem_insert, mem_singleton] at hvT
            rcases hvT with h1 | h1 | h1
            · exact h.2.2.1 (congrArg Subtype.val h1)
            · exact h.2.2.right.1 (congrArg Subtype.val h1)
            · exact h.2.2.right.2 (congrArg Subtype.val h1)
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro e he
        simp only [edgesCut, R, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, not_or] at he
        have hnotUV : H.u e ≠ u ∧ H.v e ≠ u ∧ H.u e ≠ v ∧ H.v e ≠ v := by
          rcases he with ⟨huR, hv5⟩ | ⟨hu5, hvR⟩
          · refine ⟨huR.1, ?_, huR.2.1, ?_⟩
            · intro hvu
              have : H.u e ∈ H.neighbors u := mem_filter.mpr ⟨mem_univ _, ⟨e, mem_univ _, Or.inr ⟨rfl, hvu⟩⟩⟩
              rw [hNu] at this; simp only [mem_insert, mem_singleton] at this
              rcases this with h | h | h | h <;> [exact huR.2.1 h; exact huR.2.2.1 h; exact huR.2.2.right.1 h; exact huR.2.2.right.2 h]
            · intro hvv
              have : H.u e ∈ H.neighbors v := mem_filter.mpr ⟨mem_univ _, ⟨e, mem_univ _, Or.inr ⟨rfl, hvv⟩⟩⟩
              rw [hNv] at this; simp only [mem_insert, mem_singleton] at this
              rcases this with h | h | h | h <;> [exact huR.1 h; exact huR.2.2.1 h; exact huR.2.2.right.1 h; exact huR.2.2.right.2 h]
          · refine ⟨?_, hvR.1, ?_, hvR.2.1⟩
            · intro huu
              have : H.v e ∈ H.neighbors u := mem_filter.mpr ⟨mem_univ _, ⟨e, mem_univ _, Or.inl ⟨huu, rfl⟩⟩⟩
              rw [hNu] at this; simp only [mem_insert, mem_singleton] at this
              rcases this with h | h | h | h <;> [exact hvR.2.1 h; exact hvR.2.2.1 h; exact hvR.2.2.right.1 h; exact hvR.2.2.right.2 h]
            · intro huv'
              have : H.v e ∈ H.neighbors v := mem_filter.mpr ⟨mem_univ _, ⟨e, mem_univ _, Or.inl ⟨huv', rfl⟩⟩⟩
              rw [hNv] at this; simp only [mem_insert, mem_singleton] at this
              rcases this with h | h | h | h <;> [exact hvR.1 h; exact hvR.2.2.1 h; exact hvR.2.2.right.1 h; exact hvR.2.2.right.2 h]
        refine ⟨⟨e, hnotUV⟩, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and, tips, M, mem_insert, mem_singleton]
        rcases he with ⟨_, hv5⟩ | ⟨hu5, _⟩
        · right; push Not at hv5
          by_cases h0 : H.v e = a₀
          · exact Or.inl (Subtype.ext h0)
          · by_cases h1 : H.v e = a₁
            · exact Or.inr (Or.inl (Subtype.ext h1))
            · exact Or.inr (Or.inr (Subtype.ext (hv5 hnotUV.2.1 hnotUV.2.2.2 h0 h1)))
        · left; push Not at hu5
          by_cases h0 : H.u e = a₀
          · exact Or.inl (Subtype.ext h0)
          · by_cases h1 : H.u e = a₁
            · exact Or.inr (Or.inl (Subtype.ext h1))
            · exact Or.inr (Or.inr (Subtype.ext (hu5 hnotUV.1 hnotUV.2.2.1 h0 h1)))
    rw [hbij]
    have hhand := M.handshake_univ tips
    have hin0 : (M.edgesIn tips).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he; exact hno_tip_edge e (mem_filter.mp he).2
    have hsum6 : ∑ x ∈ tips, M.deg Finset.univ x = 6 := by
      have hcard3 : tips.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ha_inj.eq_iff]),
            Finset.card_pair (by simp [ha_inj.eq_iff])]
      calc ∑ x ∈ tips, M.deg Finset.univ x = ∑ _x ∈ tips, 2 :=
            Finset.sum_congr rfl fun x hx => by rw [hdegM x, if_pos hx]
        _ = 6 := by simp [hcard3]
    have hcut_eq : (Finset.univ.filter fun e : E_M => M.u e ∈ tips ∨ M.v e ∈ tips) = M.edgesCut tips := by
      ext e; simp only [edgesCut, mem_filter, mem_univ, true_and]
      have hnb := hno_tip_edge e; tauto
    rw [hcut_eq]; omega
  have hR_ge2 : 2 ≤ R.card := by
    by_contra hlt2
    have hRle1 : R.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hRle1 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at hcutR_card
      have : H.edgesCut ∅ = ∅ := by ext e; simp [edgesCut]
      rw [this, card_empty] at hcutR_card; omega
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
      rw [hr, H.edgesCut_singleton r, hH.reg4 r] at hcutR_card; omega
  have hV'_ge5 : 5 ≤ Fintype.card V' := by
    have hRcard : R.card = Fintype.card V - 5 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h5card]
    omega
  -- Prove `M[R']` is connected (using `|H.edgesCut R| = 6 < 8`)!
  have hR'conn : ∀ r₁ ∈ R', ∀ r₂ ∈ R', (M.toSimpleGraph (M.edgesIn R')).Reachable r₁ r₂ := by
    -- First show `H[R]` is connected.
    have hHR_conn : ∀ x ∈ R, ∀ y ∈ R, (H.toSimpleGraph (H.edgesIn R)).Reachable x y := by
      apply H.induced_connected_of_cut R
      intro A hAne hAssub
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      let B : Finset V := R \ A
      obtain ⟨w, hwR, hwA⟩ := Finset.exists_of_ssubset hAssub
      have hBne : B.Nonempty := ⟨w, mem_sdiff.mpr ⟨hwR, hwA⟩⟩
      have hAuniv : A ≠ Finset.univ := fun h => by
        have : u ∈ R := hAssub.subset (h ▸ mem_univ u)
        simp [R] at this
      have hBuniv : B ≠ Finset.univ := fun h => by
        have huB : u ∈ B := h ▸ mem_univ u
        have : u ∈ R := Finset.sdiff_subset huB
        simp [R] at this
      have hA4 := hH.four_ec A hAne hAuniv
      have hB4 := hH.four_ec B hBne hBuniv
      have hAsub : H.edgesCut A ⊆ H.edgesCut R := by
        intro e he
        simp only [edgesCut, mem_filter, mem_univ, true_and] at he ⊢
        rcases he with ⟨huA, hvA⟩ | ⟨huA, hvA⟩
        · have huR := hAssub.subset huA
          refine Or.inl ⟨huR, fun hvR => ?_⟩
          have : e ∈ H.edgesIn R ∩ H.edgesCut A :=
            mem_inter.mpr ⟨by simp [edgesIn, huR, hvR], by simp [edgesCut, huA, hvA]⟩
          rw [hempty] at this; exact notMem_empty _ this
        · have hvR := hAssub.subset hvA
          refine Or.inr ⟨fun huR => ?_, hvR⟩
          have : e ∈ H.edgesIn R ∩ H.edgesCut A :=
            mem_inter.mpr ⟨by simp [edgesIn, huR, hvR], by simp [edgesCut, huA, hvA]⟩
          rw [hempty] at this; exact notMem_empty _ this
      have hBsub : H.edgesCut B ⊆ H.edgesCut R := by
        intro e he
        simp only [edgesCut, mem_filter, mem_univ, true_and] at he ⊢
        rcases he with ⟨huB, hvB⟩ | ⟨huB, hvB⟩
        · have huR := (mem_sdiff.mp huB).1; have huA := (mem_sdiff.mp huB).2
          refine Or.inl ⟨huR, fun hvR => ?_⟩
          have hvA : H.v e ∈ A := by by_contra h; exact hvB (mem_sdiff.mpr ⟨hvR, h⟩)
          have : e ∈ H.edgesIn R ∩ H.edgesCut A :=
            mem_inter.mpr ⟨by simp [edgesIn, huR, hvR], by simp [edgesCut, huA, hvA]⟩
          rw [hempty] at this; exact notMem_empty _ this
        · have hvR := (mem_sdiff.mp hvB).1; have hvA := (mem_sdiff.mp hvB).2
          refine Or.inr ⟨fun huR => ?_, hvR⟩
          have huA : H.u e ∈ A := by by_contra h; exact huB (mem_sdiff.mpr ⟨huR, h⟩)
          have : e ∈ H.edgesIn R ∩ H.edgesCut A :=
            mem_inter.mpr ⟨by simp [edgesIn, huR, hvR], by simp [edgesCut, huA, hvA]⟩
          rw [hempty] at this; exact notMem_empty _ this
      have hdisj : Disjoint (H.edgesCut A) (H.edgesCut B) := by
        rw [Finset.disjoint_left]
        intro e heA heB
        have heR := hAsub heA
        simp only [edgesCut, mem_filter, mem_univ, true_and] at heA heB heR
        rcases heR with ⟨_, hvR⟩ | ⟨huR, _⟩
        · have hvA : H.v e ∉ A := fun h => hvR (hAssub.subset h)
          have hvB : H.v e ∉ B := fun h => hvR (mem_sdiff.mp h).1
          exact (mem_sdiff.mp (heB.resolve_right (fun h => hvB h.2)).1).2
            (heA.resolve_right (fun h => hvA h.2)).1
        · have huA : H.u e ∉ A := fun h => huR (hAssub.subset h)
          have huB : H.u e ∉ B := fun h => huR (mem_sdiff.mp h).1
          exact (mem_sdiff.mp (heB.resolve_left (fun h => huB h.1)).2).2
            (heA.resolve_left (fun h => huA h.1)).2
      have hge8 : 8 ≤ (H.edgesCut R).card := by
        calc 8 ≤ (H.edgesCut A).card + (H.edgesCut B).card := by omega
          _ = (H.edgesCut A ∪ H.edgesCut B).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (H.edgesCut R).card := Finset.card_le_card (Finset.union_subset hAsub hBsub)
      omega
    intro r₁ hr₁ r₂ hr₂
    have hR_iff : ∀ x : V', x ∈ R' ↔ x.1 ∈ R := by
      intro x
      simp only [R', R, tips, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
      constructor
      · rintro ⟨h0, h1, h2⟩
        exact ⟨x.2.1, x.2.2, fun h => h0 (Subtype.ext h), fun h => h1 (Subtype.ext h), fun h => h2 (Subtype.ext h)⟩
      · rintro ⟨_, _, h0, h1, h2⟩
        exact ⟨fun h => h0 (congrArg Subtype.val h), fun h => h1 (congrArg Subtype.val h), fun h => h2 (congrArg Subtype.val h)⟩
    obtain ⟨w⟩ := hHR_conn r₁.1 ((hR_iff r₁).mp hr₁) r₂.1 ((hR_iff r₂).mp hr₂)
    suffices ∀ {x y : V} (q : (H.toSimpleGraph (H.edgesIn R)).Walk x y)
        (hx : x ∈ R) (hy : y ∈ R),
        (M.toSimpleGraph (M.edgesIn R')).Reachable
          ⟨x, by simp only [R, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hx; exact ⟨hx.1, hx.2.1⟩⟩
          ⟨y, by simp only [R, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hy; exact ⟨hy.1, hy.2.1⟩⟩ from
      this w ((hR_iff r₁).mp hr₁) ((hR_iff r₂).mp hr₂)
    intro x y q hx hy
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x m y hxm _ ih =>
      rcases hxm with ⟨e, heR, huv⟩
      have heIn : H.u e ∈ R ∧ H.v e ∈ R := (mem_filter.mp heR).2
      have hmR : m ∈ R := by rcases huv with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2 ▸ heIn.2; exact h1 ▸ heIn.1]
      have he_uv : H.u e ≠ u ∧ H.v e ≠ u ∧ H.u e ≠ v ∧ H.v e ≠ v := by
        simp only [R, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at heIn
        exact ⟨heIn.1.1, heIn.2.1, heIn.1.2.1, heIn.2.2.1⟩
      have heM : (⟨e, he_uv⟩ : E_M) ∈ M.edgesIn R' := by
        simp only [edgesIn, mem_filter, mem_univ, true_and, hR_iff]
        exact heIn
      have hadjM : (M.toSimpleGraph (M.edgesIn R')).Adj
          ⟨x, by simp only [R, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hx; exact ⟨hx.1, hx.2.1⟩⟩
          ⟨m, by simp only [R, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hmR; exact ⟨hmR.1, hmR.2.1⟩⟩ :=
        ⟨⟨e, he_uv⟩, heM, by
          rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
      exact hadjM.reachable.trans (ih hmR hy)
  -- Prove `H'.IsQuarticAtom` via `IsQuarticAtom.mk_of_proper_cut`!
  have hH'_atom : H'.IsQuarticAtom := by
    apply IsQuarticAtom.mk_of_proper_cut hV'_ge5
    · -- 4-regular
      intro x
      -- Split `H'.deg univ x` into `E_M` edges + `Fin 3` triangle edges.
      let oldE : Finset E_M := Finset.univ.filter fun e => M.u e = x ∨ M.v e = x
      let triE : Finset (Fin 3) := Finset.univ.filter fun k => a (gadgetK3.u k) = x ∨ a (gadgetK3.v k) = x
      have hsplit : H'.deg Finset.univ x = oldE.card + triE.card := by
        unfold deg
        have hdisj : Disjoint (oldE.map ⟨Sum.inl, Sum.inl_injective⟩)
            (triE.map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          rcases mem_map.mp h1 with ⟨_, _, rfl⟩; rcases mem_map.mp h2 with ⟨_, _, h⟩; simp at h
        have hun : (Finset.univ.filter fun e => H'.u e = x ∨ H'.v e = x) =
            oldE.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ triE.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext e; cases e with
          | inl em => simp [oldE, H', attachK3]
          | inr k => simp [triE, H', attachK3]
        rw [hun, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      have hold : oldE.card = if x ∈ tips then 2 else 4 := hdegM x
      have htri : triE.card = if x ∈ tips then 2 else 0 := by
        split_ifs with hxT
        · simp only [tips, mem_insert, mem_singleton] at hxT
          rcases hxT with rfl | rfl | rfl
          · have : triE = {0, 2} := by
              ext k; fin_cases k <;> simp [triE, gadgetK3, ha_inj.eq_iff]
            rw [this]; decide
          · have : triE = {0, 1} := by
              ext k; fin_cases k <;> simp [triE, gadgetK3, ha_inj.eq_iff]
            rw [this]; decide
          · have : triE = {1, 2} := by
              ext k; fin_cases k <;> simp [triE, gadgetK3, ha_inj.eq_iff]
            rw [this]; decide
        · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro k hk; simp only [triE, mem_filter, mem_univ, true_and] at hk
          rcases hk with h | h <;> exact hxT (h ▸ ha_mem_tips _)
      rw [hsplit, hold, htri]; split_ifs <;> rfl
    · -- Proper cut ≥ 6: put `u, v` on the side containing at least 2 of `{a 0, a 1, a 2}`!
      intro X hX1 hX2
      -- WLOG `2 ≤ (tips ∩ X).card` (otherwise replace `X` by `univ \ X`).
      suffices hmain : ∀ Y : Finset V', 2 ≤ Y.card → 2 ≤ (Finset.univ \ Y).card →
          2 ≤ (tips ∩ Y).card → 6 ≤ (H'.edgesCut Y).card by
        by_cases h2 : 2 ≤ (tips ∩ X).card
        · exact hmain X hX1 hX2 h2
        · have hdisj : Disjoint (tips ∩ X) (tips ∩ (Finset.univ \ X)) := by
            rw [Finset.disjoint_left]; intro z h1 h2; exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
          have hun : (tips ∩ X) ∪ (tips ∩ (Finset.univ \ X)) = tips := by
            ext z; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          have htips3 : tips.card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [ha_inj.eq_iff]),
                Finset.card_pair (by simp [ha_inj.eq_iff])]
          have hsum3 : (tips ∩ X).card + (tips ∩ (Finset.univ \ X)).card = 3 := by
            rw [← Finset.card_union_of_disjoint hdisj, hun, htips3]
          rw [← H'.edgesCut_sdiff_univ X]
          have hcompl : Finset.univ \ (Finset.univ \ X) = X := by ext z; simp
          exact hmain (Finset.univ \ X) hX2 (by rw [hcompl]; exact hX1) (by omega)
      intro Y hY1 hY2 hYtips
      -- Lift `Y` to `L = Y.map Subtype.val ∪ {u, v}` in `H`.
      let L : Finset V := insert u (insert v (Y.map ⟨Subtype.val, Subtype.val_injective⟩))
      have hL1 : 2 ≤ L.card := by
        have hsub : Y.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ L := fun z hz =>
          mem_insert_of_mem (mem_insert_of_mem hz)
        have := Finset.card_le_card hsub; rw [Finset.card_map] at this; omega
      have hL2 : 2 ≤ (Finset.univ \ L).card := by
        have hsub : (Finset.univ \ Y).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Finset.univ \ L := by
          intro w hw
          rcases mem_map.mp hw with ⟨z, hz, rfl⟩
          rw [mem_sdiff] at hz ⊢
          refine ⟨mem_univ _, ?_⟩
          simp only [L, mem_insert, mem_map, Function.Embedding.coeFn_mk, not_or, not_exists, not_and]
          exact ⟨z.2.1, z.2.2, fun z' hz' heq => hz.2 ((Subtype.ext heq) ▸ hz')⟩
        have := Finset.card_le_card hsub; rw [Finset.card_map] at this; omega
      have hH6 := hH.proper_cut_ge_six L hL1 hL2
      -- Compare `(H'.edgesCut Y).card` with `(H.edgesCut L).card`:
      -- Both equal `(M.edgesCut Y).card` + `(if tips ⊆ Y then 0 else 2)`!
      let triCut : Finset (Fin 3) := Finset.univ.filter fun k =>
        (a (gadgetK3.u k) ∈ Y ∧ a (gadgetK3.v k) ∉ Y) ∨ (a (gadgetK3.u k) ∉ Y ∧ a (gadgetK3.v k) ∈ Y)
      have hH'_split : (H'.edgesCut Y).card = (M.edgesCut Y).card + triCut.card := by
        have hdisj : Disjoint ((M.edgesCut Y).map ⟨Sum.inl, Sum.inl_injective⟩)
            (triCut.map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          rcases mem_map.mp h1 with ⟨_, _, rfl⟩; rcases mem_map.mp h2 with ⟨_, _, h⟩; simp at h
        have hun : H'.edgesCut Y = (M.edgesCut Y).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            triCut.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext e; cases e with
          | inl em => simp [edgesCut, H', attachK3]
          | inr k => simp [edgesCut, triCut, H', attachK3]
        rw [hun, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      -- In `H`, `H.edgesCut L` splits into `E_M`-edges (= `M.edgesCut Y`) and edges incident to `{u, v}`!
      let HcutM := (H.edgesCut L).filter fun e => H.u e ≠ u ∧ H.v e ≠ u ∧ H.u e ≠ v ∧ H.v e ≠ v
      let HcutUV := (H.edgesCut L).filter fun e => ¬ (H.u e ≠ u ∧ H.v e ≠ u ∧ H.u e ≠ v ∧ H.v e ≠ v)
      have hHpart := Finset.card_filter_add_card_filter_not (s := H.edgesCut L)
        (p := fun e => H.u e ≠ u ∧ H.v e ≠ u ∧ H.u e ≠ v ∧ H.v e ≠ v)
      have hHcutM_eq : HcutM.card = (M.edgesCut Y).card := by
        symm
        apply Finset.card_bij (fun e _ => e.1)
        · intro e he
          simp only [edgesCut, mem_filter, mem_univ, true_and] at he
          simp only [HcutM, edgesCut, L, mem_filter, mem_univ, true_and, mem_insert, mem_map,
            Function.Embedding.coeFn_mk]
          refine ⟨?_, e.2⟩
          rcases he with ⟨huY, hvY⟩ | ⟨huY, hvY⟩
          · left; refine ⟨Or.inr (Or.inr ⟨M.u e, huY, rfl⟩), ?_⟩
            rintro (h1 | h2 | ⟨z, hz, hze⟩)
            · exact e.2.2.1 h1
            · exact e.2.2.right.2 h2
            · exact hvY ((Subtype.ext hze : z = M.v e) ▸ hz)
          · right; refine ⟨?_, Or.inr (Or.inr ⟨M.v e, hvY, rfl⟩)⟩
            rintro (h1 | h2 | ⟨z, hz, hze⟩)
            · exact e.2.1 h1
            · exact e.2.2.right.1 h2
            · exact huY ((Subtype.ext hze : z = M.u e) ▸ hz)
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro e he
          simp only [HcutM, edgesCut, L, mem_filter, mem_univ, true_and, mem_insert, mem_map,
            Function.Embedding.coeFn_mk] at he
          refine ⟨⟨e, he.2⟩, ?_, rfl⟩
          simp only [edgesCut, mem_filter, mem_univ, true_and]
          rcases he.1 with ⟨huL, hvL⟩ | ⟨huL, hvL⟩
          · left
            rcases huL with h1 | h2 | ⟨z, hz, hze⟩
            · exact absurd h1 he.2.1
            · exact absurd h2 he.2.2.right.1
            · exact ⟨(Subtype.ext hze : z = M.u ⟨e, he.2⟩) ▸ hz,
                fun hvY => hvL (Or.inr (Or.inr ⟨M.v ⟨e, he.2⟩, hvY, rfl⟩))⟩
          · right
            rcases hvL with h1 | h2 | ⟨z, hz, hze⟩
            · exact absurd h1 he.2.2.1
            · exact absurd h2 he.2.2.right.2
            · exact ⟨fun huY => huL (Or.inr (Or.inr ⟨M.u ⟨e, he.2⟩, huY, rfl⟩)),
                (Subtype.ext hze : z = M.v ⟨e, he.2⟩) ▸ hz⟩
      -- Show `HcutUV.card = triCut.card` (both are `0` if `tips ⊆ Y`, and `2` if `|tips ∩ Y| = 2`)!
      have hUV_le_tri : HcutUV.card ≤ triCut.card := by
        -- Every edge in `HcutUV` has one end in `{u, v}` and the other end in `tips \ Y`!
        let missing := tips \ Y
        have hmissing_le1 : missing.card ≤ 1 := by
          have htips3 : tips.card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [ha_inj.eq_iff]),
                Finset.card_pair (by simp [ha_inj.eq_iff])]
          have hsd_add : missing.card + (tips ∩ Y).card = tips.card := Finset.card_sdiff_add_card_inter tips Y
          omega
        -- Each edge in `HcutUV` connects `{u, v}` to some `z ∈ missing`, so `HcutUV.card ≤ 2 * missing.card`!
        have hHcutUV_le : HcutUV.card ≤ 2 * missing.card := by
          -- Map `e ∈ HcutUV` injectively to `(Bool, V')` recording `(is_u, other_end_in_missing)`!
          have hinj_card : HcutUV.card ≤ ((Finset.univ : Finset Bool) ×ˢ missing).card := by
            have hle : HcutUV.card ≤ ((Finset.univ : Finset Bool) ×ˢ missing).card := by
              have hmaps : ∀ e ∈ HcutUV,
                  ∃ p ∈ ((Finset.univ : Finset Bool) ×ˢ missing),
                    (if p.1 then (H.u e = u ∧ H.v e = p.2.1) ∨ (H.v e = u ∧ H.u e = p.2.1)
                     else (H.u e = v ∧ H.v e = p.2.1) ∨ (H.v e = v ∧ H.u e = p.2.1)) := by
                intro e he
                simp only [HcutUV, edgesCut, L, mem_filter, mem_univ, true_and, mem_insert, mem_map,
                  Function.Embedding.coeFn_mk] at he
                have huL : u ∈ L := mem_insert_self u _
                have hvL : v ∈ L := mem_insert_of_mem (mem_insert_self v _)
                -- The endpoint outside `L` is `≠ u, v` and adjacent to `u` or `v`, hence in `missing`!
                have hnotUV : ¬ (H.u e ≠ u ∧ H.v e ≠ u ∧ H.u e ≠ v ∧ H.v e ≠ v) := he.2
                rcases he.1 with ⟨hu_in, hv_out⟩ | ⟨hu_out, hv_in⟩
                · have hv_ne_u : H.v e ≠ u := fun h => hv_out (h ▸ Or.inl rfl)
                  have hv_ne_v : H.v e ≠ v := fun h => hv_out (h ▸ Or.inr (Or.inl rfl))
                  have hu_uv : H.u e = u ∨ H.u e = v := by
                    by_contra h; push Not at h; exact hnotUV ⟨h.1, hv_ne_u, h.2, hv_ne_v⟩
                  let z : V' := ⟨H.v e, hv_ne_u, hv_ne_v⟩
                  have hzY : z ∉ Y := fun h => hv_out (Or.inr (Or.inr ⟨z, h, rfl⟩))
                  have hzT : z ∈ tips := by
                    rcases hu_uv with h | h
                    · have hN : H.v e ∈ H.neighbors u := mem_filter.mpr ⟨mem_univ _, ⟨e, mem_univ _, Or.inl ⟨h, rfl⟩⟩⟩
                      rw [hNu] at hN; simp only [mem_insert, mem_singleton] at hN
                      rcases hN with h' | h' | h' | h'
                      · exact absurd h' hv_ne_v
                      · simp [tips, a, Subtype.ext_iff, z, h']
                      · simp [tips, a, Subtype.ext_iff, z, h']
                      · simp [tips, a, Subtype.ext_iff, z, h']
                    · have hN : H.v e ∈ H.neighbors v := mem_filter.mpr ⟨mem_univ _, ⟨e, mem_univ _, Or.inl ⟨h, rfl⟩⟩⟩
                      rw [hNv] at hN; simp only [mem_insert, mem_singleton] at hN
                      rcases hN with h' | h' | h' | h'
                      · exact absurd h' hv_ne_u
                      · simp [tips, a, Subtype.ext_iff, z, h']
                      · simp [tips, a, Subtype.ext_iff, z, h']
                      · simp [tips, a, Subtype.ext_iff, z, h']
                  rcases hu_uv with h | h
                  · exact ⟨(true, z), mem_product.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hzT, hzY⟩⟩, Or.inl ⟨h, rfl⟩⟩
                  · exact ⟨(false, z), mem_product.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hzT, hzY⟩⟩, Or.inl ⟨h, rfl⟩⟩
                · have hu_ne_u : H.u e ≠ u := fun h => hu_out (h ▸ Or.inl rfl)
                  have hu_ne_v : H.u e ≠ v := fun h => hu_out (h ▸ Or.inr (Or.inl rfl))
                  have hv_uv : H.v e = u ∨ H.v e = v := by
                    by_contra h; push Not at h; exact hnotUV ⟨hu_ne_u, h.1, hu_ne_v, h.2⟩
                  let z : V' := ⟨H.u e, hu_ne_u, hu_ne_v⟩
                  have hzY : z ∉ Y := fun h => hu_out (Or.inr (Or.inr ⟨z, h, rfl⟩))
                  have hzT : z ∈ tips := by
                    rcases hv_uv with h | h
                    · have hN : H.u e ∈ H.neighbors u := mem_filter.mpr ⟨mem_univ _, ⟨e, mem_univ _, Or.inr ⟨rfl, h⟩⟩⟩
                      rw [hNu] at hN; simp only [mem_insert, mem_singleton] at hN
                      rcases hN with h' | h' | h' | h'
                      · exact absurd h' hu_ne_v
                      · simp [tips, a, Subtype.ext_iff, z, h']
                      · simp [tips, a, Subtype.ext_iff, z, h']
                      · simp [tips, a, Subtype.ext_iff, z, h']
                    · have hN : H.u e ∈ H.neighbors v := mem_filter.mpr ⟨mem_univ _, ⟨e, mem_univ _, Or.inr ⟨rfl, h⟩⟩⟩
                      rw [hNv] at hN; simp only [mem_insert, mem_singleton] at hN
                      rcases hN with h' | h' | h' | h'
                      · exact absurd h' hu_ne_u
                      · simp [tips, a, Subtype.ext_iff, z, h']
                      · simp [tips, a, Subtype.ext_iff, z, h']
                      · simp [tips, a, Subtype.ext_iff, z, h']
                  rcases hv_uv with h | h
                  · exact ⟨(true, z), mem_product.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hzT, hzY⟩⟩, Or.inr ⟨h, rfl⟩⟩
                  · exact ⟨(false, z), mem_product.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hzT, hzY⟩⟩, Or.inr ⟨h, rfl⟩⟩
              choose f hf_mem hf_prop using hmaps
              refine Finset.card_le_card_of_injOn (fun e => if he : e ∈ HcutUV then f e he else (true, a 0)) ?_ ?_
              · intro e he
                have he' : e ∈ HcutUV := mem_coe.mp he
                simp only [dif_pos he', mem_coe]
                exact hf_mem e he'
              · intro e₁ he₁ e₂ he₂ heq
                have he₁' : e₁ ∈ HcutUV := mem_coe.mp he₁
                have he₂' : e₂ ∈ HcutUV := mem_coe.mp he₂
                simp only [dif_pos he₁', dif_pos he₂'] at heq
                have h1 := hf_prop e₁ he₁'
                have h2 := hf_prop e₂ he₂'
                rw [heq] at h1
                apply hH.simple e₁ e₂
                cases hb : (f e₂ he₂').1 <;> simp only [hb, ↓reduceIte] at h1 h2
                all_goals
                  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
                  · exact Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩
                  · exact Or.inr ⟨a1.trans a2.symm, b1.trans b2.symm⟩
                  · exact Or.inr ⟨b1.trans b2.symm, a1.trans a2.symm⟩
                  · exact Or.inl ⟨b1.trans b2.symm, a1.trans a2.symm⟩
            exact hle
          rw [Finset.card_product] at hinj_card
          simpa using hinj_card
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmissing_le1 with h0 | h1
        · omega
        · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp h1
          have hz_mem : z ∈ missing := hz_eq ▸ mem_singleton_self z
          have hzT : z ∈ tips := (mem_sdiff.mp hz_mem).1
          have hzY : z ∉ Y := (mem_sdiff.mp hz_mem).2
          have hother_Y : ∀ i : Fin 3, a i ≠ z → a i ∈ Y := by
            intro i hne; by_contra hnot
            have : a i ∈ missing := mem_sdiff.mpr ⟨ha_mem_tips i, hnot⟩
            rw [hz_eq, mem_singleton] at this; exact hne this
          have htri2 : triCut.card = 2 := by
            have htri_mem : ∀ k : Fin 3, k ∈ triCut ↔
                (a (gadgetK3.u k) ∈ Y ∧ a (gadgetK3.v k) ∉ Y) ∨
                (a (gadgetK3.u k) ∉ Y ∧ a (gadgetK3.v k) ∈ Y) := by
              intro k; simp [triCut]
            have hu0 : gadgetK3.u 0 = 0 := rfl
            have hu1 : gadgetK3.u 1 = 1 := rfl
            have hu2 : gadgetK3.u 2 = 2 := rfl
            have hv0 : gadgetK3.v 0 = 1 := rfl
            have hv1 : gadgetK3.v 1 = 2 := rfl
            have hv2 : gadgetK3.v 2 = 0 := rfl
            simp only [tips, mem_insert, mem_singleton] at hzT
            rcases hzT with rfl | rfl | rfl
            · have h1Y := hother_Y 1 (fun h => by have := congrArg Fin.val (ha_inj h); omega)
              have h2Y := hother_Y 2 (fun h => by have := congrArg Fin.val (ha_inj h); omega)
              have : triCut = {0, 2} := by
                ext k; rw [htri_mem]; fin_cases k
                · simp [hu0, hv0, hzY, h1Y]
                · simp [hu1, hv1, h1Y, h2Y]
                · simp [hu2, hv2, hzY, h2Y]
              rw [this, Finset.card_pair (by simp)]
            · have h0Y := hother_Y 0 (fun h => by have := congrArg Fin.val (ha_inj h); omega)
              have h2Y := hother_Y 2 (fun h => by have := congrArg Fin.val (ha_inj h); omega)
              have : triCut = {0, 1} := by
                ext k; rw [htri_mem]; fin_cases k
                · simp [hu0, hv0, hzY, h0Y]
                · simp [hu1, hv1, hzY, h2Y]
                · simp [hu2, hv2, h0Y, h2Y]
              rw [this, Finset.card_pair (by simp)]
            · have h0Y := hother_Y 0 (fun h => by have := congrArg Fin.val (ha_inj h); omega)
              have h1Y := hother_Y 1 (fun h => by have := congrArg Fin.val (ha_inj h); omega)
              have : triCut = {1, 2} := by
                ext k; rw [htri_mem]; fin_cases k
                · simp [hu0, hv0, h0Y, h1Y]
                · simp [hu1, hv1, hzY, h1Y]
                · simp [hu2, hv2, hzY, h0Y]
              rw [this, Finset.card_pair (by simp)]
          omega
      change HcutM.card + HcutUV.card = (H.edgesCut L).card at hHpart
      omega
  -- Construct the 6-port map `port : Fin 6 → E_M` for `M`!
  have hex_ports : ∀ i : Fin 3, ∃ e₁ e₂ : E_M, e₁ ≠ e₂ ∧
      (Finset.univ.filter fun e : E_M => M.u e = a i ∨ M.v e = a i) = {e₁, e₂} := by
    intro i
    have hc2 : (Finset.univ.filter fun e : E_M => M.u e = a i ∨ M.v e = a i).card = 2 := by
      have := hdegM (a i); rw [if_pos (ha_mem_tips i)] at this; exact this
    exact Finset.card_eq_two.mp hc2
  choose p1 p2 hp12 hp_eq using hex_ports
  let port : Fin 6 → E_M := fun p =>
    if p.val % 2 = 0 then p1 ⟨p.val / 2, by omega⟩ else p2 ⟨p.val / 2, by omega⟩
  have hport_inc : ∀ p : Fin 6,
      M.u (port p) = a ⟨p.val / 2, by omega⟩ ∨ M.v (port p) = a ⟨p.val / 2, by omega⟩ := by
    intro p
    let i : Fin 3 := ⟨p.val / 2, by omega⟩
    have hmem : port p ∈ ({p1 i, p2 i} : Finset E_M) := by
      dsimp only [port, i]; split_ifs <;> simp
    rw [← hp_eq i, mem_filter] at hmem
    exact hmem.2
  have hport_end : ∀ p : Fin 6,
      (M.u (port p) = a ⟨p.val / 2, by omega⟩ ∧ M.v (port p) ∉ tips) ∨
      (M.v (port p) = a ⟨p.val / 2, by omega⟩ ∧ M.u (port p) ∉ tips) := by
    intro p
    have hnb := hno_tip_edge (port p)
    rcases hport_inc p with hu | hv
    · exact Or.inl ⟨hu, fun hvT => hnb ⟨hu ▸ ha_mem_tips _, hvT⟩⟩
    · exact Or.inr ⟨hv, fun huT => hnb ⟨huT, hv ▸ ha_mem_tips _⟩⟩
  have hport_inj : Function.Injective port := by
    intro p q heq
    have htip_eq : (⟨p.val / 2, by omega⟩ : Fin 3) = ⟨q.val / 2, by omega⟩ := by
      rcases hport_end p with ⟨hpu, hpv⟩ | ⟨hpv, hpu⟩ <;>
        rcases hport_end q with ⟨hqu, hqv⟩ | ⟨hqv, hqu⟩ <;> rw [heq] at hpu hpv
      · exact ha_inj (hpu.symm.trans hqu)
      · exact absurd (by rw [hqv]; exact ha_mem_tips _) hpv
      · exact absurd (by rw [hqu]; exact ha_mem_tips _) hpu
      · exact ha_inj (hpv.symm.trans hqv)
    have hdiv : p.val / 2 = q.val / 2 := congrArg Fin.val htip_eq
    by_cases hp0 : p.val % 2 = 0 <;> by_cases hq0 : q.val % 2 = 0
    · exact Fin.ext (by omega)
    · exfalso
      simp only [port, hp0, hq0, ↓reduceIte, htip_eq] at heq
      exact hp12 _ heq
    · exfalso
      simp only [port, hp0, hq0, ↓reduceIte, htip_eq] at heq
      exact (hp12 _).symm heq
    · exact Fin.ext (by omega)
  have honly_ports : ∀ e : E_M, (M.u e ∈ tips ∨ M.v e ∈ tips) → ∃ p : Fin 6, port p = e := by
    intro e he
    have hex_i : ∃ i : Fin 3, M.u e = a i ∨ M.v e = a i := by
      rcases he with hu | hv
      · simp only [tips, mem_insert, mem_singleton] at hu
        rcases hu with h | h | h <;> [exact ⟨0, Or.inl h⟩; exact ⟨1, Or.inl h⟩; exact ⟨2, Or.inl h⟩]
      · simp only [tips, mem_insert, mem_singleton] at hv
        rcases hv with h | h | h <;> [exact ⟨0, Or.inr h⟩; exact ⟨1, Or.inr h⟩; exact ⟨2, Or.inr h⟩]
    obtain ⟨i, hi⟩ := hex_i
    have hmem : e ∈ ({p1 i, p2 i} : Finset E_M) := by
      rw [← hp_eq i]; exact mem_filter.mpr ⟨mem_univ _, hi⟩
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · refine ⟨⟨2 * i.val, by omega⟩, ?_⟩
      have hmod : (2 * i.val) % 2 = 0 := by omega
      have hdiv : (⟨(2 * i.val) / 2, by omega⟩ : Fin 3) = i := Fin.ext (by dsimp; omega)
      simp [port, hmod, hdiv]
    · refine ⟨⟨2 * i.val + 1, by omega⟩, ?_⟩
      have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin 3) = i := Fin.ext (by dsimp; omega)
      simp [port, hmod, hdiv]
  -- Build isomorphism `Iso (H.deleteEdge e₀) G23`!
  let vEq : V ≃ V' ⊕ Fin 2 :=
    { toFun := fun x =>
        if h : x ≠ u ∧ x ≠ v then Sum.inl ⟨x, h⟩
        else if x = u then Sum.inr 0 else Sum.inr 1
      invFun := fun y => match y with
        | Sum.inl x => x.1
        | Sum.inr 0 => u
        | Sum.inr 1 => v
      left_inv := fun x => by
        by_cases h : x ≠ u ∧ x ≠ v
        · simp [h]
        · simp only [h, ↓reduceDIte]
          by_cases hxu : x = u
          · simp [hxu]
          · have hxv : x = v := by by_contra hnv; exact h ⟨hxu, hnv⟩
            simp [hxu, hxv, huv.symm]
      right_inv := fun y => by
        cases y with
        | inl x =>
          have hx1 : x.1 ≠ u := x.2.1
          have hx2 : x.1 ≠ v := x.2.2
          simp [hx1, hx2]
        | inr j => fin_cases j <;> simp [huv, huv.symm] }
  have hNu' : H.neighbors u = {v, a₀, a₁, a₂} := hNu
  have hNv' : H.neighbors v = {u, a₀, a₁, a₂} := hNv
  have hex_k23 : ∀ k : Fin 6, ∃ e : {e : E // e ≠ e₀},
      (H.u e.1 = vEq.symm (embedK23Vert a (gadgetK23.u k)) ∧
       H.v e.1 = vEq.symm (embedK23Vert a (gadgetK23.v k))) ∨
      (H.u e.1 = vEq.symm (embedK23Vert a (gadgetK23.v k)) ∧
       H.v e.1 = vEq.symm (embedK23Vert a (gadgetK23.u k))) := by
    intro k
    have hadj : H.Adj (vEq.symm (embedK23Vert a (gadgetK23.u k)))
        (vEq.symm (embedK23Vert a (gadgetK23.v k))) := by
      fin_cases k <;>
        simp only [gadgetK23, embedK23Vert, vEq, a, Matrix.cons_val, Equiv.coe_fn_symm_mk]
      · exact (mem_filter.mp (show a₀ ∈ H.neighbors u by rw [hNu']; simp)).2
      · exact (mem_filter.mp (show a₁ ∈ H.neighbors u by rw [hNu']; simp)).2
      · exact (mem_filter.mp (show a₂ ∈ H.neighbors u by rw [hNu']; simp)).2
      · exact (mem_filter.mp (show a₀ ∈ H.neighbors v by rw [hNv']; simp)).2
      · exact (mem_filter.mp (show a₁ ∈ H.neighbors v by rw [hNv']; simp)).2
      · exact (mem_filter.mp (show a₂ ∈ H.neighbors v by rw [hNv']; simp)).2
    obtain ⟨e, _, huv'⟩ := hadj
    have hne_e0 : e ≠ e₀ := by
      intro h; subst h
      fin_cases k <;>
        simp only [gadgetK23, embedK23Vert, vEq, a, Matrix.cons_val, Equiv.coe_fn_symm_mk] at huv'
      all_goals
        rcases huv' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | exact ha0v h2.symm | exact ha1v h2.symm | exact ha2v h2.symm | exact ha0u h1.symm | exact ha1u h1.symm | exact ha2u h1.symm | exact ha0u h2.symm | exact ha1u h2.symm | exact ha2u h2.symm | exact ha0v h1.symm | exact ha1v h1.symm | exact ha2v h1.symm
    exact ⟨⟨e, hne_e0⟩, huv'⟩
  choose gk23 hgk23 using hex_k23
  let fEdge : E_M ⊕ Fin 6 → {e : E // e ≠ e₀} := fun e => match e with
    | Sum.inl em => ⟨em.1, fun h => em.2.1 (by rw [h])⟩
    | Sum.inr k => gk23 k
  have hfEdge_inj : Function.Injective fEdge := by
    intro e₁ e₂ heq
    cases e₁ with
    | inl em₁ =>
      cases e₂ with
      | inl em₂ => exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val (p := fun e : E => e ≠ e₀)) heq))
      | inr k =>
        exfalso
        have h := hgk23 k
        have hval : (gk23 k).1 = em₁.1 := (congrArg Subtype.val heq).symm
        rw [hval] at h
        fin_cases k <;>
          simp only [gadgetK23, embedK23Vert, vEq, a, Matrix.cons_val, Equiv.coe_fn_symm_mk] at h
        all_goals
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
          first | exact em₁.2.1 h1 | exact em₁.2.2.1 h2 | exact em₁.2.2.right.1 h1 | exact em₁.2.2.right.2 h2
    | inr k₁ =>
      cases e₂ with
      | inl em₂ =>
        exfalso
        have h := hgk23 k₁
        have hval : (gk23 k₁).1 = em₂.1 := congrArg Subtype.val heq
        rw [hval] at h
        fin_cases k₁ <;>
          simp only [gadgetK23, embedK23Vert, vEq, a, Matrix.cons_val, Equiv.coe_fn_symm_mk] at h
        all_goals
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
          first | exact em₂.2.1 h1 | exact em₂.2.2.1 h2 | exact em₂.2.2.right.1 h1 | exact em₂.2.2.right.2 h2
      | inr k₂ =>
        congr 1
        have h1 := hgk23 k₁; have h2 := hgk23 k₂
        have hval : (gk23 k₁).1 = (gk23 k₂).1 := congrArg Subtype.val heq
        rw [hval] at h1
        apply gadgetK23_isSimple k₁ k₂
        rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact Or.inl ⟨embedK23Vert_inj ha_inj (vEq.symm.injective (a1.symm.trans a2)),
                        embedK23Vert_inj ha_inj (vEq.symm.injective (b1.symm.trans b2))⟩
        · exact Or.inr ⟨embedK23Vert_inj ha_inj (vEq.symm.injective (a1.symm.trans a2)),
                        embedK23Vert_inj ha_inj (vEq.symm.injective (b1.symm.trans b2))⟩
        · exact Or.inr ⟨embedK23Vert_inj ha_inj (vEq.symm.injective (b1.symm.trans b2)),
                        embedK23Vert_inj ha_inj (vEq.symm.injective (a1.symm.trans a2))⟩
        · exact Or.inl ⟨embedK23Vert_inj ha_inj (vEq.symm.injective (b1.symm.trans b2)),
                        embedK23Vert_inj ha_inj (vEq.symm.injective (a1.symm.trans a2))⟩
  have hfEdge_surj : Function.Surjective fEdge := by
    intro e
    by_cases hM : H.u e.1 ≠ u ∧ H.v e.1 ≠ u ∧ H.u e.1 ≠ v ∧ H.v e.1 ≠ v
    · exact ⟨Sum.inl ⟨e.1, hM⟩, Subtype.ext rfl⟩
    · -- `e.1 ≠ e₀` is incident to `u` or `v`, so its other endpoint is one of `a₀, a₁, a₂`!
      have hex_k : ∃ k : Fin 6, gk23 k = e := by
        have hcase : (H.u e.1 = u ∧ (H.v e.1 = a₀ ∨ H.v e.1 = a₁ ∨ H.v e.1 = a₂)) ∨
                     (H.v e.1 = u ∧ (H.u e.1 = a₀ ∨ H.u e.1 = a₁ ∨ H.u e.1 = a₂)) ∨
                     (H.u e.1 = v ∧ (H.v e.1 = a₀ ∨ H.v e.1 = a₁ ∨ H.v e.1 = a₂)) ∨
                     (H.v e.1 = v ∧ (H.u e.1 = a₀ ∨ H.u e.1 = a₁ ∨ H.u e.1 = a₂)) := by
          have hor : H.u e.1 = u ∨ H.v e.1 = u ∨ H.u e.1 = v ∨ H.v e.1 = v := by tauto
          rcases hor with hu' | hv' | hu' | hv'
          · have hvN : H.v e.1 ∈ H.neighbors u := mem_filter.mpr ⟨mem_univ _, ⟨e.1, mem_univ _, Or.inl ⟨hu', rfl⟩⟩⟩
            rw [hNu] at hvN; simp only [mem_insert, mem_singleton] at hvN
            rcases hvN with hv_v | h | h | h
            · exact absurd (hH.simple e.1 e₀ (Or.inl ⟨hu', hv_v⟩)) e.2
            · exact Or.inl ⟨hu', Or.inl h⟩
            · exact Or.inl ⟨hu', Or.inr (Or.inl h)⟩
            · exact Or.inl ⟨hu', Or.inr (Or.inr h)⟩
          · have huN : H.u e.1 ∈ H.neighbors u := mem_filter.mpr ⟨mem_univ _, ⟨e.1, mem_univ _, Or.inr ⟨rfl, hv'⟩⟩⟩
            rw [hNu] at huN; simp only [mem_insert, mem_singleton] at huN
            rcases huN with hu_v | h | h | h
            · exact absurd (hH.simple e.1 e₀ (Or.inr ⟨hu_v, hv'⟩)) e.2
            · exact Or.inr (Or.inl ⟨hv', Or.inl h⟩)
            · exact Or.inr (Or.inl ⟨hv', Or.inr (Or.inl h)⟩)
            · exact Or.inr (Or.inl ⟨hv', Or.inr (Or.inr h)⟩)
          · have hvN : H.v e.1 ∈ H.neighbors v := mem_filter.mpr ⟨mem_univ _, ⟨e.1, mem_univ _, Or.inl ⟨hu', rfl⟩⟩⟩
            rw [hNv] at hvN; simp only [mem_insert, mem_singleton] at hvN
            rcases hvN with hv_u | h | h | h
            · exact absurd (hH.simple e.1 e₀ (Or.inr ⟨hu', hv_u⟩)) e.2
            · exact Or.inr (Or.inr (Or.inl ⟨hu', Or.inl h⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨hu', Or.inr (Or.inl h)⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨hu', Or.inr (Or.inr h)⟩))
          · have huN : H.u e.1 ∈ H.neighbors v := mem_filter.mpr ⟨mem_univ _, ⟨e.1, mem_univ _, Or.inr ⟨rfl, hv'⟩⟩⟩
            rw [hNv] at huN; simp only [mem_insert, mem_singleton] at huN
            rcases huN with hu_u | h | h | h
            · exact absurd (hH.simple e.1 e₀ (Or.inl ⟨hu_u, hv'⟩)) e.2
            · exact Or.inr (Or.inr (Or.inr ⟨hv', Or.inl h⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hv', Or.inr (Or.inl h)⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hv', Or.inr (Or.inr h)⟩))
        have hmatch : ∀ k : Fin 6,
            ((H.u e.1 = vEq.symm (embedK23Vert a (gadgetK23.u k)) ∧ H.v e.1 = vEq.symm (embedK23Vert a (gadgetK23.v k))) ∨
             (H.u e.1 = vEq.symm (embedK23Vert a (gadgetK23.v k)) ∧ H.v e.1 = vEq.symm (embedK23Vert a (gadgetK23.u k)))) →
            gk23 k = e := by
          intro k hpair
          apply Subtype.ext
          apply hH.simple (gk23 k).1 e.1
          have hg := hgk23 k
          rcases hg with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hpair with ⟨a2, b2⟩ | ⟨a2, b2⟩
          · exact Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩
          · exact Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩
          · exact Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩
          · exact Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩
        rcases hcase with ⟨hu', h | h | h⟩ | ⟨hv', h | h | h⟩ | ⟨hu', h | h | h⟩ | ⟨hv', h | h | h⟩
        · exact ⟨0, hmatch 0 (Or.inl ⟨hu', h⟩)⟩
        · exact ⟨1, hmatch 1 (Or.inl ⟨hu', h⟩)⟩
        · exact ⟨2, hmatch 2 (Or.inl ⟨hu', h⟩)⟩
        · exact ⟨0, hmatch 0 (Or.inr ⟨h, hv'⟩)⟩
        · exact ⟨1, hmatch 1 (Or.inr ⟨h, hv'⟩)⟩
        · exact ⟨2, hmatch 2 (Or.inr ⟨h, hv'⟩)⟩
        · exact ⟨3, hmatch 3 (Or.inl ⟨hu', h⟩)⟩
        · exact ⟨4, hmatch 4 (Or.inl ⟨hu', h⟩)⟩
        · exact ⟨5, hmatch 5 (Or.inl ⟨hu', h⟩)⟩
        · exact ⟨3, hmatch 3 (Or.inr ⟨h, hv'⟩)⟩
        · exact ⟨4, hmatch 4 (Or.inr ⟨h, hv'⟩)⟩
        · exact ⟨5, hmatch 5 (Or.inr ⟨h, hv'⟩)⟩
      obtain ⟨k, hk⟩ := hex_k
      exact ⟨Sum.inr k, hk⟩
  let eEq : {e : E // e ≠ e₀} ≃ E_M ⊕ Fin 6 := (Equiv.ofBijective fEdge ⟨hfEdge_inj, hfEdge_surj⟩).symm
  let φ23 : Iso (H.deleteEdge e₀) G23 :=
    { vEquiv := vEq
      eEquiv := eEq
      endpoints := fun e => by
        have hfs : fEdge (eEq e) = e := Equiv.ofBijective_apply_symm_apply _ _ _
        rcases hs : eEq e with em | k
        · rw [hs] at hfs
          have heval : e.1 = em.1 := (congrArg Subtype.val hfs).symm
          have hu1 : H.u em.1 ≠ u := em.2.1
          have hv1 : H.v em.1 ≠ u := em.2.2.1
          have hu2 : H.u em.1 ≠ v := em.2.2.right.1
          have hv2 : H.v em.1 ≠ v := em.2.2.right.2
          left
          simp [G23, attachK23, M, deleteEdge, vEq, heval, hu1, hv1, hu2, hv2]
        · rw [hs] at hfs
          have hgk : gk23 k = e := hfs
          have h := hgk23 k
          rw [hgk] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            exact ⟨(vEq.eq_symm_apply.mp h1).symm, (vEq.eq_symm_apply.mp h2).symm⟩
          · right
            exact ⟨(vEq.eq_symm_apply.mp h2).symm, (vEq.eq_symm_apply.mp h1).symm⟩ }
  obtain ⟨hcard_eq, hpos_H', hineq⟩ :=
    K23_vs_K3_exterior_bound M a ha_inj port hport_inj hport_end honly_ports hR'conn
  refine ⟨H', hcardV', hH'_atom, ?_, hpos_H', ?_⟩
  · rw [← φ23.coset_empty_card_eq]; exact hcard_eq
  · rw [← φ23.coset_empty_card_eq, ← φ23.sum_cPlus_eq]; exact hineq

end ExceptionalReplacement

/-! ### Section 7: Admissible Smoothing Step & Unconditional Quartic `C` Bound -/

section QuarticAtomMain

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

set_option maxHeartbeats 800000 in
/-- Admissible smoothing step: if `e₀` has endpoints `{w, o}`, and `w` has three other distinct
neighbors `x, y, z` such that smoothing `w` by pairing `(o, x)` and `(y, z)` yields a quartic
atom `H₁`, then deleting `wx` from `H - e₀` and suppressing degree-2 vertex `w` yields
`H₁ - ox`, giving the exact inductive inequality
`8 * ∑_{H - e₀} c_+ ≤ 16 * ∑_{H₁ - ox} c_+ + |(H₁ - ox).coset ∅|`. -/
lemma admissible_smoothing_step {H : Multigraph V E} (hH : H.IsQuarticAtom)
    (e₀ : E) (w o x y z : V)
    (he₀_ends : (H.u e₀ = w ∧ H.v e₀ = o) ∨ (H.u e₀ = o ∧ H.v e₀ = w))
    (ho : o ≠ w) (hx : x ≠ w) (hy : y ≠ w) (hz : z ≠ w)
    (hox : o ≠ x) (hoy : o ≠ y) (hoz : o ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hN : H.neighbors w = {o, x, y, z}) :
    let H₁ := H.smoothVertex w o x y z ho hx hy hz hox hyz
    let H₁' := H₁.deleteEdge (Sum.inr 0)
    ((H.deleteEdge e₀).coset ∅).card = 2 * (H₁'.coset ∅).card ∧
    0 < (H₁'.coset ∅).card ∧
    8 * (∑ A ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus A) ≤
      16 * (∑ B ∈ H₁'.coset ∅, H₁'.cPlus B) + (H₁'.coset ∅).card := by
  intro H₁ H₁'
  -- Helper: two edges incident to `w` with distinct other endpoints `a ≠ b` are distinct!
  have hedge_ne_of_other : ∀ {e₁ e₂ : E} {a b : V}, a ≠ w → b ≠ w → a ≠ b →
      ((H.u e₁ = w ∧ H.v e₁ = a) ∨ (H.u e₁ = a ∧ H.v e₁ = w)) →
      ((H.u e₂ = w ∧ H.v e₂ = b) ∨ (H.u e₂ = b ∧ H.v e₂ = w)) → e₁ ≠ e₂ := by
    intro e₁ e₂ a b haw hbw hab h1 h2 heq
    subst heq
    rcases h1 with ⟨u1, v1⟩ | ⟨u1, v1⟩ <;> rcases h2 with ⟨u2, v2⟩ | ⟨u2, v2⟩
    · exact hab (v1.symm.trans v2)
    · exact hbw (u1.symm.trans u2).symm
    · exact hbw (v1.symm.trans v2).symm
    · exact hab (u1.symm.trans u2)
  -- Extract the three distinct edges `e_wx, e_wy, e_wz` of `H` incident to `w` (all `≠ e₀`).
  have hex_edge : ∀ {q : V}, q ∈ H.neighbors w → q ≠ w → q ≠ o →
      ∃ e : E, e ≠ e₀ ∧ ((H.u e = w ∧ H.v e = q) ∨ (H.u e = q ∧ H.v e = w)) := by
    intro q hqN hqw hqo
    obtain ⟨e, _, huv⟩ := (mem_filter.mp hqN).2
    exact ⟨e, hedge_ne_of_other hqw ho hqo huv he₀_ends, huv⟩
  obtain ⟨ewx, hwx_ne0, hwx_ends⟩ := hex_edge (by rw [hN]; simp) hx hox.symm
  obtain ⟨ewy, hwy_ne0, hwy_ends⟩ := hex_edge (by rw [hN]; simp) hy hoy.symm
  obtain ⟨ewz, hwz_ne0, hwz_ends⟩ := hex_edge (by rw [hN]; simp) hz hoz.symm
  have hxy_e : ewx ≠ ewy := hedge_ne_of_other hx hy hxy hwx_ends hwy_ends
  have hxz_e : ewx ≠ ewz := hedge_ne_of_other hx hz hxz hwx_ends hwz_ends
  have hyz_e : ewy ≠ ewz := hedge_ne_of_other hy hz hyz hwy_ends hwz_ends
  -- Step 1: Apply `edge_deletion_cPlus_bound` to `G₁ := H.deleteEdge e₀` at `e₁ := ⟨ewx, hwx_ne0⟩`!
  let G₁ := H.deleteEdge e₀
  let e₁ : {e : E // e ≠ e₀} := ⟨ewx, hwx_ne0⟩
  have hnopar : ∀ e : {e : E // e ≠ e₀},
      ((G₁.u e = G₁.u e₁ ∧ G₁.v e = G₁.v e₁) ∨ (G₁.u e = G₁.v e₁ ∧ G₁.v e = G₁.u e₁)) → e = e₁ :=
    fun e h => Subtype.ext (hH.simple e.1 e₁.1 h)
  -- `(G₁)[V \ {G₁.u e₁, G₁.v e₁}]` has the EXACT same edges as `H[V \ {H.u ewx, H.v ewx}]` since `e₀` touches `w ∈ {H.u ewx, H.v ewx}`!
  have hRconn : ∀ r₁ ∈ (Finset.univ.erase (G₁.u e₁)).erase (G₁.v e₁),
      ∀ r₂ ∈ (Finset.univ.erase (G₁.u e₁)).erase (G₁.v e₁),
      (G₁.toSimpleGraph (G₁.edgesIn ((Finset.univ.erase (G₁.u e₁)).erase (G₁.v e₁)))).Reachable r₁ r₂ := by
    let R := (Finset.univ.erase (H.u ewx)).erase (H.v ewx)
    have hHR := hH.deletePair_connected ewx
    suffices hlift : ∀ x y : V, (H.toSimpleGraph (H.edgesIn R)).Reachable x y →
        (G₁.toSimpleGraph (G₁.edgesIn R)).Reachable x y from
      fun r₁ hr₁ r₂ hr₂ => hlift r₁ r₂ (hHR r₁ hr₁ r₂ hr₂)
    intro x y ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      rcases hadj with ⟨e, heR, huv⟩
      have heIn : H.u e ∈ R ∧ H.v e ∈ R := (mem_filter.mp heR).2
      have he_ne0 : e ≠ e₀ := by
        intro h
        rw [h] at heIn
        have hw_notin : w ∉ R := by
          simp only [R, mem_erase, not_and]
          rcases hwx_ends with ⟨h1, _⟩ | ⟨_, h2⟩
          · intro _ hw1; exact absurd h1.symm hw1
          · intro hw2; exact absurd h2.symm hw2
        rcases he₀_ends with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hw_notin (h1 ▸ heIn.1)
        · exact hw_notin (h2 ▸ heIn.2)
      have heG₁ : (⟨e, he_ne0⟩ : {e : E // e ≠ e₀}) ∈ G₁.edgesIn R := by
        simp only [edgesIn, mem_filter, mem_univ, true_and, G₁, deleteEdge]
        exact heIn
      have hadjG₁ : (G₁.toSimpleGraph (G₁.edgesIn R)).Adj _ _ := ⟨⟨e, he_ne0⟩, heG₁, huv⟩
      exact hadjG₁.reachable.trans ih
  -- Degrees of `w` (`3`) and `x` (`4`) in `G₁ = H - e₀`:
  have hdeg_G₁ : ∀ q : V, G₁.deg Finset.univ q = if q = w ∨ q = o then 3 else 4 := by
    intro q
    rw [H.deg_deleteEdge]
    have hemb : embDeleteEdge e₀ Finset.univ = Finset.univ.erase e₀ := by
      ext e
      simp only [embDeleteEdge, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_erase, and_true]
      exact ⟨fun ⟨e', heq⟩ => heq ▸ e'.2, fun hne => ⟨⟨e, hne⟩, rfl⟩⟩
    rw [hemb]
    have hinc_e0 : (H.u e₀ = q ∨ H.v e₀ = q) ↔ (q = w ∨ q = o) := by
      rcases he₀_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact ⟨fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
               fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
      · exact ⟨fun h => h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm),
               fun h => h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩
    unfold deg
    have h4 := hH.reg4 q
    unfold deg at h4
    split_ifs with hq
    · have he0_mem : e₀ ∈ Finset.univ.filter (fun e => H.u e = q ∨ H.v e = q) :=
        mem_filter.mpr ⟨mem_univ _, hinc_e0.mpr hq⟩
      have hfilt : ((Finset.univ.erase e₀).filter fun e => H.u e = q ∨ H.v e = q) =
          (Finset.univ.filter fun e => H.u e = q ∨ H.v e = q).erase e₀ := by
        ext e; simp [mem_filter, mem_erase]
      rw [hfilt, Finset.card_erase_of_mem he0_mem, h4]
    · have hfilt : ((Finset.univ.erase e₀).filter fun e => H.u e = q ∨ H.v e = q) =
          Finset.univ.filter fun e => H.u e = q ∨ H.v e = q := by
        ext e; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true, and_iff_right_iff_imp]
        intro h heq; exact hq (hinc_e0.mp (heq ▸ h))
      rw [hfilt, h4]
  have hdeg_w : G₁.deg Finset.univ w = 3 := by rw [hdeg_G₁ w, if_pos (Or.inl rfl)]
  have hdeg_x : G₁.deg Finset.univ x = 4 := by rw [hdeg_G₁ x, if_neg (by push Not; exact ⟨hx, hox.symm⟩)]
  have hdel_bound :
      (G₁.coset ∅).card = 2 * ((G₁.deleteEdge e₁).coset ∅).card ∧
      0 < ((G₁.deleteEdge e₁).coset ∅).card ∧
      8 * (∑ A ∈ G₁.coset ∅, G₁.cPlus A) ≤
        16 * (∑ Z ∈ (G₁.deleteEdge e₁).coset ∅, (G₁.deleteEdge e₁).cPlus Z) +
          ((G₁.deleteEdge e₁).coset ∅).card := by
    have hcard_del := G₁.card_deleteEdge_coset_eq_cosetIn e₁ ∅
    have hsum_del : (∑ Z ∈ (G₁.deleteEdge e₁).coset ∅, (G₁.deleteEdge e₁).cPlus Z) =
        ∑ Z ∈ G₁.cosetIn (Finset.univ.erase e₁) ∅, G₁.cPlus Z := by
      calc ∑ Z ∈ (G₁.deleteEdge e₁).coset ∅, (G₁.deleteEdge e₁).cPlus Z
          = ∑ Z ∈ (G₁.deleteEdge e₁).coset ∅, G₁.cPlus (embDeleteEdge e₁ Z) :=
            Finset.sum_congr rfl fun Z _ => G₁.cPlus_deleteEdge e₁ Z
        _ = ∑ Z ∈ G₁.cosetIn (Finset.univ.erase e₁) ∅, G₁.cPlus Z :=
            G₁.sum_deleteEdge_coset_eq_cosetIn e₁ ∅ G₁.cPlus
    rw [hcard_del, hsum_del]
    rcases hwx_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hdu : G₁.deg Finset.univ (G₁.u e₁) = 2 + 1 := by
        change G₁.deg Finset.univ (H.u ewx) = 3; rw [h1]; exact hdeg_w
      have hdv : G₁.deg Finset.univ (G₁.v e₁) = 3 + 1 := by
        change G₁.deg Finset.univ (H.v ewx) = 4; rw [h2]; exact hdeg_x
      obtain ⟨hc, hp, hi⟩ := G₁.edge_deletion_cPlus_bound (a := 2) (b := 3) e₁ (by omega) (by omega)
        hnopar hRconn hdu hdv
      exact ⟨hc, hp, by simpa using hi⟩
    · have hdu : G₁.deg Finset.univ (G₁.u e₁) = 3 + 1 := by
        change G₁.deg Finset.univ (H.u ewx) = 4; rw [h1]; exact hdeg_x
      have hdv : G₁.deg Finset.univ (G₁.v e₁) = 2 + 1 := by
        change G₁.deg Finset.univ (H.v ewx) = 3; rw [h2]; exact hdeg_w
      obtain ⟨hc, hp, hi⟩ := G₁.edge_deletion_cPlus_bound (a := 3) (b := 2) e₁ (by omega) (by omega)
        hnopar hRconn hdu hdv
      exact ⟨hc, hp, by simpa using hi⟩
  -- Step 2: Suppress degree-2 vertex `w` in `G₂ := G₁.deleteEdge e₁`!
  let G₂ := G₁.deleteEdge e₁
  let e_y : {e : {e : E // e ≠ e₀} // e ≠ e₁} := ⟨⟨ewy, hwy_ne0⟩, fun h => hxy_e (congrArg Subtype.val h).symm⟩
  let e_z : {e : {e : E // e ≠ e₀} // e ≠ e₁} := ⟨⟨ewz, hwz_ne0⟩, fun h => hxz_e (congrArg Subtype.val h).symm⟩
  have heyz_ne : e_y ≠ e_z := fun h => hyz_e (congrArg (fun t => t.1.1) h)
  have he₀_inc : H.u e₀ = w ∨ H.v e₀ = w := by rcases he₀_ends with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hwx_inc : H.u ewx = w ∨ H.v ewx = w := by rcases hwx_ends with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hwy_inc : H.u ewy = w ∨ H.v ewy = w := by rcases hwy_ends with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hwz_inc : H.u ewz = w ∨ H.v ewz = w := by rcases hwz_ends with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hinc_w : ∀ e : {e : {e : E // e ≠ e₀} // e ≠ e₁},
      (G₂.u e = w ∨ G₂.v e = w) ↔ (e = e_y ∨ e = e_z) := by
    intro e
    constructor
    · intro hinc
      change H.u e.1.1 = w ∨ H.v e.1.1 = w at hinc
      have hother_N : H.otherEnd w e.1.1 ∈ H.neighbors w :=
        mem_filter.mpr ⟨mem_univ _, H.adj_otherEnd (mem_univ _) hinc⟩
      rw [hN] at hother_N
      simp only [mem_insert, mem_singleton] at hother_N
      have hne_o : H.otherEnd w e.1.1 ≠ o := fun ho_eq => by
        apply e.1.2
        apply H.otherEnd_inj_of_simple hH.simple hinc he₀_inc
        rw [ho_eq]; unfold otherEnd
        rcases he₀_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · have hne : H.u e₀ ≠ w := fun hu => H.loopless e₀ (hu.trans h2.symm)
          rw [if_neg hne, h1]
      have hne_x : H.otherEnd w e.1.1 ≠ x := fun hx_eq => by
        apply e.2; apply Subtype.ext
        apply H.otherEnd_inj_of_simple hH.simple hinc hwx_inc
        rw [hx_eq]; unfold otherEnd
        rcases hwx_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · have hne : H.u ewx ≠ w := fun hu => H.loopless ewx (hu.trans h2.symm)
          rw [if_neg hne, h1]
      rcases hother_N with h | h | h | h
      · exact absurd h hne_o
      · exact absurd h hne_x
      · left; apply Subtype.ext; apply Subtype.ext
        apply H.otherEnd_inj_of_simple hH.simple hinc hwy_inc
        rw [h]; unfold otherEnd
        rcases hwy_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · have hne : H.u ewy ≠ w := fun hu => H.loopless ewy (hu.trans h2.symm)
          rw [if_neg hne, h1]
      · right; apply Subtype.ext; apply Subtype.ext
        apply H.otherEnd_inj_of_simple hH.simple hinc hwz_inc
        rw [h]; unfold otherEnd
        rcases hwz_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · have hne : H.u ewz ≠ w := fun hu => H.loopless ewz (hu.trans h2.symm)
          rw [if_neg hne, h1]
    · rintro (rfl | rfl)
      · rcases hwy_ends with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
      · rcases hwz_ends with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
  have hother_ey : G₂.otherEnd w e_y = y := by
    unfold otherEnd; rcases hwy_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [G₂, G₁, deleteEdge, e_y, h1, h2]
    · have hne : G₂.u e_y ≠ w := fun hu => H.loopless ewy (hu.trans h2.symm)
      rw [if_neg hne]; exact h1
  have hother_ez : G₂.otherEnd w e_z = z := by
    unfold otherEnd; rcases hwz_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [G₂, G₁, deleteEdge, e_z, h1, h2]
    · have hne : G₂.u e_z ≠ w := fun hu => H.loopless ewz (hu.trans h2.symm)
      rw [if_neg hne]; exact h1
  have hyz_other : G₂.otherEnd w e_y ≠ G₂.otherEnd w e_z := by rw [hother_ey, hother_ez]; exact hyz
  obtain ⟨hsup_card, hsup_sum⟩ := G₂.suppressDeg2_cPlus_eq w e_y e_z heyz_ne hinc_w hyz_other
  -- Step 3: Build explicit isomorphism `Iso (G₂.suppressDeg2 w e_y e_z hinc_w hyz_other) H₁'`!
  let G_sup := G₂.suppressDeg2 w e_y e_z hinc_w hyz_other
  let eEq : Option {e : {e : {e : E // e ≠ e₀} // e ≠ e₁} // e ≠ e_y ∧ e ≠ e_z} ≃
      {e : {e : E // H.u e ≠ w ∧ H.v e ≠ w} ⊕ Fin 2 // e ≠ Sum.inr 0} :=
    { toFun := fun e => match e with
        | none => ⟨Sum.inr 1, by simp⟩
        | some e₀' => ⟨Sum.inl ⟨e₀'.1.1.1, by
            have hni : ¬ (G₂.u e₀'.1 = w ∨ G₂.v e₀'.1 = w) := by
              rw [hinc_w]; push Not; exact e₀'.2
            push Not at hni; exact hni⟩, by simp⟩
      invFun := fun e => match e with
        | ⟨Sum.inr 0, h⟩ => absurd rfl h
        | ⟨Sum.inr 1, _⟩ => none
        | ⟨Sum.inl em, _⟩ => some ⟨⟨⟨em.1, fun h => by
            have hu' := em.2.1; have hv' := em.2.2; rw [h] at hu' hv'
            rcases he₀_ends with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hu' h1
            · exact hv' h2⟩, fun h => by
            have h' : em.1 = ewx := congrArg Subtype.val h
            have hu' := em.2.1; have hv' := em.2.2; rw [h'] at hu' hv'
            rcases hwx_ends with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hu' h1
            · exact hv' h2⟩, ⟨fun h => by
            have h' : em.1 = ewy := congrArg (fun t => t.1.1) h
            have hu' := em.2.1; have hv' := em.2.2; rw [h'] at hu' hv'
            rcases hwy_ends with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hu' h1
            · exact hv' h2, fun h => by
            have h' : em.1 = ewz := congrArg (fun t => t.1.1) h
            have hu' := em.2.1; have hv' := em.2.2; rw [h'] at hu' hv'
            rcases hwz_ends with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hu' h1
            · exact hv' h2⟩⟩
      left_inv := fun e => by
        cases e with
        | none => rfl
        | some e₀' => rfl
      right_inv := fun ⟨e, he⟩ => by
        cases e with
        | inl em => rfl
        | inr i => fin_cases i; exact absurd rfl he; rfl }
  let φ : Iso G_sup H₁' :=
    { vEquiv := Equiv.refl _
      eEquiv := eEq
      endpoints := fun e => by
        cases e with
        | none =>
          left
          exact ⟨Subtype.ext hother_ey.symm, Subtype.ext hother_ez.symm⟩
        | some e₀' => left; exact ⟨rfl, rfl⟩ }
  rw [φ.coset_empty_card_eq, φ.sum_cPlus_eq, ← hsup_card, ← hsup_sum]
  exact hdel_bound

/-- Strong-induction engine in `Type 0` proving the division-free edge-deleted bound:
`32 * ∑ A ∈ (H.deleteEdge e).coset ∅, (H.deleteEdge e).cPlus A ≤ (2 * n + 21) * |(H.deleteEdge e).coset ∅|`
for every quartic atom `H` of order `n ≥ 5` and every edge `e`. -/
private theorem quartic_atom_deleteEdge_cPlus_bound_type0 :
    ∀ (n : ℕ), 5 ≤ n →
      ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (H : Multigraph V E), Fintype.card V = n → H.IsQuarticAtom →
        ∀ e₀ : E,
          32 * (∑ A ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus A) ≤
            (2 * n + 21) * ((H.deleteEdge e₀).coset ∅).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h5 V E _ _ _ _ H hcardV hH e₀
    by_cases hn5 : n = 5
    · subst hn5
      exact le_of_eq (quartic_atom_card_five_deleteEdge_cPlus hH hcardV e₀).2.2
    · have h6 : 6 ≤ Fintype.card V := by omega
      let u := H.u e₀
      let v := H.v e₀
      have huv : u ≠ v := H.loopless e₀
      have hv_Nu : v ∈ H.neighbors u := mem_filter.mpr ⟨mem_univ _, ⟨e₀, mem_univ _, Or.inl ⟨rfl, rfl⟩⟩⟩
      have hu_Nv : u ∈ H.neighbors v := mem_filter.mpr ⟨mem_univ _, ⟨e₀, mem_univ _, Or.inr ⟨rfl, rfl⟩⟩⟩
      obtain ⟨x₁, y₁, z₁, hx1, hy1, hz1, hvx1, hvy1, hvz1, hxy1, hxz1, hyz1, hNu⟩ :=
        hH.exists_three_other_neighbors hv_Nu
      obtain ⟨x₂, y₂, z₂, hx2, hy2, hz2, hux2, huy2, huz2, hxy2, hxz2, hyz2, hNv⟩ :=
        hH.exists_three_other_neighbors hu_Nv
      -- Helper to close from ANY admissible smoothing at `u` or `v`!
      have close_from_smooth : ∀ (w o x y z : V)
          (he₀_ends : (H.u e₀ = w ∧ H.v e₀ = o) ∨ (H.u e₀ = o ∧ H.v e₀ = w))
          (ho : o ≠ w) (hx : x ≠ w) (hy : y ≠ w) (hz : z ≠ w)
          (hox : o ≠ x) (hoy : o ≠ y) (hoz : o ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
          (hNw : H.neighbors w = {o, x, y, z}),
          (H.smoothVertex w o x y z ho hx hy hz hox hyz).IsQuarticAtom →
          32 * (∑ A ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus A) ≤
            (2 * n + 21) * ((H.deleteEdge e₀).coset ∅).card := by
        intro w o x y z he₀_ends ho hx hy hz hox hoy hoz hxy hxz hyz hNw hS_atom
        let H₁ := H.smoothVertex w o x y z ho hx hy hz hox hyz
        obtain ⟨hcard, _, h8⟩ :=
          admissible_smoothing_step hH e₀ w o x y z he₀_ends ho hx hy hz hox hoy hoz hxy hxz hyz hNw
        have hV₁ : Fintype.card {q : V // q ≠ w} = n - 1 := by rw [card_subtype_ne, hcardV]
        have hih := ih (n - 1) (by omega) (by omega) _ _ H₁ hV₁ hS_atom (Sum.inr 0)
        -- `32 * S ≤ 64 * S₁ + 4 * M₁ ≤ 2 * (2*(n-1) + 21) * M₁ + 4 * M₁ = (2n + 21) * (2 * M₁)`!
        change ((H.deleteEdge e₀).coset ∅).card = 2 * ((H₁.deleteEdge (Sum.inr 0)).coset ∅).card at hcard
        change 8 * (∑ A ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus A) ≤
          16 * (∑ B ∈ (H₁.deleteEdge (Sum.inr 0)).coset ∅, (H₁.deleteEdge (Sum.inr 0)).cPlus B) +
            ((H₁.deleteEdge (Sum.inr 0)).coset ∅).card at h8
        have h1 : 32 * (∑ A ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus A) ≤
            64 * (∑ B ∈ (H₁.deleteEdge (Sum.inr 0)).coset ∅, (H₁.deleteEdge (Sum.inr 0)).cPlus B) +
              4 * ((H₁.deleteEdge (Sum.inr 0)).coset ∅).card := by omega
        have h2 : 64 * (∑ B ∈ (H₁.deleteEdge (Sum.inr 0)).coset ∅, (H₁.deleteEdge (Sum.inr 0)).cPlus B) ≤
            2 * ((2 * (n - 1) + 21) * ((H₁.deleteEdge (Sum.inr 0)).coset ∅).card) := by omega
        rw [hcard]
        have hlin : 2 * (2 * (n - 1) + 21) + 4 = (2 * n + 21) * 2 := by omega
        nlinarith
      -- Check the 3 smoothings at `u`:
      by_cases hu1 : (H.smoothVertex u v x₁ y₁ z₁ huv.symm hx1 hy1 hz1 hvx1 hyz1).IsQuarticAtom
      · exact close_from_smooth u v x₁ y₁ z₁ (Or.inl ⟨rfl, rfl⟩) huv.symm hx1 hy1 hz1 hvx1 hvy1 hvz1 hxy1 hxz1 hyz1 hNu hu1
      · by_cases hu2 : (H.smoothVertex u v y₁ x₁ z₁ huv.symm hy1 hx1 hz1 hvy1 hxz1).IsQuarticAtom
        · exact close_from_smooth u v y₁ x₁ z₁ (Or.inl ⟨rfl, rfl⟩) huv.symm hy1 hx1 hz1 hvy1 hvx1 hvz1 hxy1.symm hyz1 hxz1
            (by rw [hNu]; ext q; simp; tauto) hu2
        · by_cases hu3 : (H.smoothVertex u v z₁ x₁ y₁ huv.symm hz1 hx1 hy1 hvz1 hxy1).IsQuarticAtom
          · exact close_from_smooth u v z₁ x₁ y₁ (Or.inl ⟨rfl, rfl⟩) huv.symm hz1 hx1 hy1 hvz1 hvx1 hvy1 hxz1.symm hyz1.symm hxy1
              (by rw [hNu]; ext q; simp; tauto) hu3
          · -- Check the 3 smoothings at `v`:
            by_cases hv1 : (H.smoothVertex v u x₂ y₂ z₂ huv hx2 hy2 hz2 hux2 hyz2).IsQuarticAtom
            · exact close_from_smooth v u x₂ y₂ z₂ (Or.inr ⟨rfl, rfl⟩) huv hx2 hy2 hz2 hux2 huy2 huz2 hxy2 hxz2 hyz2 hNv hv1
            · by_cases hv2 : (H.smoothVertex v u y₂ x₂ z₂ huv hy2 hx2 hz2 huy2 hxz2).IsQuarticAtom
              · exact close_from_smooth v u y₂ x₂ z₂ (Or.inr ⟨rfl, rfl⟩) huv hy2 hx2 hz2 huy2 hux2 huz2 hxy2.symm hyz2 hxz2
                  (by rw [hNv]; ext q; simp; tauto) hv2
              · by_cases hv3 : (H.smoothVertex v u z₂ x₂ y₂ huv hz2 hx2 hy2 huz2 hxy2).IsQuarticAtom
                · exact close_from_smooth v u z₂ x₂ y₂ (Or.inr ⟨rfl, rfl⟩) huv hz2 hx2 hy2 huz2 hux2 huy2 hxz2.symm hyz2.symm hxy2
                    (by rw [hNv]; ext q; simp; tauto) hv3
                · -- NO smoothing at `u` or `v` is admissible: apply Smoothing Lemma + Exceptional Replacement!
                  have hu_twin := smoothing_lemma hH h6 u v x₁ y₁ z₁ huv.symm hx1 hy1 hz1 hvx1 hvy1 hvz1 hxy1 hxz1 hyz1 hNu hu1 hu2 hu3
                  have hv_twin := smoothing_lemma hH h6 v u x₂ y₂ z₂ huv hx2 hy2 hz2 hux2 huy2 huz2 hxy2 hxz2 hyz2 hNv hv1 hv2 hv3
                  obtain ⟨H', hV', hH'_atom, hcard_eq, _, hineq⟩ :=
                    exceptional_edge_replacement hH h6 e₀ hu_twin hv_twin
                  -- Apply IH to `H'` (order `n - 2 ≥ 5`) at edge `Sum.inr 0` + `H'.edge_deletion_step`!
                  have hn2_ge5 : 5 ≤ n - 2 := by have := hH'_atom.card_ge_five; omega
                  have hih' := ih (n - 2) (by omega) hn2_ge5 _ _ H' (by omega) hH'_atom (Sum.inr 0)
                  obtain ⟨hcardH', _, hstepH'⟩ := hH'_atom.edge_deletion_step (Sum.inr 0)
                  -- `16 * S(H') ≤ (n + 9) * M(H')`, hence `32 * S(H - e₀) ≤ (2n + 20) * M(H - e₀) ≤ (2n + 21) * M(H - e₀)`!
                  have hH'_bound : 16 * (∑ B ∈ H'.coset ∅, H'.cPlus B) ≤ (n + 9) * (H'.coset ∅).card := by
                    have : 2 * (n - 2) + 21 + 1 = (n + 9) * 2 := by omega
                    nlinarith
                  nlinarith

/-- **Quartic Atom Edge-Deleted Nonempty Component Bound (Division-Free Form):**
For every simple quartic atom `H` of order `n ≥ 5` (in any universes) and every edge `e`,
`32 * ∑ A ∈ (H.deleteEdge e).coset ∅, (H.deleteEdge e).cPlus A ≤ (2 * n + 21) * |(H.deleteEdge e).coset ∅|`. -/
theorem quartic_atom_deleteEdge_cPlus_bound {H : Multigraph V E} (hH : H.IsQuarticAtom) (e₀ : E) :
    32 * (∑ A ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus A) ≤
      (2 * Fintype.card V + 21) * ((H.deleteEdge e₀).coset ∅).card := by
  obtain ⟨G', φ⟩ := H.toFinIso
  have hG' : G'.IsQuarticAtom := φ.isQuarticAtom_mp hH
  have hbound := quartic_atom_deleteEdge_cPlus_bound_type0 (Fintype.card V) hH.card_ge_five
    _ _ G' (Fintype.card_fin _) hG' (φ.eEquiv e₀)
  let ψ := φ.deleteEdgeIso e₀
  rw [← ψ.coset_empty_card_eq, ← ψ.sum_cPlus_eq]
  exact hbound

/-- **Quartic Atom Nonempty Component Bound (Division-Free Form):**
For every simple quartic atom `H` of order `n ≥ 5`,
`16 * ∑ A ∈ H.coset ∅, H.cPlus A ≤ (n + 11) * |(H.coset ∅)|`. -/
theorem quartic_atom_cPlus_bound {H : Multigraph V E} (hH : H.IsQuarticAtom) :
    16 * (∑ A ∈ H.coset ∅, H.cPlus A) ≤ (Fintype.card V + 11) * (H.coset ∅).card := by
  -- A quartic atom has `|E| = 2 * |V| ≥ 10 > 0`, so it has at least one edge `e₀`.
  have hEpos : 0 < Fintype.card E := by have := hH.card_edges; have := hH.card_ge_five; omega
  obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp hEpos
  obtain ⟨hcard, _, hstep⟩ := hH.edge_deletion_step e₀
  have hdel := quartic_atom_deleteEdge_cPlus_bound hH e₀
  rw [hcard]
  have hlin : (2 * Fintype.card V + 21) + 1 = (Fintype.card V + 11) * 2 := by omega
  nlinarith

/-- **Quartic Atom Nonempty Component Expectation Bound (Exact Rational Form):**
For every simple quartic atom `H` of order `n ≥ 5`,
`C(H) = (1 / |J_∅(H)|) ∑_{A ∈ J_∅(H)} c_+(A) ≤ n / 16 + 11 / 16`. -/
theorem quartic_atom_C_bound {H : Multigraph V E} (hH : H.IsQuarticAtom) :
    ((∑ A ∈ H.coset ∅, (H.cPlus A : ℚ)) / (H.coset ∅).card) ≤
      (Fintype.card V : ℚ) / 16 + 11 / 16 := by
  have hpos : 0 < (H.coset ∅).card :=
    Finset.card_pos.mpr ⟨∅, by simp [coset, boundary_empty]⟩
  have hposQ : (0 : ℚ) < ((H.coset ∅).card : ℚ) := Nat.cast_pos.mpr hpos
  have hnat := quartic_atom_cPlus_bound hH
  have hq : ((16 * (∑ A ∈ H.coset ∅, H.cPlus A) : ℕ) : ℚ) ≤
      (((Fintype.card V + 11) * (H.coset ∅).card : ℕ) : ℚ) := Nat.cast_le.mpr hnat
  push_cast at hq
  rw [div_le_iff₀ hposQ]
  linarith

/-- **Quartic Atom Edge-Deleted Nonempty Component Expectation Bound (Exact Rational Form):**
For every simple quartic atom `H` of order `n ≥ 5` and every edge `e₀`,
`C(H - e₀) ≤ n / 16 + 21 / 32`. -/
theorem quartic_atom_deleteEdge_C_bound {H : Multigraph V E} (hH : H.IsQuarticAtom) (e₀ : E) :
    ((∑ A ∈ (H.deleteEdge e₀).coset ∅, ((H.deleteEdge e₀).cPlus A : ℚ)) /
      ((H.deleteEdge e₀).coset ∅).card) ≤
      (Fintype.card V : ℚ) / 16 + 21 / 32 := by
  have hpos : 0 < ((H.deleteEdge e₀).coset ∅).card :=
    Finset.card_pos.mpr ⟨∅, by simp [coset, boundary_empty]⟩
  have hposQ : (0 : ℚ) < (((H.deleteEdge e₀).coset ∅).card : ℚ) := Nat.cast_pos.mpr hpos
  have hnat := quartic_atom_deleteEdge_cPlus_bound hH e₀
  have hq : ((32 * (∑ A ∈ (H.deleteEdge e₀).coset ∅, (H.deleteEdge e₀).cPlus A) : ℕ) : ℚ) ≤
      (((2 * Fintype.card V + 21) * ((H.deleteEdge e₀).coset ∅).card : ℕ) : ℚ) :=
    Nat.cast_le.mpr hnat
  push_cast at hq
  rw [div_le_iff₀ hposQ]
  linarith

end QuarticAtomMain

end Multigraph

end CubicTSP.Coset
