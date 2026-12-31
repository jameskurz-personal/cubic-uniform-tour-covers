module
public import CubicTSP.FourTerminalCoset
public import CubicTSP.SmallBaseCasesAndK23
public import Mathlib.Tactic

@[expose] public section

/-!
# Cycle-Space Edge Deletion Bound & Exact 3-Cut Splicing Identity

This module proves two foundational theorems for the nonempty connected-component
expectation `C(G) = (1 / |J_∅(G)|) ∑_{A ∈ J_∅(G)} c_+(G, A)` (zero `sorry`, standard axioms only):

1. **Nonempty Component Count Under Cycle-Space Edge Deletion (Section 4, Lemma 4.2):**
   For any finite loopless multigraph `G` and non-parallel edge `e₀ = xy` with `R = V \ {x, y}`
   connected and degrees `a + 1, b + 1` at `x, y` (`a ≥ 1, b ≥ 1`):
   - Division-free integer form (`edge_deletion_cPlus_bound`):
     `2^(a + b - 2) * ∑ A ∈ J_∅(G), c_+(A) ≤ 2^(a + b - 1) * ∑ Z ∈ J_∅(G - e₀), c_+(Z) + |J_∅(G - e₀)|`.
   - Exact rational form (`edge_deletion_C_bound`):
     `C(G) ≤ C(G - e₀) + 2 / 2^(a + b)` (i.e. `C(G) ≤ C(G - e₀) + 2^(1 - a - b)`).

2. **Exact 3-Cut Splicing Identity for `C0` (Section 3.2):**
   For a 3-edge cut `δ(X)` separating a finite loopless multigraph `H` into connected shores
   `X` and `Xᶜ = V \ X` (in particular, any proper 3-edge cut of a 3-edge-connected cubic
   multigraph), with capped blocks `H₁ = H.capShore X` and `H₂ = H.capShore Xᶜ`:
   - Division-free integer identity (`three_cut_splice_cPlus`):
     `4 * ∑ A ∈ J_∅(H), c_+(A) + 3 * |J_∅(H)| = |J_∅(H₂)| * ∑ A₁ ∈ J_∅(H₁), c_+(A₁) + |J_∅(H₁)| * ∑ A₂ ∈ J_∅(H₂), c_+(A₂)`
     and `4 * |J_∅(H)| = |J_∅(H₁)| * |J_∅(H₂)|`.
   - Exact rational identity (`three_cut_splice_C`):
     `C(H) = C(H₁) + C(H₂) - 3 / 4`.
   - 3-edge-connectivity shore-connectedness helper (`shores_connected_of_three_ec_three_cut`)
     and direct 3-EC corollary (`three_cut_splice_C_of_three_ec`).
-/

open Finset

namespace CubicTSP.Coset

namespace Multigraph

section SharedHelpers

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Every nonempty finite set `S` has exactly `2^(|S| - 1)` even-cardinality subsets. -/
lemma card_even_subsets {α : Type*} [DecidableEq α] {S : Finset α} (hS : S.Nonempty) :
    (S.powerset.filter fun A => Even A.card).card = 2 ^ (S.card - 1) := by
  obtain ⟨a, ha⟩ := hS
  have heq : (S.powerset.filter fun A => Even A.card).card =
      (S.powerset.filter fun A => ¬ Even A.card).card := by
    apply Finset.card_bij (fun A _ => symmDiff {a} A)
    · intro A hA
      simp only [mem_filter, mem_powerset] at hA ⊢
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [mem_symmDiff, mem_singleton] at hx
        rcases hx with ⟨rfl, _⟩ | ⟨hxA, _⟩
        · exact ha
        · exact hA.1 hxA
      · rw [Nat.not_even_iff_odd, card_symmDiff_odd_iff]
        have h1 : Odd ({a} : Finset α).card := by simp
        have h2 : ¬ Odd A.card := Nat.not_odd_iff_even.mpr hA.2
        tauto
    · intro A₁ _ A₂ _ h
      have := congrArg (symmDiff {a}) h
      simpa [symmDiff_symmDiff_cancel_left] using this
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB
      refine ⟨symmDiff {a} B, ?_, by simp [symmDiff_symmDiff_cancel_left]⟩
      simp only [mem_filter, mem_powerset]
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [mem_symmDiff, mem_singleton] at hx
        rcases hx with ⟨rfl, _⟩ | ⟨hxB, _⟩
        · exact ha
        · exact hB.1 hxB
      · rw [← Nat.not_odd_iff_even, card_symmDiff_odd_iff]
        have h1 : Odd ({a} : Finset α).card := by simp
        have h2 : Odd B.card := Nat.not_even_iff_odd.mp hB.2
        tauto
  have htot := Finset.card_filter_add_card_filter_not (s := S.powerset) (p := fun A => Even A.card)
  rw [Finset.card_powerset, ← heq] at htot
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hpow : 2 ^ S.card = 2 * 2 ^ (S.card - 1) := by
    have : S.card = (S.card - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  omega

/-- Nonempty connected components of `(V, A)` disjoint from `T`. -/
noncomputable def nonemptyCompsOut (G : Multigraph V E) (T : Finset V) (A : Finset E) :
    Finset (G.toSimpleGraph A).ConnectedComponent :=
  (G.nonemptyComps A).filter fun c => c ∉ T.image (G.toSimpleGraph A).connectedComponentMk

/-- Nonempty connected components of `(V, A)` meeting `T`. -/
noncomputable def nonemptyCompsMeet (G : Multigraph V E) (T : Finset V) (A : Finset E) :
    Finset (G.toSimpleGraph A).ConnectedComponent :=
  (G.nonemptyComps A).filter fun c => c ∈ T.image (G.toSimpleGraph A).connectedComponentMk

/-- Number of nonempty connected components of `(V, A)` disjoint from `T`. -/
noncomputable def cPlusOut (G : Multigraph V E) (T : Finset V) (A : Finset E) : ℕ :=
  (G.nonemptyCompsOut T A).card

/-- Number of nonempty connected components of `(V, A)` meeting `T`. -/
noncomputable def cPlusMeet (G : Multigraph V E) (T : Finset V) (A : Finset E) : ℕ :=
  (G.nonemptyCompsMeet T A).card

omit [Fintype E] [DecidableEq E] in
lemma cPlus_eq_cPlusOut_add_cPlusMeet (G : Multigraph V E) (T : Finset V) (A : Finset E) :
    G.cPlus A = G.cPlusOut T A + G.cPlusMeet T A := by
  rw [G.cPlus_eq_card_nonemptyComps]
  unfold cPlusOut cPlusMeet nonemptyCompsOut nonemptyCompsMeet
  have h := Finset.card_filter_add_card_filter_not (s := G.nonemptyComps A)
    (p := fun c => c ∈ T.image (G.toSimpleGraph A).connectedComponentMk)
  omega

/-- Valid `(K, F)` pairs encoding a single NONEMPTY connected even component `K` disjoint from `T`. -/
noncomputable def validNonemptyOutPairs (G : Multigraph V E) (T : Finset V) :
    Finset (Finset V × Finset E) :=
  (G.validOutPairs T).filter fun p => p.2.Nonempty

lemma cPlusOut_eq_card_validNonemptyOutPairs (G : Multigraph V E) (T : Finset V) {T' : Finset V}
    (hT' : T' ⊆ T) {A : Finset E} (hA : A ∈ G.coset T') :
    G.cPlusOut T A = ((G.validNonemptyOutPairs T).filter fun p => A ∈ G.extSet p.1 p.2 T').card := by
  unfold cPlusOut nonemptyCompsOut
  apply Finset.card_bij
    (fun c _ => (Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = c,
      A ∩ G.edgesIn (Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = c)))
  · intro c hc
    simp only [nonemptyComps, mem_filter, mem_univ, true_and, mem_image, not_exists, not_and] at hc
    rcases hc with ⟨⟨v₀, hv₀c, hdeg0⟩, hnotT⟩
    set K : Finset V := Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = c
    set F : Finset E := A ∩ G.edgesIn K
    have hKne : K.Nonempty := ⟨v₀, by simp [K, hv₀c]⟩
    have hdisj : Disjoint K T := by
      rw [Finset.disjoint_left]
      intro v hvK hvT
      simp only [K, mem_filter, mem_univ, true_and] at hvK
      exact hnotT v hvT hvK
    have hcut : Disjoint A (G.edgesCut K) := by
      rw [Finset.disjoint_left]
      intro e heA hecut
      have hadj : (G.toSimpleGraph A).Adj (G.u e) (G.v e) := ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩
      have hmk : (G.toSimpleGraph A).connectedComponentMk (G.u e) =
          (G.toSimpleGraph A).connectedComponentMk (G.v e) :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      simp only [edgesCut, K, mem_filter, mem_univ, true_and] at hecut
      rcases hecut with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (hmk ▸ hu)
      · exact hu (hmk.symm ▸ hv)
    have hFne : F.Nonempty := by
      unfold deg at hdeg0
      obtain ⟨e, he⟩ := Finset.card_pos.mp hdeg0
      rw [mem_filter] at he
      refine ⟨e, Finset.mem_inter.mpr ⟨he.1, ?_⟩⟩
      have hnc : e ∉ G.edgesCut K := Finset.disjoint_left.mp hcut he.1
      simp only [edgesCut, mem_filter, mem_univ, true_and, not_or, not_and, not_not] at hnc
      have hv₀K : v₀ ∈ K := by simp [K, hv₀c]
      simp only [edgesIn, mem_filter, mem_univ, true_and]
      rcases he.2 with hu | hv
      · exact ⟨hu ▸ hv₀K, hnc.1 (hu ▸ hv₀K)⟩
      · exact ⟨by by_contra hnu; exact absurd (hv ▸ hv₀K) (hnc.2 hnu), hv ▸ hv₀K⟩
    have hbdF : G.boundary F = ∅ := by
      rw [G.boundary_inter_edgesIn_of_no_cut A K hcut]
      simp only [coset, mem_filter, mem_univ, true_and] at hA
      rw [hA]
      exact Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hT')
    have hconnK : ∀ x ∈ K, ∀ y ∈ K, (G.toSimpleGraph F).Reachable x y := by
      have hiff := (G.reachable_iff_of_no_cut (K := K) (A := A) (F := F) rfl hcut).2
      intro x hx y hy
      rw [← hiff x hx y hy]
      simp only [K, mem_filter, mem_univ, true_and] at hx hy
      exact SimpleGraph.ConnectedComponent.exact (hx.trans hy.symm)
    simp only [validNonemptyOutPairs, validOutPairs, extSet, mem_filter, mem_univ, true_and]
    exact ⟨⟨⟨hKne, hdisj, Finset.inter_subset_right, hbdF, hconnK⟩, hFne⟩, hA, rfl, hcut⟩
  · intro c₁ _ c₂ _ heq
    have h1 : (Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = c₁) =
        (Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = c₂) :=
      congrArg Prod.fst heq
    obtain ⟨v, rfl⟩ := c₁.exists_rep
    have hv : v ∈ Finset.univ.filter fun w =>
        (G.toSimpleGraph A).connectedComponentMk w = Quot.mk (G.toSimpleGraph A).Reachable v := by
      simp only [mem_filter, mem_univ, true_and]; rfl
    rw [h1] at hv
    simp only [mem_filter, mem_univ, true_and] at hv
    exact hv
  · intro p hp
    simp only [validNonemptyOutPairs, validOutPairs, extSet, mem_filter, mem_univ, true_and] at hp
    rcases hp with ⟨⟨⟨⟨v₀, hv₀⟩, hdisj, hFsub, _, hconnK⟩, ⟨e₀, he₀F⟩⟩, _, hAin, hcut⟩
    let c₀ := (G.toSimpleGraph A).connectedComponentMk v₀
    have hKeq : Finset.univ.filter (fun v => (G.toSimpleGraph A).connectedComponentMk v = c₀) = p.1 := by
      have hreach := G.reachable_iff_of_no_cut hAin hcut
      ext v
      simp only [mem_filter, mem_univ, true_and, c₀]
      constructor
      · intro hmk
        exact hreach.1 v₀ hv₀ v (SimpleGraph.ConnectedComponent.exact hmk.symm)
      · intro hv
        exact SimpleGraph.ConnectedComponent.eq.mpr
          ((hreach.2 v hv v₀ hv₀).mpr (hconnK v hv v₀ hv₀))
    have he₀A : e₀ ∈ A := (Finset.mem_inter.mp (hAin ▸ he₀F)).1
    have hu₀K : G.u e₀ ∈ p.1 := by
      have := hFsub he₀F
      simp only [edgesIn, mem_filter, mem_univ, true_and] at this
      exact this.1
    have hmk_u₀ : (G.toSimpleGraph A).connectedComponentMk (G.u e₀) = c₀ := by
      have : G.u e₀ ∈ Finset.univ.filter (fun v => (G.toSimpleGraph A).connectedComponentMk v = c₀) := by
        rw [hKeq]; exact hu₀K
      simpa using this
    refine ⟨c₀, ?_, ?_⟩
    · simp only [nonemptyComps, mem_filter, mem_univ, true_and, mem_image, not_exists, not_and]
      refine ⟨⟨G.u e₀, hmk_u₀, G.deg_pos_of_mem_edge_left he₀A⟩, ?_⟩
      intro t ht hmk
      have htK : t ∈ p.1 := by rw [← hKeq]; simp [hmk]
      exact Finset.disjoint_left.mp hdisj htK ht
    · exact Prod.ext hKeq (by rw [hKeq, hAin])

/-- Nonempty-component analogue of `sum_Nout_le`: for every multigraph `G` and `T ⊆ V`,
`∑_{A ∈ J_T} c_+^{out}(T, A) ≤ ∑_{A ∈ J_∅} c_+^{out}(T, A)`. -/
theorem sum_cPlusOut_le (G : Multigraph V E) (T : Finset V) :
    ∑ A ∈ G.coset T, G.cPlusOut T A ≤ ∑ A ∈ G.coset ∅, G.cPlusOut T A := by
  have hL : ∑ A ∈ G.coset T, G.cPlusOut T A =
      ∑ p ∈ G.validNonemptyOutPairs T, (G.extSet p.1 p.2 T).card := by
    calc ∑ A ∈ G.coset T, G.cPlusOut T A
        = ∑ A ∈ G.coset T, ((G.validNonemptyOutPairs T).filter fun p => A ∈ G.extSet p.1 p.2 T).card := by
          apply Finset.sum_congr rfl
          intro A hA; exact G.cPlusOut_eq_card_validNonemptyOutPairs T (Finset.Subset.refl T) hA
      _ = ∑ A ∈ G.coset T, ∑ p ∈ G.validNonemptyOutPairs T, if A ∈ G.extSet p.1 p.2 T then 1 else 0 := by
          apply Finset.sum_congr rfl; intro A _; rw [Finset.card_filter]
      _ = ∑ p ∈ G.validNonemptyOutPairs T, ∑ A ∈ G.coset T, if A ∈ G.extSet p.1 p.2 T then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ p ∈ G.validNonemptyOutPairs T, (G.extSet p.1 p.2 T).card := by
          apply Finset.sum_congr rfl
          intro p _
          rw [← Finset.card_filter]
          congr 1; ext A; simp [extSet]
  have hR : ∑ A ∈ G.coset ∅, G.cPlusOut T A =
      ∑ p ∈ G.validNonemptyOutPairs T, (G.extSet p.1 p.2 ∅).card := by
    calc ∑ A ∈ G.coset ∅, G.cPlusOut T A
        = ∑ A ∈ G.coset ∅, ((G.validNonemptyOutPairs T).filter fun p => A ∈ G.extSet p.1 p.2 ∅).card := by
          apply Finset.sum_congr rfl
          intro A hA; exact G.cPlusOut_eq_card_validNonemptyOutPairs T (Finset.empty_subset T) hA
      _ = ∑ A ∈ G.coset ∅, ∑ p ∈ G.validNonemptyOutPairs T, if A ∈ G.extSet p.1 p.2 ∅ then 1 else 0 := by
          apply Finset.sum_congr rfl; intro A _; rw [Finset.card_filter]
      _ = ∑ p ∈ G.validNonemptyOutPairs T, ∑ A ∈ G.coset ∅, if A ∈ G.extSet p.1 p.2 ∅ then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ p ∈ G.validNonemptyOutPairs T, (G.extSet p.1 p.2 ∅).card := by
          apply Finset.sum_congr rfl
          intro p _
          rw [← Finset.card_filter]
          congr 1; ext A; simp [extSet]
  rw [hL, hR]
  apply Finset.sum_le_sum
  intro p hp
  simp only [validNonemptyOutPairs, validOutPairs, mem_filter, mem_univ, true_and] at hp
  rcases hp with ⟨⟨_, hdisj, hFin, hbd, _⟩, _⟩
  have hle := G.extSet_card_le (K := p.1) (F := p.2) (T₁ := ∅) (T₂ := T)
    hFin hbd hdisj.symm
  simpa using hle

/-- Deleting a single edge `e₀` from `G` yields a loopless multigraph on `(V, {e // e ≠ e₀})`. -/
def deleteEdge (G : Multigraph V E) (e₀ : E) : Multigraph V {e : E // e ≠ e₀} where
  u e := G.u e.val
  v e := G.v e.val
  loopless e := G.loopless e.val

/-- Embedding of edge subsets of `G.deleteEdge e₀` into `Finset E`. -/
def embDeleteEdge (e₀ : E) (Z : Finset {e : E // e ≠ e₀}) : Finset E :=
  Z.map ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype V] [DecidableEq V] in
lemma embDeleteEdge_subset_erase (e₀ : E) (Z : Finset {e : E // e ≠ e₀}) :
    embDeleteEdge e₀ Z ⊆ Finset.univ.erase e₀ := by
  intro e he
  simp only [embDeleteEdge, mem_map, Function.Embedding.coeFn_mk] at he
  obtain ⟨⟨e', hne⟩, _, rfl⟩ := he
  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma toSimpleGraph_deleteEdge (G : Multigraph V E) (e₀ : E) (Z : Finset {e : E // e ≠ e₀}) :
    (G.deleteEdge e₀).toSimpleGraph Z = G.toSimpleGraph (embDeleteEdge e₀ Z) := by
  ext a b
  simp only [toSimpleGraph, deleteEdge, embDeleteEdge, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨e, he, huv⟩; exact ⟨e.val, ⟨e, he, rfl⟩, huv⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, huv⟩; exact ⟨e, he, huv⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma deg_deleteEdge (G : Multigraph V E) (e₀ : E) (Z : Finset {e : E // e ≠ e₀}) (v : V) :
    (G.deleteEdge e₀).deg Z v = G.deg (embDeleteEdge e₀ Z) v := by
  unfold deg embDeleteEdge
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    rw [Finset.mem_filter] at he
    simp only [mem_filter, mem_map, Function.Embedding.coeFn_mk]
    exact ⟨⟨e, he.1, rfl⟩, he.2⟩
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    simp only [mem_filter, mem_map, Function.Embedding.coeFn_mk] at he
    obtain ⟨⟨e', he', rfl⟩, hinc⟩ := he
    exact ⟨e', Finset.mem_filter.mpr ⟨he', hinc⟩, rfl⟩

omit [Fintype E] [DecidableEq E] in
lemma boundary_deleteEdge (G : Multigraph V E) (e₀ : E) (Z : Finset {e : E // e ≠ e₀}) :
    (G.deleteEdge e₀).boundary Z = G.boundary (embDeleteEdge e₀ Z) := by
  ext v; simp [boundary, deg_deleteEdge]

omit [Fintype E] [DecidableEq E] in
lemma cPlus_deleteEdge (G : Multigraph V E) (e₀ : E) (Z : Finset {e : E // e ≠ e₀}) :
    (G.deleteEdge e₀).cPlus Z = G.cPlus (embDeleteEdge e₀ Z) := by
  unfold cPlus kappa isolatedCount isolatedVerts
  rw [toSimpleGraph_deleteEdge]
  congr 2; ext v; simp [deg_deleteEdge]

private lemma card_cPlusOut_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂) {d₁ d₂ : V → ℕ} (hd : d₁ = d₂) (T : Finset V) :
    ((Finset.univ.filter fun c : G₁.ConnectedComponent =>
        ∃ v : V, G₁.connectedComponentMk v = c ∧ 0 < d₁ v).filter
        fun c => c ∉ T.image G₁.connectedComponentMk).card =
    ((Finset.univ.filter fun c : G₂.ConnectedComponent =>
        ∃ v : V, G₂.connectedComponentMk v = c ∧ 0 < d₂ v).filter
        fun c => c ∉ T.image G₂.connectedComponentMk).card := by
  subst hG; subst hd; rfl

omit [Fintype E] [DecidableEq E] in
lemma cPlusOut_deleteEdge (G : Multigraph V E) (e₀ : E) (T : Finset V)
    (Z : Finset {e : E // e ≠ e₀}) :
    (G.deleteEdge e₀).cPlusOut T Z = G.cPlusOut T (embDeleteEdge e₀ Z) :=
  card_cPlusOut_congr (G.toSimpleGraph_deleteEdge e₀ Z)
    (funext (G.deg_deleteEdge e₀ Z)) T

lemma sum_deleteEdge_coset_eq_cosetIn (G : Multigraph V E) (e₀ : E) (T : Finset V)
    (f : Finset E → ℕ) :
    ∑ Z ∈ (G.deleteEdge e₀).coset T, f (embDeleteEdge e₀ Z) =
      ∑ A ∈ G.cosetIn (Finset.univ.erase e₀) T, f A := by
  apply Finset.sum_bij (fun Z _ => embDeleteEdge e₀ Z)
  · intro Z hZ
    simp only [coset, mem_filter, mem_univ, true_and] at hZ
    simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
    exact ⟨by rw [← boundary_deleteEdge, hZ], embDeleteEdge_subset_erase e₀ Z⟩
  · intro Z₁ _ Z₂ _ h
    ext e
    have := Finset.ext_iff.mp h e.val
    simpa [embDeleteEdge] using this
  · intro A hA
    simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hA
    let Z : Finset {e : E // e ≠ e₀} := Finset.univ.filter fun e => e.val ∈ A
    have hemb : embDeleteEdge e₀ Z = A := by
      ext e
      simp only [embDeleteEdge, Z, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨e', _⟩, he', rfl⟩; exact he'
      · intro heA
        have hne : e ≠ e₀ := (Finset.mem_erase.mp (hA.2 heA)).1
        exact ⟨⟨e, hne⟩, heA, rfl⟩
    refine ⟨Z, ?_, hemb⟩
    simp only [coset, mem_filter, mem_univ, true_and]
    rw [boundary_deleteEdge, hemb, hA.1]
  · intro _ _; rfl

lemma card_deleteEdge_coset_eq_cosetIn (G : Multigraph V E) (e₀ : E) (T : Finset V) :
    ((G.deleteEdge e₀).coset T).card = (G.cosetIn (Finset.univ.erase e₀) T).card := by
  simpa using G.sum_deleteEdge_coset_eq_cosetIn e₀ T (fun _ => 1)

end SharedHelpers

/-! ### Part I: Nonempty Component Count Under Cycle-Space Edge Deletion (Section 4, Lemma 4.2) -/

section EdgeDeletion

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Cycle-Space Edge Deletion Bound (Section 4, Lemma 4.2, Division-Free Form):**
Let `G` be a finite loopless multigraph and `e₀ = xy` a non-parallel edge with `R = V \ {x, y}`
connected, `deg_G(x) = a + 1`, `deg_G(y) = b + 1` (`a ≥ 1`, `b ≥ 1`). Then:
1. `|J_∅(G)| = 2 * |J_∅(G - e₀)|` and `0 < |J_∅(G - e₀)|`;
2. `2^(a + b - 2) * ∑ A ∈ J_∅(G), c_+(A) ≤ 2^(a + b - 1) * ∑ Z ∈ J_∅(G - e₀), c_+(Z) + |J_∅(G - e₀)|`. -/
theorem edge_deletion_cPlus_bound (G : Multigraph V E) (e₀ : E) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hnopar : ∀ e : E, ((G.u e = G.u e₀ ∧ G.v e = G.v e₀) ∨
      (G.u e = G.v e₀ ∧ G.v e = G.u e₀)) → e = e₀)
    (hRconn : ∀ r₁ ∈ (Finset.univ.erase (G.u e₀)).erase (G.v e₀),
              ∀ r₂ ∈ (Finset.univ.erase (G.u e₀)).erase (G.v e₀),
              (G.toSimpleGraph (G.edgesIn ((Finset.univ.erase (G.u e₀)).erase (G.v e₀)))).Reachable r₁ r₂)
    (hdegx : G.deg Finset.univ (G.u e₀) = a + 1)
    (hdegy : G.deg Finset.univ (G.v e₀) = b + 1) :
    let E' := Finset.univ.erase e₀
    (G.coset ∅).card = 2 * (G.cosetIn E' ∅).card ∧
    0 < (G.cosetIn E' ∅).card ∧
    2 ^ (a + b - 2) * (∑ A ∈ G.coset ∅, G.cPlus A) ≤
      2 ^ (a + b - 1) * (∑ Z ∈ G.cosetIn E' ∅, G.cPlus Z) + (G.cosetIn E' ∅).card := by
  intro E'
  set x : V := G.u e₀
  set y : V := G.v e₀
  have hxy : x ≠ y := G.loopless e₀
  set R : Finset V := (Finset.univ.erase x).erase y
  set portsX : Finset E := E'.filter fun e => G.u e = x ∨ G.v e = x
  set portsY : Finset E := E'.filter fun e => G.u e = y ∨ G.v e = y
  set ports : Finset E := portsX ∪ portsY
  -- Cardinalities of `portsX` and `portsY`
  have hcardX : portsX.card = a := by
    have he₀_in : e₀ ∈ Finset.univ.filter (fun e => G.u e = x ∨ G.v e = x) := by
      simp [x]
    have hfilt : portsX = (Finset.univ.filter fun e => G.u e = x ∨ G.v e = x).erase e₀ := by
      ext e; simp [portsX, E', mem_filter, mem_erase]
    rw [hfilt, Finset.card_erase_of_mem he₀_in]
    unfold deg at hdegx
    omega
  have hcardY : portsY.card = b := by
    have he₀_in : e₀ ∈ Finset.univ.filter (fun e => G.u e = y ∨ G.v e = y) := by
      simp [y]
    have hfilt : portsY = (Finset.univ.filter fun e => G.u e = y ∨ G.v e = y).erase e₀ := by
      ext e; simp [portsY, E', mem_filter, mem_erase]
    rw [hfilt, Finset.card_erase_of_mem he₀_in]
    unfold deg at hdegy
    omega
  -- Disjointness & partition of `E'` into `portsX ∪ portsY ∪ edgesIn R`
  have hdisjXY : Disjoint portsX portsY := by
    rw [Finset.disjoint_left]
    intro e hex hey
    simp only [portsX, portsY, E', mem_filter, mem_erase, mem_univ, and_true] at hex hey
    rcases hex.2 with hux | hvx <;> rcases hey.2 with huy | hvy
    · exact hxy (hux.symm.trans huy)
    · exact hex.1 (hnopar e (Or.inl ⟨hux, hvy⟩))
    · exact hex.1 (hnopar e (Or.inr ⟨huy, hvx⟩))
    · exact hxy (hvx.symm.trans hvy)
  have hdisjXR : Disjoint portsX (G.edgesIn R) := by
    rw [Finset.disjoint_left]
    intro e hex heR
    simp only [portsX, edgesIn, R, mem_filter, mem_erase, mem_univ, true_and] at hex heR
    rcases hex.2 with hux | hvx
    · exact heR.1.2.1 hux
    · exact heR.2.2.1 hvx
  have hdisjYR : Disjoint portsY (G.edgesIn R) := by
    rw [Finset.disjoint_left]
    intro e hey heR
    simp only [portsY, edgesIn, R, mem_filter, mem_erase, mem_univ, true_and] at hey heR
    rcases hey.2 with huy | hvy
    · exact heR.1.1 huy
    · exact heR.2.1 hvy
  have hR_sub_E' : G.edgesIn R ⊆ E' := by
    intro e heR
    simp only [edgesIn, R, mem_filter, mem_erase, mem_univ, true_and] at heR
    simp only [E', mem_erase, mem_univ, and_true]
    rintro rfl
    exact heR.1.2.1 rfl
  have hE'_part : ∀ e ∈ E', e ∈ portsX ∨ e ∈ portsY ∨ e ∈ G.edgesIn R := by
    intro e he
    by_cases hx : G.u e = x ∨ G.v e = x
    · exact Or.inl (Finset.mem_filter.mpr ⟨he, hx⟩)
    · by_cases hy : G.u e = y ∨ G.v e = y
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨he, hy⟩))
      · right; right
        simp only [edgesIn, R, mem_filter, mem_erase, mem_univ, true_and, and_true]
        push Not at hx hy
        exact ⟨⟨hy.1, hx.1⟩, ⟨hy.2, hx.2⟩⟩
  -- Nonemptiness of `cosetIn E' {x, y}` via a path from `x` to `y` through `R`
  have hne_xy : (G.cosetIn E' {x, y}).Nonempty := by
    obtain ⟨ex, hex⟩ := Finset.card_pos.mp (by omega : 0 < portsX.card)
    obtain ⟨ey, hey⟩ := Finset.card_pos.mp (by omega : 0 < portsY.card)
    have hex' := Finset.mem_filter.mp hex
    have hey' := Finset.mem_filter.mp hey
    let r₁ := G.otherEnd x ex
    let r₂ := G.otherEnd y ey
    have hr₁_R : r₁ ∈ R := by
      have hne_x : r₁ ≠ x := G.otherEnd_ne hex'.2
      have hne_y : r₁ ≠ y := by
        intro h
        have : ex ∈ portsY := by
          refine Finset.mem_filter.mpr ⟨hex'.1, ?_⟩
          unfold r₁ otherEnd at h; split_ifs at h <;> [exact Or.inr h; exact Or.inl h]
        exact Finset.disjoint_left.mp hdisjXY hex this
      simp [R, hne_x, hne_y]
    have hr₂_R : r₂ ∈ R := by
      have hne_y : r₂ ≠ y := G.otherEnd_ne hey'.2
      have hne_x : r₂ ≠ x := by
        intro h
        have : ey ∈ portsX := by
          refine Finset.mem_filter.mpr ⟨hey'.1, ?_⟩
          unfold r₂ otherEnd at h; split_ifs at h <;> [exact Or.inr h; exact Or.inl h]
        exact Finset.disjoint_left.mp hdisjXY this hey
      simp [R, hne_x, hne_y]
    have hreach_x_r₁ : (G.toSimpleGraph E').Reachable x r₁ :=
      (G.adj_otherEnd hex'.1 hex'.2).reachable
    have hreach_r₁_r₂ : (G.toSimpleGraph E').Reachable r₁ r₂ := by
      obtain ⟨w⟩ := hRconn r₁ hr₁_R r₂ hr₂_R
      have hle : G.toSimpleGraph (G.edgesIn R) ≤ G.toSimpleGraph E' :=
        fun a b ⟨e, heR, huv⟩ => ⟨e, hR_sub_E' heR, huv⟩
      exact ⟨w.mapLe hle⟩
    have hreach_r₂_y : (G.toSimpleGraph E').Reachable r₂ y :=
      (G.adj_otherEnd hey'.1 hey'.2).symm.reachable
    have hreach_xy : (G.toSimpleGraph E').Reachable x y :=
      (hreach_x_r₁.trans hreach_r₁_r₂).trans hreach_r₂_y
    rw [G.exists_mem_cosetIn_iff]
    intro c
    have hmk : (G.toSimpleGraph E').connectedComponentMk x =
        (G.toSimpleGraph E').connectedComponentMk y :=
      SimpleGraph.ConnectedComponent.eq.mpr hreach_xy
    by_cases hc : (G.toSimpleGraph E').connectedComponentMk x = c
    · have hfilt : ({x, y} : Finset V).filter
          (fun v => (G.toSimpleGraph E').connectedComponentMk v = c) = {x, y} := by
        ext v; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
        rintro (rfl | rfl)
        · exact hc
        · exact hmk.symm.trans hc
      rw [hfilt, Finset.card_pair hxy]; exact ⟨1, rfl⟩
    · have hfilt : ({x, y} : Finset V).filter
          (fun v => (G.toSimpleGraph E').connectedComponentMk v = c) = ∅ := by
        ext v; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        rintro (rfl | rfl)
        · exact hc
        · rw [← hmk]; exact hc
      rw [hfilt, card_empty]; exact ⟨0, rfl⟩
  have hcard_xy : (G.cosetIn E' {x, y}).card = (G.cosetIn E' ∅).card := by
    obtain ⟨Z₀, hZ₀⟩ := hne_xy
    exact G.cosetIn_card_eq_of_mem hZ₀
  have hpos_sig : 0 < (G.cosetIn E' ∅).card :=
    Finset.card_pos.mpr ⟨∅, by simp [cosetIn, coset, boundary_empty]⟩
  -- Splitting `G.coset ∅` into `e₀ ∉ A` (`cosetIn E' ∅`) and `e₀ ∈ A` (`insert e₀` of `cosetIn E' {x, y}`)
  have hsplit_sum : ∀ f : Finset E → ℕ,
      ∑ A ∈ G.coset ∅, f A =
        (∑ Z ∈ G.cosetIn E' ∅, f Z) + (∑ Z ∈ G.cosetIn E' {x, y}, f (insert e₀ Z)) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not (G.coset ∅) (fun A => e₀ ∉ A)]
    congr 1
    · congr 1
      ext A
      simp only [cosetIn, E', mem_filter, Finset.subset_iff, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨hA, hnot⟩; exact ⟨hA, fun e he heq => hnot (heq ▸ he)⟩
      · rintro ⟨hA, hsub⟩; exact ⟨hA, fun he => hsub he rfl⟩
    · symm
      apply Finset.sum_bij (fun Z _ => insert e₀ Z)
      · intro Z hZ
        simp only [cosetIn, coset, E', mem_filter, mem_univ, true_and] at hZ
        have hnot : e₀ ∉ Z := fun h => (Finset.mem_erase.mp (hZ.2 h)).1 rfl
        have hins : insert e₀ Z = symmDiff {e₀} Z := by
          ext e; by_cases he : e = e₀ <;> simp [mem_symmDiff, he, hnot]
        simp only [coset, mem_filter, mem_univ, true_and, not_not, mem_insert, true_or, and_true]
        rw [hins, G.boundary_symmDiff, G.boundary_singleton, hZ.1]
        exact symmDiff_self _
      · intro Z₁ hZ₁ Z₂ hZ₂ heq
        simp only [cosetIn, E', mem_filter] at hZ₁ hZ₂
        have h1 : e₀ ∉ Z₁ := fun h => (Finset.mem_erase.mp (hZ₁.2 h)).1 rfl
        have h2 : e₀ ∉ Z₂ := fun h => (Finset.mem_erase.mp (hZ₂.2 h)).1 rfl
        have := congrArg (fun S => S.erase e₀) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · intro A hA
        simp only [coset, mem_filter, mem_univ, true_and, not_not] at hA
        refine ⟨A.erase e₀, ?_, Finset.insert_erase hA.2⟩
        simp only [cosetIn, coset, E', mem_filter, mem_univ, true_and]
        refine ⟨?_, fun e he => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he).1, Finset.mem_univ _⟩⟩
        have hsd : A.erase e₀ = symmDiff {e₀} A := by
          ext e; by_cases he : e = e₀ <;> simp [mem_symmDiff, he, hA.2]
        rw [hsd, G.boundary_symmDiff, G.boundary_singleton, hA.1, ← Finset.bot_eq_empty, symmDiff_bot]
      · intro _ _; rfl
  have hcard_G : (G.coset ∅).card = 2 * (G.cosetIn E' ∅).card := by
    have h1 := hsplit_sum (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  -- Part 1: Components inside `R` (`cPlusOut {x, y}`)
  have hcPlusOut_ins : ∀ Z ∈ G.cosetIn E' {x, y},
      G.cPlusOut {x, y} (insert e₀ Z) = G.cPlusOut {x, y} Z := by
    intro Z hZ
    simp only [cosetIn, coset, E', mem_filter, mem_univ, true_and] at hZ
    have hnot : e₀ ∉ Z := fun h => (Finset.mem_erase.mp (hZ.2 h)).1 rfl
    have hins_mem : insert e₀ Z ∈ G.coset ∅ := by
      have hins : insert e₀ Z = symmDiff {e₀} Z := by
        ext e; by_cases he : e = e₀ <;> simp [mem_symmDiff, he, hnot]
      simp only [coset, mem_filter, mem_univ, true_and]
      rw [hins, G.boundary_symmDiff, G.boundary_singleton, hZ.1]
      exact symmDiff_self _
    have hZ_mem : Z ∈ G.coset {x, y} := by simp [coset, hZ.1]
    rw [G.cPlusOut_eq_card_validNonemptyOutPairs {x, y} (Finset.empty_subset _) hins_mem,
        G.cPlusOut_eq_card_validNonemptyOutPairs {x, y} (Finset.Subset.refl _) hZ_mem]
    congr 1
    ext p
    simp only [mem_filter]
    refine and_congr_right fun hp => ?_
    simp only [validNonemptyOutPairs, validOutPairs, mem_filter, mem_univ, true_and] at hp
    have hdisjK : Disjoint p.1 {x, y} := hp.1.2.1
    have hxK : x ∉ p.1 := fun h => Finset.disjoint_left.mp hdisjK h (by simp)
    have hyK : y ∉ p.1 := fun h => Finset.disjoint_left.mp hdisjK h (by simp)
    have he₀_not_in : e₀ ∉ G.edgesIn p.1 := by
      simp only [edgesIn, mem_filter, mem_univ, true_and]
      intro h; exact hxK h.1
    have he₀_not_cut : e₀ ∉ G.edgesCut p.1 := by
      simp only [edgesCut, mem_filter, mem_univ, true_and]
      rintro (⟨hu, _⟩ | ⟨_, hv⟩)
      · exact hxK hu
      · exact hyK hv
    simp only [extSet, mem_filter, hins_mem, hZ_mem, true_and]
    constructor <;> rintro ⟨hin, hcut⟩
    · refine ⟨?_, hcut.mono_left (Finset.subset_insert _ _)⟩
      rw [← hin]; ext e
      by_cases he : e = e₀
      · subst he; simp [he₀_not_in]
      · simp [he]
    · refine ⟨?_, Finset.disjoint_insert_left.mpr ⟨he₀_not_cut, hcut⟩⟩
      rw [← hin]; ext e
      by_cases he : e = e₀
      · subst he; simp [he₀_not_in]
      · simp [he]
  have hOut_dom : ∑ Z ∈ G.cosetIn E' {x, y}, G.cPlusOut {x, y} Z ≤
      ∑ Z ∈ G.cosetIn E' ∅, G.cPlusOut {x, y} Z := by
    have h := (G.deleteEdge e₀).sum_cPlusOut_le {x, y}
    have hL : ∑ Z ∈ (G.deleteEdge e₀).coset {x, y}, (G.deleteEdge e₀).cPlusOut {x, y} Z =
        ∑ A ∈ G.cosetIn E' {x, y}, G.cPlusOut {x, y} A := by
      calc ∑ Z ∈ (G.deleteEdge e₀).coset {x, y}, (G.deleteEdge e₀).cPlusOut {x, y} Z
          = ∑ Z ∈ (G.deleteEdge e₀).coset {x, y}, G.cPlusOut {x, y} (embDeleteEdge e₀ Z) :=
            Finset.sum_congr rfl fun Z _ => G.cPlusOut_deleteEdge e₀ {x, y} Z
        _ = ∑ A ∈ G.cosetIn E' {x, y}, G.cPlusOut {x, y} A :=
            G.sum_deleteEdge_coset_eq_cosetIn e₀ {x, y} (G.cPlusOut {x, y})
    have hR : ∑ Z ∈ (G.deleteEdge e₀).coset ∅, (G.deleteEdge e₀).cPlusOut {x, y} Z =
        ∑ A ∈ G.cosetIn E' ∅, G.cPlusOut {x, y} A := by
      calc ∑ Z ∈ (G.deleteEdge e₀).coset ∅, (G.deleteEdge e₀).cPlusOut {x, y} Z
          = ∑ Z ∈ (G.deleteEdge e₀).coset ∅, G.cPlusOut {x, y} (embDeleteEdge e₀ Z) :=
            Finset.sum_congr rfl fun Z _ => G.cPlusOut_deleteEdge e₀ {x, y} Z
        _ = ∑ A ∈ G.cosetIn E' ∅, G.cPlusOut {x, y} A :=
            G.sum_deleteEdge_coset_eq_cosetIn e₀ ∅ (G.cPlusOut {x, y})
    omega
  have hOut_sum : ∑ A ∈ G.coset ∅, G.cPlusOut {x, y} A ≤
      2 * ∑ Z ∈ G.cosetIn E' ∅, G.cPlusOut {x, y} Z := by
    rw [hsplit_sum (G.cPlusOut {x, y})]
    have heq : ∑ Z ∈ G.cosetIn E' {x, y}, G.cPlusOut {x, y} (insert e₀ Z) =
        ∑ Z ∈ G.cosetIn E' {x, y}, G.cPlusOut {x, y} Z :=
      Finset.sum_congr rfl hcPlusOut_ins
    rw [heq]; omega
  -- Part 2: Components meeting `{x, y}` (`cPlusMeet {x, y}`)
  have hMeet_ins : ∀ Z : Finset E, G.cPlusMeet {x, y} (insert e₀ Z) = 1 := by
    intro Z
    unfold cPlusMeet nonemptyCompsMeet
    have hadj : (G.toSimpleGraph (insert e₀ Z)).Adj x y :=
      ⟨e₀, Finset.mem_insert_self _ _, Or.inl ⟨rfl, rfl⟩⟩
    have hmk : (G.toSimpleGraph (insert e₀ Z)).connectedComponentMk y =
        (G.toSimpleGraph (insert e₀ Z)).connectedComponentMk x :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable
    have hset : (G.nonemptyComps (insert e₀ Z)).filter
        (fun c => c ∈ ({x, y} : Finset V).image (G.toSimpleGraph (insert e₀ Z)).connectedComponentMk) =
        {(G.toSimpleGraph (insert e₀ Z)).connectedComponentMk x} := by
      ext c
      simp only [nonemptyComps, mem_filter, mem_univ, true_and, mem_image, mem_insert,
        mem_singleton]
      constructor
      · rintro ⟨_, ⟨v, rfl | rfl, rfl⟩⟩
        · rfl
        · exact hmk
      · rintro rfl
        exact ⟨⟨x, rfl, G.deg_pos_of_mem_edge_left (Finset.mem_insert_self _ _)⟩,
               ⟨x, Or.inl rfl, rfl⟩⟩
    rw [hset, Finset.card_singleton]
  have hMeet_pos : ∀ Z ∈ G.cosetIn E' ∅, ¬ Disjoint Z ports → 1 ≤ G.cPlusMeet {x, y} Z := by
    intro Z _ hndisj
    rw [Finset.not_disjoint_iff] at hndisj
    obtain ⟨e, heZ, heP⟩ := hndisj
    unfold cPlusMeet nonemptyCompsMeet
    rw [mem_union] at heP
    rcases heP with heX | heY
    · have hinc := (Finset.mem_filter.mp heX).2
      refine Finset.card_pos.mpr ⟨(G.toSimpleGraph Z).connectedComponentMk x, ?_⟩
      simp only [nonemptyComps, mem_filter, mem_univ, true_and, mem_image, mem_insert, mem_singleton]
      refine ⟨⟨x, rfl, ?_⟩, ⟨x, Or.inl rfl, rfl⟩⟩
      rcases hinc with hux | hvx
      · rw [← hux]; exact G.deg_pos_of_mem_edge_left heZ
      · rw [← hvx]; exact G.deg_pos_of_mem_edge_right heZ
    · have hinc := (Finset.mem_filter.mp heY).2
      refine Finset.card_pos.mpr ⟨(G.toSimpleGraph Z).connectedComponentMk y, ?_⟩
      simp only [nonemptyComps, mem_filter, mem_univ, true_and, mem_image, mem_insert, mem_singleton]
      refine ⟨⟨y, rfl, ?_⟩, ⟨y, Or.inr rfl, rfl⟩⟩
      rcases hinc with huy | hvy
      · rw [← huy]; exact G.deg_pos_of_mem_edge_left heZ
      · rw [← hvy]; exact G.deg_pos_of_mem_edge_right heZ
  let N₀ : ℕ := ((G.cosetIn E' ∅).filter fun Z => Disjoint Z ports).card
  have hMeet_sum : ∑ A ∈ G.coset ∅, G.cPlusMeet {x, y} A ≤
      2 * (∑ Z ∈ G.cosetIn E' ∅, G.cPlusMeet {x, y} Z) + N₀ := by
    rw [hsplit_sum (G.cPlusMeet {x, y})]
    have h2 : ∑ Z ∈ G.cosetIn E' {x, y}, G.cPlusMeet {x, y} (insert e₀ Z) =
        (G.cosetIn E' ∅).card := by
      calc ∑ Z ∈ G.cosetIn E' {x, y}, G.cPlusMeet {x, y} (insert e₀ Z)
          = ∑ _Z ∈ G.cosetIn E' {x, y}, 1 := Finset.sum_congr rfl fun Z _ => hMeet_ins Z
        _ = (G.cosetIn E' {x, y}).card := by simp
        _ = (G.cosetIn E' ∅).card := hcard_xy
    rw [h2]
    have hpt : ∑ Z ∈ G.cosetIn E' ∅, (G.cPlusMeet {x, y} Z + 1) ≤
        ∑ Z ∈ G.cosetIn E' ∅, (2 * G.cPlusMeet {x, y} Z + if Disjoint Z ports then 1 else 0) := by
      apply Finset.sum_le_sum
      intro Z hZ
      by_cases hd : Disjoint Z ports
      · simp [hd]; omega
      · have h1 := hMeet_pos Z hZ hd
        simp [hd]; omega
    have hL : ∑ Z ∈ G.cosetIn E' ∅, (G.cPlusMeet {x, y} Z + 1) =
        (∑ Z ∈ G.cosetIn E' ∅, G.cPlusMeet {x, y} Z) + (G.cosetIn E' ∅).card := by
      rw [Finset.sum_add_distrib]; simp
    have hR : ∑ Z ∈ G.cosetIn E' ∅,
          (2 * G.cPlusMeet {x, y} Z + if Disjoint Z ports then 1 else 0) =
        2 * (∑ Z ∈ G.cosetIn E' ∅, G.cPlusMeet {x, y} Z) + N₀ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter]
    omega
  -- Part 3: Exact port-isolation identity `|cosetIn E' ∅| = 2^(a + b - 2) * N₀`
  have hN₀_eq : N₀ = (G.cosetIn (G.edgesIn R) ∅).card := by
    show ((G.cosetIn E' ∅).filter fun Z => Disjoint Z ports).card = _
    congr 1
    ext Z
    simp only [cosetIn, mem_filter]
    constructor
    · rintro ⟨⟨hZ, hZE'⟩, hdisjP⟩
      refine ⟨hZ, fun e heZ => ?_⟩
      rcases hE'_part e (hZE' heZ) with hX | hY | hR
      · exact absurd (Finset.mem_union_left _ hX) (Finset.disjoint_left.mp hdisjP heZ)
      · exact absurd (Finset.mem_union_right _ hY) (Finset.disjoint_left.mp hdisjP heZ)
      · exact hR
    · rintro ⟨hZ, hZR⟩
      refine ⟨⟨hZ, hZR.trans hR_sub_E'⟩, ?_⟩
      exact Finset.disjoint_union_right.mpr
        ⟨hdisjXR.symm.mono_left hZR, hdisjYR.symm.mono_left hZR⟩
  let evenX := portsX.powerset.filter fun P => Even P.card
  let evenY := portsY.powerset.filter fun P => Even P.card
  have hcard_evenX : evenX.card = 2 ^ (a - 1) := by
    rw [← hcardX]; exact card_even_subsets (Finset.card_pos.mp (by omega))
  have hcard_evenY : evenY.card = 2 ^ (b - 1) := by
    rw [← hcardY]; exact card_even_subsets (Finset.card_pos.mp (by omega))
  have hfibre : ∀ p ∈ evenX ×ˢ evenY,
      ((G.cosetIn E' ∅).filter fun Z => Z ∩ portsX = p.1 ∧ Z ∩ portsY = p.2).card = N₀ := by
    rintro ⟨PX, PY⟩ hp
    rw [mem_product] at hp
    simp only [evenX, evenY, mem_filter, mem_powerset] at hp
    rcases hp with ⟨⟨hPXsub, hPXev⟩, ⟨hPYsub, hPYev⟩⟩
    have hdisjPXY : Disjoint PX PY := hdisjXY.mono hPXsub hPYsub
    have hPX_disjR : Disjoint PX (G.edgesIn R) := hdisjXR.mono_left hPXsub
    have hPY_disjR : Disjoint PY (G.edgesIn R) := hdisjYR.mono_left hPYsub
    have hbd_sub_R : G.boundary (PX ∪ PY) ⊆ R := by
      intro v hv
      rw [G.mem_boundary] at hv
      have hne_x : v ≠ x := by
        rintro rfl
        have hfilt : (PX ∪ PY).filter (fun e => G.u e = x ∨ G.v e = x) = PX := by
          ext e
          simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨h1 | h2, hinc⟩
            · exact h1
            · exfalso
              have heE' : e ∈ E' := (Finset.mem_filter.mp (hPYsub h2)).1
              exact Finset.disjoint_left.mp hdisjXY (Finset.mem_filter.mpr ⟨heE', hinc⟩) (hPYsub h2)
          · intro he; exact ⟨Or.inl he, (Finset.mem_filter.mp (hPXsub he)).2⟩
        unfold deg at hv; rw [hfilt] at hv
        exact absurd hv (Nat.not_odd_iff_even.mpr hPXev)
      have hne_y : v ≠ y := by
        rintro rfl
        have hfilt : (PX ∪ PY).filter (fun e => G.u e = y ∨ G.v e = y) = PY := by
          ext e
          simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨h1 | h2, hinc⟩
            · exfalso
              have heE' : e ∈ E' := (Finset.mem_filter.mp (hPXsub h1)).1
              exact Finset.disjoint_left.mp hdisjXY (hPXsub h1) (Finset.mem_filter.mpr ⟨heE', hinc⟩)
            · exact h2
          · intro he; exact ⟨Or.inr he, (Finset.mem_filter.mp (hPYsub he)).2⟩
        unfold deg at hv; rw [hfilt] at hv
        exact absurd hv (Nat.not_odd_iff_even.mpr hPYev)
      simp [R, hne_x, hne_y]
    have hcos_ne : (G.cosetIn (G.edgesIn R) (G.boundary (PX ∪ PY))).Nonempty := by
      rw [G.exists_mem_cosetIn_iff]
      intro c
      obtain ⟨w, rfl⟩ := c.exists_rep
      by_cases hwR : w ∈ R
      · have hfilt : (G.boundary (PX ∪ PY)).filter
            (fun v => (G.toSimpleGraph (G.edgesIn R)).connectedComponentMk v =
              (G.toSimpleGraph (G.edgesIn R)).connectedComponentMk w) = G.boundary (PX ∪ PY) := by
          ext v
          simp only [mem_filter, and_iff_left_iff_imp]
          intro hv
          exact SimpleGraph.ConnectedComponent.eq.mpr (hRconn v (hbd_sub_R hv) w hwR)
        change Even ((G.boundary (PX ∪ PY)).filter
            (fun v => (G.toSimpleGraph (G.edgesIn R)).connectedComponentMk v =
              (G.toSimpleGraph (G.edgesIn R)).connectedComponentMk w)).card
        rw [hfilt]; exact G.boundary_even_card _
      · have hfilt : (G.boundary (PX ∪ PY)).filter
            (fun v => (G.toSimpleGraph (G.edgesIn R)).connectedComponentMk v =
              (G.toSimpleGraph (G.edgesIn R)).connectedComponentMk w) = ∅ := by
          ext v
          simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hv hmk
          have hr := SimpleGraph.ConnectedComponent.exact hmk
          have hdeg0 : G.deg (G.edgesIn R) w = 0 := by
            unfold deg
            have hem : (G.edgesIn R).filter (fun e => G.u e = w ∨ G.v e = w) = ∅ := by
              ext e; simp only [edgesIn, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
              rintro ⟨hu, hv'⟩ (rfl | rfl) <;> exact hwR ‹_›
            rw [hem, card_empty]
          have hvw := G.eq_of_reachable_of_deg_zero hdeg0 hr.symm
          exact hwR (hvw ▸ hbd_sub_R hv)
        change Even ((G.boundary (PX ∪ PY)).filter
            (fun v => (G.toSimpleGraph (G.edgesIn R)).connectedComponentMk v =
              (G.toSimpleGraph (G.edgesIn R)).connectedComponentMk w)).card
        rw [hfilt, card_empty]; exact ⟨0, rfl⟩
    have hcos_card : (G.cosetIn (G.edgesIn R) (G.boundary (PX ∪ PY))).card = N₀ := by
      rw [hN₀_eq]
      obtain ⟨F₀, hF₀⟩ := hcos_ne
      exact G.cosetIn_card_eq_of_mem hF₀
    rw [← hcos_card]
    apply Finset.card_bij (fun Z _ => Z ∩ G.edgesIn R)
    · intro Z hZ
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hZ
      rcases hZ with ⟨⟨hZbd, hZE'⟩, hZX, hZY⟩
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
      refine ⟨?_, Finset.inter_subset_right⟩
      have hZeq : Z = symmDiff (PX ∪ PY) (Z ∩ G.edgesIn R) := by
        have hdisj : Disjoint (PX ∪ PY) (Z ∩ G.edgesIn R) :=
          (Finset.disjoint_union_left.mpr ⟨hPX_disjR, hPY_disjR⟩).mono_right Finset.inter_subset_right
        rw [← union_eq_symmDiff_of_disjoint hdisj]
        ext e
        simp only [mem_union, mem_inter]
        constructor
        · intro heZ
          rcases hE'_part e (hZE' heZ) with hX | hY | hR
          · left; left; rw [← hZX]; exact Finset.mem_inter.mpr ⟨heZ, hX⟩
          · left; right; rw [← hZY]; exact Finset.mem_inter.mpr ⟨heZ, hY⟩
          · right; exact ⟨heZ, hR⟩
        · rintro ((heX | heY) | ⟨heZ, _⟩)
          · rw [← hZX] at heX; exact (Finset.mem_inter.mp heX).1
          · rw [← hZY] at heY; exact (Finset.mem_inter.mp heY).1
          · exact heZ
      have := congrArg G.boundary hZeq
      rw [hZbd, G.boundary_symmDiff] at this
      have := congrArg (symmDiff (G.boundary (PX ∪ PY))) this
      simpa [symmDiff_symmDiff_cancel_left, ← Finset.bot_eq_empty, symmDiff_bot] using this.symm
    · intro Z₁ hZ₁ Z₂ hZ₂ heq
      simp only [cosetIn, mem_filter] at hZ₁ hZ₂
      ext e
      by_cases heE' : e ∈ E'
      · rcases hE'_part e heE' with hX | hY | hR
        · have h1 : e ∈ Z₁ ↔ e ∈ PX := by rw [← hZ₁.2.1]; simp [hX]
          have h2 : e ∈ Z₂ ↔ e ∈ PX := by rw [← hZ₂.2.1]; simp [hX]
          exact h1.trans h2.symm
        · have h1 : e ∈ Z₁ ↔ e ∈ PY := by rw [← hZ₁.2.2]; simp [hY]
          have h2 : e ∈ Z₂ ↔ e ∈ PY := by rw [← hZ₂.2.2]; simp [hY]
          exact h1.trans h2.symm
        · have h1 : e ∈ Z₁ ↔ e ∈ Z₁ ∩ G.edgesIn R := by simp [hR]
          have h2 : e ∈ Z₂ ↔ e ∈ Z₂ ∩ G.edgesIn R := by simp [hR]
          rw [h1, h2, heq]
      · have h1 : e ∉ Z₁ := fun h => heE' (hZ₁.1.2 h)
        have h2 : e ∉ Z₂ := fun h => heE' (hZ₂.1.2 h)
        simp [h1, h2]
    · intro F hF
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hF
      have hdisjF : Disjoint (PX ∪ PY) F :=
        (Finset.disjoint_union_left.mpr ⟨hPX_disjR, hPY_disjR⟩).mono_right hF.2
      refine ⟨(PX ∪ PY) ∪ F, ?_, ?_⟩
      · simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [union_eq_symmDiff_of_disjoint hdisjF, G.boundary_symmDiff, hF.1, symmDiff_self]
          rfl
        · intro e he
          simp only [mem_union] at he
          rcases he with (h1 | h2) | h3
          · exact (Finset.mem_filter.mp (hPXsub h1)).1
          · exact (Finset.mem_filter.mp (hPYsub h2)).1
          · exact hR_sub_E' (hF.2 h3)
        · ext e; simp only [mem_inter, mem_union]
          constructor
          · rintro ⟨(h1 | h2) | h3, hX⟩
            · exact h1
            · exact absurd (hPYsub h2) (Finset.disjoint_left.mp hdisjXY hX)
            · exact absurd (hF.2 h3) (Finset.disjoint_left.mp hdisjXR hX)
          · intro h1; exact ⟨Or.inl (Or.inl h1), hPXsub h1⟩
        · ext e; simp only [mem_inter, mem_union]
          constructor
          · rintro ⟨(h1 | h2) | h3, hY⟩
            · exact absurd hY (Finset.disjoint_left.mp hdisjXY (hPXsub h1))
            · exact h2
            · exact absurd (hF.2 h3) (Finset.disjoint_left.mp hdisjYR hY)
          · intro h2; exact ⟨Or.inl (Or.inr h2), hPYsub h2⟩
      · ext e; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨(h1 | h2) | h3, hR⟩
          · exact absurd hR (Finset.disjoint_left.mp hdisjXR (hPXsub h1))
          · exact absurd hR (Finset.disjoint_left.mp hdisjYR (hPYsub h2))
          · exact h3
        · intro h3; exact ⟨Or.inr h3, hF.2 h3⟩
  have hcard_sig : (G.cosetIn E' ∅).card = 2 ^ (a + b - 2) * N₀ := by
    have hmap : ∀ Z ∈ G.cosetIn E' ∅, (Z ∩ portsX, Z ∩ portsY) ∈ evenX ×ˢ evenY := by
      intro Z hZ
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hZ
      rw [mem_product]
      simp only [evenX, evenY, mem_filter, mem_powerset]
      refine ⟨⟨Finset.inter_subset_right, ?_⟩, ⟨Finset.inter_subset_right, ?_⟩⟩
      · have hfilt : Z.filter (fun e => G.u e = x ∨ G.v e = x) = Z ∩ portsX := by
          ext e; simp only [portsX, mem_filter, mem_inter]
          constructor
          · rintro ⟨heZ, hinc⟩; exact ⟨heZ, hZ.2 heZ, hinc⟩
          · rintro ⟨heZ, _, hinc⟩; exact ⟨heZ, hinc⟩
        have hev : Even (G.deg Z x) := G.even_deg_of_mem_coset_empty (by simp [coset, hZ.1]) x
        unfold deg at hev; rwa [hfilt] at hev
      · have hfilt : Z.filter (fun e => G.u e = y ∨ G.v e = y) = Z ∩ portsY := by
          ext e; simp only [portsY, mem_filter, mem_inter]
          constructor
          · rintro ⟨heZ, hinc⟩; exact ⟨heZ, hZ.2 heZ, hinc⟩
          · rintro ⟨heZ, _, hinc⟩; exact ⟨heZ, hinc⟩
        have hev : Even (G.deg Z y) := G.even_deg_of_mem_coset_empty (by simp [coset, hZ.1]) y
        unfold deg at hev; rwa [hfilt] at hev
    have hpart := Finset.card_eq_sum_card_fiberwise hmap
    rw [hpart]
    have hsum : ∑ p ∈ evenX ×ˢ evenY,
          ((G.cosetIn E' ∅).filter fun Z => (Z ∩ portsX, Z ∩ portsY) = p).card =
        ∑ _p ∈ evenX ×ˢ evenY, N₀ := by
      apply Finset.sum_congr rfl
      intro p hp
      have heq : (G.cosetIn E' ∅).filter (fun Z => (Z ∩ portsX, Z ∩ portsY) = p) =
          (G.cosetIn E' ∅).filter (fun Z => Z ∩ portsX = p.1 ∧ Z ∩ portsY = p.2) := by
        ext Z; simp [Prod.ext_iff]
      rw [heq, hfibre p hp]
    rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_product, hcard_evenX, hcard_evenY,
      ← pow_add]
    have hexp : (a - 1) + (b - 1) = a + b - 2 := by omega
    rw [hexp]
  -- Combine Part 1 + Part 2 + Part 3!
  have hmain : ∑ A ∈ G.coset ∅, G.cPlus A ≤
      2 * (∑ Z ∈ G.cosetIn E' ∅, G.cPlus Z) + N₀ := by
    have hL : ∑ A ∈ G.coset ∅, G.cPlus A =
        (∑ A ∈ G.coset ∅, G.cPlusOut {x, y} A) + (∑ A ∈ G.coset ∅, G.cPlusMeet {x, y} A) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun A _ => G.cPlus_eq_cPlusOut_add_cPlusMeet {x, y} A
    have hR : ∑ Z ∈ G.cosetIn E' ∅, G.cPlus Z =
        (∑ Z ∈ G.cosetIn E' ∅, G.cPlusOut {x, y} Z) +
        (∑ Z ∈ G.cosetIn E' ∅, G.cPlusMeet {x, y} Z) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Z _ => G.cPlus_eq_cPlusOut_add_cPlusMeet {x, y} Z
    omega
  refine ⟨hcard_G, hpos_sig, ?_⟩
  have hmul := Nat.mul_le_mul_left (2 ^ (a + b - 2)) hmain
  rw [Nat.mul_add, ← hcard_sig, ← mul_assoc] at hmul
  have hpow : 2 ^ (a + b - 2) * 2 = 2 ^ (a + b - 1) := by
    have : a + b - 1 = (a + b - 2) + 1 := by omega
    rw [this, pow_succ]
  rwa [hpow] at hmul

/-- **Cycle-Space Edge Deletion Bound (Exact Rational & `deleteEdge` Corollary):**
`C(G) ≤ C(G - e₀) + 2 / 2^(a + b)` (i.e. `C(G) ≤ C(G - e₀) + 2^(1 - a - b)`). -/
theorem edge_deletion_C_bound (G : Multigraph V E) (e₀ : E) {a b : ℕ}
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
      (2 : ℚ) / (2 : ℚ) ^ (a + b) := by
  obtain ⟨hcardG, hpos, hineq⟩ :=
    G.edge_deletion_cPlus_bound e₀ ha hb hnopar hRconn hdegx hdegy
  have hcard_del : ((G.deleteEdge e₀).coset ∅).card = (G.cosetIn (Finset.univ.erase e₀) ∅).card :=
    G.card_deleteEdge_coset_eq_cosetIn e₀ ∅
  have hsum_del : (∑ Z ∈ (G.deleteEdge e₀).coset ∅, (G.deleteEdge e₀).cPlus Z) =
      ∑ Z ∈ G.cosetIn (Finset.univ.erase e₀) ∅, G.cPlus Z := by
    calc ∑ Z ∈ (G.deleteEdge e₀).coset ∅, (G.deleteEdge e₀).cPlus Z
        = ∑ Z ∈ (G.deleteEdge e₀).coset ∅, G.cPlus (embDeleteEdge e₀ Z) :=
          Finset.sum_congr rfl fun Z _ => G.cPlus_deleteEdge e₀ Z
      _ = ∑ Z ∈ G.cosetIn (Finset.univ.erase e₀) ∅, G.cPlus Z :=
          G.sum_deleteEdge_coset_eq_cosetIn e₀ ∅ G.cPlus
  set SG : ℕ := ∑ A ∈ G.coset ∅, G.cPlus A
  set SG' : ℕ := ∑ Z ∈ G.cosetIn (Finset.univ.erase e₀) ∅, G.cPlus Z
  set M : ℕ := (G.cosetIn (Finset.univ.erase e₀) ∅).card
  have hSGq : (∑ A ∈ G.coset ∅, (G.cPlus A : ℚ)) = (SG : ℚ) := by
    simp only [SG, Nat.cast_sum]
  have hSG'q : (∑ Z ∈ (G.deleteEdge e₀).coset ∅, ((G.deleteEdge e₀).cPlus Z : ℚ)) = (SG' : ℚ) := by
    rw [← Nat.cast_sum, hsum_del]
  rw [hSGq, hSG'q, hcardG, hcard_del]
  have hMq : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hpos
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (a + b) := by positivity
  have hpow_split : (2 : ℚ) ^ (a + b) = (2 : ℚ) ^ (a + b - 2) * 4 := by
    have : a + b = (a + b - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]; norm_num
  have hpow1 : (2 : ℚ) ^ (a + b - 1) = (2 : ℚ) ^ (a + b - 2) * 2 := by
    have : a + b - 1 = (a + b - 2) + 1 := by omega
    rw [this, pow_succ]
  have hineq_q : ((2 ^ (a + b - 2) * SG : ℕ) : ℚ) ≤
      ((2 ^ (a + b - 1) * SG' + M : ℕ) : ℚ) := Nat.cast_le.mpr hineq
  push_cast at hineq_q ⊢
  rw [hpow_split]
  rw [hpow1] at hineq_q
  have hp2 : (0 : ℚ) < (2 : ℚ) ^ (a + b - 2) := by positivity
  rw [div_add_div _ _ (ne_of_gt hMq) (ne_of_gt (by positivity : (0 : ℚ) < (2 : ℚ) ^ (a + b - 2) * 4))]
  rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < 2 * (M : ℚ))
      (by positivity : (0 : ℚ) < (M : ℚ) * ((2 : ℚ) ^ (a + b - 2) * 4))]
  nlinarith

end EdgeDeletion

/-! ### Part II: Exact 3-Cut Splicing Identity for `C0` (Section 3.2) -/

section ThreeCutSplice

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Map vertices into the capped shore `Option {w : V // w ∈ X}`: vertices in `X` stay
`some ⟨v, hv⟩`, and all vertices outside `X` contract to `none`. -/
def capVert (X : Finset V) (v : V) : Option {w : V // w ∈ X} :=
  if hv : v ∈ X then some ⟨v, hv⟩ else none

/-- Capped block `H.capShore X` obtained by contracting `V \ X` to a single vertex `none`
and keeping edges in `H.edgesIn X ∪ H.edgesCut X`. -/
def capShore (H : Multigraph V E) (X : Finset V) :
    Multigraph (Option {w : V // w ∈ X}) {e : E // e ∈ H.edgesIn X ∪ H.edgesCut X} where
  u e := capVert X (H.u e.val)
  v e := capVert X (H.v e.val)
  loopless e := by
    have hmem := e.property
    simp only [edgesIn, edgesCut, mem_union, mem_filter, mem_univ, true_and] at hmem
    unfold capVert
    by_cases hu : H.u e.val ∈ X <;> by_cases hv : H.v e.val ∈ X
    · simp only [hu, hv, ↓reduceDIte]
      intro h; exact H.loopless e.val (congrArg Subtype.val (Option.some.inj h))
    · simp [hu, hv]
    · simp [hu, hv]
    · exfalso; rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hu h1
      · exact hu h1
      · exact hv h2

/-- Projection of an edge subset `A ⊆ E` onto the edge set of `H.capShore X`. -/
def projShore (H : Multigraph V E) (X : Finset V) (A : Finset E) :
    Finset {e : E // e ∈ H.edgesIn X ∪ H.edgesCut X} :=
  Finset.univ.filter fun e => e.val ∈ A

omit [DecidableEq E] in
lemma edgesIn_compl (H : Multigraph V E) (X : Finset V) :
    H.edgesIn (Finset.univ \ X) = H.edgesOut X := by
  ext e; simp [edgesIn, edgesOut]

omit [DecidableEq E] in
lemma edgesCut_compl (H : Multigraph V E) (X : Finset V) :
    H.edgesCut (Finset.univ \ X) = H.edgesCut X := by
  ext e; simp [edgesCut]; tauto

omit [DecidableEq E] in
lemma edgesOut_compl (H : Multigraph V E) (X : Finset V) :
    H.edgesOut (Finset.univ \ X) = H.edgesIn X := by
  ext e; simp [edgesOut, edgesIn]

/-- Parity of `∂A ∩ X` equals parity of `A ∩ δ(X)` (Cut Handshaking Lemma). -/
lemma odd_boundary_inter_iff_odd_cut (H : Multigraph V E) (X : Finset V) (A : Finset E) :
    Odd (H.boundary A ∩ X).card ↔ Odd (A ∩ H.edgesCut X).card := by
  induction A using Finset.induction_on with
  | empty => simp [boundary_empty]
  | insert e A he ih =>
    have hins : insert e A = symmDiff {e} A := by
      ext e'; by_cases h : e' = e <;> simp [mem_symmDiff, h, he]
    have hbd : H.boundary (insert e A) ∩ X =
        symmDiff ({H.u e, H.v e} ∩ X) (H.boundary A ∩ X) := by
      rw [hins, H.boundary_symmDiff, H.boundary_singleton]
      ext v; simp only [mem_symmDiff, mem_inter]; tauto
    have hcut : insert e A ∩ H.edgesCut X =
        symmDiff ({e} ∩ H.edgesCut X) (A ∩ H.edgesCut X) := by
      rw [hins]; ext e'; simp only [mem_symmDiff, mem_inter]; tauto
    rw [hbd, hcut, card_symmDiff_odd_iff, card_symmDiff_odd_iff, ih]
    have hsingle : Odd (({H.u e, H.v e} : Finset V) ∩ X).card ↔
        Odd (({e} : Finset E) ∩ H.edgesCut X).card := by
      have hne := H.loopless e
      by_cases hu : H.u e ∈ X <;> by_cases hv : H.v e ∈ X
      · have h1 : ({H.u e, H.v e} : Finset V) ∩ X = {H.u e, H.v e} := by
          ext v; simp only [mem_inter, mem_insert, mem_singleton]; constructor
          · exact fun h => h.1
          · rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, hu⟩; exact ⟨Or.inr rfl, hv⟩]
        have h2 : ({e} : Finset E) ∩ H.edgesCut X = ∅ := by
          ext e'; simp [edgesCut, hu, hv]
        rw [h1, Finset.card_pair hne, h2, card_empty]; decide
      · have h1 : ({H.u e, H.v e} : Finset V) ∩ X = {H.u e} := by
          ext v; simp only [mem_inter, mem_insert, mem_singleton]; constructor
          · rintro ⟨rfl | rfl, h⟩; exact rfl; exact absurd h hv
          · rintro rfl; exact ⟨Or.inl rfl, hu⟩
        have h2 : ({e} : Finset E) ∩ H.edgesCut X = {e} := by
          ext e'; simp only [edgesCut, mem_inter, mem_singleton, mem_filter, mem_univ, true_and]
          constructor; exact fun h => h.1; rintro rfl; exact ⟨rfl, Or.inl ⟨hu, hv⟩⟩
        rw [h1, card_singleton, h2, card_singleton]
      · have h1 : ({H.u e, H.v e} : Finset V) ∩ X = {H.v e} := by
          ext v; simp only [mem_inter, mem_insert, mem_singleton]; constructor
          · rintro ⟨rfl | rfl, h⟩; exact absurd h hu; exact rfl
          · rintro rfl; exact ⟨Or.inr rfl, hv⟩
        have h2 : ({e} : Finset E) ∩ H.edgesCut X = {e} := by
          ext e'; simp only [edgesCut, mem_inter, mem_singleton, mem_filter, mem_univ, true_and]
          constructor; exact fun h => h.1; rintro rfl; exact ⟨rfl, Or.inr ⟨hu, hv⟩⟩
        rw [h1, card_singleton, h2, card_singleton]
      · have h1 : ({H.u e, H.v e} : Finset V) ∩ X = ∅ := by
          ext v; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) <;> assumption
        have h2 : ({e} : Finset E) ∩ H.edgesCut X = ∅ := by
          ext e'; simp [edgesCut, hu, hv]
        rw [h1, card_empty, h2, card_empty]
    tauto

/-- Every even subgraph `A ∈ J_∅(H)` crosses every cut `δ(X)` in an even number of edges. -/
lemma even_card_inter_edgesCut (H : Multigraph V E) (X : Finset V) {A : Finset E}
    (hA : A ∈ H.coset ∅) : Even (A ∩ H.edgesCut X).card := by
  simp only [coset, mem_filter, mem_univ, true_and] at hA
  rw [← Nat.not_odd_iff_even, ← H.odd_boundary_inter_iff_odd_cut X A, hA]
  simp

omit [Fintype V] in
lemma deg_capShore_some (H : Multigraph V E) (X : Finset V) (A : Finset E)
    (v : {w : V // w ∈ X}) :
    (H.capShore X).deg (H.projShore X A) (some v) = H.deg A v.val := by
  unfold deg projShore capShore
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    refine Finset.mem_filter.mpr ⟨he.1, ?_⟩
    rcases he.2 with hu | hv
    · left; unfold capVert at hu; split_ifs at hu with h'
      exact congrArg Subtype.val (Option.some.inj hu)
    · right; unfold capVert at hv; split_ifs at hv with h'
      exact congrArg Subtype.val (Option.some.inj hv)
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    rw [mem_filter] at he
    have he_mem : e ∈ H.edgesIn X ∪ H.edgesCut X := by
      simp only [edgesIn, edgesCut, mem_union, mem_filter, mem_univ, true_and]
      rcases he.2 with hu | hv
      · by_cases h' : H.v e ∈ X
        · exact Or.inl ⟨hu ▸ v.property, h'⟩
        · exact Or.inr (Or.inl ⟨hu ▸ v.property, h'⟩)
      · by_cases h' : H.u e ∈ X
        · exact Or.inl ⟨h', hv ▸ v.property⟩
        · exact Or.inr (Or.inr ⟨h', hv ▸ v.property⟩)
    refine ⟨⟨e, he_mem⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨he.1, ?_⟩
    rcases he.2 with hu | hv
    · left; simp [capVert, hu, v.property]
    · right; simp [capVert, hv, v.property]

omit [Fintype V] in
lemma deg_capShore_none (H : Multigraph V E) (X : Finset V) (A : Finset E) :
    (H.capShore X).deg (H.projShore X A) none = (A ∩ H.edgesCut X).card := by
  unfold deg projShore capShore
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    refine Finset.mem_inter.mpr ⟨he.1, ?_⟩
    have hmem := e.property
    simp only [edgesIn, edgesCut, mem_union, mem_filter, mem_univ, true_and] at hmem
    simp only [edgesCut, mem_filter, mem_univ, true_and]
    rcases he.2 with hu | hv
    · unfold capVert at hu; split_ifs at hu with h'
      rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ | h3
      · exact absurd h1 h'
      · exact absurd h1 h'
      · exact Or.inr h3
    · unfold capVert at hv; split_ifs at hv with h'
      rcases hmem with ⟨_, h2⟩ | h2 | ⟨_, h2⟩
      · exact absurd h2 h'
      · exact Or.inl h2
      · exact absurd h2 h'
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    rw [mem_inter] at he
    have he_mem : e ∈ H.edgesIn X ∪ H.edgesCut X := Finset.mem_union_right _ he.2
    refine ⟨⟨e, he_mem⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨he.1, ?_⟩
    have hcut := he.2
    simp only [edgesCut, mem_filter, mem_univ, true_and] at hcut
    rcases hcut with ⟨_, hv⟩ | ⟨hu, _⟩
    · right; simp [capVert, hv]
    · left; simp [capVert, hu]

lemma projShore_mem_coset_empty (H : Multigraph V E) (X : Finset V) {A : Finset E}
    (hA : A ∈ H.coset ∅) : H.projShore X A ∈ (H.capShore X).coset ∅ := by
  simp only [coset, mem_filter, mem_univ, true_and]
  ext w
  rw [(H.capShore X).mem_boundary]
  simp only [notMem_empty, iff_false]
  rw [Nat.not_odd_iff_even]
  cases w with
  | none => rw [H.deg_capShore_none X A]; exact H.even_card_inter_edgesCut X hA
  | some v => rw [H.deg_capShore_some X A v]; exact H.even_deg_of_mem_coset_empty hA v.val

/-- Nonempty components of `(V, A)` whose vertices all lie strictly inside `X`. -/
noncomputable def inShoreComps (H : Multigraph V E) (X : Finset V) (A : Finset E) :
    Finset (H.toSimpleGraph A).ConnectedComponent :=
  (H.nonemptyComps A).filter fun c => ∀ v : V, (H.toSimpleGraph A).connectedComponentMk v = c → v ∈ X

/-- Nonempty components of `H.capShore X` not containing the contracted vertex `none`. -/
noncomputable def nonNoneComps (H : Multigraph V E) (X : Finset V) (A : Finset E) :
    Finset ((H.capShore X).toSimpleGraph (H.projShore X A)).ConnectedComponent :=
  ((H.capShore X).nonemptyComps (H.projShore X A)).filter fun c =>
    c ≠ ((H.capShore X).toSimpleGraph (H.projShore X A)).connectedComponentMk none

/-- Universal bijection: for ANY `A ⊆ E` and ANY `X ⊆ V`, the nonempty components of `(V, A)`
strictly inside `X` are in exact bijection with the nonempty components of `H.capShore X`
avoiding `none`. -/
lemma card_inShoreComps_eq_card_nonNoneComps (H : Multigraph V E) (X : Finset V) (A : Finset E) :
    (H.inShoreComps X A).card = (H.nonNoneComps X A).card := by
  let H₁ := H.capShore X
  let A₁ := H.projShore X A
  have hadj_to_H₁ : ∀ {a b : V} (ha : a ∈ X) (hb : b ∈ X),
      (H.toSimpleGraph A).Adj a b ↔
        (H₁.toSimpleGraph A₁).Adj (some ⟨a, ha⟩) (some ⟨b, hb⟩) := by
    intro a b ha hb
    constructor
    · rintro ⟨e, heA, huv⟩
      have he_mem : e ∈ H.edgesIn X ∪ H.edgesCut X := by
        apply Finset.mem_union_left
        simp only [edgesIn, mem_filter, mem_univ, true_and]
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha, hb⟩
        · exact ⟨hb, ha⟩
      refine ⟨⟨e, he_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heA⟩, ?_⟩
      rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left; simp [H₁, capShore, capVert, hu, hv, ha, hb]
      · right; simp [H₁, capShore, capVert, hu, hv, ha, hb]
    · rintro ⟨e, heA₁, huv⟩
      have heA : e.val ∈ A := (Finset.mem_filter.mp heA₁).2
      refine ⟨e.val, heA, ?_⟩
      rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left; simp only [H₁, capShore, capVert] at hu hv
        split_ifs at hu with h1; split_ifs at hv with h2
        exact ⟨congrArg Subtype.val (Option.some.inj hu), congrArg Subtype.val (Option.some.inj hv)⟩
      · right; simp only [H₁, capShore, capVert] at hu hv
        split_ifs at hu with h1; split_ifs at hv with h2
        exact ⟨congrArg Subtype.val (Option.some.inj hu), congrArg Subtype.val (Option.some.inj hv)⟩
  have hadj_none : ∀ {a : V} (ha : a ∈ X),
      (H₁.toSimpleGraph A₁).Adj (some ⟨a, ha⟩) none →
        ∃ b ∉ X, (H.toSimpleGraph A).Adj a b := by
    intro a ha ⟨e, heA₁, huv⟩
    have heA : e.val ∈ A := (Finset.mem_filter.mp heA₁).2
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp only [H₁, capShore, capVert] at hu hv
      split_ifs at hu with h1; split_ifs at hv with h2
      exact ⟨H.v e.val, h2, e.val, heA, Or.inl ⟨congrArg Subtype.val (Option.some.inj hu), rfl⟩⟩
    · simp only [H₁, capShore, capVert] at hu hv
      split_ifs at hu with h1; split_ifs at hv with h2
      exact ⟨H.u e.val, h1, e.val, heA, Or.inr ⟨rfl, congrArg Subtype.val (Option.some.inj hv)⟩⟩
  -- Walk lifting/lowering when avoiding `Xc` / `none`
  have hwalk_H_to_H₁ : ∀ {a b : V} (p : (H.toSimpleGraph A).Walk a b) (ha : a ∈ X) (hb : b ∈ X),
      (∀ v, (H.toSimpleGraph A).Reachable a v → v ∈ X) →
      (H₁.toSimpleGraph A₁).Reachable (some ⟨a, ha⟩) (some ⟨b, hb⟩) := by
    intro a b p
    induction p with
    | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
    | @cons u v z hadj q ih =>
      intro huX hzX hall
      have hvX : v ∈ X := hall v hadj.reachable
      have h1 : (H₁.toSimpleGraph A₁).Adj (some ⟨u, huX⟩) (some ⟨v, hvX⟩) :=
        (hadj_to_H₁ huX hvX).mp hadj
      have hall' : ∀ w, (H.toSimpleGraph A).Reachable v w → w ∈ X :=
        fun w hr => hall w (hadj.reachable.trans hr)
      exact h1.reachable.trans (ih hvX hzX hall')
  have hwalk_H₁_to_H : ∀ {w₁ w₂ : Option {w : V // w ∈ X}} (p : (H₁.toSimpleGraph A₁).Walk w₁ w₂),
      (∀ z, (H₁.toSimpleGraph A₁).Reachable w₁ z → z ≠ none) →
      ∀ (a b : {w : V // w ∈ X}), w₁ = some a → w₂ = some b →
        (H.toSimpleGraph A).Reachable a.val b.val := by
    intro w₁ w₂ p
    induction p with
    | nil =>
      intro _ a b h1 h2
      have : a = b := Option.some.inj (h1.symm.trans h2)
      subst this; exact SimpleGraph.Reachable.refl _
    | @cons x₁ y₁ z₁ hadj q ih =>
      intro hno a b hx hz
      subst hx
      have hyne : y₁ ≠ none := hno y₁ hadj.reachable
      cases hy : y₁ with
      | none => exact absurd hy hyne
      | some m =>
        subst hy
        have hstep : (H.toSimpleGraph A).Adj a.val m.val := (hadj_to_H₁ a.property m.property).mpr hadj
        have hno' : ∀ z, (H₁.toSimpleGraph A₁).Reachable (some m) z → z ≠ none :=
          fun z hr => hno z (hadj.reachable.trans hr)
        exact hstep.reachable.trans (ih hno' m b rfl hz)
  have hno_none_of_inX : ∀ {a : V} (ha : a ∈ X),
      (∀ v, (H.toSimpleGraph A).Reachable a v → v ∈ X) →
      ¬ (H₁.toSimpleGraph A₁).Reachable (some ⟨a, ha⟩) none := by
    intro a ha hall ⟨p⟩
    -- Take the first step that reaches `none`
    have hcontra : ∀ {w₁ w₂ : Option {v : V // v ∈ X}} (q : (H₁.toSimpleGraph A₁).Walk w₁ w₂),
        w₂ = none → ∀ (u : {v : V // v ∈ X}), w₁ = some u →
        (∀ v, (H.toSimpleGraph A).Reachable u.val v → v ∈ X) → False := by
      intro w₁ w₂ q
      induction q with
      | nil => intro h2 u h1 _; exact absurd (h1.symm.trans h2) (by simp)
      | @cons x₁ y₁ z₁ hadj r ih =>
        intro hz u hx hallu
        subst hx
        cases hy : y₁ with
        | none =>
          subst hy
          obtain ⟨b, hbX, hadjb⟩ := hadj_none u.property hadj
          exact hbX (hallu b hadjb.reachable)
        | some m =>
          subst hy
          have hstep : (H.toSimpleGraph A).Adj u.val m.val := (hadj_to_H₁ u.property m.property).mpr hadj
          exact ih hz m rfl (fun v hr => hallu v (hstep.reachable.trans hr))
    exact hcontra p rfl ⟨a, ha⟩ rfl hall
  have hinX_of_no_none : ∀ {a : {v : V // v ∈ X}},
      ¬ (H₁.toSimpleGraph A₁).Reachable (some a) none →
      ∀ v, (H.toSimpleGraph A).Reachable a.val v → v ∈ X := by
    intro a hnone v ⟨p⟩
    have hstay : ∀ {x y : V} (q : (H.toSimpleGraph A).Walk x y),
        ∀ (hx : x ∈ X), ¬ (H₁.toSimpleGraph A₁).Reachable (some ⟨x, hx⟩) none → y ∈ X := by
      intro x y q
      induction q with
      | nil => intro hx _; exact hx
      | @cons u w z hadj r ih =>
        intro huX hnu
        by_cases hwX : w ∈ X
        · have hstep : (H₁.toSimpleGraph A₁).Adj (some ⟨u, huX⟩) (some ⟨w, hwX⟩) :=
            (hadj_to_H₁ huX hwX).mp hadj
          exact ih hwX (fun hr => hnu (hstep.reachable.trans hr))
        · exfalso
          apply hnu
          rcases hadj with ⟨e, heA, huv⟩
          have he_mem : e ∈ H.edgesIn X ∪ H.edgesCut X := by
            apply Finset.mem_union_right
            simp only [edgesCut, mem_filter, mem_univ, true_and]
            rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨huX, hwX⟩
            · exact Or.inr ⟨hwX, huX⟩
          have hadj1 : (H₁.toSimpleGraph A₁).Adj (some ⟨u, huX⟩) none := by
            refine ⟨⟨e, he_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heA⟩, ?_⟩
            rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · left; simp [H₁, capShore, capVert, hu, hv, huX, hwX]
            · right; simp [H₁, capShore, capVert, hu, hv, huX, hwX]
          exact hadj1.reachable
    exact hstay p a.property hnone
  -- Now establish the exact bijection between `inShoreComps` and `nonNoneComps`
  apply Finset.card_bij
    (fun (c : (H.toSimpleGraph A).ConnectedComponent) (hc : c ∈ H.inShoreComps X A) =>
      let v := c.exists_rep.choose
      let hvX : v ∈ X := (Finset.mem_filter.mp hc).2 v c.exists_rep.choose_spec
      (H₁.toSimpleGraph A₁).connectedComponentMk (some ⟨v, hvX⟩))
  · intro c hc
    have hspec := c.exists_rep.choose_spec
    set v := c.exists_rep.choose
    have hc' := Finset.mem_filter.mp hc
    have hvX : v ∈ X := hc'.2 v hspec
    have hall : ∀ w, (H.toSimpleGraph A).Reachable v w → w ∈ X := fun w hr =>
      hc'.2 w ((SimpleGraph.ConnectedComponent.eq.mpr hr.symm).trans hspec)
    have hnn : ¬ (H₁.toSimpleGraph A₁).Reachable (some ⟨v, hvX⟩) none :=
      hno_none_of_inX hvX hall
    simp only [nonNoneComps, nonemptyComps, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun h => hnn (SimpleGraph.ConnectedComponent.exact h)⟩
    have hcne := Finset.mem_filter.mp hc'.1
    obtain ⟨w, hwc, hpos⟩ := hcne.2
    have hwX : w ∈ X := hc'.2 w hwc
    have hr_vw : (H.toSimpleGraph A).Reachable v w :=
      SimpleGraph.ConnectedComponent.exact (hspec.trans hwc.symm)
    obtain ⟨p⟩ := hr_vw
    have hr1 := hwalk_H_to_H₁ p hvX hwX hall
    refine ⟨some ⟨w, hwX⟩, SimpleGraph.ConnectedComponent.eq.mpr hr1.symm, ?_⟩
    rwa [H.deg_capShore_some X A ⟨w, hwX⟩]
  · intro c₁ hc₁ c₂ hc₂ heq
    have hs1 := c₁.exists_rep.choose_spec
    have hs2 := c₂.exists_rep.choose_spec
    set v₁ := c₁.exists_rep.choose
    set v₂ := c₂.exists_rep.choose
    have hc1' := Finset.mem_filter.mp hc₁
    have hc2' := Finset.mem_filter.mp hc₂
    have hv₁X : v₁ ∈ X := hc1'.2 v₁ hs1
    have hv₂X : v₂ ∈ X := hc2'.2 v₂ hs2
    have hall1 : ∀ w, (H.toSimpleGraph A).Reachable v₁ w → w ∈ X := fun w hr =>
      hc1'.2 w ((SimpleGraph.ConnectedComponent.eq.mpr hr.symm).trans hs1)
    have hnn1 : ¬ (H₁.toSimpleGraph A₁).Reachable (some ⟨v₁, hv₁X⟩) none :=
      hno_none_of_inX hv₁X hall1
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
    have hreach : (H.toSimpleGraph A).Reachable v₁ v₂ :=
      hwalk_H₁_to_H p (fun z hr hz => hnn1 (hz ▸ hr)) ⟨v₁, hv₁X⟩ ⟨v₂, hv₂X⟩ rfl rfl
    rw [← hs1, ← hs2]
    exact SimpleGraph.ConnectedComponent.eq.mpr hreach
  · intro c₁ hc₁
    simp only [nonNoneComps, nonemptyComps, mem_filter, mem_univ, true_and] at hc₁
    rcases hc₁ with ⟨⟨w, hwc₁, hpos⟩, hne_none⟩
    cases hw : w with
    | none => subst hw; exact absurd hwc₁.symm hne_none
    | some a =>
      subst hw
      have hnn : ¬ (H₁.toSimpleGraph A₁).Reachable (some a) none := fun hr =>
        hne_none (hwc₁.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr hr))
      have hall : ∀ v, (H.toSimpleGraph A).Reachable a.val v → v ∈ X := hinX_of_no_none hnn
      let c := (H.toSimpleGraph A).connectedComponentMk a.val
      have hc_mem : c ∈ H.inShoreComps X A := by
        simp only [inShoreComps, nonemptyComps, mem_filter, mem_univ, true_and]
        refine ⟨⟨a.val, rfl, ?_⟩, fun v hv => hall v (SimpleGraph.ConnectedComponent.exact hv.symm)⟩
        rwa [← H.deg_capShore_some X A a]
      refine ⟨c, hc_mem, ?_⟩
      have hspec := c.exists_rep.choose_spec
      set v := c.exists_rep.choose
      have hvX : v ∈ X := (Finset.mem_filter.mp hc_mem).2 v hspec
      have hr_av : (H.toSimpleGraph A).Reachable a.val v :=
        SimpleGraph.ConnectedComponent.exact hspec.symm
      obtain ⟨p⟩ := hr_av
      have hr1 := hwalk_H_to_H₁ p a.property hvX hall
      exact (SimpleGraph.ConnectedComponent.eq.mpr hr1.symm).trans hwc₁

/-- **Pointwise 3-Cut Splicing Component Identity:**
For every `A ∈ H.coset ∅` with `(A ∩ δ(X)).card ∈ {0, 2}`:
- If `(A ∩ δ(X)).card = 0`, then `c_+(H, A) = c_+(H₁, A₁) + c_+(H₂, A₂)`.
- If `(A ∩ δ(X)).card = 2`, then `c_+(H, A) + 1 = c_+(H₁, A₁) + c_+(H₂, A₂)`. -/
lemma cPlus_three_cut_pointwise (H : Multigraph V E) (X : Finset V) {A : Finset E}
    (hA : A ∈ H.coset ∅) (hle : (A ∩ H.edgesCut X).card ≤ 3) :
    let Xc := Finset.univ \ X
    let H₁ := H.capShore X
    let H₂ := H.capShore Xc
    H.cPlus A + (if (A ∩ H.edgesCut X).card = 2 then 1 else 0) =
      H₁.cPlus (H.projShore X A) + H₂.cPlus (H.projShore Xc A) := by
  intro Xc H₁ H₂
  have hev := H.even_card_inter_edgesCut X hA
  have hcases : (A ∩ H.edgesCut X).card = 0 ∨ (A ∩ H.edgesCut X).card = 2 := by
    rcases hev with ⟨k, hk⟩; omega
  have hdisj_in : Disjoint (H.inShoreComps X A) (H.inShoreComps Xc A) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨v, rfl⟩ := c.exists_rep
    have hv1 : v ∈ X := (Finset.mem_filter.mp hc1).2 v rfl
    have hv2 : v ∈ Xc := (Finset.mem_filter.mp hc2).2 v rfl
    simp [Xc, hv1] at hv2
  have hbij1 := H.card_inShoreComps_eq_card_nonNoneComps X A
  have hbij2 := H.card_inShoreComps_eq_card_nonNoneComps Xc A
  rcases hcases with h0 | h2
  · -- Case 0: `A ∩ δ(X) = ∅`
    simp only [h0, OfNat.zero_ne_ofNat, ↓reduceIte, add_zero]
    have hcut_disj : Disjoint A (H.edgesCut X) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have hpart : H.nonemptyComps A = H.inShoreComps X A ∪ H.inShoreComps Xc A := by
      ext c
      simp only [inShoreComps, mem_union, mem_filter]
      constructor
      · intro hc
        obtain ⟨v, rfl⟩ := c.exists_rep
        by_cases hvX : v ∈ X
        · left
          refine ⟨hc, fun w hw => ?_⟩
          exact (H.reachable_iff_of_no_cut (K := X) (A := A) (F := A ∩ H.edgesIn X) rfl hcut_disj).1
            v hvX w (SimpleGraph.ConnectedComponent.exact hw.symm)
        · right
          have hvXc : v ∈ Xc := by simp [Xc, hvX]
          have hcut_disj' : Disjoint A (H.edgesCut Xc) := by rwa [H.edgesCut_compl X]
          refine ⟨hc, fun w hw => ?_⟩
          exact (H.reachable_iff_of_no_cut (K := Xc) (A := A) (F := A ∩ H.edgesIn Xc) rfl hcut_disj').1
            v hvXc w (SimpleGraph.ConnectedComponent.exact hw.symm)
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    have hnone1 : (H₁.toSimpleGraph (H.projShore X A)).connectedComponentMk none ∉
        H₁.nonemptyComps (H.projShore X A) := by
      simp only [nonemptyComps, mem_filter, mem_univ, true_and, not_exists, not_and]
      intro w hw hpos
      have hdeg0 : H₁.deg (H.projShore X A) none = 0 := by
        rw [H.deg_capShore_none X A, h0]
      have hweq := H₁.eq_of_reachable_of_deg_zero hdeg0 (SimpleGraph.ConnectedComponent.exact hw.symm)
      subst hweq; omega
    have hnone2 : (H₂.toSimpleGraph (H.projShore Xc A)).connectedComponentMk none ∉
        H₂.nonemptyComps (H.projShore Xc A) := by
      simp only [nonemptyComps, mem_filter, mem_univ, true_and, not_exists, not_and]
      intro w hw hpos
      have hdeg0 : H₂.deg (H.projShore Xc A) none = 0 := by
        rw [H.deg_capShore_none Xc A, H.edgesCut_compl X, h0]
      have hweq := H₂.eq_of_reachable_of_deg_zero hdeg0 (SimpleGraph.ConnectedComponent.exact hw.symm)
      subst hweq; omega
    have hnn1 : H.nonNoneComps X A = H₁.nonemptyComps (H.projShore X A) := by
      ext c; simp only [nonNoneComps, mem_filter]
      exact ⟨fun h => h.1, fun hc => ⟨hc, fun heq => hnone1 (heq ▸ hc)⟩⟩
    have hnn2 : H.nonNoneComps Xc A = H₂.nonemptyComps (H.projShore Xc A) := by
      ext c; simp only [nonNoneComps, mem_filter]
      exact ⟨fun h => h.1, fun hc => ⟨hc, fun heq => hnone2 (heq ▸ hc)⟩⟩
    rw [H.cPlus_eq_card_nonemptyComps, H₁.cPlus_eq_card_nonemptyComps,
        H₂.cPlus_eq_card_nonemptyComps, hpart, Finset.card_union_of_disjoint hdisj_in,
        hbij1, hbij2, hnn1, hnn2]
  · -- Case 2: `(A ∩ δ(X)).card = 2`
    simp only [h2, ↓reduceIte]
    obtain ⟨e₁, e₂, he12, hcut_eq⟩ := Finset.card_eq_two.mp h2
    have he1_mem : e₁ ∈ A ∩ H.edgesCut X := by rw [hcut_eq]; simp
    have he2_mem : e₂ ∈ A ∩ H.edgesCut X := by rw [hcut_eq]; simp
    have he1A : e₁ ∈ A := (Finset.mem_inter.mp he1_mem).1
    have he1C : e₁ ∈ H.edgesCut X := (Finset.mem_inter.mp he1_mem).2
    have he2A : e₂ ∈ A := (Finset.mem_inter.mp he2_mem).1
    have he2C : e₂ ∈ H.edgesCut X := (Finset.mem_inter.mp he2_mem).2
    -- Pick the `X`-endpoints `x₁, x₂` of `e₁, e₂`
    let x₁ : V := if H.u e₁ ∈ X then H.u e₁ else H.v e₁
    let x₂ : V := if H.u e₂ ∈ X then H.u e₂ else H.v e₂
    have hx₁X : x₁ ∈ X := by
      simp only [edgesCut, mem_filter, mem_univ, true_and] at he1C
      dsimp only [x₁]; split_ifs with h <;> tauto
    have hx₂X : x₂ ∈ X := by
      simp only [edgesCut, mem_filter, mem_univ, true_and] at he2C
      dsimp only [x₂]; split_ifs with h <;> tauto
    -- Prove `x₁` and `x₂` are reachable in `(V, A ∩ H.edgesIn X)` via parity handshaking!
    have hreach_x12 : (H.toSimpleGraph (A ∩ H.edgesIn X)).Reachable x₁ x₂ := by
      by_cases hxeq : x₁ = x₂
      · rw [hxeq]
      · -- `H.boundary (A ∩ H.edgesIn X) = {x₁, x₂}`
        have hbd_in : H.boundary (A ∩ H.edgesIn X) = {x₁, x₂} := by
          have hA_split : A = symmDiff (A ∩ H.edgesIn X) (symmDiff {e₁, e₂} (A ∩ H.edgesOut X)) := by
            have h12 : Disjoint (A ∩ H.edgesIn X) {e₁, e₂} := by
              rw [← hcut_eq]; exact (H.disjoint_edgesIn_edgesCut X).mono Finset.inter_subset_right Finset.inter_subset_right
            have h13 : Disjoint (A ∩ H.edgesIn X) (A ∩ H.edgesOut X) :=
              (H.disjoint_edgesIn_edgesOut X).mono Finset.inter_subset_right Finset.inter_subset_right
            have h23 : Disjoint {e₁, e₂} (A ∩ H.edgesOut X) := by
              rw [← hcut_eq]; exact (H.disjoint_edgesOut_edgesCut X).symm.mono Finset.inter_subset_right Finset.inter_subset_right
            rw [← union_eq_symmDiff_of_disjoint h23,
                ← union_eq_symmDiff_of_disjoint (Finset.disjoint_union_right.mpr ⟨h12, h13⟩)]
            ext e
            simp only [mem_union, mem_inter]
            constructor
            · intro heA
              rcases H.edges_partition X e with hin | hcut | hout
              · exact Or.inl ⟨heA, hin⟩
              · right; left; rw [← hcut_eq]; exact Finset.mem_inter.mpr ⟨heA, hcut⟩
              · exact Or.inr (Or.inr ⟨heA, hout⟩)
            · rintro (⟨heA, _⟩ | he | ⟨heA, _⟩)
              · exact heA
              · rw [← hcut_eq] at he; exact (Finset.mem_inter.mp he).1
              · exact heA
          have hbdA : H.boundary A = ∅ := (Finset.mem_filter.mp hA).2
          have hbd_eq := congrArg H.boundary hA_split
          rw [hbdA, H.boundary_symmDiff, H.boundary_symmDiff] at hbd_eq
          have hbd_in_sub : H.boundary (A ∩ H.edgesIn X) ⊆ X :=
            H.boundary_subset_of_subset_edgesIn Finset.inter_subset_right
          have hbd_out_disj : Disjoint (H.boundary (A ∩ H.edgesOut X)) X :=
            H.boundary_disjoint_of_subset_edgesOut Finset.inter_subset_right
          have hbd_pair : H.boundary {e₁, e₂} = symmDiff {H.u e₁, H.v e₁} {H.u e₂, H.v e₂} := by
            have : ({e₁, e₂} : Finset E) = symmDiff {e₁} {e₂} := by
              ext e
              by_cases h1 : e = e₁ <;> by_cases h2 : e = e₂
              · exact absurd (h1.symm.trans h2) he12
              · simp [mem_symmDiff, h1, he12]
              · simp [mem_symmDiff, h2, he12.symm]
              · simp [mem_symmDiff, h1, h2]
            rw [this, H.boundary_symmDiff, H.boundary_singleton, H.boundary_singleton]
          have h1X : ∀ v ∈ X, v ∈ ({H.u e₁, H.v e₁} : Finset V) ↔ v = x₁ := by
            intro v hv
            simp only [edgesCut, mem_filter, mem_univ, true_and] at he1C
            dsimp only [x₁]; split_ifs with hu
            · rcases he1C with ⟨_, hv1⟩ | ⟨hnu, _⟩
              · simp only [mem_insert, mem_singleton]; constructor
                · rintro (rfl | rfl); rfl; exact absurd hv hv1
                · rintro rfl; exact Or.inl rfl
              · exact absurd hu hnu
            · rcases he1C with ⟨hu1, _⟩ | ⟨_, hv1⟩
              · exact absurd hu1 hu
              · simp only [mem_insert, mem_singleton]; constructor
                · rintro (rfl | rfl); exact absurd hv hu; rfl
                · rintro rfl; exact Or.inr rfl
          have h2X : ∀ v ∈ X, v ∈ ({H.u e₂, H.v e₂} : Finset V) ↔ v = x₂ := by
            intro v hv
            simp only [edgesCut, mem_filter, mem_univ, true_and] at he2C
            dsimp only [x₂]; split_ifs with hu
            · rcases he2C with ⟨_, hv2⟩ | ⟨hnu, _⟩
              · simp only [mem_insert, mem_singleton]; constructor
                · rintro (rfl | rfl); rfl; exact absurd hv hv2
                · rintro rfl; exact Or.inl rfl
              · exact absurd hu hnu
            · rcases he2C with ⟨hu2, _⟩ | ⟨_, hv2⟩
              · exact absurd hu2 hu
              · simp only [mem_insert, mem_singleton]; constructor
                · rintro (rfl | rfl); exact absurd hv hu; rfl
                · rintro rfl; exact Or.inr rfl
          ext v
          by_cases hvX : v ∈ X
          · have hnot_out : v ∉ H.boundary (A ∩ H.edgesOut X) :=
              Finset.disjoint_right.mp hbd_out_disj hvX
            have h0v : v ∉ symmDiff (H.boundary (A ∩ H.edgesIn X))
                (symmDiff (H.boundary {e₁, e₂}) (H.boundary (A ∩ H.edgesOut X))) := by
              rw [← hbd_eq]; exact Finset.notMem_empty v
            rw [hbd_pair] at h0v
            simp only [mem_symmDiff, hnot_out, not_false_eq_true, and_true, false_and, or_false,
              h1X v hvX, h2X v hvX, mem_insert, mem_singleton] at h0v ⊢
            by_cases h1 : v = x₁ <;> by_cases h2 : v = x₂
            · exact absurd (h1.symm.trans h2) hxeq
            · tauto
            · tauto
            · tauto
          · have h1 : v ∉ H.boundary (A ∩ H.edgesIn X) := fun h => hvX (hbd_in_sub h)
            have h2 : v ∉ ({x₁, x₂} : Finset V) := by
              simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> exact hvX ‹_›
            simp [h1, h2]
        -- Now apply `NT_eq_one_of_card_two` to `A ∩ H.edgesIn X`!
        have hNT := H.NT_eq_one_of_card_two (T := {x₁, x₂}) (Finset.card_pair hxeq)
          (A := A ∩ H.edgesIn X) (by simp [coset, hbd_in])
        unfold NT at hNT
        have himg : ({x₁, x₂} : Finset V).image (H.toSimpleGraph (A ∩ H.edgesIn X)).connectedComponentMk =
            {(H.toSimpleGraph (A ∩ H.edgesIn X)).connectedComponentMk x₁,
             (H.toSimpleGraph (A ∩ H.edgesIn X)).connectedComponentMk x₂} := by
          simp
        rw [himg] at hNT
        by_contra hnr
        have hne_mk : (H.toSimpleGraph (A ∩ H.edgesIn X)).connectedComponentMk x₁ ≠
            (H.toSimpleGraph (A ∩ H.edgesIn X)).connectedComponentMk x₂ :=
          fun h => hnr (SimpleGraph.ConnectedComponent.exact h)
        rw [Finset.card_pair hne_mk] at hNT
        omega
    -- All endpoints of `e₁` and `e₂` lie in the SAME component `cStar` of `(V, A)`!
    let cStar := (H.toSimpleGraph A).connectedComponentMk x₁
    have hreach_x12_A : (H.toSimpleGraph A).Reachable x₁ x₂ := by
      obtain ⟨w⟩ := hreach_x12
      have hle : H.toSimpleGraph (A ∩ H.edgesIn X) ≤ H.toSimpleGraph A :=
        fun a b ⟨e, he, huv⟩ => ⟨e, (Finset.mem_inter.mp he).1, huv⟩
      exact ⟨w.mapLe hle⟩
    have hcStar_u1 : (H.toSimpleGraph A).connectedComponentMk (H.u e₁) = cStar := by
      have hadj : (H.toSimpleGraph A).Adj (H.u e₁) (H.v e₁) := ⟨e₁, he1A, Or.inl ⟨rfl, rfl⟩⟩
      dsimp only [cStar, x₁]; split_ifs
      · rfl
      · exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    have hcStar_v1 : (H.toSimpleGraph A).connectedComponentMk (H.v e₁) = cStar := by
      have hadj : (H.toSimpleGraph A).Adj (H.u e₁) (H.v e₁) := ⟨e₁, he1A, Or.inl ⟨rfl, rfl⟩⟩
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hcStar_u1
    have hcStar_u2 : (H.toSimpleGraph A).connectedComponentMk (H.u e₂) = cStar := by
      have hadj : (H.toSimpleGraph A).Adj (H.u e₂) (H.v e₂) := ⟨e₂, he2A, Or.inl ⟨rfl, rfl⟩⟩
      have hx2c : (H.toSimpleGraph A).connectedComponentMk x₂ = cStar :=
        SimpleGraph.ConnectedComponent.eq.mpr hreach_x12_A.symm
      rw [← hx2c]; dsimp only [x₂]; split_ifs
      · rfl
      · exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    have hcStar_v2 : (H.toSimpleGraph A).connectedComponentMk (H.v e₂) = cStar := by
      have hadj : (H.toSimpleGraph A).Adj (H.u e₂) (H.v e₂) := ⟨e₂, he2A, Or.inl ⟨rfl, rfl⟩⟩
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hcStar_u2
    have hcStar_mem : cStar ∈ H.nonemptyComps A := by
      simp only [nonemptyComps, mem_filter, mem_univ, true_and]
      exact ⟨H.u e₁, hcStar_u1, H.deg_pos_of_mem_edge_left he1A⟩
    have hcStar_not_X : cStar ∉ H.inShoreComps X A := by
      intro h
      have hall := (Finset.mem_filter.mp h).2
      simp only [edgesCut, mem_filter, mem_univ, true_and] at he1C
      rcases he1C with ⟨_, hnv⟩ | ⟨hnu, _⟩
      · exact hnv (hall (H.v e₁) hcStar_v1)
      · exact hnu (hall (H.u e₁) hcStar_u1)
    have hcStar_not_Xc : cStar ∉ H.inShoreComps Xc A := by
      intro h
      have hall := (Finset.mem_filter.mp h).2
      have h1 : x₁ ∈ Xc := hall x₁ rfl
      simp [Xc, hx₁X] at h1
    -- Every other nonempty component lies strictly in `X` or strictly in `Xc`!
    have hpart : H.nonemptyComps A = insert cStar (H.inShoreComps X A ∪ H.inShoreComps Xc A) := by
      ext c
      simp only [mem_insert, mem_union]
      constructor
      · intro hc
        by_cases hcs : c = cStar
        · exact Or.inl hcs
        · right
          -- Any walk in `A` from a vertex of `c` cannot use `e₁` or `e₂` (else `c = cStar`)!
          have hno_cross : ∀ {a b : V}, (H.toSimpleGraph A).connectedComponentMk a = c →
              (H.toSimpleGraph A).Adj a b → (a ∈ X ↔ b ∈ X) := by
            intro a b hac ⟨e, heA, huv⟩
            by_cases heC : e ∈ H.edgesCut X
            · exfalso
              have he12' : e = e₁ ∨ e = e₂ := by
                have : e ∈ ({e₁, e₂} : Finset E) := hcut_eq ▸ Finset.mem_inter.mpr ⟨heA, heC⟩
                simpa using this
              apply hcs
              rw [← hac]
              rcases he12' with rfl | rfl
              · rcases huv with ⟨rfl, _⟩ | ⟨_, rfl⟩
                · exact hcStar_u1
                · exact hcStar_v1
              · rcases huv with ⟨rfl, _⟩ | ⟨_, rfl⟩
                · exact hcStar_u2
                · exact hcStar_v2
            · simp only [edgesCut, mem_filter, mem_univ, true_and, not_or, not_and, not_not] at heC
              rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
          have hsame_side : ∀ {a b : V}, (H.toSimpleGraph A).connectedComponentMk a = c →
              (H.toSimpleGraph A).Reachable a b → (a ∈ X ↔ b ∈ X) := by
            intro a b hac ⟨p⟩
            induction p with
            | nil => rfl
            | @cons u w z hadj q ih =>
              have h1 := hno_cross hac hadj
              have hwc : (H.toSimpleGraph A).connectedComponentMk w = c :=
                (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hac
              exact h1.trans (ih hwc)
          obtain ⟨v, rfl⟩ := c.exists_rep
          by_cases hvX : v ∈ X
          · left
            refine Finset.mem_filter.mpr ⟨hc, fun w hw => ?_⟩
            exact (hsame_side rfl (SimpleGraph.ConnectedComponent.exact hw.symm)).mp hvX
          · right
            refine Finset.mem_filter.mpr ⟨hc, fun w hw => ?_⟩
            simp only [Xc, mem_sdiff, mem_univ, true_and]
            intro hwX
            exact hvX ((hsame_side rfl (SimpleGraph.ConnectedComponent.exact hw.symm)).mpr hwX)
      · rintro (rfl | hc | hc)
        · exact hcStar_mem
        · exact (Finset.mem_filter.mp hc).1
        · exact (Finset.mem_filter.mp hc).1
    -- In `H₁` and `H₂`, `none` has degree 2 > 0, so `mk none` belongs to `nonemptyComps`!
    have hnone1_mem : (H₁.toSimpleGraph (H.projShore X A)).connectedComponentMk none ∈
        H₁.nonemptyComps (H.projShore X A) := by
      simp only [nonemptyComps, mem_filter, mem_univ, true_and]
      refine ⟨none, rfl, ?_⟩
      rw [H.deg_capShore_none X A, h2]; omega
    have hnone2_mem : (H₂.toSimpleGraph (H.projShore Xc A)).connectedComponentMk none ∈
        H₂.nonemptyComps (H.projShore Xc A) := by
      simp only [nonemptyComps, mem_filter, mem_univ, true_and]
      refine ⟨none, rfl, ?_⟩
      rw [H.deg_capShore_none Xc A, H.edgesCut_compl X, h2]; omega
    have hnn1 : (H.nonNoneComps X A).card + 1 = H₁.cPlus (H.projShore X A) := by
      rw [H₁.cPlus_eq_card_nonemptyComps]
      have heq : H.nonNoneComps X A =
          (H₁.nonemptyComps (H.projShore X A)).erase
            ((H₁.toSimpleGraph (H.projShore X A)).connectedComponentMk none) := by
        ext c; simp only [nonNoneComps, mem_filter, mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem hnone1_mem]
      have hpos1 : 0 < (H₁.nonemptyComps (H.projShore X A)).card := Finset.card_pos.mpr ⟨_, hnone1_mem⟩
      omega
    have hnn2 : (H.nonNoneComps Xc A).card + 1 = H₂.cPlus (H.projShore Xc A) := by
      rw [H₂.cPlus_eq_card_nonemptyComps]
      have heq : H.nonNoneComps Xc A =
          (H₂.nonemptyComps (H.projShore Xc A)).erase
            ((H₂.toSimpleGraph (H.projShore Xc A)).connectedComponentMk none) := by
        ext c; simp only [nonNoneComps, mem_filter, mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem hnone2_mem]
      have hpos2 : 0 < (H₂.nonemptyComps (H.projShore Xc A)).card := Finset.card_pos.mpr ⟨_, hnone2_mem⟩
      omega
    rw [H.cPlus_eq_card_nonemptyComps, hpart,
        Finset.card_insert_of_notMem (by simp [hcStar_not_X, hcStar_not_Xc]),
        Finset.card_union_of_disjoint hdisj_in, hbij1, hbij2]
    omega

/-- Helper: given connected shore `X`, for every even subset `S ⊆ H.edgesCut X`,
the number of completions `F ⊆ H.edgesIn X` with `∂F = ∂S ∩ X` equals `|cosetIn (edgesIn X) ∅|`. -/
private lemma card_shore_completions (H : Multigraph V E) (X : Finset V)
    (hXconn : ∀ a ∈ X, ∀ b ∈ X, (H.toSimpleGraph (H.edgesIn X)).Reachable a b)
    {S : Finset E} (hSsub : S ⊆ H.edgesCut X) (hSev : Even S.card) :
    (H.cosetIn (H.edgesIn X) (H.boundary S ∩ X)).card = (H.cosetIn (H.edgesIn X) ∅).card := by
  have hT_ev : Even (H.boundary S ∩ X).card := by
    rw [← Nat.not_odd_iff_even, H.odd_boundary_inter_iff_odd_cut X S]
    have hinter : S ∩ H.edgesCut X = S := Finset.inter_eq_left.mpr hSsub
    rw [hinter]
    exact Nat.not_odd_iff_even.mpr hSev
  have hne : (H.cosetIn (H.edgesIn X) (H.boundary S ∩ X)).Nonempty := by
    rw [H.exists_mem_cosetIn_iff]
    intro c
    obtain ⟨w, rfl⟩ := c.exists_rep
    by_cases hwX : w ∈ X
    · have hfilt : (H.boundary S ∩ X).filter
          (fun v => (H.toSimpleGraph (H.edgesIn X)).connectedComponentMk v =
            (H.toSimpleGraph (H.edgesIn X)).connectedComponentMk w) = H.boundary S ∩ X := by
        ext v
        simp only [mem_filter, and_iff_left_iff_imp]
        intro hv
        exact SimpleGraph.ConnectedComponent.eq.mpr (hXconn v (Finset.mem_inter.mp hv).2 w hwX)
      change Even ((H.boundary S ∩ X).filter
          (fun v => (H.toSimpleGraph (H.edgesIn X)).connectedComponentMk v =
            (H.toSimpleGraph (H.edgesIn X)).connectedComponentMk w)).card
      rw [hfilt]; exact hT_ev
    · have hfilt : (H.boundary S ∩ X).filter
          (fun v => (H.toSimpleGraph (H.edgesIn X)).connectedComponentMk v =
            (H.toSimpleGraph (H.edgesIn X)).connectedComponentMk w) = ∅ := by
        ext v
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hv hmk
        have hr := SimpleGraph.ConnectedComponent.exact hmk
        have hdeg0 : H.deg (H.edgesIn X) w = 0 := by
          unfold deg
          have hem : (H.edgesIn X).filter (fun e => H.u e = w ∨ H.v e = w) = ∅ := by
            ext e; simp only [edgesIn, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
            rintro ⟨hu, hv'⟩ (rfl | rfl) <;> exact hwX ‹_›
          rw [hem, card_empty]
        have hvw := H.eq_of_reachable_of_deg_zero hdeg0 hr.symm
        exact hwX (hvw ▸ (Finset.mem_inter.mp hv).2)
      change Even ((H.boundary S ∩ X).filter
          (fun v => (H.toSimpleGraph (H.edgesIn X)).connectedComponentMk v =
            (H.toSimpleGraph (H.edgesIn X)).connectedComponentMk w)).card
      rw [hfilt, card_empty]; exact ⟨0, rfl⟩
  obtain ⟨F₀, hF₀⟩ := hne
  exact H.cosetIn_card_eq_of_mem hF₀

/-- Helper: every `A₁ ∈ (H.capShore X).coset ∅` has exact fibre size `|(H.cosetIn (H.edgesOut X) ∅)|`
under `H.projShore X`. -/
private lemma card_projShore_fiber (H : Multigraph V E) (X : Finset V)
    (hXcconn : ∀ a ∈ Finset.univ \ X, ∀ b ∈ Finset.univ \ X,
      (H.toSimpleGraph (H.edgesOut X)).Reachable a b)
    {A₁ : Finset {e : E // e ∈ H.edgesIn X ∪ H.edgesCut X}}
    (hA₁ : A₁ ∈ (H.capShore X).coset ∅) :
    ((H.coset ∅).filter fun A => H.projShore X A = A₁).card =
      (H.cosetIn (H.edgesOut X) ∅).card := by
  let Xc := Finset.univ \ X
  let A₁_val : Finset E := A₁.map ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset E := A₁_val ∩ H.edgesCut X
  have hA₁_sub : A₁_val ⊆ H.edgesIn X ∪ H.edgesCut X := by
    intro e he
    simp only [A₁_val, mem_map, Function.Embedding.coeFn_mk] at he
    obtain ⟨e', _, rfl⟩ := he; exact e'.property
  have hdisj_A₁_out : Disjoint A₁_val (H.edgesOut X) :=
    (Finset.disjoint_union_left.mpr
      ⟨H.disjoint_edgesIn_edgesOut X, (H.disjoint_edgesOut_edgesCut X).symm⟩).mono_left hA₁_sub
  -- Parity of `S` and `∂A₁_val`
  have hSev : Even S.card := by
    have hnone := (H.capShore X).even_deg_of_mem_coset_empty hA₁ none
    have hproj : H.projShore X A₁_val = A₁ := by
      ext e; simp [projShore, A₁_val]
    have hdeg := H.deg_capShore_none X A₁_val
    rw [hproj] at hdeg
    rwa [← hdeg]
  have hbd_A₁_sub_Xc : H.boundary A₁_val = H.boundary S ∩ Xc := by
    have hA₁_part : A₁_val = symmDiff (A₁_val ∩ H.edgesIn X) S := by
      have hd : Disjoint (A₁_val ∩ H.edgesIn X) S :=
        (H.disjoint_edgesIn_edgesCut X).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← union_eq_symmDiff_of_disjoint hd]
      ext e; simp only [S, mem_union, mem_inter]
      constructor
      · intro he
        rcases Finset.mem_union.mp (hA₁_sub he) with hin | hcut
        · exact Or.inl ⟨he, hin⟩
        · exact Or.inr ⟨he, hcut⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    ext v
    by_cases hvX : v ∈ X
    · have hv_notXc : v ∉ Xc := by simp [Xc, hvX]
      simp only [mem_inter, hv_notXc, and_false, iff_false]
      rw [H.mem_boundary, Nat.not_odd_iff_even]
      have hproj : H.projShore X A₁_val = A₁ := by ext e; simp [projShore, A₁_val]
      have hdeg := H.deg_capShore_some X A₁_val ⟨v, hvX⟩
      rw [hproj] at hdeg
      rw [← hdeg]
      exact (H.capShore X).even_deg_of_mem_coset_empty hA₁ (some ⟨v, hvX⟩)
    · have hvXc : v ∈ Xc := by simp [Xc, hvX]
      simp only [mem_inter, hvXc, and_true]
      rw [hA₁_part, H.boundary_symmDiff, mem_symmDiff]
      have hnot_in : v ∉ H.boundary (A₁_val ∩ H.edgesIn X) :=
        fun h => hvX (H.boundary_subset_of_subset_edgesIn Finset.inter_subset_right h)
      simp [hnot_in]
  have hcomp_card : (H.cosetIn (H.edgesOut X) (H.boundary A₁_val)).card =
      (H.cosetIn (H.edgesOut X) ∅).card := by
    rw [hbd_A₁_sub_Xc, ← H.edgesIn_compl X]
    exact H.card_shore_completions Xc (by rw [H.edgesIn_compl X]; exact hXcconn)
      (by rw [H.edgesCut_compl X]; exact Finset.inter_subset_right) hSev
  rw [← hcomp_card]
  apply Finset.card_bij (fun A _ => A ∩ H.edgesOut X)
  · intro A hA
    simp only [coset, mem_filter, mem_univ, true_and] at hA
    rcases hA with ⟨hAbd, hproj⟩
    simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
    refine ⟨?_, Finset.inter_subset_right⟩
    have hAsplit : A = symmDiff A₁_val (A ∩ H.edgesOut X) := by
      have hd : Disjoint A₁_val (A ∩ H.edgesOut X) := hdisj_A₁_out.mono_right Finset.inter_subset_right
      rw [← union_eq_symmDiff_of_disjoint hd]
      ext e
      simp only [mem_union, mem_inter]
      constructor
      · intro heA
        rcases H.edges_partition X e with hin | hcut | hout
        · left
          have hm : e ∈ H.edgesIn X ∪ H.edgesCut X := Finset.mem_union_left _ hin
          have h1 : ⟨e, hm⟩ ∈ A₁ := by rw [← hproj]; simp [projShore, heA]
          exact Finset.mem_map.mpr ⟨⟨e, hm⟩, h1, rfl⟩
        · left
          have hm : e ∈ H.edgesIn X ∪ H.edgesCut X := Finset.mem_union_right _ hcut
          have h1 : ⟨e, hm⟩ ∈ A₁ := by rw [← hproj]; simp [projShore, heA]
          exact Finset.mem_map.mpr ⟨⟨e, hm⟩, h1, rfl⟩
        · right; exact ⟨heA, hout⟩
      · rintro (he1 | ⟨heA, _⟩)
        · simp only [A₁_val, mem_map, Function.Embedding.coeFn_mk] at he1
          obtain ⟨e', he', rfl⟩ := he1
          rw [← hproj] at he'; exact (Finset.mem_filter.mp he').2
        · exact heA
    have := congrArg H.boundary hAsplit
    rw [hAbd, H.boundary_symmDiff] at this
    have := congrArg (symmDiff (H.boundary A₁_val)) this
    simpa [symmDiff_symmDiff_cancel_left, ← Finset.bot_eq_empty, symmDiff_bot] using this.symm
  · intro A hA B hB heq
    simp only [mem_filter] at hA hB
    ext e
    rcases H.edges_partition X e with hin | hcut | hout
    · have hm : e ∈ H.edgesIn X ∪ H.edgesCut X := Finset.mem_union_left _ hin
      have h1 : e ∈ A ↔ ⟨e, hm⟩ ∈ H.projShore X A := by simp [projShore]
      have h2 : e ∈ B ↔ ⟨e, hm⟩ ∈ H.projShore X B := by simp [projShore]
      rw [h1, h2, hA.2, hB.2]
    · have hm : e ∈ H.edgesIn X ∪ H.edgesCut X := Finset.mem_union_right _ hcut
      have h1 : e ∈ A ↔ ⟨e, hm⟩ ∈ H.projShore X A := by simp [projShore]
      have h2 : e ∈ B ↔ ⟨e, hm⟩ ∈ H.projShore X B := by simp [projShore]
      rw [h1, h2, hA.2, hB.2]
    · have h1 : e ∈ A ↔ e ∈ A ∩ H.edgesOut X := by simp [hout]
      have h2 : e ∈ B ↔ e ∈ B ∩ H.edgesOut X := by simp [hout]
      rw [h1, h2, heq]
  · intro F₂ hF₂
    simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hF₂
    have hd : Disjoint A₁_val F₂ := hdisj_A₁_out.mono_right hF₂.2
    refine ⟨A₁_val ∪ F₂, ?_, ?_⟩
    · simp only [coset, mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [union_eq_symmDiff_of_disjoint hd, H.boundary_symmDiff, hF₂.1, symmDiff_self]; rfl
      · ext e
        simp only [projShore, mem_filter, mem_univ, true_and, mem_union]
        constructor
        · rintro (h1 | h2)
          · simp only [A₁_val, mem_map, Function.Embedding.coeFn_mk] at h1
            obtain ⟨e', he', heq⟩ := h1
            exact (Subtype.ext heq) ▸ he'
          · exfalso
            have hnot : e.val ∉ H.edgesOut X := by
              rcases Finset.mem_union.mp e.property with hin | hcut
              · exact Finset.disjoint_left.mp (H.disjoint_edgesIn_edgesOut X) hin
              · exact Finset.disjoint_right.mp (H.disjoint_edgesOut_edgesCut X) hcut
            exact hnot (hF₂.2 h2)
        · intro he; left; exact Finset.mem_map.mpr ⟨e, he, rfl⟩
    · ext e; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h2, hout⟩
        · exact absurd hout (Finset.disjoint_left.mp hdisj_A₁_out h1)
        · exact h2
      · intro h2; exact ⟨Or.inr h2, hF₂.2 h2⟩

/-- Helper: for a 3-edge cut with connected shore `X`, `|(H.capShore X).coset ∅| = 4 * |cosetIn (edgesIn X) ∅|`. -/
private lemma card_capShore_coset_empty (H : Multigraph V E) (X : Finset V)
    (hXconn : ∀ a ∈ X, ∀ b ∈ X, (H.toSimpleGraph (H.edgesIn X)).Reachable a b)
    (hcut3 : (H.edgesCut X).card = 3) :
    ((H.capShore X).coset ∅).card = 4 * (H.cosetIn (H.edgesIn X) ∅).card := by
  let evenCut := (H.edgesCut X).powerset.filter fun S => Even S.card
  have hcard_evenCut : evenCut.card = 4 := by
    have h := card_even_subsets (Finset.card_pos.mp (by omega : 0 < (H.edgesCut X).card))
    rw [hcut3] at h; simpa using h
  let liftE : Finset {e : E // e ∈ H.edgesIn X ∪ H.edgesCut X} → Finset E :=
    fun A₁ => A₁.map ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ∀ A₁ ∈ (H.capShore X).coset ∅, liftE A₁ ∩ H.edgesCut X ∈ evenCut := by
    intro A₁ hA₁
    simp only [evenCut, mem_filter, mem_powerset]
    refine ⟨Finset.inter_subset_right, ?_⟩
    have hnone := (H.capShore X).even_deg_of_mem_coset_empty hA₁ none
    have hproj : H.projShore X (liftE A₁) = A₁ := by ext e; simp [projShore, liftE]
    have hdeg := H.deg_capShore_none X (liftE A₁)
    rw [hproj] at hdeg; rwa [← hdeg]
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfib : ∀ S ∈ evenCut,
      (((H.capShore X).coset ∅).filter fun A₁ => liftE A₁ ∩ H.edgesCut X = S).card =
        (H.cosetIn (H.edgesIn X) ∅).card := by
    intro S hS
    simp only [evenCut, mem_filter, mem_powerset] at hS
    rw [← H.card_shore_completions X hXconn hS.1 hS.2]
    apply Finset.card_bij (fun A₁ _ => liftE A₁ ∩ H.edgesIn X)
    · intro A₁ hA₁
      simp only [mem_filter] at hA₁
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
      refine ⟨?_, Finset.inter_subset_right⟩
      have hdisj : Disjoint (liftE A₁ ∩ H.edgesIn X) S :=
        (H.disjoint_edgesIn_edgesCut X).mono Finset.inter_subset_right hS.1
      have hsplit : liftE A₁ = symmDiff (liftE A₁ ∩ H.edgesIn X) S := by
        rw [← union_eq_symmDiff_of_disjoint hdisj]
        ext e; simp only [mem_union, mem_inter]
        constructor
        · intro he
          have he' := he
          simp only [liftE, mem_map, Function.Embedding.coeFn_mk] at he'
          obtain ⟨⟨_, hmem⟩, _, rfl⟩ := he'
          rcases Finset.mem_union.mp hmem with hin | hcut
          · exact Or.inl ⟨he, hin⟩
          · right; rw [← hA₁.2]; exact Finset.mem_inter.mpr ⟨he, hcut⟩
        · rintro (⟨he, _⟩ | heS)
          · exact he
          · rw [← hA₁.2] at heS; exact (Finset.mem_inter.mp heS).1
      ext v
      by_cases hvX : v ∈ X
      · have hproj : H.projShore X (liftE A₁) = A₁ := by ext e; simp [projShore, liftE]
        have hev : Even (H.deg (liftE A₁) v) := by
          rw [← H.deg_capShore_some X (liftE A₁) ⟨v, hvX⟩, hproj]
          exact (H.capShore X).even_deg_of_mem_coset_empty hA₁.1 (some ⟨v, hvX⟩)
        have hnotbd : v ∉ H.boundary (liftE A₁) := by
          rw [H.mem_boundary]; exact Nat.not_odd_iff_even.mpr hev
        rw [hsplit, H.boundary_symmDiff, mem_symmDiff] at hnotbd
        simp only [mem_inter, hvX, and_true]; tauto
      · have h1 : v ∉ H.boundary (liftE A₁ ∩ H.edgesIn X) :=
          fun h => hvX (H.boundary_subset_of_subset_edgesIn Finset.inter_subset_right h)
        simp [hvX, h1]
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [mem_filter] at hA₁ hA₂
      ext e
      have h1 : e ∈ A₁ ↔ e.val ∈ liftE A₁ := by simp [liftE]
      have h2 : e ∈ A₂ ↔ e.val ∈ liftE A₂ := by simp [liftE]
      rw [h1, h2]
      rcases Finset.mem_union.mp e.property with hin | hcut
      · have a1 : e.val ∈ liftE A₁ ↔ e.val ∈ liftE A₁ ∩ H.edgesIn X := by simp [hin]
        have a2 : e.val ∈ liftE A₂ ↔ e.val ∈ liftE A₂ ∩ H.edgesIn X := by simp [hin]
        rw [a1, a2, heq]
      · have a1 : e.val ∈ liftE A₁ ↔ e.val ∈ liftE A₁ ∩ H.edgesCut X := by simp [hcut]
        have a2 : e.val ∈ liftE A₂ ↔ e.val ∈ liftE A₂ ∩ H.edgesCut X := by simp [hcut]
        rw [a1, a2, hA₁.2, hA₂.2]
    · intro F hF
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hF
      have hdisj : Disjoint F S := (H.disjoint_edgesIn_edgesCut X).mono hF.2 hS.1
      let A₁ := H.projShore X (F ∪ S)
      have hlift : liftE A₁ = F ∪ S := by
        ext e; simp only [liftE, A₁, projShore, mem_map, mem_filter, mem_univ, true_and,
          Function.Embedding.coeFn_mk, mem_union]
        constructor
        · rintro ⟨_, h, rfl⟩; exact h
        · rintro (h | h)
          · exact ⟨⟨e, Finset.mem_union_left _ (hF.2 h)⟩, Or.inl h, rfl⟩
          · exact ⟨⟨e, Finset.mem_union_right _ (hS.1 h)⟩, Or.inr h, rfl⟩
      refine ⟨A₁, ?_, ?_⟩
      · simp only [mem_filter]
        refine ⟨?_, ?_⟩
        · simp only [coset, mem_filter, mem_univ, true_and]
          ext w
          rw [(H.capShore X).mem_boundary]
          simp only [notMem_empty, iff_false, Nat.not_odd_iff_even]
          cases w with
          | none =>
            rw [H.deg_capShore_none X (F ∪ S)]
            have hinter : (F ∪ S) ∩ H.edgesCut X = S := by
              ext e; simp only [mem_inter, mem_union]
              constructor
              · rintro ⟨h1 | h2, hC⟩
                · exact absurd hC (Finset.disjoint_left.mp (H.disjoint_edgesIn_edgesCut X) (hF.2 h1))
                · exact h2
              · intro h2; exact ⟨Or.inr h2, hS.1 h2⟩
            rw [hinter]; exact hS.2
          | some v =>
            rw [H.deg_capShore_some X (F ∪ S) v, ← Nat.not_odd_iff_even, ← H.mem_boundary]
            rw [union_eq_symmDiff_of_disjoint hdisj, H.boundary_symmDiff, hF.1, mem_symmDiff]
            simp [v.property]
        · rw [hlift]
          ext e; simp only [mem_inter, mem_union]
          constructor
          · rintro ⟨h1 | h2, hC⟩
            · exact absurd hC (Finset.disjoint_left.mp (H.disjoint_edgesIn_edgesCut X) (hF.2 h1))
            · exact h2
          · intro h2; exact ⟨Or.inr h2, hS.1 h2⟩
      · rw [hlift]
        ext e; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h1 | h2, hin⟩
          · exact h1
          · exact absurd (hS.1 h2) (Finset.disjoint_left.mp (H.disjoint_edgesIn_edgesCut X) hin)
        · intro h1; exact ⟨Or.inl h1, hF.2 h1⟩
  have hsum : ∑ S ∈ evenCut,
        (((H.capShore X).coset ∅).filter fun A₁ => liftE A₁ ∩ H.edgesCut X = S).card =
      ∑ _S ∈ evenCut, (H.cosetIn (H.edgesIn X) ∅).card :=
    Finset.sum_congr rfl hfib
  rw [hsum, Finset.sum_const, smul_eq_mul, hcard_evenCut]

/-- **Exact 3-Cut Splicing Identity for `C0` (Division-Free Integer Form):**
For any finite loopless multigraph `H` and 3-edge cut `δ(X)` whose two shores `X` and `Xᶜ`
are connected, with capped blocks `H₁ = H.capShore X` and `H₂ = H.capShore Xᶜ`:
1. `4 * |J_∅(H)| = |J_∅(H₁)| * |J_∅(H₂)|` and `0 < |J_∅(H₁)|`, `0 < |J_∅(H₂)|`;
2. `4 * ∑ A ∈ J_∅(H), c_+(A) + 3 * |J_∅(H)| = |J_∅(H₂)| * ∑ A₁ ∈ J_∅(H₁), c_+(A₁) + |J_∅(H₁)| * ∑ A₂ ∈ J_∅(H₂), c_+(A₂)`. -/
theorem three_cut_splice_cPlus (H : Multigraph V E) (X : Finset V)
    (hXconn : ∀ a ∈ X, ∀ b ∈ X, (H.toSimpleGraph (H.edgesIn X)).Reachable a b)
    (hXcconn : ∀ a ∈ Finset.univ \ X, ∀ b ∈ Finset.univ \ X,
      (H.toSimpleGraph (H.edgesOut X)).Reachable a b)
    (hcut3 : (H.edgesCut X).card = 3) :
    let Xc := Finset.univ \ X
    let H₁ := H.capShore X
    let H₂ := H.capShore Xc
    0 < (H₁.coset ∅).card ∧
    0 < (H₂.coset ∅).card ∧
    4 * (H.coset ∅).card = (H₁.coset ∅).card * (H₂.coset ∅).card ∧
    4 * (∑ A ∈ H.coset ∅, H.cPlus A) + 3 * (H.coset ∅).card =
      (H₂.coset ∅).card * (∑ A₁ ∈ H₁.coset ∅, H₁.cPlus A₁) +
      (H₁.coset ∅).card * (∑ A₂ ∈ H₂.coset ∅, H₂.cPlus A₂) := by
  intro Xc H₁ H₂
  set N₁ : ℕ := (H.cosetIn (H.edgesIn X) ∅).card
  set N₂ : ℕ := (H.cosetIn (H.edgesOut X) ∅).card
  have hN₁_pos : 0 < N₁ := Finset.card_pos.mpr ⟨∅, by simp [cosetIn, coset, boundary_empty]⟩
  have hN₂_pos : 0 < N₂ := Finset.card_pos.mpr ⟨∅, by simp [cosetIn, coset, boundary_empty]⟩
  have hcard1 : (H₁.coset ∅).card = 4 * N₁ :=
    H.card_capShore_coset_empty X hXconn hcut3
  have hcard2 : (H₂.coset ∅).card = 4 * N₂ := by
    have h := H.card_capShore_coset_empty Xc
      (by rw [H.edgesIn_compl X]; exact hXcconn)
      (by rw [H.edgesCut_compl X]; exact hcut3)
    rw [h, H.edgesIn_compl X]
  -- Sum over `H.coset ∅` by fibres of `projShore X` and `projShore Xc`
  have hsum_proj1 : ∀ f : Finset {e : E // e ∈ H.edgesIn X ∪ H.edgesCut X} → ℕ,
      ∑ A ∈ H.coset ∅, f (H.projShore X A) = N₂ * ∑ A₁ ∈ H₁.coset ∅, f A₁ := by
    intro f
    have hmap : ∀ A ∈ H.coset ∅, H.projShore X A ∈ H₁.coset ∅ :=
      fun A hA => H.projShore_mem_coset_empty X hA
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun A => f (H.projShore X A))]
    have hcongr : ∑ A₁ ∈ H₁.coset ∅,
          ∑ A ∈ (H.coset ∅).filter (fun A => H.projShore X A = A₁), f (H.projShore X A) =
        ∑ A₁ ∈ H₁.coset ∅, N₂ * f A₁ := by
      apply Finset.sum_congr rfl
      intro A₁ hA₁
      have hconst : ∑ A ∈ (H.coset ∅).filter (fun A => H.projShore X A = A₁), f (H.projShore X A) =
          ∑ _A ∈ (H.coset ∅).filter (fun A => H.projShore X A = A₁), f A₁ :=
        Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
      rw [hconst, Finset.sum_const, smul_eq_mul, H.card_projShore_fiber X hXcconn hA₁]
    rw [hcongr, ← Finset.mul_sum]
  have hsum_proj2 : ∀ f : Finset {e : E // e ∈ H.edgesIn Xc ∪ H.edgesCut Xc} → ℕ,
      ∑ A ∈ H.coset ∅, f (H.projShore Xc A) = N₁ * ∑ A₂ ∈ H₂.coset ∅, f A₂ := by
    intro f
    have hmap : ∀ A ∈ H.coset ∅, H.projShore Xc A ∈ H₂.coset ∅ :=
      fun A hA => H.projShore_mem_coset_empty Xc hA
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun A => f (H.projShore Xc A))]
    have hXc_conn : ∀ a ∈ Finset.univ \ Xc, ∀ b ∈ Finset.univ \ Xc,
        (H.toSimpleGraph (H.edgesOut Xc)).Reachable a b := by
      have hcc : Finset.univ \ Xc = X := by ext v; simp [Xc]
      rw [hcc, H.edgesOut_compl X]; exact hXconn
    have hcongr : ∑ A₂ ∈ H₂.coset ∅,
          ∑ A ∈ (H.coset ∅).filter (fun A => H.projShore Xc A = A₂), f (H.projShore Xc A) =
        ∑ A₂ ∈ H₂.coset ∅, N₁ * f A₂ := by
      apply Finset.sum_congr rfl
      intro A₂ hA₂
      have hconst : ∑ A ∈ (H.coset ∅).filter (fun A => H.projShore Xc A = A₂), f (H.projShore Xc A) =
          ∑ _A ∈ (H.coset ∅).filter (fun A => H.projShore Xc A = A₂), f A₂ :=
        Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
      have hfib := H.card_projShore_fiber Xc hXc_conn hA₂
      rw [H.edgesOut_compl X] at hfib
      rw [hconst, Finset.sum_const, smul_eq_mul, hfib]
    rw [hcongr, ← Finset.mul_sum]
  have hcardH : (H.coset ∅).card = 4 * N₁ * N₂ := by
    have h := hsum_proj1 (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard1] at h
    linarith
  -- Count `{A ∈ H.coset ∅ : (A ∩ δ(X)).card = 2}` = `3 * N₁ * N₂`
  -- Equivalently `{A ∈ H.coset ∅ : (A ∩ δ(X)).card = 0}` = `N₁ * N₂`!
  have hcard_zero : ((H.coset ∅).filter fun A => (A ∩ H.edgesCut X).card = 0).card = N₁ * N₂ := by
    have hfilt : (H.coset ∅).filter (fun A => (A ∩ H.edgesCut X).card = 0) =
        ((H.cosetIn (H.edgesIn X) ∅) ×ˢ (H.cosetIn (H.edgesOut X) ∅)).image (fun p => p.1 ∪ p.2) := by
      ext A
      simp only [mem_filter, mem_image, mem_product]
      constructor
      · rintro ⟨hA, h0⟩
        have hdisjC : Disjoint A (H.edgesCut X) :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
        refine ⟨(A ∩ H.edgesIn X, A ∩ H.edgesOut X), ⟨?_, ?_⟩, ?_⟩
        · simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
          refine ⟨?_, Finset.inter_subset_right⟩
          rw [H.boundary_inter_edgesIn_of_no_cut A X hdisjC, (Finset.mem_filter.mp hA).2]; simp
        · simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
          refine ⟨?_, Finset.inter_subset_right⟩
          have hdisjC' : Disjoint A (H.edgesCut Xc) := by rwa [H.edgesCut_compl X]
          rw [← H.edgesIn_compl X, H.boundary_inter_edgesIn_of_no_cut A Xc hdisjC',
              (Finset.mem_filter.mp hA).2]; simp
        · ext e; simp only [mem_union, mem_inter]
          constructor
          · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
          · intro heA
            rcases H.edges_partition X e with hin | hcut | hout
            · exact Or.inl ⟨heA, hin⟩
            · exact absurd hcut (Finset.disjoint_left.mp hdisjC heA)
            · exact Or.inr ⟨heA, hout⟩
      · rintro ⟨⟨F₁, F₂⟩, ⟨hF₁, hF₂⟩, rfl⟩
        simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hF₁ hF₂
        have hdisj12 : Disjoint F₁ F₂ := (H.disjoint_edgesIn_edgesOut X).mono hF₁.2 hF₂.2
        have hdisjC : Disjoint (F₁ ∪ F₂) (H.edgesCut X) :=
          Finset.disjoint_union_left.mpr
            ⟨(H.disjoint_edgesIn_edgesCut X).mono_left hF₁.2,
             (H.disjoint_edgesOut_edgesCut X).mono_left hF₂.2⟩
        refine ⟨?_, Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisjC)⟩
        simp only [coset, mem_filter, mem_univ, true_and]
        rw [union_eq_symmDiff_of_disjoint hdisj12, H.boundary_symmDiff, hF₁.1, hF₂.1]; simp
    rw [hfilt, Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨F₁, F₂⟩ h1 ⟨G₁, G₂⟩ h2 heq
    dsimp only at heq
    simp only [mem_coe, mem_product, cosetIn, mem_filter] at h1 h2
    have hF : F₁ = G₁ := by
      ext e
      have h1' : e ∈ F₁ ↔ e ∈ (F₁ ∪ F₂) ∩ H.edgesIn X := by
        simp only [mem_inter, mem_union]; constructor
        · intro he; exact ⟨Or.inl he, h1.1.2 he⟩
        · rintro ⟨h | h, hin⟩
          · exact h
          · exact absurd hin (Finset.disjoint_right.mp (H.disjoint_edgesIn_edgesOut X) (h1.2.2 h))
      have h2' : e ∈ G₁ ↔ e ∈ (G₁ ∪ G₂) ∩ H.edgesIn X := by
        simp only [mem_inter, mem_union]; constructor
        · intro he; exact ⟨Or.inl he, h2.1.2 he⟩
        · rintro ⟨h | h, hin⟩
          · exact h
          · exact absurd hin (Finset.disjoint_right.mp (H.disjoint_edgesIn_edgesOut X) (h2.2.2 h))
      rw [h1', h2', heq]
    have hG : F₂ = G₂ := by
      ext e
      have h1' : e ∈ F₂ ↔ e ∈ (F₁ ∪ F₂) ∩ H.edgesOut X := by
        simp only [mem_inter, mem_union]; constructor
        · intro he; exact ⟨Or.inr he, h1.2.2 he⟩
        · rintro ⟨h | h, hout⟩
          · exact absurd (h1.1.2 h) (Finset.disjoint_right.mp (H.disjoint_edgesIn_edgesOut X) hout)
          · exact h
      have h2' : e ∈ G₂ ↔ e ∈ (G₁ ∪ G₂) ∩ H.edgesOut X := by
        simp only [mem_inter, mem_union]; constructor
        · intro he; exact ⟨Or.inr he, h2.2.2 he⟩
        · rintro ⟨h | h, hout⟩
          · exact absurd (h2.1.2 h) (Finset.disjoint_right.mp (H.disjoint_edgesIn_edgesOut X) hout)
          · exact h
      rw [h1', h2', heq]
    exact Prod.ext hF hG
  have hcard_two : ((H.coset ∅).filter fun A => (A ∩ H.edgesCut X).card = 2).card = 3 * N₁ * N₂ := by
    have hpart := Finset.card_filter_add_card_filter_not (s := H.coset ∅)
      (p := fun A => (A ∩ H.edgesCut X).card = 0)
    have hnot : (H.coset ∅).filter (fun A => ¬ (A ∩ H.edgesCut X).card = 0) =
        (H.coset ∅).filter (fun A => (A ∩ H.edgesCut X).card = 2) := by
      ext A
      simp only [mem_filter]
      refine and_congr_right fun hA => ?_
      have hev := H.even_card_inter_edgesCut X hA
      have hle : (A ∩ H.edgesCut X).card ≤ 3 := by
        rw [← hcut3]; exact Finset.card_le_card Finset.inter_subset_right
      rcases hev with ⟨k, hk⟩; omega
    rw [hnot, hcard_zero, hcardH] at hpart
    linarith
  -- Sum the pointwise identity over `H.coset ∅`!
  have hsum_eq : ∑ A ∈ H.coset ∅, H.cPlus A + 3 * N₁ * N₂ =
      N₂ * (∑ A₁ ∈ H₁.coset ∅, H₁.cPlus A₁) + N₁ * (∑ A₂ ∈ H₂.coset ∅, H₂.cPlus A₂) := by
    have hpt : ∑ A ∈ H.coset ∅,
          (H.cPlus A + if (A ∩ H.edgesCut X).card = 2 then 1 else 0) =
        ∑ A ∈ H.coset ∅, (H₁.cPlus (H.projShore X A) + H₂.cPlus (H.projShore Xc A)) := by
      apply Finset.sum_congr rfl
      intro A hA
      have hle : (A ∩ H.edgesCut X).card ≤ 3 := by
        rw [← hcut3]; exact Finset.card_le_card Finset.inter_subset_right
      exact H.cPlus_three_cut_pointwise X hA hle
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter, hcard_two,
        hsum_proj1 H₁.cPlus, hsum_proj2 H₂.cPlus] at hpt
    exact hpt
  refine ⟨by omega, by omega, by rw [hcardH, hcard1, hcard2]; ring, ?_⟩
  rw [hcardH, hcard1, hcard2]
  linarith

/-- **Exact 3-Cut Splicing Identity for `C0` (Exact Rational Form):**
`C(H) = C(H₁) + C(H₂) - 3 / 4`. -/
theorem three_cut_splice_C (H : Multigraph V E) (X : Finset V)
    (hXconn : ∀ a ∈ X, ∀ b ∈ X, (H.toSimpleGraph (H.edgesIn X)).Reachable a b)
    (hXcconn : ∀ a ∈ Finset.univ \ X, ∀ b ∈ Finset.univ \ X,
      (H.toSimpleGraph (H.edgesOut X)).Reachable a b)
    (hcut3 : (H.edgesCut X).card = 3) :
    let Xc := Finset.univ \ X
    let H₁ := H.capShore X
    let H₂ := H.capShore Xc
    ((∑ A ∈ H.coset ∅, (H.cPlus A : ℚ)) / (H.coset ∅).card) =
      ((∑ A₁ ∈ H₁.coset ∅, (H₁.cPlus A₁ : ℚ)) / (H₁.coset ∅).card) +
      ((∑ A₂ ∈ H₂.coset ∅, (H₂.cPlus A₂ : ℚ)) / (H₂.coset ∅).card) - 3 / 4 := by
  intro Xc H₁ H₂
  obtain ⟨hpos1, hpos2, hcard_eq, hsum_eq⟩ := H.three_cut_splice_cPlus X hXconn hXcconn hcut3
  have hposH : 0 < (H.coset ∅).card :=
    Finset.card_pos.mpr ⟨∅, by simp [coset, boundary_empty]⟩
  set SH : ℕ := ∑ A ∈ H.coset ∅, H.cPlus A
  set S1 : ℕ := ∑ A₁ ∈ H₁.coset ∅, H₁.cPlus A₁
  set S2 : ℕ := ∑ A₂ ∈ H₂.coset ∅, H₂.cPlus A₂
  set MH : ℕ := (H.coset ∅).card
  set M1 : ℕ := (H₁.coset ∅).card
  set M2 : ℕ := (H₂.coset ∅).card
  have hSHq : (∑ A ∈ H.coset ∅, (H.cPlus A : ℚ)) = (SH : ℚ) := by simp only [SH, Nat.cast_sum]
  have hS1q : (∑ A₁ ∈ H₁.coset ∅, (H₁.cPlus A₁ : ℚ)) = (S1 : ℚ) := by simp only [S1, Nat.cast_sum]
  have hS2q : (∑ A₂ ∈ H₂.coset ∅, (H₂.cPlus A₂ : ℚ)) = (S2 : ℚ) := by simp only [S2, Nat.cast_sum]
  rw [hSHq, hS1q, hS2q]
  have hMHq : (MH : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hposH)
  have hM1q : (M1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos1)
  have hM2q : (M2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos2)
  have hc_q : (4 : ℚ) * (MH : ℚ) = (M1 : ℚ) * (M2 : ℚ) := by exact_mod_cast hcard_eq
  have hs_q : (4 : ℚ) * (SH : ℚ) + 3 * (MH : ℚ) =
      (M2 : ℚ) * (S1 : ℚ) + (M1 : ℚ) * (S2 : ℚ) := by exact_mod_cast hsum_eq
  field_simp [hMHq, hM1q, hM2q]
  nlinarith

/-- A multigraph is 3-edge-connected if every nonempty proper vertex cut has at least 3 edges. -/
def ThreeEdgeConnected (H : Multigraph V E) : Prop :=
  ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → 3 ≤ (H.edgesCut S).card

/-- In a 3-edge-connected multigraph, both shores of any 3-edge cut are automatically connected! -/
lemma shores_connected_of_three_ec_three_cut (H : Multigraph V E)
    (h3ec : H.ThreeEdgeConnected) {X : Finset V}
    (hXne : X.Nonempty) (hXcne : (Finset.univ \ X).Nonempty)
    (hcut3 : (H.edgesCut X).card = 3) :
    (∀ a ∈ X, ∀ b ∈ X, (H.toSimpleGraph (H.edgesIn X)).Reachable a b) ∧
    (∀ a ∈ Finset.univ \ X, ∀ b ∈ Finset.univ \ X,
      (H.toSimpleGraph (H.edgesOut X)).Reachable a b) := by
  have hone : ∀ (Y : Finset V), Y.Nonempty → (Finset.univ \ Y).Nonempty →
      (H.edgesCut Y).card = 3 →
      ∀ a ∈ Y, ∀ b ∈ Y, (H.toSimpleGraph (H.edgesIn Y)).Reachable a b := by
    intro Y _ hYcne hYcut a ha b hb
    by_contra hnr
    let K : Finset V := Y.filter fun v => (H.toSimpleGraph (H.edgesIn Y)).Reachable a v
    let L : Finset V := Y \ K
    have hKne : K.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, SimpleGraph.Reachable.refl _⟩⟩
    have hLne : L.Nonempty := ⟨b, Finset.mem_sdiff.mpr ⟨hb, fun h => hnr (Finset.mem_filter.mp h).2⟩⟩
    have hKsub : K ⊆ Y := Finset.filter_subset _ _
    have hLsub : L ⊆ Y := Finset.sdiff_subset
    have hdisjKL : Disjoint K L := disjoint_sdiff_self_right
    have hKcne : (Finset.univ \ K).Nonempty := hLne.mono fun v hv => by
      simp [Finset.disjoint_right.mp hdisjKL hv]
    have hLcne : (Finset.univ \ L).Nonempty := hKne.mono fun v hv => by
      simp [Finset.disjoint_left.mp hdisjKL hv]
    -- Every edge in `edgesCut K` must lie in `edgesCut Y` (no edge of `edgesIn Y` leaves `K`!)
    have hcutK_sub : H.edgesCut K ⊆ H.edgesCut Y := by
      intro e he
      simp only [edgesCut, mem_filter, mem_univ, true_and] at he ⊢
      rcases he with ⟨huK, hvK⟩ | ⟨huK, hvK⟩
      · left
        refine ⟨hKsub huK, fun hvY => hvK ?_⟩
        have hadj : (H.toSimpleGraph (H.edgesIn Y)).Adj (H.u e) (H.v e) :=
          ⟨e, by simp [edgesIn, hKsub huK, hvY], Or.inl ⟨rfl, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨hvY, (Finset.mem_filter.mp huK).2.trans hadj.reachable⟩
      · right
        refine ⟨fun huY => huK ?_, hKsub hvK⟩
        have hadj : (H.toSimpleGraph (H.edgesIn Y)).Adj (H.v e) (H.u e) :=
          ⟨e, by simp [edgesIn, huY, hKsub hvK], Or.inr ⟨rfl, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨huY, (Finset.mem_filter.mp hvK).2.trans hadj.reachable⟩
    have hcutL_sub : H.edgesCut L ⊆ H.edgesCut Y := by
      intro e he
      simp only [edgesCut, mem_filter, mem_univ, true_and] at he ⊢
      rcases he with ⟨huL, hvL⟩ | ⟨huL, hvL⟩
      · left
        refine ⟨hLsub huL, fun hvY => ?_⟩
        have hvK : H.v e ∈ K := by
          by_contra h; exact hvL (Finset.mem_sdiff.mpr ⟨hvY, h⟩)
        have hadj : (H.toSimpleGraph (H.edgesIn Y)).Adj (H.v e) (H.u e) :=
          ⟨e, by simp [edgesIn, hLsub huL, hvY], Or.inr ⟨rfl, rfl⟩⟩
        have huK : H.u e ∈ K :=
          Finset.mem_filter.mpr ⟨hLsub huL, (Finset.mem_filter.mp hvK).2.trans hadj.reachable⟩
        exact (Finset.mem_sdiff.mp huL).2 huK
      · right
        refine ⟨fun huY => ?_, hLsub hvL⟩
        have huK : H.u e ∈ K := by
          by_contra h; exact huL (Finset.mem_sdiff.mpr ⟨huY, h⟩)
        have hadj : (H.toSimpleGraph (H.edgesIn Y)).Adj (H.u e) (H.v e) :=
          ⟨e, by simp [edgesIn, huY, hLsub hvL], Or.inl ⟨rfl, rfl⟩⟩
        have hvK : H.v e ∈ K :=
          Finset.mem_filter.mpr ⟨hLsub hvL, (Finset.mem_filter.mp huK).2.trans hadj.reachable⟩
        exact (Finset.mem_sdiff.mp hvL).2 hvK
    have hdisj_cuts : Disjoint (H.edgesCut K) (H.edgesCut L) := by
      rw [Finset.disjoint_left]
      intro e heK heL
      have heY := hcutK_sub heK
      simp only [edgesCut, mem_filter, mem_univ, true_and] at heK heL heY
      rcases heY with ⟨_, hvY⟩ | ⟨huY, _⟩
      · rcases heK with ⟨huK, _⟩ | ⟨_, hvK⟩
        · rcases heL with ⟨huL, _⟩ | ⟨_, hvL⟩
          · exact Finset.disjoint_left.mp hdisjKL huK huL
          · exact hvY (hLsub hvL)
        · exact hvY (hKsub hvK)
      · rcases heK with ⟨huK, _⟩ | ⟨_, hvK⟩
        · exact huY (hKsub huK)
        · rcases heL with ⟨huL, _⟩ | ⟨_, hvL⟩
          · exact huY (hLsub huL)
          · exact Finset.disjoint_left.mp hdisjKL hvK hvL
    have hle : (H.edgesCut K).card + (H.edgesCut L).card ≤ (H.edgesCut Y).card := by
      rw [← Finset.card_union_of_disjoint hdisj_cuts]
      exact Finset.card_le_card (Finset.union_subset hcutK_sub hcutL_sub)
    have h3K := h3ec K hKne hKcne
    have h3L := h3ec L hLne hLcne
    omega
  refine ⟨hone X hXne hXcne hcut3, ?_⟩
  rw [← H.edgesIn_compl X]
  exact hone (Finset.univ \ X) hXcne (by have : Finset.univ \ (Finset.univ \ X) = X := by ext v; simp
                                         rw [this]; exact hXne) (by rwa [H.edgesCut_compl X])

/-- **3-Edge-Connected Corollary (`C0` 3-Cut Splicing):**
For ANY 3-edge-connected loopless multigraph `H` (in particular any 3-EC cubic multigraph)
and any proper 3-edge cut `δ(X)`, `C(H) = C(H₁) + C(H₂) - 3 / 4` (both exact integer and
rational forms). -/
theorem three_cut_splice_C_of_three_ec (H : Multigraph V E) (h3ec : H.ThreeEdgeConnected)
    (X : Finset V) (hXne : X.Nonempty) (hXcne : (Finset.univ \ X).Nonempty)
    (hcut3 : (H.edgesCut X).card = 3) :
    let Xc := Finset.univ \ X
    let H₁ := H.capShore X
    let H₂ := H.capShore Xc
    4 * (∑ A ∈ H.coset ∅, H.cPlus A) + 3 * (H.coset ∅).card =
      (H₂.coset ∅).card * (∑ A₁ ∈ H₁.coset ∅, H₁.cPlus A₁) +
      (H₁.coset ∅).card * (∑ A₂ ∈ H₂.coset ∅, H₂.cPlus A₂) ∧
    ((∑ A ∈ H.coset ∅, (H.cPlus A : ℚ)) / (H.coset ∅).card) =
      ((∑ A₁ ∈ H₁.coset ∅, (H₁.cPlus A₁ : ℚ)) / (H₁.coset ∅).card) +
      ((∑ A₂ ∈ H₂.coset ∅, (H₂.cPlus A₂ : ℚ)) / (H₂.coset ∅).card) - 3 / 4 := by
  obtain ⟨h1, h2⟩ := H.shores_connected_of_three_ec_three_cut h3ec hXne hXcne hcut3
  exact ⟨(H.three_cut_splice_cPlus X h1 h2 hcut3).2.2.2, H.three_cut_splice_C X h1 h2 hcut3⟩

end ThreeCutSplice

end Multigraph

end CubicTSP.Coset
