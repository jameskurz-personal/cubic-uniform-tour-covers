module
public import CubicTSP.EightNinthsDefs
public import Mathlib.Combinatorics.SimpleGraph.Tutte

@[expose] public section

/-!
# Prescribed 2-Factors, Four-Port Capping, and Square Merges (Section 8)

This module formalizes Section 8 of *Random Even Subgraphs and the Four-Thirds Conjecture
for `2/3`-Uniform Points*:
1. **Schönberger's Theorem (`exists_perfectMatching_mem_of_bridgeless_cubic`)** proved
   directly from `SimpleGraph.tutte` (avoiding matching polytope geometry), and its
   complement **`exists_twoFactor_omit_edge`**.
2. **Four-Port Shore Capping & Auxiliary 4-Cycle** for minimal large 4-edge shores.
3. **Prescribed Factor (`exists_prescribed_factor`, Lemma 8.2):** Every loopless
   3-edge-connected cubic multigraph `H` and edge `e₀` admits a 2-factor `F` omitting `e₀`
   and meeting every 3-edge and 4-edge cut (`MeetsThreeFourCuts H F`).
4. **Square Merges (`exists_square_merged_factor`, Lemma 8.3)** and the quotient corollary
   **`quotient_no_forbidden_light_square`** for minimal cubic blocks.
-/

open Finset BigOperators
open CubicTSP.Coset
open CubicTSP.Coset.Multigraph
open CubicTSP.Reduction
open CubicTSP.BlockGluing

namespace CubicTSP.EightNinths

/-! ## Section 1: Handshaking, Cut Parity, Submodularity, and Connectivity Helpers -/

section BasicCutLemmas

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
lemma mem_edgesCut_iff (H : Coset.Multigraph V E) (S : Finset V) (e : E) :
    e ∈ H.edgesCut S ↔ (H.u e ∈ S ∧ H.v e ∉ S) ∨ (H.u e ∉ S ∧ H.v e ∈ S) := by
  simp [Coset.Multigraph.edgesCut]

omit [Fintype V] in
/-- Handshaking identity on any vertex subset `S` and edge subset `A`:
`∑ v ∈ S, deg_A(v) = 2 * |A ∩ edgesIn S| + |A ∩ edgesCut S|`. -/
lemma sum_deg_eq_two_mul_inter_edgesIn_add_inter_edgesCut
    (H : Coset.Multigraph V E) (A : Finset E) (S : Finset V) :
    ∑ v ∈ S, H.deg A v =
      2 * (A ∩ H.edgesIn S).card + (A ∩ H.edgesCut S).card := by
  have hdeg : ∀ v : V, H.deg A v =
      ∑ e ∈ A, ((if H.u e = v then 1 else 0) + (if H.v e = v then 1 else 0)) := by
    intro v
    unfold Coset.Multigraph.deg
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hne := H.loopless e
    by_cases hu : H.u e = v <;> by_cases hv : H.v e = v
    · exact absurd (hu.trans hv.symm) hne
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  simp_rw [hdeg]
  rw [Finset.sum_comm]
  have h1 : 2 * (A ∩ H.edgesIn S).card =
      ∑ e ∈ A, if H.u e ∈ S ∧ H.v e ∈ S then 2 else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    congr 1
    ext e
    simp [Coset.Multigraph.edgesIn]
  have h2 : (A ∩ H.edgesCut S).card =
      ∑ e ∈ A, if (H.u e ∈ S ∧ H.v e ∉ S) ∨ (H.u e ∉ S ∧ H.v e ∈ S) then 1 else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext e
    simp [Coset.Multigraph.edgesCut]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_add_distrib]
  have hsu : (∑ v ∈ S, if H.u e = v then 1 else 0) = if H.u e ∈ S then 1 else 0 := by
    simp
  have hsv : (∑ v ∈ S, if H.v e = v then 1 else 0) = if H.v e ∈ S then 1 else 0 := by
    simp
  rw [hsu, hsv]
  by_cases hu : H.u e ∈ S <;> by_cases hv : H.v e ∈ S <;> simp [hu, hv]

omit [Fintype V] in
/-- Handshaking identity on `S` for all edges of a 3-regular multigraph:
`3 * |S| = 2 * |edgesIn S| + |edgesCut S|`. -/
lemma three_mul_card_eq_two_mul_edgesIn_add_edgesCut
    (H : Coset.Multigraph V E) (hreg : IsRegular H 3) (S : Finset V) :
    3 * S.card = 2 * (H.edgesIn S).card + (H.edgesCut S).card := by
  have h := sum_deg_eq_two_mul_inter_edgesIn_add_inter_edgesCut H Finset.univ S
  simp only [Finset.univ_inter] at h
  have hlhs : ∑ v ∈ S, H.deg Finset.univ v = 3 * S.card := by
    calc ∑ v ∈ S, H.deg Finset.univ v = ∑ _v ∈ S, 3 := Finset.sum_congr rfl fun v _ => hreg v
      _ = 3 * S.card := by simp [mul_comm]
  omega

/-- In a 3-regular multigraph, `|V|` is even. -/
lemma even_card_of_regular_three
    (H : Coset.Multigraph V E) (hreg : IsRegular H 3) :
    Even (Fintype.card V) := by
  have h := three_mul_card_eq_two_mul_edgesIn_add_edgesCut H hreg Finset.univ
  have hcut : (H.edgesCut Finset.univ).card = 0 := by
    simp [Coset.Multigraph.edgesCut]
  rw [hcut, add_zero, Finset.card_univ] at h
  rw [Nat.even_iff]
  omega

omit [Fintype V] in
/-- Cut parity in a 3-regular multigraph: `|edgesCut S| % 2 = |S| % 2`. -/
lemma edgesCut_card_mod_two
    (H : Coset.Multigraph V E) (hreg : IsRegular H 3) (S : Finset V) :
    (H.edgesCut S).card % 2 = S.card % 2 := by
  have h := three_mul_card_eq_two_mul_edgesIn_add_edgesCut H hreg S
  omega

omit [Fintype V] [DecidableEq E] in
/-- Cut submodularity: `|δ(A ∩ B)| + |δ(A ∪ B)| ≤ |δ(A)| + |δ(B)|`. -/
lemma edgesCut_submodular (H : Coset.Multigraph V E) (A B : Finset V) :
    (H.edgesCut (A ∩ B)).card + (H.edgesCut (A ∪ B)).card ≤
      (H.edgesCut A).card + (H.edgesCut B).card := by
  have hcard : ∀ K : Finset V, (H.edgesCut K).card =
      ∑ e : E, if (H.u e ∈ K ∧ H.v e ∉ K) ∨ (H.u e ∉ K ∧ H.v e ∈ K) then 1 else 0 := by
    intro K
    unfold Coset.Multigraph.edgesCut
    rw [Finset.card_filter]
  simp_rw [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases huA : H.u e ∈ A <;> by_cases hvA : H.v e ∈ A <;>
  by_cases huB : H.u e ∈ B <;> by_cases hvB : H.v e ∈ B <;>
  simp [huA, hvA, huB, hvB]

omit [DecidableEq E] in
/-- Opposite-corner submodularity: `|δ(A \ B)| + |δ(B \ A)| ≤ |δ(A)| + |δ(B)|`. -/
lemma edgesCut_sdiff_submodular (H : Coset.Multigraph V E) (A B : Finset V) :
    (H.edgesCut (A \ B)).card + (H.edgesCut (B \ A)).card ≤
      (H.edgesCut A).card + (H.edgesCut B).card := by
  have h := edgesCut_submodular H A (Finset.univ \ B)
  have h1 : A ∩ (Finset.univ \ B) = A \ B := by ext x; simp
  have h2 : Finset.univ \ (A ∪ (Finset.univ \ B)) = B \ A := by ext x; simp; tauto
  rw [h1, ← BlockGluing.edgesCut_compl H (A ∪ (Finset.univ \ B)), h2,
      BlockGluing.edgesCut_compl H B] at h
  exact h

omit [DecidableEq E] in
/-- Monotonicity of `IsKEdgeConnected` in `k`. -/
lemma isKEdgeConnected_mono {H : Coset.Multigraph V E} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : IsKEdgeConnected H k₂) : IsKEdgeConnected H k₁ :=
  fun X hne hnu => le_trans hk (h X hne hnu)

omit [Fintype V] in
/-- If two vertices `x ∈ S` and `y ∉ S` are reachable in `(H, A)`, then `A` meets `H.edgesCut S`. -/
lemma exists_edge_in_cut_of_reachable (H : Coset.Multigraph V E) (A : Finset E) (S : Finset V)
    {x y : V} (hx : x ∈ S) (hy : y ∉ S) (hr : (H.toSimpleGraph A).Reachable x y) :
    (A ∩ H.edgesCut S).Nonempty := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact absurd hx hy
  | @cons u v w hadj _ ih =>
    by_cases hv : v ∈ S
    · exact ih hv hy
    · rcases hadj with ⟨e, heA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨e, Finset.mem_inter.mpr ⟨heA, by simp [Coset.Multigraph.edgesCut, hx, hv]⟩⟩
      · exact ⟨e, Finset.mem_inter.mpr ⟨heA, by simp [Coset.Multigraph.edgesCut, hx, hv]⟩⟩

/-- Any 3-edge-connected cubic multigraph on at least 4 vertices is simple. -/
lemma isSimple_of_threeEC_card_ge_four (H : Coset.Multigraph V E)
    (hreg : IsRegular H 3) (h3 : IsKEdgeConnected H 3) (h4 : 4 ≤ Fintype.card V) :
    Reduction.IsSimple H := by
  intro e₁ e₂ hpair
  by_contra hne
  let S : Finset V := {H.u e₁, H.v e₁}
  have hScard : S.card = 2 := Finset.card_pair (H.loopless e₁)
  have hSne : S.Nonempty := ⟨H.u e₁, by simp [S]⟩
  have hSnu : S ≠ Finset.univ := by
    intro h
    have : S.card = Fintype.card V := by rw [h, Finset.card_univ]
    omega
  have he1 : e₁ ∈ H.edgesIn S := by simp [Coset.Multigraph.edgesIn, S]
  have he2 : e₂ ∈ H.edgesIn S := by
    simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and, S, mem_insert,
      mem_singleton]
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hin2 : 2 ≤ (H.edgesIn S).card := by
    have hsub : ({e₁, e₂} : Finset E) ⊆ H.edgesIn S := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    calc 2 = ({e₁, e₂} : Finset E).card := (Finset.card_pair hne).symm
      _ ≤ (H.edgesIn S).card := Finset.card_le_card hsub
  have hhs := three_mul_card_eq_two_mul_edgesIn_add_edgesCut H hreg S
  have hcut := h3 S hSne hSnu
  omega

/-- Every 2-factor in a 3-edge-connected cubic multigraph meets every cut with a shore of size `≤ 2`. -/
lemma twoFactor_meets_small_cut (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    (h3 : IsKEdgeConnected H 3) (F : Finset E) (hF : IsTwoFactor H F) (S : Finset V)
    (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) (hsmall : S.card ≤ 2) :
    (F ∩ H.edgesCut S).Nonempty := by
  have hhsF := sum_deg_eq_two_mul_inter_edgesIn_add_inter_edgesCut H F S
  have hsumF : ∑ v ∈ S, H.deg F v = 2 * S.card := by
    calc ∑ v ∈ S, H.deg F v = ∑ _v ∈ S, 2 := Finset.sum_congr rfl fun v _ => hF v
      _ = 2 * S.card := by simp [mul_comm]
  rw [hsumF] at hhsF
  have hhsH := three_mul_card_eq_two_mul_edgesIn_add_edgesCut H hreg S
  have hcut3 : 3 ≤ (H.edgesCut S).card := h3 S hSne hSnu
  have hle : (F ∩ H.edgesIn S).card ≤ (H.edgesIn S).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hcut_pos : 0 < (F ∩ H.edgesCut S).card := by omega
  exact Finset.card_pos.mp hcut_pos

end BasicCutLemmas

/-! ## Section 2: Schönberger's Theorem via `SimpleGraph.tutte` -/

section Schonberger

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Schönberger's Theorem (1934)** via `SimpleGraph.tutte`:
Every connected bridgeless (`IsKEdgeConnected H 2`) loopless cubic multigraph `H` admits a
perfect matching containing any specified edge `e₀`. -/
theorem exists_perfectMatching_mem_of_bridgeless_cubic
    (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    (_hconn : H.Connected) (h2ec : IsKEdgeConnected H 2) (e₀ : E) :
    ∃ M : Finset E, IsPerfectMatching H M ∧ e₀ ∈ M := by
  classical
  let x : V := H.u e₀
  let y : V := H.v e₀
  have hxy : x ≠ y := H.loopless e₀
  -- Delete {x, y} and form the underlying simple graph G_s on V' = V \ {x, y}
  let V' := {v : V // v ≠ x ∧ v ≠ y}
  let G_s : SimpleGraph V' := SimpleGraph.comap Subtype.val (H.toSimpleGraph Finset.univ)
  -- Step 1: Verify |V'| is even
  have hcardV_even : Even (Fintype.card V) := even_card_of_regular_three H hreg
  have hcardV' : Fintype.card V' + 2 = Fintype.card V := by
    have h1 : Fintype.card V' = (Finset.univ.filter fun v : V => v ≠ x ∧ v ≠ y).card :=
      Fintype.card_subtype _
    have h2 : (Finset.univ.filter fun v : V => v ≠ x ∧ v ≠ y) =
        Finset.univ \ ({x, y} : Finset V) := by
      ext v; simp [not_or]
    rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair hxy]
    have hle : 2 ≤ Fintype.card V := by
      calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := Finset.card_univ
    omega
  -- Step 2: Rule out every Tutte violator u : Set V'
  have hno_viol : ∀ u : Set V', ¬ G_s.IsTutteViolator u := by
    intro u hviol
    unfold SimpleGraph.IsTutteViolator at hviol
    let Gdel := ((⊤ : G_s.Subgraph).deleteVerts u).coe
    let oddC : Finset Gdel.ConnectedComponent := Gdel.oddComponents.toFinset
    have hq_eq : Gdel.oddComponents.ncard = oddC.card := by
      rw [Set.ncard_eq_toFinset_card']
    let uFin : Finset V' := u.toFinset
    have hu_eq : u.ncard = uFin.card := by
      rw [Set.ncard_eq_toFinset_card']
    -- Vertex subset S = image of u in V, and T = {x, y} ∪ S
    let S : Finset V := uFin.image Subtype.val
    have hScard : S.card = uFin.card := Finset.card_image_of_injective uFin Subtype.val_injective
    have hxS : x ∉ S := by
      simp only [S, mem_image, not_exists, not_and]
      rintro a _ hax; exact a.2.1 hax
    have hyS : y ∉ S := by
      simp only [S, mem_image, not_exists, not_and]
      rintro a _ hay; exact a.2.2 hay
    let T : Finset V := insert x (insert y S)
    have hTcard : T.card = S.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxS]),
          Finset.card_insert_of_notMem hyS]
    -- Map each component K of Gdel to its Finset of vertices in V
    let C : Gdel.ConnectedComponent → Finset V := fun K =>
      K.supp.toFinset.image (fun z => z.1.1)
    have hC_inj : Function.Injective (fun z : ((⊤ : G_s.Subgraph).deleteVerts u).verts => z.1.1) :=
      Subtype.val_injective.comp Subtype.val_injective
    have hC_card : ∀ K : Gdel.ConnectedComponent, (C K).card = K.supp.ncard := by
      intro K
      rw [Finset.card_image_of_injective _ hC_inj, Set.ncard_eq_toFinset_card']
    have hC_disj_T : ∀ K : Gdel.ConnectedComponent, Disjoint (C K) T := by
      intro K
      rw [Finset.disjoint_left]
      intro v hvC hvT
      rcases Finset.mem_image.mp hvC with ⟨z, _, rfl⟩
      have hz_not_u : z.1 ∉ u := by
        have hmem := z.2
        simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
          Set.mem_sdiff, Set.mem_univ, true_and] at hmem
        exact hmem
      simp only [T, mem_insert] at hvT
      rcases hvT with h1 | h2 | h3
      · exact z.1.2.1 h1
      · exact z.1.2.2 h2
      · rcases Finset.mem_image.mp h3 with ⟨a, ha, hav⟩
        have hza : z.1 = a := Subtype.ext hav.symm
        exact hz_not_u (hza ▸ (Set.mem_toFinset.mp ha))
    have hC_disj : ∀ K₁ K₂ : Gdel.ConnectedComponent, K₁ ≠ K₂ → Disjoint (C K₁) (C K₂) := by
      intro K₁ K₂ hne
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨z₁, hz1, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨z₂, hz2, hval⟩
      have hz : z₁ = z₂ := hC_inj hval.symm
      subst hz
      have h1 : Gdel.connectedComponentMk z₁ = K₁ := Set.mem_toFinset.mp hz1
      have h2 : Gdel.connectedComponentMk z₁ = K₂ := Set.mem_toFinset.mp hz2
      exact hne (h1.symm.trans h2)
    -- Every edge in H.edgesCut (C K) has its other endpoint in T
    have hcut_sub : ∀ K : Gdel.ConnectedComponent, H.edgesCut (C K) ⊆ H.edgesCut T := by
      intro K e he
      simp only [Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and] at he ⊢
      have hstep : ∀ a b : V, a ∈ C K → b ∉ C K →
          (H.toSimpleGraph Finset.univ).Adj a b → b ∈ T := by
        intro a b ha hb hadj
        by_contra hbT
        have hbx : b ≠ x := fun h => hbT (by simp [T, h])
        have hby : b ≠ y := fun h => hbT (by simp [T, h])
        let b' : V' := ⟨b, hbx, hby⟩
        have hb'u : b' ∉ u := by
          intro hbu
          apply hbT
          refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          exact Finset.mem_image.mpr ⟨b', Set.mem_toFinset.mpr hbu, rfl⟩
        have hb_verts : b' ∈ ((⊤ : G_s.Subgraph).deleteVerts u).verts := by
          simp [hb'u]
        rcases Finset.mem_image.mp ha with ⟨za, hza, rfl⟩
        have hza_eq : Gdel.connectedComponentMk za = K := Set.mem_toFinset.mp hza
        have hadj_del : Gdel.Adj za ⟨b', hb_verts⟩ := by
          change ((⊤ : G_s.Subgraph).deleteVerts u).Adj za.1 b'
          simp only [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
          refine ⟨?_, ?_, ?_, hb'u, hadj⟩
          · exact trivial
          · have hmem := za.2
            simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
              Set.mem_sdiff, Set.mem_univ, true_and] at hmem
            exact hmem
          · exact trivial
        have hb_in : ⟨b', hb_verts⟩ ∈ K.supp := by
          change Gdel.connectedComponentMk ⟨b', hb_verts⟩ = K
          rw [← hza_eq]
          exact SimpleGraph.ConnectedComponent.eq.mpr hadj_del.symm.reachable
        exact hb (Finset.mem_image.mpr ⟨⟨b', hb_verts⟩, Set.mem_toFinset.mpr hb_in, rfl⟩)
      rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have huT : H.u e ∉ T := Finset.disjoint_left.mp (hC_disj_T K) hu
        have hvT : H.v e ∈ T := hstep (H.u e) (H.v e) hu hv
          ⟨e, Finset.mem_univ e, Or.inl ⟨rfl, rfl⟩⟩
        exact Or.inr ⟨huT, hvT⟩
      · have hvT : H.v e ∉ T := Finset.disjoint_left.mp (hC_disj_T K) hv
        have huT : H.u e ∈ T := hstep (H.v e) (H.u e) hv hu
          ⟨e, Finset.mem_univ e, Or.inr ⟨rfl, rfl⟩⟩
        exact Or.inl ⟨huT, hvT⟩
    -- Cuts of distinct components are pairwise disjoint
    have hcut_disj : Set.PairwiseDisjoint (oddC : Set Gdel.ConnectedComponent)
        (fun K => H.edgesCut (C K)) := by
      intro K₁ _ K₂ _ hne
      change Disjoint (H.edgesCut (C K₁)) (H.edgesCut (C K₂))
      rw [Finset.disjoint_left]
      intro e he1 he2
      have heT := hcut_sub K₁ he1
      simp only [Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and] at he1 he2 heT
      have hd1 := hC_disj_T K₁
      have hd2 := hC_disj_T K₂
      have hd12 := hC_disj K₁ K₂ hne
      rcases heT with ⟨huT, _⟩ | ⟨_, hvT⟩
      · have hu1 : H.u e ∉ C K₁ := Finset.disjoint_right.mp hd1 huT
        have hu2 : H.u e ∉ C K₂ := Finset.disjoint_right.mp hd2 huT
        have hv1 : H.v e ∈ C K₁ := he1.elim (fun h => absurd h.1 hu1) (fun h => h.2)
        have hv2 : H.v e ∈ C K₂ := he2.elim (fun h => absurd h.1 hu2) (fun h => h.2)
        exact Finset.disjoint_left.mp hd12 hv1 hv2
      · have hv1 : H.v e ∉ C K₁ := Finset.disjoint_right.mp hd1 hvT
        have hv2 : H.v e ∉ C K₂ := Finset.disjoint_right.mp hd2 hvT
        have hu1 : H.u e ∈ C K₁ := he1.elim (fun h => h.1) (fun h => absurd h.2 hv1)
        have hu2 : H.u e ∈ C K₂ := he2.elim (fun h => h.1) (fun h => absurd h.2 hv2)
        exact Finset.disjoint_left.mp hd12 hu1 hu2
    -- Each odd component K has |H.edgesCut (C K)| ≥ 3
    have hcut_ge3 : ∀ K ∈ oddC, 3 ≤ (H.edgesCut (C K)).card := by
      intro K hK
      have hKodd : Odd K.supp.ncard := Set.mem_toFinset.mp hK
      have hCKodd : Odd (C K).card := by rwa [hC_card K]
      have hCKne : (C K).Nonempty := by
        rw [← Finset.card_pos]
        rcases hCKodd with ⟨m, hm⟩
        omega
      have hCKnu : C K ≠ Finset.univ := by
        intro h
        have hxCK : x ∈ C K := by rw [h]; exact Finset.mem_univ x
        exact Finset.disjoint_left.mp (hC_disj_T K) hxCK (by simp [T])
      have hge2 : 2 ≤ (H.edgesCut (C K)).card := h2ec (C K) hCKne hCKnu
      have hpar := edgesCut_card_mod_two H hreg (C K)
      rcases hCKodd with ⟨m, hm⟩
      omega
    -- Upper bound |H.edgesCut T| ≤ 3 * S.card + 4 using e₀ ∈ H.edgesIn T
    have hcutT_le : (H.edgesCut T).card ≤ 3 * S.card + 4 := by
      have hhs := three_mul_card_eq_two_mul_edgesIn_add_edgesCut H hreg T
      have he0_in : e₀ ∈ H.edgesIn T := by
        simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and, T, mem_insert]
        exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
      have hin1 : 1 ≤ (H.edgesIn T).card := Finset.card_pos.mpr ⟨e₀, he0_in⟩
      omega
    -- Combine: 3 * oddC.card ≤ (H.edgesCut T).card ≤ 3 * S.card + 4
    have h3q : 3 * oddC.card ≤ 3 * S.card + 4 := by
      calc 3 * oddC.card
          = ∑ _K ∈ oddC, 3 := by simp [mul_comm]
        _ ≤ ∑ K ∈ oddC, (H.edgesCut (C K)).card := Finset.sum_le_sum hcut_ge3
        _ = (oddC.biUnion fun K => H.edgesCut (C K)).card :=
            (Finset.card_biUnion hcut_disj).symm
        _ ≤ (H.edgesCut T).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun K _ => hcut_sub K)
        _ ≤ 3 * S.card + 4 := hcutT_le
    -- Parity: Odd oddC.card ↔ Odd uFin.card
    have hpar_odd : Odd Gdel.oddComponents.ncard ↔ Odd u.ncard := by
      rw [SimpleGraph.odd_ncard_oddComponents]
      have hdel_card : Nat.card ((⊤ : G_s.Subgraph).deleteVerts u).verts + u.ncard =
          Fintype.card V' := by
        have h1 : Nat.card ((⊤ : G_s.Subgraph).deleteVerts u).verts =
            (Finset.univ \ uFin).card := by
          rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
          congr 1
          ext a
          simp [uFin]
        rw [h1, hu_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have hle : uFin.card ≤ Fintype.card V' := Finset.card_le_univ uFin
        omega
      rcases hcardV_even with ⟨m, hm⟩
      rw [Nat.odd_iff, Nat.odd_iff]
      omega
    rw [hq_eq, hu_eq] at hpar_odd hviol
    rw [hScard] at h3q
    rw [Nat.odd_iff, Nat.odd_iff] at hpar_odd
    omega
  -- Step 3: Apply Tutte's theorem to G_s!
  obtain ⟨Ms, hMs⟩ := SimpleGraph.tutte.mpr hno_viol
  -- For each vertex a : V', pick its unique matched partner w(a) and an edge in H joining a.1, w(a).1
  have hpick : ∀ s ∈ Ms.edgeSet.toFinset,
      ∃ e : E, s(H.u e, H.v e) = Sym2.map Subtype.val s := by
    intro s hs
    have hsM : s ∈ Ms.edgeSet := Set.mem_toFinset.mp hs
    induction s using Sym2.ind with
    | _ a b =>
      have hadjM : Ms.Adj a b := Ms.mem_edgeSet.mp hsM
      have hadjG : G_s.Adj a b := Ms.adj_sub hadjM
      rcases hadjG with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨e, by simp [h1, h2]⟩
      · exact ⟨e, by simp [h1, h2, Sym2.eq_swap]⟩
  choose f hf using fun (s : {s // s ∈ Ms.edgeSet.toFinset}) => hpick s.1 s.2
  let M' : Finset E := Finset.univ.image f
  let M : Finset E := insert e₀ M'
  refine ⟨M, ?_, Finset.mem_insert_self e₀ M'⟩
  -- Verify IsPerfectMatching H M: every vertex v : V has exact degree 1 in M
  intro v
  have hf_val : ∀ s : {s // s ∈ Ms.edgeSet.toFinset},
      (H.u (f s) = v ∨ H.v (f s) = v) ↔ v ∈ Sym2.map Subtype.val s.1 := by
    intro s
    rw [← hf s]
    simp only [Sym2.mem_iff]
    tauto
  have hf_ne_xy : ∀ s : {s // s ∈ Ms.edgeSet.toFinset},
      H.u (f s) ≠ x ∧ H.v (f s) ≠ x ∧ H.u (f s) ≠ y ∧ H.v (f s) ≠ y := by
    intro s
    have hsM : s.1 ∈ Ms.edgeSet := Set.mem_toFinset.mp s.2
    induction hseq : s.1 using Sym2.ind with
    | _ a b =>
      have hmap : s(H.u (f s), H.v (f s)) = s(a.1, b.1) := by
        simpa [hseq] using hf s
      rw [Sym2.eq_iff] at hmap
      rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ a.2.1, h2 ▸ b.2.1, h1 ▸ a.2.2, h2 ▸ b.2.2⟩
      · exact ⟨h1 ▸ b.2.1, h2 ▸ a.2.1, h1 ▸ b.2.2, h2 ▸ a.2.2⟩
  by_cases hvx : v = x
  · subst hvx
    unfold Coset.Multigraph.deg
    have hfilt : M.filter (fun e => H.u e = x ∨ H.v e = x) = {e₀} := by
      ext e
      simp only [M, M', mem_filter, mem_insert, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨s, rfl⟩, hinc⟩
        · rfl
        · rcases hinc with h | h
          · exact absurd h (hf_ne_xy s).1
          · exact absurd h (hf_ne_xy s).2.1
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    rw [hfilt, Finset.card_singleton]
  · by_cases hvy : v = y
    · subst hvy
      unfold Coset.Multigraph.deg
      have hfilt : M.filter (fun e => H.u e = y ∨ H.v e = y) = {e₀} := by
        ext e
        simp only [M, M', mem_filter, mem_insert, mem_image, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨s, rfl⟩, hinc⟩
          · rfl
          · rcases hinc with h | h
            · exact absurd h (hf_ne_xy s).2.2.1
            · exact absurd h (hf_ne_xy s).2.2.2
        · rintro rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩
      rw [hfilt, Finset.card_singleton]
    · let a : V' := ⟨v, hvx, hvy⟩
      obtain ⟨b, hab, huniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hMs a
      have hs_mem : s(a, b) ∈ Ms.edgeSet.toFinset := Set.mem_toFinset.mpr (Ms.mem_edgeSet.mpr hab)
      let s₀ : {s // s ∈ Ms.edgeSet.toFinset} := ⟨s(a, b), hs_mem⟩
      unfold Coset.Multigraph.deg
      have hfilt : M.filter (fun e => H.u e = v ∨ H.v e = v) = {f s₀} := by
        ext e
        simp only [M, M', mem_filter, mem_insert, mem_image, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨s, rfl⟩, hinc⟩
          · rcases hinc with h | h
            · exact absurd h.symm hvx
            · exact absurd h.symm hvy
          · have hv_mem : v ∈ Sym2.map Subtype.val s.1 := (hf_val s).mp hinc
            have ha_mem : a ∈ s.1 := by
              rcases Sym2.mem_map.mp hv_mem with ⟨z, hz, hzv⟩
              have hza : z = a := Subtype.ext hzv
              rwa [← hza]
            have hs_eq : s = s₀ := by
              apply Subtype.ext
              have hsM : s.1 ∈ Ms.edgeSet := Set.mem_toFinset.mp s.2
              induction hseq : s.1 using Sym2.ind with
              | _ p q =>
                rw [hseq] at ha_mem hsM
                have hadj : Ms.Adj p q := Ms.mem_edgeSet.mp hsM
                simp only [Sym2.mem_iff] at ha_mem
                rcases ha_mem with rfl | rfl
                · have hqb : q = b := huniq q hadj
                  simp [s₀, hqb]
                · have hpb : p = b := huniq p hadj.symm
                  simp [s₀, hpb, Sym2.eq_swap]
            rw [hs_eq]
        · rintro rfl
          refine ⟨Or.inr ⟨s₀, rfl⟩, (hf_val s₀).mpr ?_⟩
          exact Sym2.mem_map.mpr ⟨a, by simp [s₀], rfl⟩
      rw [hfilt, Finset.card_singleton]

/-- Every connected bridgeless loopless cubic multigraph `H` admits a 2-factor omitting any
specified edge `e₀`. -/
theorem exists_twoFactor_omit_edge
    (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    (hconn : H.Connected) (h2ec : IsKEdgeConnected H 2) (e₀ : E) :
    ∃ F : Finset E, IsTwoFactor H F ∧ e₀ ∉ F := by
  obtain ⟨M, hM, he₀M⟩ := exists_perfectMatching_mem_of_bridgeless_cubic H hreg hconn h2ec e₀
  refine ⟨Finset.univ \ M, ?_, by simp [he₀M]⟩
  rw [isTwoFactor_iff_compl_isPerfectMatching H hreg]
  have hcc : Finset.univ \ (Finset.univ \ M) = M := by ext e; simp
  rwa [hcc]

end Schonberger

/-! ## Section 3: Four-Port Shore Capping, Auxiliary 4-Cycle, and 4-Vertex Shores -/

section FourShoreCapping

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A large 4-edge shore `Y` has at least 3 vertices on each side and exact cut size 4. -/
def IsLargeFourShore (H : Coset.Multigraph V E) (Y : Finset V) : Prop :=
  3 ≤ Y.card ∧ 3 ≤ (Finset.univ \ Y).card ∧ (H.edgesCut Y).card = 4

omit [DecidableEq E] in
lemma isLargeFourShore_compl {H : Coset.Multigraph V E} {Y : Finset V}
    (hY : IsLargeFourShore H Y) :
    IsLargeFourShore H (Finset.univ \ Y) := by
  refine ⟨hY.2.1, ?_, ?_⟩
  · have hcc : Finset.univ \ (Finset.univ \ Y) = Y := by ext x; simp
    rw [hcc]; exact hY.1
  · rw [BlockGluing.edgesCut_compl]; exact hY.2.2

/-- Both shores of a large 4-edge cut in a cubic multigraph have even size `≥ 4`. -/
lemma largeFourShore_card_ge_four (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    {Y : Finset V} (hY : IsLargeFourShore H Y) :
    Even Y.card ∧ Even (Finset.univ \ Y).card ∧ 4 ≤ Y.card ∧ 4 ≤ (Finset.univ \ Y).card := by
  rcases hY with ⟨hY3, hXc3, hcut4⟩
  have hp1 := edgesCut_card_mod_two H hreg Y
  have hp2 := edgesCut_card_mod_two H hreg (Finset.univ \ Y)
  rw [BlockGluing.edgesCut_compl] at hp2
  rw [hcut4] at hp1 hp2
  refine ⟨Nat.even_iff.mpr (by omega), Nat.even_iff.mpr (by omega), by omega, by omega⟩

/-- In a 3-EC cubic multigraph with no proper 3-edge cut, every large 4-edge cut is a matching
on `Y`: each vertex `y ∈ Y` is incident to at most one edge of `H.edgesCut Y`. -/
lemma largeFourShore_cut_deg_le_one (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    (h3 : IsKEdgeConnected H 3) (hnop : ∀ S : Finset V, ¬ IsProperThreeEdgeCut H S)
    {Y : Finset V} (hY : IsLargeFourShore H Y) (y : V) (hy : y ∈ Y) :
    H.deg (H.edgesCut Y) y ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hge4 := largeFourShore_card_ge_four H hreg hY
  let Y' : Finset V := Y.erase y
  have hY'card : Y'.card = Y.card - 1 := Finset.card_erase_of_mem hy
  have hY'c : (Finset.univ \ Y').card = (Finset.univ \ Y).card + 1 := by
    have hsub : Finset.univ \ Y' = insert y (Finset.univ \ Y) := by
      ext x; simp only [Y', mem_sdiff, mem_univ, true_and, mem_erase, mem_insert]
      by_cases hxy : x = y <;> simp [hxy, hy]
    rw [hsub, Finset.card_insert_of_notMem (by simp [hy])]
  -- Compare edgesCut Y' with edgesCut Y
  have hcut_eq : (H.edgesCut Y').card + 2 * H.deg (H.edgesCut Y) y = (H.edgesCut Y).card + 3 := by
    have hdeg3 : H.deg Finset.univ y = 3 := hreg y
    have hsplit_e : ∀ e : E,
        (if e ∈ H.edgesCut Y' then 1 else 0) +
          2 * (if e ∈ H.edgesCut Y ∧ (H.u e = y ∨ H.v e = y) then 1 else 0) =
        (if e ∈ H.edgesCut Y then 1 else 0) +
          (if H.u e = y ∨ H.v e = y then 1 else 0) := by
      intro e
      have hne := H.loopless e
      simp only [Y', Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and, mem_erase]
      by_cases huy : H.u e = y
      · have hvy : H.v e ≠ y := fun h => hne (huy.trans h.symm)
        subst huy
        by_cases hvY : H.v e ∈ Y <;> simp [hy, hvy, hvY]
      · by_cases hvy : H.v e = y
        · subst hvy
          by_cases huY : H.u e ∈ Y <;> simp [hy, huy, huY]
        · by_cases huY : H.u e ∈ Y <;> by_cases hvY : H.v e ∈ Y <;> simp [huy, hvy, huY, hvY]
    have hsum : ∑ e : E, ((if e ∈ H.edgesCut Y' then 1 else 0) +
          2 * (if e ∈ H.edgesCut Y ∧ (H.u e = y ∨ H.v e = y) then 1 else 0)) =
        ∑ e : E, ((if e ∈ H.edgesCut Y then 1 else 0) +
          (if H.u e = y ∨ H.v e = y then 1 else 0)) :=
      Finset.sum_congr rfl fun e _ => hsplit_e e
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
    have h1 : (Finset.univ.filter fun e : E => e ∈ H.edgesCut Y') = H.edgesCut Y' := by
      ext e; simp
    have h2 : (Finset.univ.filter fun e : E => e ∈ H.edgesCut Y ∧ (H.u e = y ∨ H.v e = y)) =
        (H.edgesCut Y).filter (fun e => H.u e = y ∨ H.v e = y) := by
      ext e; simp
    have h3' : (Finset.univ.filter fun e : E => e ∈ H.edgesCut Y) = H.edgesCut Y := by
      ext e; simp
    rw [h1, h2, h3'] at hsum
    change (H.edgesCut Y').card + 2 * H.deg (H.edgesCut Y) y =
        (H.edgesCut Y).card + H.deg Finset.univ y at hsum
    omega
  have hY'ne : Y'.Nonempty := Finset.card_pos.mp (by omega)
  have hY'nu : Y' ≠ Finset.univ := by
    intro h
    have : (Finset.univ \ Y').card = 0 := by rw [h]; simp
    omega
  have hge3 : 3 ≤ (H.edgesCut Y').card := h3 Y' hY'ne hY'nu
  have hY4 : (H.edgesCut Y).card = 4 := hY.2.2
  have heq3 : (H.edgesCut Y').card = 3 := by omega
  exact hnop Y' ⟨by omega, by omega, heq3⟩

/-- In a 3-EC cubic multigraph with no proper 3-edge cut, every large 4-edge shore `Y` is
internally bridgeless: every nontrivial split `A ⊂ Y` has at least 2 internal crossing edges. -/
lemma largeFourShore_internal_bridgeless (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    (h3 : IsKEdgeConnected H 3) (hnop : ∀ S : Finset V, ¬ IsProperThreeEdgeCut H S)
    {Y : Finset V} (hY : IsLargeFourShore H Y)
    {A : Finset V} (hAY : A ⊆ Y) (hAne : A.Nonempty) (hAnY : A ≠ Y) :
    2 ≤ (H.edgesIn Y ∩ H.edgesCut A).card := by
  have hge4 := largeFourShore_card_ge_four H hreg hY
  let B : Finset V := Y \ A
  have hBne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hAnY (Finset.Subset.antisymm hAY h)
  have hABcard : A.card + B.card = Y.card := by
    rw [Finset.card_sdiff_of_subset hAY]
    have := Finset.card_le_card hAY
    omega
  -- Every edge of edgesCut A lies in (edgesIn Y ∩ edgesCut A) ⊔ (edgesCut Y ∩ edgesCut A)
  have hsplitA : (H.edgesCut A).card =
      (H.edgesIn Y ∩ H.edgesCut A).card + (H.edgesCut Y ∩ H.edgesCut A).card := by
    rw [← Finset.card_union_of_disjoint
        ((H.disjoint_edgesIn_edgesCut Y).mono Finset.inter_subset_left Finset.inter_subset_left)]
    congr 1; ext e
    simp only [mem_union, mem_inter, Coset.Multigraph.edgesIn, Coset.Multigraph.edgesCut,
      mem_filter, mem_univ, true_and]
    constructor
    · intro hA
      rcases hA with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have huY := hAY hu
        by_cases hvY : H.v e ∈ Y
        · exact Or.inl ⟨⟨huY, hvY⟩, Or.inl ⟨hu, hv⟩⟩
        · exact Or.inr ⟨Or.inl ⟨huY, hvY⟩, Or.inl ⟨hu, hv⟩⟩
      · have hvY := hAY hv
        by_cases huY : H.u e ∈ Y
        · exact Or.inl ⟨⟨huY, hvY⟩, Or.inr ⟨hu, hv⟩⟩
        · exact Or.inr ⟨Or.inr ⟨huY, hvY⟩, Or.inr ⟨hu, hv⟩⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hsplitB : (H.edgesCut B).card =
      (H.edgesIn Y ∩ H.edgesCut B).card + (H.edgesCut Y ∩ H.edgesCut B).card := by
    rw [← Finset.card_union_of_disjoint
        ((H.disjoint_edgesIn_edgesCut Y).mono Finset.inter_subset_left Finset.inter_subset_left)]
    congr 1; ext e
    simp only [mem_union, mem_inter, Coset.Multigraph.edgesIn, Coset.Multigraph.edgesCut,
      mem_filter, mem_univ, true_and]
    constructor
    · intro hB
      rcases hB with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have huY := (Finset.mem_sdiff.mp hu).1
        by_cases hvY : H.v e ∈ Y
        · exact Or.inl ⟨⟨huY, hvY⟩, Or.inl ⟨hu, hv⟩⟩
        · exact Or.inr ⟨Or.inl ⟨huY, hvY⟩, Or.inl ⟨hu, hv⟩⟩
      · have hvY := (Finset.mem_sdiff.mp hv).1
        by_cases huY : H.u e ∈ Y
        · exact Or.inl ⟨⟨huY, hvY⟩, Or.inr ⟨hu, hv⟩⟩
        · exact Or.inr ⟨Or.inr ⟨huY, hvY⟩, Or.inr ⟨hu, hv⟩⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hin_eq : H.edgesIn Y ∩ H.edgesCut B = H.edgesIn Y ∩ H.edgesCut A := by
    ext e
    simp only [B, mem_inter, Coset.Multigraph.edgesIn, Coset.Multigraph.edgesCut,
      mem_filter, mem_univ, true_and, mem_sdiff]
    tauto
  have hcutY_split : (H.edgesCut Y ∩ H.edgesCut A).card + (H.edgesCut Y ∩ H.edgesCut B).card =
      (H.edgesCut Y).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [B, mem_union, mem_inter, Coset.Multigraph.edgesCut,
        mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · by_cases huA : H.u e ∈ A
          · exact Or.inl ⟨Or.inl ⟨hu, hv⟩, Or.inl ⟨huA, fun h => hv (hAY h)⟩⟩
          · exact Or.inr ⟨Or.inl ⟨hu, hv⟩, Or.inl ⟨⟨hu, huA⟩, fun h => hv h.1⟩⟩
        · by_cases hvA : H.v e ∈ A
          · exact Or.inl ⟨Or.inr ⟨hu, hv⟩, Or.inr ⟨fun h => hu (hAY h), hvA⟩⟩
          · exact Or.inr ⟨Or.inr ⟨hu, hv⟩, Or.inr ⟨fun h => hu h.1, ⟨hv, hvA⟩⟩⟩
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [B, mem_inter, Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and,
        mem_sdiff] at h1 h2
      rcases h1.1 with ⟨huY, hvY⟩ | ⟨huY, hvY⟩
      · have huA : H.u e ∈ A := h1.2.elim (fun h => h.1) (fun h => absurd (hAY h.2) hvY)
        have huB : H.u e ∈ Y ∧ H.u e ∉ A := h2.2.elim (fun h => h.1) (fun h => absurd h.2.1 hvY)
        exact huB.2 huA
      · have hvA : H.v e ∈ A := h1.2.elim (fun h => absurd (hAY h.1) huY) (fun h => h.2)
        have hvB : H.v e ∈ Y ∧ H.v e ∉ A := h2.2.elim (fun h => absurd h.1.1 huY) (fun h => h.2)
        exact hvB.2 hvA
  have hAnu : A ≠ Finset.univ := by
    intro h
    have : (Finset.univ \ Y).card = 0 := by
      have hYeq : Y = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) (h ▸ hAY)
      rw [hYeq]; simp
    omega
  have hBnu : B ≠ Finset.univ := by
    intro h
    have hBY : B ⊆ Y := Finset.sdiff_subset
    have hYeq : Y = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) (h ▸ hBY)
    have : (Finset.univ \ Y).card = 0 := by rw [hYeq]; simp
    omega
  have hA3 : 3 ≤ (H.edgesCut A).card := h3 A hAne hAnu
  have hB3 : 3 ≤ (H.edgesCut B).card := h3 B hBne hBnu
  have hY4 : (H.edgesCut Y).card = 4 := hY.2.2
  rw [hin_eq] at hsplitB
  by_contra hlt
  push Not at hlt
  have hcin1 : (H.edgesIn Y ∩ H.edgesCut A).card = 1 := by omega
  have hAeq3 : (H.edgesCut A).card = 3 := by omega
  have hBeq3 : (H.edgesCut B).card = 3 := by omega
  have hAc : 2 ≤ (Finset.univ \ A).card := by
    have hsub : Finset.univ \ Y ⊆ Finset.univ \ A := Finset.sdiff_subset_sdiff Subset.rfl hAY
    have := Finset.card_le_card hsub; omega
  have hBc : 2 ≤ (Finset.univ \ B).card := by
    have hsub : Finset.univ \ Y ⊆ Finset.univ \ B :=
      Finset.sdiff_subset_sdiff Subset.rfl Finset.sdiff_subset
    have := Finset.card_le_card hsub; omega
  have hA1 : A.card < 2 := by
    by_contra h; push Not at h; exact hnop A ⟨h, hAc, hAeq3⟩
  have hB1 : B.card < 2 := by
    by_contra h; push Not at h; exact hnop B ⟨h, hBc, hBeq3⟩
  omega

/-- Vertex type for capping a 4-edge shore `Z` by two adjacent cap vertices:
`none` is `c₁`, `some none` is `c₂`, and `some (some ⟨z, hz⟩)` is `z ∈ Z`. -/
abbrev CapFourVert (Z : Finset V) := Option (Option {z : V // z ∈ Z})

/-- Edge type for capping a 4-edge shore `Z`:
`none` is the link `e_link` between `c₁` and `c₂`, and `some ⟨e, he⟩` is an edge of
`H.edgesIn Z ∪ H.edgesCut Z`. -/
abbrev CapFourEdge (H : Coset.Multigraph V E) (Z : Finset V) :=
  Option {e : E // e ∈ H.edgesIn Z ∪ H.edgesCut Z}

omit [Fintype V] in
/-- Helper: every edge in `H.edgesIn Z ∪ H.edgesCut Z` has at least one endpoint in `Z`. -/
lemma mem_edgesIn_union_edgesCut_iff (H : Coset.Multigraph V E) (Z : Finset V) (e : E) :
    e ∈ H.edgesIn Z ∪ H.edgesCut Z ↔ H.u e ∈ Z ∨ H.v e ∈ Z := by
  simp only [mem_union, Coset.Multigraph.edgesIn, Coset.Multigraph.edgesCut,
    mem_filter, mem_univ, true_and]
  tauto

/-- Capping a 4-edge shore `Z` with two adjacent vertices `c₁ = none` (receiving `P₁`) and
`c₂ = some none` (receiving `H.edgesCut Z \ P₁`), joined by the link edge `none`. -/
def capFourShore (H : Coset.Multigraph V E) (Z : Finset V) (P₁ : Finset E) :
    Coset.Multigraph (CapFourVert Z) (CapFourEdge H Z) where
  u
    | none => none
    | some ⟨e, he⟩ =>
      if hu : H.u e ∈ Z then some (some ⟨H.u e, hu⟩)
      else if e ∈ P₁ then none else some none
  v
    | none => some none
    | some ⟨e, he⟩ =>
      if hv : H.v e ∈ Z then some (some ⟨H.v e, hv⟩)
      else if e ∈ P₁ then none else some none
  loopless
    | none => by simp
    | some ⟨e, he⟩ => by
      have hor := (mem_edgesIn_union_edgesCut_iff H Z e).mp he
      by_cases hu : H.u e ∈ Z <;> by_cases hv : H.v e ∈ Z
      · simp [hu, hv, H.loopless e]
      · by_cases hp : e ∈ P₁ <;> simp [hu, hv, hp]
      · by_cases hp : e ∈ P₁ <;> simp [hu, hv, hp]
      · exact absurd hor (by simp [hu, hv])

/-- Lift an edge subset of `capFourShore H Z P₁` back to original edges of `H` (dropping `e_link`). -/
def liftCapFourEdges (H : Coset.Multigraph V E) (Z : Finset V)
    (F_cap : Finset (CapFourEdge H Z)) : Finset E :=
  Finset.univ.filter fun e => ∃ h : e ∈ H.edgesIn Z ∪ H.edgesCut Z, some ⟨e, h⟩ ∈ F_cap

omit [Fintype V] in
lemma mem_liftCapFourEdges (H : Coset.Multigraph V E) (Z : Finset V)
    (F_cap : Finset (CapFourEdge H Z)) (e : E) :
    e ∈ liftCapFourEdges H Z F_cap ↔ ∃ h : e ∈ H.edgesIn Z ∪ H.edgesCut Z, some ⟨e, h⟩ ∈ F_cap := by
  simp [liftCapFourEdges]

omit [Fintype V] in
lemma liftCapFourEdges_subset (H : Coset.Multigraph V E) (Z : Finset V)
    (F_cap : Finset (CapFourEdge H Z)) :
    liftCapFourEdges H Z F_cap ⊆ H.edgesIn Z ∪ H.edgesCut Z := by
  intro e he
  exact ((mem_liftCapFourEdges H Z F_cap e).mp he).1

omit [Fintype V] in
lemma liftCapFourEdges_univ (H : Coset.Multigraph V E) (Z : Finset V) :
    liftCapFourEdges H Z Finset.univ = H.edgesIn Z ∪ H.edgesCut Z := by
  ext e
  simp [liftCapFourEdges]

omit [Fintype V] in
/-- Degree of an interior vertex `z ∈ Z` in `capFourShore H Z P₁` equals its `H`-degree
in `liftCapFourEdges H Z F_cap`. -/
lemma capFourShore_deg_interior (H : Coset.Multigraph V E) (Z : Finset V) (P₁ : Finset E)
    (F_cap : Finset (CapFourEdge H Z)) (z : {z : V // z ∈ Z}) :
    (capFourShore H Z P₁).deg F_cap (some (some z)) =
      H.deg (liftCapFourEdges H Z F_cap) z.1 := by
  unfold Coset.Multigraph.deg
  symm
  refine Finset.card_bij
    (fun e he =>
      have hl := (mem_liftCapFourEdges H Z F_cap e).mp (Finset.mem_filter.mp he).1
      (some ⟨e, hl.1⟩ : CapFourEdge H Z))
    ?_ ?_ ?_
  · intro e he
    have hmem := Finset.mem_filter.mp he
    have hl := (mem_liftCapFourEdges H Z F_cap e).mp hmem.1
    refine Finset.mem_filter.mpr ⟨hl.2, ?_⟩
    rcases hmem.2 with hu | hv
    · left
      simp only [capFourShore, hu, z.2, ↓reduceDIte]
    · right
      simp only [capFourShore, hv, z.2, ↓reduceDIte]
  · intro e₁ _ e₂ _ h
    exact congrArg Subtype.val (Option.some.inj h)
  · intro ec hec
    have hmem := Finset.mem_filter.mp hec
    cases ec with
    | none =>
      simp [capFourShore] at hmem
    | some e =>
      have hinc : H.u e.1 = z.1 ∨ H.v e.1 = z.1 := by
        rcases hmem.2 with hu | hv
        · left
          dsimp only [capFourShore] at hu
          by_cases h1 : H.u e.1 ∈ Z
          · simp only [h1, ↓reduceDIte] at hu
            exact congrArg Subtype.val (Option.some.inj (Option.some.inj hu))
          · simp only [h1, ↓reduceDIte] at hu
            by_cases h2 : e.1 ∈ P₁ <;> simp [h2] at hu
        · right
          dsimp only [capFourShore] at hv
          by_cases h1 : H.v e.1 ∈ Z
          · simp only [h1, ↓reduceDIte] at hv
            exact congrArg Subtype.val (Option.some.inj (Option.some.inj hv))
          · simp only [h1, ↓reduceDIte] at hv
            by_cases h2 : e.1 ∈ P₁ <;> simp [h2] at hv
      refine ⟨e.1, Finset.mem_filter.mpr ⟨(mem_liftCapFourEdges H Z F_cap e.1).mpr ⟨e.2, hmem.1⟩, hinc⟩, rfl⟩

omit [Fintype V] in
/-- Degree of cap vertex `c₁ = none` in `capFourShore H Z P₁`. -/
lemma capFourShore_deg_c1 (H : Coset.Multigraph V E) (Z : Finset V) (P₁ : Finset E)
    (hP₁ : P₁ ⊆ H.edgesCut Z) (F_cap : Finset (CapFourEdge H Z)) :
    (capFourShore H Z P₁).deg F_cap none =
      (if (none : CapFourEdge H Z) ∈ F_cap then 1 else 0) +
        (liftCapFourEdges H Z F_cap ∩ P₁).card := by
  unfold Coset.Multigraph.deg
  let S_link := F_cap.filter fun ec : CapFourEdge H Z => ec = none
  let S_port := F_cap.filter fun ec : CapFourEdge H Z =>
    ∃ h : ec.isSome, (ec.get h).1 ∈ P₁
  have hpart : (F_cap.filter fun ec =>
      (capFourShore H Z P₁).u ec = none ∨ (capFourShore H Z P₁).v ec = none) =
      S_link ∪ S_port := by
    ext ec
    simp only [S_link, S_port, mem_union, mem_filter]
    constructor
    · rintro ⟨hec, hinc⟩
      cases ec with
      | none => exact Or.inl ⟨hec, rfl⟩
      | some e =>
        right
        refine ⟨hec, Option.isSome_some, ?_⟩
        simp only [Option.get_some]
        rcases hinc with hu | hv
        · simp only [capFourShore] at hu
          split_ifs at hu with h1 h2
          exact h2
        · simp only [capFourShore] at hv
          split_ifs at hv with h1 h2
          exact h2
    · rintro (⟨hec, rfl⟩ | ⟨hec, hs, hp⟩)
      · exact ⟨hec, Or.inl rfl⟩
      · cases ec with
        | none => simp at hs
        | some e =>
          simp only [Option.get_some] at hp
          refine ⟨hec, ?_⟩
          have hcut := hP₁ hp
          simp only [Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and] at hcut
          rcases hcut with ⟨_, hv⟩ | ⟨hu, _⟩
          · right; dsimp only [capFourShore]; simp [hv, hp]
          · left; dsimp only [capFourShore]; simp [hu, hp]
  have hdisj : Disjoint S_link S_port := by
    rw [Finset.disjoint_left]
    intro ec h1 h2
    have hnone : ec = none := (Finset.mem_filter.mp h1).2
    subst hnone
    have hs := (Finset.mem_filter.mp h2).2.1
    simp at hs
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · by_cases hn : (none : CapFourEdge H Z) ∈ F_cap
    · have : S_link = {none} := by ext ec; simp [S_link]; rintro rfl; exact hn
      rw [this, Finset.card_singleton]; simp [hn]
    · have : S_link = ∅ := by ext ec; simp [S_link]; rintro h rfl; exact hn h
      rw [this, Finset.card_empty]; simp [hn]
  · symm
    refine Finset.card_bij
      (fun e he =>
        have hl := (mem_liftCapFourEdges H Z F_cap e).mp (Finset.mem_inter.mp he).1
        (some ⟨e, hl.1⟩ : CapFourEdge H Z))
      ?_ ?_ ?_
    · intro e he
      have hm := Finset.mem_inter.mp he
      have hl := (mem_liftCapFourEdges H Z F_cap e).mp hm.1
      exact Finset.mem_filter.mpr ⟨hl.2, Option.isSome_some, hm.2⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val (Option.some.inj h)
    · intro ec hec
      have hm := Finset.mem_filter.mp hec
      cases ec with
      | none => simp at hm
      | some e =>
        exact ⟨e.1, Finset.mem_inter.mpr ⟨(mem_liftCapFourEdges H Z F_cap e.1).mpr ⟨e.2, hm.1⟩, hm.2.2⟩, rfl⟩

omit [Fintype V] in
/-- Degree of cap vertex `c₂ = some none` in `capFourShore H Z P₁`. -/
lemma capFourShore_deg_c2 (H : Coset.Multigraph V E) (Z : Finset V) (P₁ : Finset E)
    (F_cap : Finset (CapFourEdge H Z)) :
    (capFourShore H Z P₁).deg F_cap (some none) =
      (if (none : CapFourEdge H Z) ∈ F_cap then 1 else 0) +
        (liftCapFourEdges H Z F_cap ∩ (H.edgesCut Z \ P₁)).card := by
  unfold Coset.Multigraph.deg
  let S_link := F_cap.filter fun ec : CapFourEdge H Z => ec = none
  let S_port := F_cap.filter fun ec : CapFourEdge H Z =>
    ∃ h : ec.isSome, (ec.get h).1 ∈ H.edgesCut Z \ P₁
  have hpart : (F_cap.filter fun ec =>
      (capFourShore H Z P₁).u ec = some none ∨ (capFourShore H Z P₁).v ec = some none) =
      S_link ∪ S_port := by
    ext ec
    simp only [S_link, S_port, mem_union, mem_filter]
    constructor
    · rintro ⟨hec, hinc⟩
      cases ec with
      | none => exact Or.inl ⟨hec, rfl⟩
      | some e =>
        right
        refine ⟨hec, Option.isSome_some, Finset.mem_sdiff.mpr ?_⟩
        simp only [Option.get_some]
        have hor := (mem_edgesIn_union_edgesCut_iff H Z e.1).mp e.2
        rcases hinc with hu | hv
        · dsimp only [capFourShore] at hu
          by_cases h1 : H.u e.1 ∈ Z
          · simp [h1] at hu
          · simp only [h1, ↓reduceDIte] at hu
            by_cases h2 : e.1 ∈ P₁
            · simp [h2] at hu
            · refine ⟨?_, h2⟩
              rw [mem_edgesCut_iff]
              exact Or.inr ⟨h1, hor.resolve_left h1⟩
        · dsimp only [capFourShore] at hv
          by_cases h1 : H.v e.1 ∈ Z
          · simp [h1] at hv
          · simp only [h1, ↓reduceDIte] at hv
            by_cases h2 : e.1 ∈ P₁
            · simp [h2] at hv
            · refine ⟨?_, h2⟩
              rw [mem_edgesCut_iff]
              exact Or.inl ⟨hor.resolve_right h1, h1⟩
    · rintro (⟨hec, rfl⟩ | ⟨hec, hs, hp⟩)
      · exact ⟨hec, Or.inr rfl⟩
      · cases ec with
        | none => simp at hs
        | some e =>
          simp only [Option.get_some] at hp
          refine ⟨hec, ?_⟩
          have hsd := Finset.mem_sdiff.mp hp
          have hcut := hsd.1
          rw [mem_edgesCut_iff] at hcut
          rcases hcut with ⟨_, hv⟩ | ⟨hu, _⟩
          · right; dsimp only [capFourShore]; simp [hv, hsd.2]
          · left; dsimp only [capFourShore]; simp [hu, hsd.2]
  have hdisj : Disjoint S_link S_port := by
    rw [Finset.disjoint_left]
    intro ec h1 h2
    have hnone : ec = none := (Finset.mem_filter.mp h1).2
    subst hnone
    have hs := (Finset.mem_filter.mp h2).2.1
    simp at hs
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · by_cases hn : (none : CapFourEdge H Z) ∈ F_cap
    · have : S_link = {none} := by ext ec; simp [S_link]; rintro rfl; exact hn
      rw [this, Finset.card_singleton]; simp [hn]
    · have : S_link = ∅ := by ext ec; simp [S_link]; rintro h rfl; exact hn h
      rw [this, Finset.card_empty]; simp [hn]
  · symm
    refine Finset.card_bij
      (fun e he =>
        have hl := (mem_liftCapFourEdges H Z F_cap e).mp (Finset.mem_inter.mp he).1
        (some ⟨e, hl.1⟩ : CapFourEdge H Z))
      ?_ ?_ ?_
    · intro e he
      have hm := Finset.mem_inter.mp he
      have hl := (mem_liftCapFourEdges H Z F_cap e).mp hm.1
      exact Finset.mem_filter.mpr ⟨hl.2, Option.isSome_some, hm.2⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val (Option.some.inj h)
    · intro ec hec
      have hm := Finset.mem_filter.mp hec
      cases ec with
      | none => simp at hm
      | some e =>
        exact ⟨e.1, Finset.mem_inter.mpr ⟨(mem_liftCapFourEdges H Z F_cap e.1).mpr ⟨e.2, hm.1⟩, hm.2.2⟩, rfl⟩

omit [Fintype V] in
/-- `capFourShore H Z P₁` is 3-regular whenever `H` is 3-regular and `P₁` splits the 4-cut 2+2. -/
lemma capFourShore_regular (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    (Z : Finset V) (hcut4 : (H.edgesCut Z).card = 4)
    (P₁ : Finset E) (hP₁sub : P₁ ⊆ H.edgesCut Z) (hP₁card : P₁.card = 2) :
    IsRegular (capFourShore H Z P₁) 3 := by
  intro w
  cases w with
  | none =>
    rw [capFourShore_deg_c1 H Z P₁ hP₁sub Finset.univ, liftCapFourEdges_univ]
    have hsub : P₁ ⊆ H.edgesIn Z ∪ H.edgesCut Z := hP₁sub.trans Finset.subset_union_right
    rw [Finset.inter_eq_right.mpr hsub, hP₁card]
    simp
  | some w' =>
    cases w' with
    | none =>
      rw [capFourShore_deg_c2 H Z P₁ Finset.univ, liftCapFourEdges_univ]
      have hsub : H.edgesCut Z \ P₁ ⊆ H.edgesIn Z ∪ H.edgesCut Z :=
        Finset.sdiff_subset.trans Finset.subset_union_right
      rw [Finset.inter_eq_right.mpr hsub, Finset.card_sdiff_of_subset hP₁sub, hcut4, hP₁card]
      simp
    | some z =>
      rw [capFourShore_deg_interior H Z P₁ Finset.univ z, liftCapFourEdges_univ]
      have hdeg : H.deg (H.edgesIn Z ∪ H.edgesCut Z) z.1 = H.deg Finset.univ z.1 := by
        unfold Coset.Multigraph.deg
        congr 1; ext e
        simp only [mem_filter, mem_univ, true_and, mem_edgesIn_union_edgesCut_iff]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          rcases h with hu | hv
          · exact Or.inl (hu ▸ z.2)
          · exact Or.inr (hv ▸ z.2)
      rw [hdeg, hreg z.1]

/-- `capFourShore H Z P₁` is 3-edge-connected for any large 4-edge shore `Z` in a 3-EC cubic
multigraph with no proper 3-edge cut. -/
lemma capFourShore_threeEC (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    (h3 : IsKEdgeConnected H 3) (hnop : ∀ S : Finset V, ¬ IsProperThreeEdgeCut H S)
    {Z : Finset V} (hZ : IsLargeFourShore H Z)
    (P₁ : Finset E) (hP₁sub : P₁ ⊆ H.edgesCut Z) (hP₁card : P₁.card = 2) :
    IsKEdgeConnected (capFourShore H Z P₁) 3 := by
  intro K hKne hKnu
  -- WLOG assume c₁ = none ∈ K (by replacing K with univ \ K if needed)
  suffices hmain : ∀ K : Finset (CapFourVert Z), K.Nonempty → K ≠ Finset.univ →
      (none : CapFourVert Z) ∈ K → 3 ≤ ((capFourShore H Z P₁).edgesCut K).card by
    by_cases hc1 : (none : CapFourVert Z) ∈ K
    · exact hmain K hKne hKnu hc1
    · rw [← BlockGluing.edgesCut_compl]
      have hne' : (Finset.univ \ K).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        exact hKnu (Finset.Subset.antisymm (Finset.subset_univ _) h)
      have hnu' : Finset.univ \ K ≠ Finset.univ := by
        intro h
        obtain ⟨x, hx⟩ := hKne
        have : x ∈ Finset.univ \ K := by rw [h]; exact Finset.mem_univ x
        exact (Finset.mem_sdiff.mp this).2 hx
      exact hmain (Finset.univ \ K) hne' hnu' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc1⟩)
  intro K hKne hKnu hc1
  let A : Finset V := Z.filter fun z => ∃ h : z ∈ Z, (some (some ⟨z, h⟩) : CapFourVert Z) ∈ K
  have hAZ : A ⊆ Z := Finset.filter_subset _ Z
  have hA_iff : ∀ z : {z : V // z ∈ Z}, z.1 ∈ A ↔ (some (some z) : CapFourVert Z) ∈ K := by
    intro z
    simp only [A, mem_filter]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨z.2, z.2, h⟩⟩
  by_cases hc2 : (some none : CapFourVert Z) ∈ K
  · -- Case 1: Both c₁ and c₂ are in K
    by_cases hAempty : A = ∅
    · -- K = {c₁, c₂}: all 4 edges of H.edgesCut Z cross K
      have hcard4 : 4 ≤ ((capFourShore H Z P₁).edgesCut K).card := by
        have hsub : (H.edgesCut Z).card ≤ ((capFourShore H Z P₁).edgesCut K).card := by
          refine Finset.card_le_card_of_injOn
            (fun e => if h : e ∈ H.edgesIn Z ∪ H.edgesCut Z then some ⟨e, h⟩ else none)
            ?_ ?_
          · intro e he
            have he' : e ∈ H.edgesCut Z := he
            have hmem : e ∈ H.edgesIn Z ∪ H.edgesCut Z := Finset.mem_union_right _ he'
            change (if h : e ∈ H.edgesIn Z ∪ H.edgesCut Z then some ⟨e, h⟩ else none) ∈
              (capFourShore H Z P₁).edgesCut K
            simp only [hmem, ↓reduceDIte]
            rw [mem_edgesCut_iff]
            rw [mem_edgesCut_iff] at he'
            rcases he' with ⟨huZ, hvZ⟩ | ⟨huZ, hvZ⟩
            · have huK : (some (some ⟨H.u e, huZ⟩) : CapFourVert Z) ∉ K := by
                intro h
                have : H.u e ∈ A := (hA_iff ⟨H.u e, huZ⟩).mpr h
                rw [hAempty] at this; exact Finset.notMem_empty _ this
              right
              refine ⟨by dsimp only [capFourShore]; simp only [huZ, ↓reduceDIte]; exact huK, ?_⟩
              dsimp only [capFourShore]; simp only [hvZ, ↓reduceDIte]
              by_cases hp : e ∈ P₁ <;> simp [hp, hc1, hc2]
            · have hvK : (some (some ⟨H.v e, hvZ⟩) : CapFourVert Z) ∉ K := by
                intro h
                have : H.v e ∈ A := (hA_iff ⟨H.v e, hvZ⟩).mpr h
                rw [hAempty] at this; exact Finset.notMem_empty _ this
              left
              refine ⟨?_, by dsimp only [capFourShore]; simp only [hvZ, ↓reduceDIte]; exact hvK⟩
              dsimp only [capFourShore]; simp only [huZ, ↓reduceDIte]
              by_cases hp : e ∈ P₁ <;> simp [hp, hc1, hc2]
          · intro e₁ h1 e₂ h2 heq
            have hm1 : e₁ ∈ H.edgesIn Z ∪ H.edgesCut Z := Finset.mem_union_right _ h1
            have hm2 : e₂ ∈ H.edgesIn Z ∪ H.edgesCut Z := Finset.mem_union_right _ h2
            simp only [hm1, hm2, ↓reduceDIte] at heq
            exact congrArg Subtype.val (Option.some.inj heq)
        have hZ4 : (H.edgesCut Z).card = 4 := hZ.2.2
        omega
      omega
    · -- A is nonempty; let B = Z \ A. B must be nonempty else K = univ!
      let B : Finset V := Z \ A
      have hBne : B.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        apply hKnu
        ext w
        simp only [mem_univ, iff_true]
        cases w with
        | none => exact hc1
        | some w' =>
          cases w' with
          | none => exact hc2
          | some z => exact (hA_iff z).mp (h z.2)
      have hBnu : B ≠ Finset.univ := by
        intro h
        have hZeq : Z = Finset.univ :=
          Finset.Subset.antisymm (Finset.subset_univ _) (h ▸ Finset.sdiff_subset)
        have : (Finset.univ \ Z).card = 0 := by rw [hZeq]; simp
        have := hZ.2.1; omega
      -- Every edge of H.edgesCut B lifts to an edge of (capFourShore H Z P₁).edgesCut K!
      have hcutB : 3 ≤ (H.edgesCut B).card := h3 B hBne hBnu
      have hle : (H.edgesCut B).card ≤ ((capFourShore H Z P₁).edgesCut K).card := by
        refine Finset.card_le_card_of_injOn
          (fun e => if h : e ∈ H.edgesIn Z ∪ H.edgesCut Z then some ⟨e, h⟩ else none)
          ?_ ?_
        · intro e he
          have he' : e ∈ H.edgesCut B := he
          rw [mem_edgesCut_iff] at he'
          have hmem : e ∈ H.edgesIn Z ∪ H.edgesCut Z := by
            rw [mem_edgesIn_union_edgesCut_iff]
            rcases he' with ⟨huB, _⟩ | ⟨_, hvB⟩
            · exact Or.inl (Finset.mem_sdiff.mp huB).1
            · exact Or.inr (Finset.mem_sdiff.mp hvB).1
          change (if h : e ∈ H.edgesIn Z ∪ H.edgesCut Z then some ⟨e, h⟩ else none) ∈
            (capFourShore H Z P₁).edgesCut K
          simp only [hmem, ↓reduceDIte]
          rw [mem_edgesCut_iff]
          rcases he' with ⟨huB, hvB⟩ | ⟨huB, hvB⟩
          · have huZ : H.u e ∈ Z := (Finset.mem_sdiff.mp huB).1
            have huA : H.u e ∉ A := (Finset.mem_sdiff.mp huB).2
            have huK : (capFourShore H Z P₁).u (some ⟨e, hmem⟩) ∉ K := by
              dsimp only [capFourShore]; simp only [huZ, ↓reduceDIte]
              exact fun h => huA ((hA_iff ⟨H.u e, huZ⟩).mpr h)
            have hvK : (capFourShore H Z P₁).v (some ⟨e, hmem⟩) ∈ K := by
              dsimp only [capFourShore]
              by_cases hvZ : H.v e ∈ Z
              · simp only [hvZ, ↓reduceDIte]
                have hvA : H.v e ∈ A := by
                  by_contra hna; exact hvB (Finset.mem_sdiff.mpr ⟨hvZ, hna⟩)
                exact (hA_iff ⟨H.v e, hvZ⟩).mp hvA
              · simp only [hvZ, ↓reduceDIte]
                by_cases hp : e ∈ P₁ <;> simp [hp, hc1, hc2]
            exact Or.inr ⟨huK, hvK⟩
          · have hvZ : H.v e ∈ Z := (Finset.mem_sdiff.mp hvB).1
            have hvA : H.v e ∉ A := (Finset.mem_sdiff.mp hvB).2
            have hvK : (capFourShore H Z P₁).v (some ⟨e, hmem⟩) ∉ K := by
              dsimp only [capFourShore]; simp only [hvZ, ↓reduceDIte]
              exact fun h => hvA ((hA_iff ⟨H.v e, hvZ⟩).mpr h)
            have huK : (capFourShore H Z P₁).u (some ⟨e, hmem⟩) ∈ K := by
              dsimp only [capFourShore]
              by_cases huZ : H.u e ∈ Z
              · simp only [huZ, ↓reduceDIte]
                have huA : H.u e ∈ A := by
                  by_contra hna; exact huB (Finset.mem_sdiff.mpr ⟨huZ, hna⟩)
                exact (hA_iff ⟨H.u e, huZ⟩).mp huA
              · simp only [huZ, ↓reduceDIte]
                by_cases hp : e ∈ P₁ <;> simp [hp, hc1, hc2]
            exact Or.inl ⟨huK, hvK⟩
        · intro e₁ h1 e₂ h2 heq
          have he1 : e₁ ∈ H.edgesCut B := h1
          have he2 : e₂ ∈ H.edgesCut B := h2
          have hm1 : e₁ ∈ H.edgesIn Z ∪ H.edgesCut Z := by
            rw [mem_edgesIn_union_edgesCut_iff]
            simp only [Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and] at he1
            rcases he1 with ⟨hu, _⟩ | ⟨_, hv⟩
            · exact Or.inl (Finset.mem_sdiff.mp hu).1
            · exact Or.inr (Finset.mem_sdiff.mp hv).1
          have hm2 : e₂ ∈ H.edgesIn Z ∪ H.edgesCut Z := by
            rw [mem_edgesIn_union_edgesCut_iff]
            simp only [Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and] at he2
            rcases he2 with ⟨hu, _⟩ | ⟨_, hv⟩
            · exact Or.inl (Finset.mem_sdiff.mp hu).1
            · exact Or.inr (Finset.mem_sdiff.mp hv).1
          simp only [hm1, hm2, ↓reduceDIte] at heq
          exact congrArg Subtype.val (Option.some.inj heq)
      omega
  · -- Case 2: c₁ ∈ K, c₂ ∉ K (so e_link = none crosses K!)
    have hlink : (none : CapFourEdge H Z) ∈ (capFourShore H Z P₁).edgesCut K := by
      rw [mem_edgesCut_iff]
      exact Or.inl ⟨hc1, hc2⟩
    by_cases hAempty : A = ∅
    · -- K = {c₁}: cut equals incident edges of c₁, which has size 3!
      have hKeq : K = {none} := by
        ext w
        simp only [mem_singleton]
        constructor
        · intro hw
          cases w with
          | none => rfl
          | some w' =>
            cases w' with
            | none => exact absurd hw hc2
            | some z =>
              have : z.1 ∈ A := (hA_iff z).mpr hw
              rw [hAempty] at this; exact absurd this (Finset.notMem_empty _)
        · rintro rfl; exact hc1
      rw [hKeq]
      have hcut_deg : ((capFourShore H Z P₁).edgesCut {none}).card =
          (capFourShore H Z P₁).deg Finset.univ none := by
        unfold Coset.Multigraph.edgesCut Coset.Multigraph.deg
        congr 1; ext ec
        have hne := (capFourShore H Z P₁).loopless ec
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hmem, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> [exact ⟨hmem, Or.inl h⟩; exact ⟨hmem, Or.inr h⟩]
        · rintro ⟨hmem, h | h⟩
          · exact ⟨hmem, Or.inl ⟨h, fun h' => hne (h.trans h'.symm)⟩⟩
          · exact ⟨hmem, Or.inr ⟨fun h' => hne (h'.trans h.symm), h⟩⟩
      rw [hcut_deg, capFourShore_regular H hreg Z hZ.2.2 P₁ hP₁sub hP₁card none]
    · by_cases hAZeq : A = Z
      · -- K = univ \ {c₂}: cut equals incident edges of c₂, which has size 3!
        have hKeq : Finset.univ \ K = {some none} := by
          ext w
          simp only [mem_sdiff, mem_univ, true_and, mem_singleton]
          constructor
          · intro hw
            cases w with
            | none => exact absurd hc1 hw
            | some w' =>
              cases w' with
              | none => rfl
              | some z =>
                have hzA : z.1 ∈ A := by rw [hAZeq]; exact z.2
                have : (some (some z) : CapFourVert Z) ∈ K := (hA_iff z).mp hzA
                exact absurd this hw
          · rintro rfl; exact hc2
        have hcompl := BlockGluing.edgesCut_compl (capFourShore H Z P₁) K
        rw [← hcompl, hKeq]
        have hcut_deg : ((capFourShore H Z P₁).edgesCut {some none}).card =
            (capFourShore H Z P₁).deg Finset.univ (some none) := by
          unfold Coset.Multigraph.edgesCut Coset.Multigraph.deg
          congr 1; ext ec
          have hne := (capFourShore H Z P₁).loopless ec
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hmem, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> [exact ⟨hmem, Or.inl h⟩; exact ⟨hmem, Or.inr h⟩]
          · rintro ⟨hmem, h | h⟩
            · exact ⟨hmem, Or.inl ⟨h, fun h' => hne (h.trans h'.symm)⟩⟩
            · exact ⟨hmem, Or.inr ⟨fun h' => hne (h'.trans h.symm), h⟩⟩
        rw [hcut_deg, capFourShore_regular H hreg Z hZ.2.2 P₁ hP₁sub hP₁card (some none)]
      · -- A is nonempty and proper in Z: ≥ 2 internal edges plus e_link = ≥ 3!
        have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hAempty
        have hbr := largeFourShore_internal_bridgeless H hreg h3 hnop hZ hAZ hAne hAZeq
        let Sin := (H.edgesIn Z ∩ H.edgesCut A).attach.image
          (fun e => (some ⟨e.1, Finset.mem_union_left _ (Finset.mem_inter.mp e.2).1⟩ : CapFourEdge H Z))
        have hSin_card : Sin.card = (H.edgesIn Z ∩ H.edgesCut A).card := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_attach
          · intro x y h
            dsimp only at h
            have h1 := Option.some.inj h
            exact Subtype.ext (congrArg (Subtype.val : {e : E // e ∈ H.edgesIn Z ∪ H.edgesCut Z} → E) h1)
        have hSin_sub : Sin ⊆ (capFourShore H Z P₁).edgesCut K := by
          intro ec hec
          rcases Finset.mem_image.mp hec with ⟨⟨e, he⟩, _, rfl⟩
          have hm := Finset.mem_inter.mp he
          have hin := hm.1
          have hcutA := hm.2
          simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and] at hin
          rw [mem_edgesCut_iff] at hcutA ⊢
          dsimp only [capFourShore]
          simp only [hin.1, hin.2, ↓reduceDIte]
          rcases hcutA with ⟨huA, hvA⟩ | ⟨huA, hvA⟩
          · exact Or.inl ⟨(hA_iff ⟨H.u e, hin.1⟩).mp huA, fun h => hvA ((hA_iff ⟨H.v e, hin.2⟩).mpr h)⟩
          · exact Or.inr ⟨fun h => huA ((hA_iff ⟨H.u e, hin.1⟩).mpr h), (hA_iff ⟨H.v e, hin.2⟩).mp hvA⟩
        have hnone_not : (none : CapFourEdge H Z) ∉ Sin := by
          simp [Sin]
        have hins_sub : insert (none : CapFourEdge H Z) Sin ⊆ (capFourShore H Z P₁).edgesCut K :=
          Finset.insert_subset_iff.mpr ⟨hlink, hSin_sub⟩
        have hcard := Finset.card_le_card hins_sub
        rw [Finset.card_insert_of_notMem hnone_not, hSin_card] at hcard
        omega

/-- Capping a large 4-edge shore `Z` strictly decreases the number of vertices. -/
lemma capFourShore_card_lt (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    {Z : Finset V} (hZ : IsLargeFourShore H Z) :
    Fintype.card (CapFourVert Z) < Fintype.card V := by
  have hge4 := largeFourShore_card_ge_four H hreg hZ
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_coe]
  have hsum : Z.card + (Finset.univ \ Z).card = Fintype.card V := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ]
    have := Finset.card_le_univ Z; omega
  omega

/-- Finite combinatorial lemma on `Fin 4`: any symmetric irreflexive relation where every vertex
has a neighbor avoiding any specified other vertex contains a 4-cycle. -/
lemma exists_four_cycle_fin4 (R : Fin 4 → Fin 4 → Prop)
    (_hirr : ∀ i, ¬ R i i) (hsym : ∀ i j, R i j → R j i)
    (hdeg : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 4, k ≠ i ∧ k ≠ j ∧ R i k) :
    ∃ (a b c d : Fin 4),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      R a b ∧ R b c ∧ R c d ∧ R d a := by
  -- Every vertex has degree ≥ 2 in K₄, so there are at least 2 distinct neighbors of 0.
  obtain ⟨x, hx0, _, h0x⟩ := hdeg 0 1 (by decide)
  obtain ⟨y, hy0, hyx, h0y⟩ := hdeg 0 x hx0.symm
  -- Let z be the unique 4th vertex of Fin 4 distinct from 0, x, y
  have hexz : ∃ z : Fin 4, z ≠ 0 ∧ z ≠ x ∧ z ≠ y := by
    fin_cases x <;> fin_cases y <;> first | contradiction | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
  obtain ⟨z, hz0, hzx, hzy⟩ := hexz
  -- Check if z is adjacent to both x and y
  by_cases hxz : R x z
  · by_cases hyz : R y z
    · exact ⟨0, x, z, y, hx0.symm, hz0.symm, hy0.symm, hzx.symm, hyx.symm, hzy, h0x, hxz, hsym y z hyz, hsym 0 y h0y⟩
    · -- z is not adjacent to y, so by hdeg z x, z is adj to 0!
      obtain ⟨w1, hw1z, hw1x, hzw1⟩ := hdeg z x hzx
      have hw10 : w1 = 0 := by
        fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w1 <;>
          first | rfl | contradiction | exact absurd (hsym _ _ hzw1) hyz
      subst hw10
      -- Also y must have a neighbor other than 0, which cannot be z, so it must be x!
      obtain ⟨w2, hw2y, hw20, hyw2⟩ := hdeg y 0 hy0
      have hw2x : w2 = x := by
        fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w2 <;>
          first | rfl | contradiction
      rw [hw2x] at hyw2
      exact ⟨0, y, x, z, hy0.symm, hx0.symm, hz0.symm, hyx, hzy.symm, hzx.symm, h0y, hyw2, hxz, hzw1⟩
  · -- x is not adjacent to z: then z must be adjacent to BOTH 0 and y, and x must be adjacent to y!
    obtain ⟨w1, hw1x, hw10, hxw1⟩ := hdeg x 0 hx0
    have hw1y : w1 = y := by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w1 <;>
        first | rfl | contradiction
    rw [hw1y] at hxw1
    obtain ⟨w2, hw2z, hw20, hzw2⟩ := hdeg z 0 hz0
    have hw2y : w2 = y := by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w2 <;>
        first | rfl | contradiction | exact absurd (hsym _ _ hzw2) hxz
    rw [hw2y] at hzw2
    obtain ⟨w3, hw3z, hw3y, hzw3⟩ := hdeg z y hzy
    have hw30 : w3 = 0 := by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w3 <;>
        first | rfl | contradiction | exact absurd (hsym _ _ hzw3) hxz
    rw [hw30] at hzw3
    exact ⟨0, x, y, z, hx0.symm, hy0.symm, hz0.symm, hyx.symm, hzx.symm, hzy.symm, h0x, hxw1, hsym _ _ hzw2, hzw3⟩

/-- Realizability of a pair `{e₁, e₂}` of cut edges on shore `Y`: there is an edge subset
`F_Y ⊆ edgesIn Y ∪ edgesCut Y` with exact degree 2 at every `y ∈ Y` and cut trace `{e₁, e₂}`. -/
def RealizesTwoPorts (H : Coset.Multigraph V E) (Y : Finset V) (e₁ e₂ : E) : Prop :=
  ∃ F_Y : Finset E, F_Y ⊆ H.edgesIn Y ∪ H.edgesCut Y ∧
    (∀ y ∈ Y, H.deg F_Y y = 2) ∧ F_Y ∩ H.edgesCut Y = {e₁, e₂}

/-- For any two distinct cut edges `e₁, e₂ ∈ H.edgesCut Y` of a large 4-edge shore `Y`,
there is a third cut edge `e₃ ∈ H.edgesCut Y` (`e₃ ≠ e₁`, `e₃ ≠ e₂`) such that
`RealizesTwoPorts H Y e₁ e₃`. -/
lemma four_port_realizable_step (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    (h3 : IsKEdgeConnected H 3) (hnop : ∀ S : Finset V, ¬ IsProperThreeEdgeCut H S)
    {Y : Finset V} (hY : IsLargeFourShore H Y)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edgesCut Y) (he₂ : e₂ ∈ H.edgesCut Y) (hne : e₁ ≠ e₂) :
    ∃ e₃ ∈ H.edgesCut Y, e₃ ≠ e₁ ∧ e₃ ≠ e₂ ∧ RealizesTwoPorts H Y e₁ e₃ := by
  let P₁ : Finset E := {e₁, e₂}
  have hP₁sub : P₁ ⊆ H.edgesCut Y := by
    intro e he; simp only [P₁, mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption
  have hP₁card : P₁.card = 2 := Finset.card_pair hne
  let Hcap := capFourShore H Y P₁
  have hcap_reg : IsRegular Hcap 3 := capFourShore_regular H hreg Y hY.2.2 P₁ hP₁sub hP₁card
  have hcap_3ec : IsKEdgeConnected Hcap 3 := capFourShore_threeEC H hreg h3 hnop hY P₁ hP₁sub hP₁card
  let e₂_cap : CapFourEdge H Y := some ⟨e₂, Finset.mem_union_right _ he₂⟩
  obtain ⟨F_cap, hF2, he₂_not⟩ := exists_twoFactor_omit_edge Hcap hcap_reg
    (three_edge_connected_connected hcap_3ec) (isKEdgeConnected_mono (by omega) hcap_3ec) e₂_cap
  let F_Y : Finset E := liftCapFourEdges H Y F_cap
  have hdeg_c1 : (if (none : CapFourEdge H Y) ∈ F_cap then 1 else 0) + (F_Y ∩ P₁).card = 2 := by
    have h1 := capFourShore_deg_c1 H Y P₁ hP₁sub F_cap
    have h2 : (capFourShore H Y P₁).deg F_cap none = 2 := hF2 none
    change (capFourShore H Y P₁).deg F_cap none =
      (if (none : CapFourEdge H Y) ∈ F_cap then 1 else 0) + (F_Y ∩ P₁).card at h1
    omega
  have hdeg_c2 : (if (none : CapFourEdge H Y) ∈ F_cap then 1 else 0) +
      (F_Y ∩ (H.edgesCut Y \ P₁)).card = 2 := by
    have h1 := capFourShore_deg_c2 H Y P₁ F_cap
    have h2 : (capFourShore H Y P₁).deg F_cap (some none) = 2 := hF2 (some none)
    change (capFourShore H Y P₁).deg F_cap (some none) =
      (if (none : CapFourEdge H Y) ∈ F_cap then 1 else 0) + (F_Y ∩ (H.edgesCut Y \ P₁)).card at h1
    omega
  have he₂_notFY : e₂ ∉ F_Y := by
    intro h
    obtain ⟨hmem, hcap_mem⟩ := (mem_liftCapFourEdges H Y F_cap e₂).mp h
    exact he₂_not hcap_mem
  have hP1_inter_le : (F_Y ∩ P₁).card ≤ 1 := by
    have hsub : F_Y ∩ P₁ ⊆ {e₁} := by
      intro e he
      have hm := Finset.mem_inter.mp he
      simp only [P₁, mem_insert, mem_singleton] at hm ⊢
      rcases hm.2 with rfl | rfl
      · rfl
      · exact absurd hm.1 he₂_notFY
    calc (F_Y ∩ P₁).card ≤ ({e₁} : Finset E).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton e₁
  -- Since deg(c₁) = 2 = (if none ∈ F_cap then 1 else 0) + |F_Y ∩ P₁| and |F_Y ∩ P₁| ≤ 1,
  -- we MUST have none ∈ F_cap and |F_Y ∩ P₁| = 1 (hence e₁ ∈ F_Y)!
  have hlink_in : (none : CapFourEdge H Y) ∈ F_cap := by
    by_contra h
    simp only [h, ↓reduceIte, zero_add] at hdeg_c1
    omega
  simp only [hlink_in, ↓reduceIte] at hdeg_c1 hdeg_c2
  have hP1_card1 : (F_Y ∩ P₁).card = 1 := by omega
  have hP2_card1 : (F_Y ∩ (H.edgesCut Y \ P₁)).card = 1 := by omega
  have he₁_inFY : e₁ ∈ F_Y := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (F_Y ∩ P₁).card)
    have hm := Finset.mem_inter.mp he
    simp only [P₁, mem_insert, mem_singleton] at hm
    rcases hm.2 with rfl | rfl
    · exact hm.1
    · exact absurd hm.1 he₂_notFY
  obtain ⟨e₃, he₃_eq⟩ := Finset.card_eq_one.mp hP2_card1
  have he₃_mem : e₃ ∈ F_Y ∩ (H.edgesCut Y \ P₁) := by rw [he₃_eq]; simp
  have he₃_FY : e₃ ∈ F_Y := (Finset.mem_inter.mp he₃_mem).1
  have he₃_cut : e₃ ∈ H.edgesCut Y := (Finset.mem_sdiff.mp (Finset.mem_inter.mp he₃_mem).2).1
  have he₃_notP1 : e₃ ∉ P₁ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp he₃_mem).2).2
  have he₃_ne1 : e₃ ≠ e₁ := fun h => he₃_notP1 (by simp [P₁, h])
  have he₃_ne2 : e₃ ≠ e₂ := fun h => he₃_notP1 (by simp [P₁, h])
  refine ⟨e₃, he₃_cut, he₃_ne1, he₃_ne2, F_Y, liftCapFourEdges_subset H Y F_cap, ?_, ?_⟩
  · intro y hy
    rw [← capFourShore_deg_interior H Y P₁ F_cap ⟨y, hy⟩]
    exact hF2 (some (some ⟨y, hy⟩))
  · ext e
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨heFY, heCut⟩
      by_cases hp : e ∈ P₁
      · simp only [P₁, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Or.inl rfl
        · exact absurd heFY he₂_notFY
      · have hmem2 : e ∈ F_Y ∩ (H.edgesCut Y \ P₁) :=
          Finset.mem_inter.mpr ⟨heFY, Finset.mem_sdiff.mpr ⟨heCut, hp⟩⟩
        rw [he₃_eq, Finset.mem_singleton] at hmem2
        exact Or.inr hmem2
    · rintro (rfl | rfl)
      · exact ⟨he₁_inFY, he₁⟩
      · exact ⟨he₃_FY, he₃_cut⟩

/-- Realizability of ALL four cut edges on a large 4-edge shore `Y`: there exists
`F_Y ⊆ edgesIn Y ∪ edgesCut Y` with degree 2 on `Y` and `F_Y ∩ edgesCut Y = edgesCut Y`. -/
lemma four_port_realize_all_four (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    (h3 : IsKEdgeConnected H 3) (hnop : ∀ S : Finset V, ¬ IsProperThreeEdgeCut H S)
    {Y : Finset V} (hY : IsLargeFourShore H Y) :
    ∃ F_Y : Finset E, F_Y ⊆ H.edgesIn Y ∪ H.edgesCut Y ∧
      (∀ y ∈ Y, H.deg F_Y y = 2) ∧ F_Y ∩ H.edgesCut Y = H.edgesCut Y := by
  have hY4 : (H.edgesCut Y).card = 4 := hY.2.2
  obtain ⟨P₁, hP₁sub, hP₁card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ (H.edgesCut Y).card)
  let Hcap := capFourShore H Y P₁
  have hcap_reg : IsRegular Hcap 3 := capFourShore_regular H hreg Y hY4 P₁ hP₁sub hP₁card
  have hcap_3ec : IsKEdgeConnected Hcap 3 := capFourShore_threeEC H hreg h3 hnop hY P₁ hP₁sub hP₁card
  obtain ⟨F_cap, hF2, hlink_not⟩ := exists_twoFactor_omit_edge Hcap hcap_reg
    (three_edge_connected_connected hcap_3ec) (isKEdgeConnected_mono (by omega) hcap_3ec) none
  let F_Y : Finset E := liftCapFourEdges H Y F_cap
  have hdeg_c1 : (F_Y ∩ P₁).card = 2 := by
    have h1 := capFourShore_deg_c1 H Y P₁ hP₁sub F_cap
    have h2 : (capFourShore H Y P₁).deg F_cap none = 2 := hF2 none
    simp only [hlink_not, ↓reduceIte, zero_add] at h1
    change (capFourShore H Y P₁).deg F_cap none = (F_Y ∩ P₁).card at h1
    omega
  have hdeg_c2 : (F_Y ∩ (H.edgesCut Y \ P₁)).card = 2 := by
    have h1 := capFourShore_deg_c2 H Y P₁ F_cap
    have h2 : (capFourShore H Y P₁).deg F_cap (some none) = 2 := hF2 (some none)
    simp only [hlink_not, ↓reduceIte, zero_add] at h1
    change (capFourShore H Y P₁).deg F_cap (some none) = (F_Y ∩ (H.edgesCut Y \ P₁)).card at h1
    omega
  have hP1_eq : F_Y ∩ P₁ = P₁ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hP2_eq : F_Y ∩ (H.edgesCut Y \ P₁) = H.edgesCut Y \ P₁ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [Finset.card_sdiff_of_subset hP₁sub, hY4, hP₁card]; omega)
  refine ⟨F_Y, liftCapFourEdges_subset H Y F_cap, ?_, ?_⟩
  · intro y hy
    rw [← capFourShore_deg_interior H Y P₁ F_cap ⟨y, hy⟩]
    exact hF2 (some (some ⟨y, hy⟩))
  · ext e
    simp only [mem_inter, and_iff_right_iff_imp]
    intro heCut
    by_cases hp : e ∈ P₁
    · have : e ∈ F_Y ∩ P₁ := hP1_eq.symm ▸ hp
      exact (Finset.mem_inter.mp this).1
    · have : e ∈ F_Y ∩ (H.edgesCut Y \ P₁) := hP2_eq.symm ▸ Finset.mem_sdiff.mpr ⟨heCut, hp⟩
      exact (Finset.mem_inter.mp this).1

/-- Structure of a 4-vertex large 4-edge shore `Y`: `H[Y]` is an induced 4-cycle
`y₀ - y₁ - y₂ - y₃ - y₀` with internal edges `c₀, c₁, c₂, c₃ ∈ H.edgesIn Y` and
one distinct port edge `p i ∈ H.edgesCut Y` attached to each `y i`. -/
lemma four_vertex_shore_is_square (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    (h3 : IsKEdgeConnected H 3) (hnop : ∀ S : Finset V, ¬ IsProperThreeEdgeCut H S)
    {Y : Finset V} (hY : IsLargeFourShore H Y) (hY4 : Y.card = 4) :
    ∃ (y : Fin 4 → V) (c : Fin 4 → E) (p : Fin 4 → E),
      Function.Injective y ∧
      Finset.univ.image y = Y ∧
      (∀ i : Fin 4, c i ∈ H.edgesIn Y ∧
        ((H.u (c i) = y i ∧ H.v (c i) = y (i + 1)) ∨
         (H.u (c i) = y (i + 1) ∧ H.v (c i) = y i))) ∧
      Function.Injective p ∧
      Finset.univ.image p = H.edgesCut Y ∧
      (∀ i : Fin 4, H.u (p i) = y i ∨ H.v (p i) = y i) := by
  have hge4 := largeFourShore_card_ge_four H hreg hY
  have hV8 : 4 ≤ Fintype.card V := by
    have hsum : Y.card + (Finset.univ \ Y).card = Fintype.card V := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_univ]
      have := Finset.card_le_univ Y; omega
    omega
  have hsimp : Reduction.IsSimple H := isSimple_of_threeEC_card_ge_four H hreg h3 hV8
  -- Each y ∈ Y has exact degree 1 in H.edgesCut Y and exact degree 2 in H.edgesIn Y
  have hdeg_cut1 : ∀ v ∈ Y, H.deg (H.edgesCut Y) v = 1 := by
    have hle1 : ∀ v ∈ Y, H.deg (H.edgesCut Y) v ≤ 1 :=
      fun v hv => largeFourShore_cut_deg_le_one H hreg h3 hnop hY v hv
    have hsum : ∑ v ∈ Y, H.deg (H.edgesCut Y) v = 4 := by
      have h := sum_deg_eq_two_mul_inter_edgesIn_add_inter_edgesCut H (H.edgesCut Y) Y
      have hdisj : H.edgesCut Y ∩ H.edgesIn Y = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (H.disjoint_edgesIn_edgesCut Y).symm
      rw [hdisj, Finset.card_empty, Finset.inter_self, hY.2.2] at h
      omega
    intro v hv
    by_contra hne1
    have h0 : H.deg (H.edgesCut Y) v = 0 := by have := hle1 v hv; omega
    have hlt : ∑ w ∈ Y, H.deg (H.edgesCut Y) w ≤ Y.card - 1 := by
      rw [← Finset.add_sum_erase _ _ hv, h0, zero_add]
      calc ∑ w ∈ Y.erase v, H.deg (H.edgesCut Y) w
          ≤ ∑ _w ∈ Y.erase v, 1 := Finset.sum_le_sum fun w hw => hle1 w (Finset.mem_of_mem_erase hw)
        _ = (Y.erase v).card := by simp
        _ = Y.card - 1 := Finset.card_erase_of_mem hv
    omega
  have hdeg_in2 : ∀ v ∈ Y, H.deg (H.edgesIn Y) v = 2 := by
    intro v hv
    have hsum : H.deg (H.edgesIn Y) v + H.deg (H.edgesCut Y) v = H.deg Finset.univ v := by
      unfold Coset.Multigraph.deg
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [mem_union, mem_filter, mem_univ, true_and, Coset.Multigraph.edgesIn,
          Coset.Multigraph.edgesCut]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h
          rcases h with rfl | rfl
          · by_cases hv2 : H.v e ∈ Y
            · exact Or.inl ⟨⟨hv, hv2⟩, Or.inl rfl⟩
            · exact Or.inr ⟨Or.inl ⟨hv, hv2⟩, Or.inl rfl⟩
          · by_cases hu2 : H.u e ∈ Y
            · exact Or.inl ⟨⟨hu2, hv⟩, Or.inr rfl⟩
            · exact Or.inr ⟨Or.inr ⟨hu2, hv⟩, Or.inr rfl⟩
      · exact (H.disjoint_edgesIn_edgesCut Y).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h3v := hreg v
    have h1v := hdeg_cut1 v hv
    omega
  -- Helper: given v ∈ Y and e ∈ edgesIn Y incident to v, get its other endpoint in Y
  let otherEnd : V → E → V := fun v e => if H.u e = v then H.v e else H.u e
  have hother_spec : ∀ v ∈ Y, ∀ e ∈ H.edgesIn Y, (H.u e = v ∨ H.v e = v) →
      otherEnd v e ∈ Y ∧ otherEnd v e ≠ v ∧
      ((H.u e = v ∧ H.v e = otherEnd v e) ∨ (H.u e = otherEnd v e ∧ H.v e = v)) := by
    intro v _ e he hinc
    have hin : H.u e ∈ Y ∧ H.v e ∈ Y := by
      simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and] at he; exact he
    have hne := H.loopless e
    rcases hinc with hu | hv
    · refine ⟨by simp [otherEnd, hu, hin.2], by dsimp [otherEnd]; simp only [hu, ↓reduceIte]; exact fun h => hne (hu.trans h.symm),
        Or.inl ⟨hu, by simp [otherEnd, hu]⟩⟩
    · have hne' : H.u e ≠ v := fun h => hne (h.trans hv.symm)
      refine ⟨by simp [otherEnd, hne', hin.1], by simp [otherEnd, hne'],
        Or.inr ⟨by simp [otherEnd, hne'], hv⟩⟩
  -- Pick y0 ∈ Y and its two distinct internal edges c0, c3 leading to distinct y1, y3 ∈ Y
  obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  have hcard0 : ((H.edgesIn Y).filter fun e => H.u e = y0 ∨ H.v e = y0).card = 2 := hdeg_in2 y0 hy0
  obtain ⟨c0, c3, hc03, hfilt0⟩ := Finset.card_eq_two.mp hcard0
  have hc0_mem : c0 ∈ (H.edgesIn Y).filter fun e => H.u e = y0 ∨ H.v e = y0 := by rw [hfilt0]; simp
  have hc3_mem : c3 ∈ (H.edgesIn Y).filter fun e => H.u e = y0 ∨ H.v e = y0 := by rw [hfilt0]; simp
  let y1 := otherEnd y0 c0
  let y3 := otherEnd y0 c3
  have hy1_spec := hother_spec y0 hy0 c0 (Finset.mem_filter.mp hc0_mem).1 (Finset.mem_filter.mp hc0_mem).2
  have hy3_spec := hother_spec y0 hy0 c3 (Finset.mem_filter.mp hc3_mem).1 (Finset.mem_filter.mp hc3_mem).2
  have hy13 : y1 ≠ y3 := by
    intro heq
    apply hc03
    apply hsimp c0 c3
    rcases hy1_spec.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hy3_spec.2.2 with ⟨h3', h4'⟩ | ⟨h3', h4'⟩
    · exact Or.inl ⟨h1.trans h3'.symm, h2.trans (heq.trans h4'.symm)⟩
    · exact Or.inr ⟨h1.trans h4'.symm, h2.trans (heq.trans h3'.symm)⟩
    · exact Or.inr ⟨h1.trans (heq.trans h4'.symm), h2.trans h3'.symm⟩
    · exact Or.inl ⟨h1.trans (heq.trans h3'.symm), h2.trans h4'.symm⟩
  -- Find the unique 4th vertex y2 ∈ Y \ {y0, y1, y3}
  have hsub3 : ({y0, y1, y3} : Finset V) ⊆ Y := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hy0
    · exact hy1_spec.1
    · exact hy3_spec.1
  have hy1_ne0 : y1 ≠ y0 := hy1_spec.2.1
  have hy3_ne0 : y3 ≠ y0 := hy3_spec.2.1
  have hcard3 : ({y0, y1, y3} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hy1_ne0, Ne.symm hy3_ne0]),
        Finset.card_pair hy13]
  have hcard_rem : (Y \ ({y0, y1, y3} : Finset V)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub3, hY4, hcard3]
  obtain ⟨y2, hy2_eq⟩ := Finset.card_eq_one.mp hcard_rem
  have hy2_mem : y2 ∈ Y \ ({y0, y1, y3} : Finset V) := by rw [hy2_eq]; simp
  have hy2 : y2 ∈ Y := (Finset.mem_sdiff.mp hy2_mem).1
  have hy2_ne : y2 ≠ y0 ∧ y2 ≠ y1 ∧ y2 ≠ y3 := by
    have hnot := (Finset.mem_sdiff.mp hy2_mem).2
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact ⟨hnot.1, hnot.2.1, hnot.2.2⟩
  -- Now look at the 2 internal edges incident to y2: neither can go to y0!
  have hcard2 : ((H.edgesIn Y).filter fun e => H.u e = y2 ∨ H.v e = y2).card = 2 := hdeg_in2 y2 hy2
  obtain ⟨d1, d2, hd12, hfilt2⟩ := Finset.card_eq_two.mp hcard2
  have hd1_mem : d1 ∈ (H.edgesIn Y).filter fun e => H.u e = y2 ∨ H.v e = y2 := by rw [hfilt2]; simp
  have hd2_mem : d2 ∈ (H.edgesIn Y).filter fun e => H.u e = y2 ∨ H.v e = y2 := by rw [hfilt2]; simp
  have hnot_y0 : ∀ e ∈ H.edgesIn Y, (H.u e = y2 ∨ H.v e = y2) → otherEnd y2 e ≠ y0 := by
    intro e he hinc h0
    have hsp := hother_spec y2 hy2 e he hinc
    rw [h0] at hsp
    have he0 : e ∈ (H.edgesIn Y).filter fun e => H.u e = y0 ∨ H.v e = y0 := by
      refine Finset.mem_filter.mpr ⟨he, ?_⟩
      rcases hsp.2.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact Or.inr h; exact Or.inl h]
    rw [hfilt0, Finset.mem_insert, Finset.mem_singleton] at he0
    rcases he0 with rfl | rfl
    · rcases hy1_spec.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc with hu | hv
      · exact hy2_ne.1 (hu.symm.trans h1)
      · exact hy2_ne.2.1 (hv.symm.trans h2)
      · exact hy2_ne.2.1 (hu.symm.trans h1)
      · exact hy2_ne.1 (hv.symm.trans h2)
    · rcases hy3_spec.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc with hu | hv
      · exact hy2_ne.1 (hu.symm.trans h1)
      · exact hy2_ne.2.2 (hv.symm.trans h2)
      · exact hy2_ne.2.2 (hu.symm.trans h1)
      · exact hy2_ne.1 (hv.symm.trans h2)
  have hY_eq4 : Y = {y0, y1, y2, y3} := by
    ext v
    by_cases hv3 : v ∈ ({y0, y1, y3} : Finset V)
    · simp only [mem_insert, mem_singleton] at hv3 ⊢
      rcases hv3 with rfl | rfl | rfl
      · exact ⟨fun _ => Or.inl rfl, fun _ => hy0⟩
      · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hy1_spec.1⟩
      · exact ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ => hy3_spec.1⟩
    · constructor
      · intro hvY
        have : v ∈ Y \ ({y0, y1, y3} : Finset V) := Finset.mem_sdiff.mpr ⟨hvY, hv3⟩
        rw [hy2_eq, Finset.mem_singleton] at this
        simp [this]
      · intro hv4
        simp only [mem_insert, mem_singleton] at hv4 hv3
        rcases hv4 with rfl | rfl | rfl | rfl
        · exact hy0
        · exact hy1_spec.1
        · exact hy2
        · exact hy3_spec.1
  have hd1_sp := hother_spec y2 hy2 d1 (Finset.mem_filter.mp hd1_mem).1 (Finset.mem_filter.mp hd1_mem).2
  have hd2_sp := hother_spec y2 hy2 d2 (Finset.mem_filter.mp hd2_mem).1 (Finset.mem_filter.mp hd2_mem).2
  have hd_ne : otherEnd y2 d1 ≠ otherEnd y2 d2 := by
    intro heq
    apply hd12
    apply hsimp d1 d2
    rcases hd1_sp.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hd2_sp.2.2 with ⟨h3', h4'⟩ | ⟨h3', h4'⟩
    · exact Or.inl ⟨h1.trans h3'.symm, h2.trans (heq.trans h4'.symm)⟩
    · exact Or.inr ⟨h1.trans h4'.symm, h2.trans (heq.trans h3'.symm)⟩
    · exact Or.inr ⟨h1.trans (heq.trans h4'.symm), h2.trans h3'.symm⟩
    · exact Or.inl ⟨h1.trans (heq.trans h3'.symm), h2.trans h4'.symm⟩
  have hd1_13 : otherEnd y2 d1 = y1 ∨ otherEnd y2 d1 = y3 := by
    have hm : otherEnd y2 d1 ∈ Y := hd1_sp.1
    rw [hY_eq4] at hm
    simp only [mem_insert, mem_singleton] at hm
    have hne0 := hnot_y0 d1 (Finset.mem_filter.mp hd1_mem).1 (Finset.mem_filter.mp hd1_mem).2
    have hne2 := hd1_sp.2.1
    rcases hm with h | h | h | h
    · exact absurd h hne0
    · exact Or.inl h
    · exact absurd h hne2
    · exact Or.inr h
  have hd2_13 : otherEnd y2 d2 = y1 ∨ otherEnd y2 d2 = y3 := by
    have hm : otherEnd y2 d2 ∈ Y := hd2_sp.1
    rw [hY_eq4] at hm
    simp only [mem_insert, mem_singleton] at hm
    have hne0 := hnot_y0 d2 (Finset.mem_filter.mp hd2_mem).1 (Finset.mem_filter.mp hd2_mem).2
    have hne2 := hd2_sp.2.1
    rcases hm with h | h | h | h
    · exact absurd h hne0
    · exact Or.inl h
    · exact absurd h hne2
    · exact Or.inr h
  -- Assign c1 (between y1 and y2) and c2 (between y2 and y3)
  let c1 : E := if otherEnd y2 d1 = y1 then d1 else d2
  let c2 : E := if otherEnd y2 d1 = y1 then d2 else d1
  have hc1_spec : c1 ∈ H.edgesIn Y ∧ ((H.u c1 = y1 ∧ H.v c1 = y2) ∨ (H.u c1 = y2 ∧ H.v c1 = y1)) := by
    by_cases h : otherEnd y2 d1 = y1
    · simp only [c1, h, ↓reduceIte]
      refine ⟨(Finset.mem_filter.mp hd1_mem).1, ?_⟩
      rcases hd1_sp.2.2 with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨a, b.trans h⟩
      · exact Or.inl ⟨a.trans h, b⟩
    · simp only [c1, h, ↓reduceIte]
      have h2 : otherEnd y2 d2 = y1 := by
        have h13 : otherEnd y2 d1 = y3 := hd1_13.resolve_left h
        rcases hd2_13 with h' | h'
        · exact h'
        · exact absurd (h13.trans h'.symm) hd_ne
      refine ⟨(Finset.mem_filter.mp hd2_mem).1, ?_⟩
      rcases hd2_sp.2.2 with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨a, b.trans h2⟩
      · exact Or.inl ⟨a.trans h2, b⟩
  have hc2_spec : c2 ∈ H.edgesIn Y ∧ ((H.u c2 = y2 ∧ H.v c2 = y3) ∨ (H.u c2 = y3 ∧ H.v c2 = y2)) := by
    by_cases h : otherEnd y2 d1 = y1
    · simp only [c2, h, ↓reduceIte]
      have h2 : otherEnd y2 d2 = y3 := by
        rcases hd2_13 with h' | h'
        · exact absurd (h.trans h'.symm) hd_ne
        · exact h'
      refine ⟨(Finset.mem_filter.mp hd2_mem).1, ?_⟩
      rcases hd2_sp.2.2 with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, b.trans h2⟩
      · exact Or.inr ⟨a.trans h2, b⟩
    · simp only [c2, h, ↓reduceIte]
      have h1 : otherEnd y2 d1 = y3 := hd1_13.resolve_left h
      refine ⟨(Finset.mem_filter.mp hd1_mem).1, ?_⟩
      rcases hd1_sp.2.2 with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, b.trans h1⟩
      · exact Or.inr ⟨a.trans h1, b⟩
  -- Define y : Fin 4 → V and c : Fin 4 → E
  let y : Fin 4 → V := ![y0, y1, y2, y3]
  let c : Fin 4 → E := ![c0, c1, c2, c3]
  have hy_inj : Function.Injective y := by
    intro i j hij
    have h01 : y0 ≠ y1 := hy1_ne0.symm
    have h02 : y0 ≠ y2 := hy2_ne.1.symm
    have h03 : y0 ≠ y3 := hy3_ne0.symm
    have h12 : y1 ≠ y2 := hy2_ne.2.1.symm
    have h23 : y2 ≠ y3 := hy2_ne.2.2
    fin_cases i <;> fin_cases j <;> change _ = _ at hij
    · rfl
    · exact absurd hij h01
    · exact absurd hij h02
    · exact absurd hij h03
    · exact absurd hij.symm h01
    · rfl
    · exact absurd hij h12
    · exact absurd hij hy13
    · exact absurd hij.symm h02
    · exact absurd hij.symm h12
    · rfl
    · exact absurd hij h23
    · exact absurd hij.symm h03
    · exact absurd hij.symm hy13
    · exact absurd hij.symm h23
    · rfl
  have hy_img : Finset.univ.image y = Y := by
    rw [hY_eq4]
    ext v
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [y]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  -- For each i : Fin 4, choose the unique port edge p i ∈ H.edgesCut Y incident to y i
  have hex_port : ∀ i : Fin 4, ∃ e ∈ H.edgesCut Y, H.u e = y i ∨ H.v e = y i := by
    intro i
    have hyi : y i ∈ Y := hy_img ▸ Finset.mem_image_of_mem y (Finset.mem_univ i)
    have hpos : 0 < ((H.edgesCut Y).filter fun e => H.u e = y i ∨ H.v e = y i).card := by
      have := hdeg_cut1 (y i) hyi; unfold Coset.Multigraph.deg at this; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  choose p hp_cut hp_inc using hex_port
  have hp_inj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hyij : y i ≠ y j := fun h => hne (hy_inj h)
    have hcut := hp_cut i
    simp only [Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and] at hcut
    have hi := hp_inc i
    have hj := hij ▸ hp_inc j
    have hyi : y i ∈ Y := hy_img ▸ Finset.mem_image_of_mem y (Finset.mem_univ i)
    have hyj : y j ∈ Y := hy_img ▸ Finset.mem_image_of_mem y (Finset.mem_univ j)
    rcases hi with hu | hv <;> rcases hj with hu' | hv'
    · exact hyij (hu.symm.trans hu')
    · rcases hcut with ⟨_, hnv⟩ | ⟨hnu, _⟩
      · exact hnv (hv' ▸ hyj)
      · exact hnu (hu ▸ hyi)
    · rcases hcut with ⟨_, hnv⟩ | ⟨hnu, _⟩
      · exact hnv (hv ▸ hyi)
      · exact hnu (hu' ▸ hyj)
    · exact hyij (hv.symm.trans hv')
  have hp_img : Finset.univ.image p = H.edgesCut Y := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact hp_cut i
    · rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin, hY.2.2]
  refine ⟨y, c, p, hy_inj, hy_img, ?_, hp_inj, hp_img, hp_inc⟩
  intro i
  fin_cases i
  · exact ⟨(Finset.mem_filter.mp hc0_mem).1, hy1_spec.2.2⟩
  · exact hc1_spec
  · exact hc2_spec
  · refine ⟨(Finset.mem_filter.mp hc3_mem).1, ?_⟩
    rcases hy3_spec.2.2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr ⟨a, b⟩
    · exact Or.inl ⟨a, b⟩

end FourShoreCapping

/-! ## Section 4: Prescribed Factor Meeting All 3-Edge and 4-Edge Cuts (Lemma 8.2) -/

section PrescribedFactorMain

/-- Auxiliary lemma: in a 2-factor `F` on `H`, removing a single edge `e ∈ F` keeps its two
endpoints reachable from each other in `F.erase e`. -/
lemma reachable_erase_of_isTwoFactor
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : Coset.Multigraph V E) {F : Finset E} (hF : IsTwoFactor H F)
    {e : E} (he : e ∈ F) :
    (H.toSimpleGraph (F.erase e)).Reachable (H.u e) (H.v e) := by
  classical
  let C : Finset V := Finset.univ.filter fun w => (H.toSimpleGraph (F.erase e)).Reachable (H.u e) w
  have huC : H.u e ∈ C := by simp [C]
  have hcut0 : (F.erase e ∩ H.edgesCut C).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    have hm := Finset.mem_inter.mp hf
    have hcut := (mem_edgesCut_iff H C f).mp hm.2
    rcases hcut with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hr : (H.toSimpleGraph (F.erase e)).Reachable (H.u e) (H.u f) := (Finset.mem_filter.mp hu).2
      have hadj : (H.toSimpleGraph (F.erase e)).Adj (H.u f) (H.v f) :=
        ⟨f, hm.1, Or.inl ⟨rfl, rfl⟩⟩
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.trans hadj.reachable⟩)
    · have hr : (H.toSimpleGraph (F.erase e)).Reachable (H.u e) (H.v f) := (Finset.mem_filter.mp hv).2
      have hadj : (H.toSimpleGraph (F.erase e)).Adj (H.v f) (H.u f) :=
        ⟨f, hm.1, Or.inr ⟨rfl, rfl⟩⟩
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.trans hadj.reachable⟩)
  have hsum_even : Even (∑ w ∈ C, H.deg (F.erase e) w) := by
    have hhs := sum_deg_eq_two_mul_inter_edgesIn_add_inter_edgesCut H (F.erase e) C
    rw [hcut0, add_zero] at hhs
    exact ⟨(F.erase e ∩ H.edgesIn C).card, by omega⟩
  have hdeg_erase : ∀ w : V, H.deg (F.erase e) w =
      if w = H.u e ∨ w = H.v e then 1 else 2 := by
    intro w
    have hFw : H.deg F w = 2 := hF w
    unfold Coset.Multigraph.deg at hFw ⊢
    by_cases hw : w = H.u e ∨ w = H.v e
    · simp only [hw, ↓reduceIte]
      have hinc : H.u e = w ∨ H.v e = w := by rcases hw with rfl | rfl <;> simp
      have he_mem : e ∈ F.filter (fun f => H.u f = w ∨ H.v f = w) :=
        Finset.mem_filter.mpr ⟨he, hinc⟩
      have heq : (F.erase e).filter (fun f => H.u f = w ∨ H.v f = w) =
          (F.filter (fun f => H.u f = w ∨ H.v f = w)).erase e := by
        ext f; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq, Finset.card_erase_of_mem he_mem, hFw]
    · simp only [hw, ↓reduceIte]
      have hnot : ¬ (H.u e = w ∨ H.v e = w) := by
        rintro (h | h) <;> exact hw (by simp [h])
      have heq : (F.erase e).filter (fun f => H.u f = w ∨ H.v f = w) =
          F.filter (fun f => H.u f = w ∨ H.v f = w) := by
        ext f; simp only [mem_filter, mem_erase]
        constructor
        · exact fun ⟨⟨_, hf⟩, h⟩ => ⟨hf, h⟩
        · intro ⟨hf, h⟩; exact ⟨⟨fun hfe => hnot (hfe ▸ h), hf⟩, h⟩
      rw [heq, hFw]
  by_contra hvnot
  have hvC : H.v e ∉ C := by simp [C, hvnot]
  have hsum_odd : Odd (∑ w ∈ C, H.deg (F.erase e) w) := by
    rw [← Finset.add_sum_erase _ _ huC, hdeg_erase (H.u e)]
    simp only [true_or, ↓reduceIte]
    have hrest : ∑ w ∈ C.erase (H.u e), H.deg (F.erase e) w = 2 * (C.erase (H.u e)).card := by
      calc ∑ w ∈ C.erase (H.u e), H.deg (F.erase e) w
          = ∑ _w ∈ C.erase (H.u e), 2 := by
            refine Finset.sum_congr rfl fun w hw => ?_
            rw [hdeg_erase w]
            have hnw : ¬ (w = H.u e ∨ w = H.v e) := by
              rintro (rfl | rfl)
              · exact (Finset.mem_erase.mp hw).1 rfl
              · exact hvC (Finset.mem_of_mem_erase hw)
            simp [hnw]
        _ = 2 * (C.erase (H.u e)).card := by simp [mul_comm]
    rw [hrest]
    exact ⟨(C.erase (H.u e)).card, by omega⟩
  exact (Nat.not_even_iff_odd.mpr hsum_odd) hsum_even

/-- Gluing two block 2-factors meeting all 3- and 4-edge cuts across a proper 3-edge cut `S`
produces a 2-factor of `H` meeting all 3- and 4-edge cuts. -/
lemma glueEdges_twoFactor_meetsThreeFourCuts
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : Coset.Multigraph V E) (_hreg : IsRegular H 3)
    {S : Finset V} (hS : IsProperThreeEdgeCut H S)
    {F₁ : Finset (H.crossEdge (leftProj S))} {F₂ : Finset (H.crossEdge (rightProj S))}
    (hF₁ : IsTwoFactor (leftBlock H S) F₁) (hF₂ : IsTwoFactor (rightBlock H S) F₂)
    (hM₁ : MeetsThreeFourCuts (leftBlock H S) F₁) (hM₂ : MeetsThreeFourCuts (rightBlock H S) F₂)
    (hmatch : MatchingCut H S F₁ F₂) :
    IsTwoFactor H (glueEdges H S F₁ F₂) ∧ MeetsThreeFourCuts H (glueEdges H S F₁ F₂) := by
  classical
  let F := glueEdges H S F₁ F₂
  have ⟨hp1, hp2⟩ := proj_glueEdges_eq hmatch
  -- First verify IsTwoFactor H F
  have hF2 : IsTwoFactor H F := by
    intro v
    by_cases hv : v ∈ S
    · have hdeg := H.deg_projEdges_eq_card_inter_edgesCut (leftProj S) F (some ⟨v, hv⟩)
      rw [hp1] at hdeg
      have hfib : (Finset.univ.filter fun x => leftProj S x = some ⟨v, hv⟩) = {v} := by
        ext x; rw [Finset.mem_filter]
        simp only [mem_univ, true_and, mem_singleton, leftProj]
        by_cases hx : x ∈ S
        · simp [hx, Subtype.ext_iff]
        · simp only [hx, ↓reduceDIte, reduceCtorEq]
          exact ⟨False.elim, fun h => absurd (h ▸ hv) hx⟩
      rw [hfib] at hdeg
      have hinter : F ∩ H.edgesCut {v} = F.filter fun e => H.u e = v ∨ H.v e = v := by
        ext e; simp only [mem_inter, mem_edgesCut_iff, mem_filter, mem_singleton]
        have hne := H.loopless e
        constructor
        · rintro ⟨he, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> [exact ⟨he, Or.inl h⟩; exact ⟨he, Or.inr h⟩]
        · rintro ⟨he, h | h⟩
          · exact ⟨he, Or.inl ⟨h, fun h' => hne (h.trans h'.symm)⟩⟩
          · exact ⟨he, Or.inr ⟨fun h' => hne (h'.trans h.symm), h⟩⟩
      rw [hinter] at hdeg
      change H.deg F v = 2
      unfold Coset.Multigraph.deg
      rw [← hdeg]
      exact hF₁ (some ⟨v, hv⟩)
    · have hdeg := H.deg_projEdges_eq_card_inter_edgesCut (rightProj S) F (some ⟨v, hv⟩)
      rw [hp2] at hdeg
      have hfib : (Finset.univ.filter fun x => rightProj S x = some ⟨v, hv⟩) = {v} := by
        ext x; rw [Finset.mem_filter]
        simp only [mem_univ, true_and, mem_singleton, rightProj]
        by_cases hx : x ∉ S
        · simp [hx, Subtype.ext_iff]
        · simp only [hx, ↓reduceDIte, reduceCtorEq]
          exact ⟨False.elim, fun h => absurd (h ▸ hv) hx⟩
      rw [hfib] at hdeg
      have hinter : F ∩ H.edgesCut {v} = F.filter fun e => H.u e = v ∨ H.v e = v := by
        ext e; simp only [mem_inter, mem_edgesCut_iff, mem_filter, mem_singleton]
        have hne := H.loopless e
        constructor
        · rintro ⟨he, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> [exact ⟨he, Or.inl h⟩; exact ⟨he, Or.inr h⟩]
        · rintro ⟨he, h | h⟩
          · exact ⟨he, Or.inl ⟨h, fun h' => hne (h.trans h'.symm)⟩⟩
          · exact ⟨he, Or.inr ⟨fun h' => hne (h'.trans h.symm), h⟩⟩
      rw [hinter] at hdeg
      change H.deg F v = 2
      unfold Coset.Multigraph.deg
      rw [← hdeg]
      exact hF₂ (some ⟨v, hv⟩)
  refine ⟨hF2, ?_⟩
  -- Next verify MeetsThreeFourCuts H F
  -- Find the 2 cut edges in F and the unique omitted cut edge e_miss
  have hcutF_card : (F ∩ H.edgesCut S).card = 2 := by
    have hdeg := H.deg_projEdges_eq_card_inter_edgesCut (leftProj S) F none
    rw [hp1] at hdeg
    have hfib : (Finset.univ.filter fun x => leftProj S x = none) = Finset.univ \ S := by
      ext x; simp [leftProj]
    rw [hfib, BlockGluing.edgesCut_compl] at hdeg
    have h2 : (leftBlock H S).deg F₁ none = 2 := hF₁ none
    change (leftBlock H S).deg F₁ none = (F ∩ H.edgesCut S).card at hdeg
    omega
  obtain ⟨f₁, f₂, hf12, hf_eq⟩ := Finset.card_eq_two.mp hcutF_card
  have hf1_mem : f₁ ∈ F ∩ H.edgesCut S := by rw [hf_eq]; simp
  have hf2_mem : f₂ ∈ F ∩ H.edgesCut S := by rw [hf_eq]; simp
  have hmiss_card : (H.edgesCut S \ (F ∩ H.edgesCut S)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hS.2.2, hcutF_card]
  obtain ⟨e_miss, hemiss_eq⟩ := Finset.card_eq_one.mp hmiss_card
  have hemiss_mem : e_miss ∈ H.edgesCut S \ (F ∩ H.edgesCut S) := by rw [hemiss_eq]; simp
  have hemiss_notF : e_miss ∉ F := fun h =>
    (Finset.mem_sdiff.mp hemiss_mem).2 (Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hemiss_mem).1⟩)
  -- Key fact: all 4 endpoints of f₁, f₂ are mutually reachable in (H, F)!
  -- Because in (B₂, F₂), none has degree 2 incident to f₁, f₂; hence the two (V\S)-endpoints
  -- are reachable in F₂ - none, which lifts to (H, F)!
  have hF2_cos : F₂ ∈ (rightBlock H S).coset ∅ := by
    simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and]
    ext w; simp [Coset.Multigraph.mem_boundary, hF₂ w]
  have hf1_in_F2 : ∃ h, (⟨f₁, h⟩ : H.crossEdge (rightProj S)) ∈ F₂ := by
    have h2 := (mem_edgesCut_cross_both (Finset.mem_inter.mp hf1_mem).2).2
    refine ⟨h2, ?_⟩
    rw [← hp2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hf1_mem).1⟩
  have hf2_in_F2 : ∃ h, (⟨f₂, h⟩ : H.crossEdge (rightProj S)) ∈ F₂ := by
    have h2 := (mem_edgesCut_cross_both (Finset.mem_inter.mp hf2_mem).2).2
    refine ⟨h2, ?_⟩
    rw [← hp2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hf2_mem).1⟩
  obtain ⟨hcr1, hf1_F2⟩ := hf1_in_F2
  obtain ⟨hcr2, hf2_F2⟩ := hf2_in_F2
  -- Get the (V \ S)-endpoints b₁, b₂ of f₁, f₂
  let endOut : E → V := fun e => if H.u e ∈ S then H.v e else H.u e
  have hendOut_notS : ∀ e ∈ H.edgesCut S, endOut e ∉ S := by
    intro e he
    rw [mem_edgesCut_iff] at he
    rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [endOut, hu, hv]
  have hendOut_adj : ∀ (e : E) (he : e ∈ H.edgesCut S),
      (rightBlock H S).u ⟨e, (mem_edgesCut_cross_both he).2⟩ = none ∧
        (rightBlock H S).v ⟨e, (mem_edgesCut_cross_both he).2⟩ = some ⟨endOut e, hendOut_notS e he⟩ ∨
      (rightBlock H S).v ⟨e, (mem_edgesCut_cross_both he).2⟩ = none ∧
        (rightBlock H S).u ⟨e, (mem_edgesCut_cross_both he).2⟩ = some ⟨endOut e, hendOut_notS e he⟩ := by
    intro e he
    rw [mem_edgesCut_iff] at he
    rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · left; simp [rightBlock, Coset.Multigraph.quotientGraph, rightProj, endOut, hu, hv]
    · right; simp [rightBlock, Coset.Multigraph.quotientGraph, rightProj, endOut, hu, hv]
  have hb12_reach : (H.toSimpleGraph F).Reachable
      (endOut f₁) (endOut f₂) := by
    let b₁ : Option {x : V // x ∉ S} := some ⟨endOut f₁, hendOut_notS f₁ (Finset.mem_inter.mp hf1_mem).2⟩
    let b₂ : Option {x : V // x ∉ S} := some ⟨endOut f₂, hendOut_notS f₂ (Finset.mem_inter.mp hf2_mem).2⟩
    have hf12_sub : (⟨f₁, hcr1⟩ : H.crossEdge (rightProj S)) ≠ ⟨f₂, hcr2⟩ :=
      fun h => hf12 (congrArg Subtype.val h)
    have hinc_none : F₂.filter (fun e => (rightBlock H S).u e = none ∨ (rightBlock H S).v e = none) =
        {⟨f₁, hcr1⟩, ⟨f₂, hcr2⟩} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · refine Finset.mem_filter.mpr ⟨hf1_F2, ?_⟩
          rcases hendOut_adj f₁ (Finset.mem_inter.mp hf1_mem).2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h1
        · refine Finset.mem_filter.mpr ⟨hf2_F2, ?_⟩
          rcases hendOut_adj f₂ (Finset.mem_inter.mp hf2_mem).2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h1
      · have hdeg2 : (rightBlock H S).deg F₂ none = 2 := hF₂ none
        unfold Coset.Multigraph.deg at hdeg2
        rw [hdeg2, Finset.card_pair hf12_sub]
    have hp1_eq : ({(rightBlock H S).u ⟨f₁, hcr1⟩, (rightBlock H S).v ⟨f₁, hcr1⟩} :
        Finset (Option {x : V // x ∉ S})) = {none, b₁} := by
      rcases hendOut_adj f₁ (Finset.mem_inter.mp hf1_mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Finset.pair_comm]
    have hp2_eq : ({(rightBlock H S).u ⟨f₂, hcr2⟩, (rightBlock H S).v ⟨f₂, hcr2⟩} :
        Finset (Option {x : V // x ∉ S})) = {none, b₂} := by
      rcases hendOut_adj f₂ (Finset.mem_inter.mp hf2_mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Finset.pair_comm]
    have hdel_reach := BlockGluing.deg_two_neighbors_reachable_in_del (rightBlock H S)
      none hF2_cos hf12_sub hinc_none (by simp [b₁]) (by simp [b₂]) hp1_eq hp2_eq
    have hlift := BlockGluing.lift_reach_rightDel (G := H) (S := S) (A := F) (hp2 ▸ hdel_reach)
    exact hlift
  have hf12_all_reach : (H.toSimpleGraph F).Reachable (H.u f₁) (H.u f₂) ∧
      (H.toSimpleGraph F).Reachable (H.u f₁) (H.v f₁) ∧
      (H.toSimpleGraph F).Reachable (H.u f₂) (H.v f₂) := by
    have hr1 : (H.toSimpleGraph F).Reachable (H.u f₁) (H.v f₁) :=
      SimpleGraph.Adj.reachable ⟨f₁, (Finset.mem_inter.mp hf1_mem).1, Or.inl ⟨rfl, rfl⟩⟩
    have hr2 : (H.toSimpleGraph F).Reachable (H.u f₂) (H.v f₂) :=
      SimpleGraph.Adj.reachable ⟨f₂, (Finset.mem_inter.mp hf2_mem).1, Or.inl ⟨rfl, rfl⟩⟩
    have he1 : (H.toSimpleGraph F).Reachable (H.u f₁) (endOut f₁) := by
      dsimp only [endOut]; split_ifs; exact hr1; exact SimpleGraph.Reachable.refl _
    have he2 : (H.toSimpleGraph F).Reachable (endOut f₂) (H.u f₂) := by
      dsimp only [endOut]; split_ifs; exact hr2.symm; exact SimpleGraph.Reachable.refl _
    exact ⟨(he1.trans hb12_reach).trans he2, hr1, hr2⟩
  -- Now prove MeetsThreeFourCuts H F by contradiction!
  intro K hKne hKnu hK4
  by_contra hmiss
  rw [Finset.not_nonempty_iff_eq_empty] at hmiss
  -- WLOG H.u f₁ ∉ K (by complementing K if needed)
  suffices hcontra : ∀ K : Finset V, K.Nonempty → K ≠ Finset.univ →
      (H.edgesCut K).card ≤ 4 → F ∩ H.edgesCut K = ∅ → H.u f₁ ∉ K → False by
    by_cases huf1 : H.u f₁ ∈ K
    · have hne' : (Finset.univ \ K).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        exact hKnu (Finset.Subset.antisymm (Finset.subset_univ _) h)
      have hnu' : Finset.univ \ K ≠ Finset.univ := by
        intro h
        obtain ⟨x, hx⟩ := hKne
        have : x ∈ Finset.univ \ K := by rw [h]; exact Finset.mem_univ x
        exact (Finset.mem_sdiff.mp this).2 hx
      exact hcontra (Finset.univ \ K) hne' hnu' (by rwa [BlockGluing.edgesCut_compl])
        (by rwa [BlockGluing.edgesCut_compl]) (by simp [huf1])
    · exact hcontra K hKne hKnu hK4 hmiss huf1
  intro K hKne hKnu hK4 hmiss huf1
  -- None of the 4 endpoints of f₁, f₂ lie in K!
  have hnotK : H.u f₁ ∉ K ∧ H.v f₁ ∉ K ∧ H.u f₂ ∉ K ∧ H.v f₂ ∉ K := by
    have hno : ∀ w : V, (H.toSimpleGraph F).Reachable (H.u f₁) w → w ∉ K := by
      intro w hr hw
      have hne := exists_edge_in_cut_of_reachable H F K hw huf1 hr.symm
      rw [hmiss] at hne; exact Finset.not_nonempty_empty hne
    exact ⟨huf1, hno _ hf12_all_reach.2.1, hno _ hf12_all_reach.1,
      hno _ (hf12_all_reach.1.trans hf12_all_reach.2.2)⟩
  -- Define projections L₁ on leftBlock H S and L₂ on rightBlock H S, both avoiding `none`
  let L₁ : Finset (Option {x : V // x ∈ S}) :=
    Finset.univ.filter fun w => match w with | none => False | some x => x.1 ∈ K
  let L₂ : Finset (Option {x : V // x ∉ S}) :=
    Finset.univ.filter fun w => match w with | none => False | some x => x.1 ∈ K
  have hL1_nu : L₁ ≠ Finset.univ := by
    intro h; have : (none : Option {x : V // x ∈ S}) ∈ L₁ := by rw [h]; exact Finset.mem_univ _
    simp [L₁] at this
  have hL2_nu : L₂ ≠ Finset.univ := by
    intro h; have : (none : Option {x : V // x ∉ S}) ∈ L₂ := by rw [h]; exact Finset.mem_univ _
    simp [L₂] at this
  -- Every edge of (leftBlock H S).edgesCut L₁ either has underlying edge in (H.edgesIn S ∩ H.edgesCut K)
  -- or has underlying edge equal to e_miss!
  have hL1_edge : ∀ e₁ ∈ (leftBlock H S).edgesCut L₁,
      (e₁.1 ∈ H.edgesIn S ∩ H.edgesCut K) ∨ e₁.1 = e_miss := by
    intro e₁ he₁
    rw [mem_edgesCut_iff] at he₁
    have hcr := (leftProj_cross_iff H S e₁.1).mp e₁.2
    by_cases hcutS : e₁.1 ∈ H.edgesCut S
    · right
      by_contra hne_miss
      have hinF : e₁.1 ∈ F ∩ H.edgesCut S := by
        by_contra hn
        have : e₁.1 ∈ H.edgesCut S \ (F ∩ H.edgesCut S) := Finset.mem_sdiff.mpr ⟨hcutS, hn⟩
        rw [hemiss_eq, Finset.mem_singleton] at this
        exact hne_miss this
      rw [hf_eq, Finset.mem_insert, Finset.mem_singleton] at hinF
      -- Neither endpoint of f₁ or f₂ is in K, so neither endpoint in leftBlock is in L₁!
      have hboth_out : (leftBlock H S).u e₁ ∉ L₁ ∧ (leftBlock H S).v e₁ ∉ L₁ := by
        rcases hinF with h | h
        · constructor
          · simp only [L₁, mem_filter, mem_univ, true_and, leftBlock, Coset.Multigraph.quotientGraph, leftProj]
            split_ifs; exact h ▸ hnotK.1; exact id
          · simp only [L₁, mem_filter, mem_univ, true_and, leftBlock, Coset.Multigraph.quotientGraph, leftProj]
            split_ifs; exact h ▸ hnotK.2.1; exact id
        · constructor
          · simp only [L₁, mem_filter, mem_univ, true_and, leftBlock, Coset.Multigraph.quotientGraph, leftProj]
            split_ifs; exact h ▸ hnotK.2.2.1; exact id
          · simp only [L₁, mem_filter, mem_univ, true_and, leftBlock, Coset.Multigraph.quotientGraph, leftProj]
            split_ifs; exact h ▸ hnotK.2.2.2; exact id
      rcases he₁ with ⟨h, _⟩ | ⟨_, h⟩
      · exact hboth_out.1 h
      · exact hboth_out.2 h
    · left
      have hinS : H.u e₁.1 ∈ S ∧ H.v e₁.1 ∈ S := by
        rw [mem_edgesCut_iff] at hcutS
        rcases hcr with hu | hv
        · exact ⟨hu, by by_contra h; exact hcutS (Or.inl ⟨hu, h⟩)⟩
        · exact ⟨by by_contra h; exact hcutS (Or.inr ⟨h, hv⟩), hv⟩
      refine Finset.mem_inter.mpr ⟨by simp [Coset.Multigraph.edgesIn, hinS], ?_⟩
      rw [mem_edgesCut_iff]
      simp only [L₁, mem_filter, mem_univ, true_and, leftBlock, Coset.Multigraph.quotientGraph,
        leftProj, hinS.1, hinS.2, ↓reduceDIte] at he₁
      exact he₁
  have hL2_edge : ∀ e₂ ∈ (rightBlock H S).edgesCut L₂,
      (e₂.1 ∈ H.edgesOut S ∩ H.edgesCut K) ∨ e₂.1 = e_miss := by
    intro e₂ he₂
    rw [mem_edgesCut_iff] at he₂
    have hcr := (rightProj_cross_iff H S e₂.1).mp e₂.2
    by_cases hcutS : e₂.1 ∈ H.edgesCut S
    · right
      by_contra hne_miss
      have hinF : e₂.1 ∈ F ∩ H.edgesCut S := by
        by_contra hn
        have : e₂.1 ∈ H.edgesCut S \ (F ∩ H.edgesCut S) := Finset.mem_sdiff.mpr ⟨hcutS, hn⟩
        rw [hemiss_eq, Finset.mem_singleton] at this
        exact hne_miss this
      rw [hf_eq, Finset.mem_insert, Finset.mem_singleton] at hinF
      have hboth_out : (rightBlock H S).u e₂ ∉ L₂ ∧ (rightBlock H S).v e₂ ∉ L₂ := by
        rcases hinF with h | h
        · constructor
          · simp only [L₂, mem_filter, mem_univ, true_and, rightBlock, Coset.Multigraph.quotientGraph, rightProj]
            by_cases hu : H.u e₂.1 ∉ S
            · simp only [hu]; exact h ▸ hnotK.1
            · simp only [hu, ↓reduceDIte]; exact id
          · simp only [L₂, mem_filter, mem_univ, true_and, rightBlock, Coset.Multigraph.quotientGraph, rightProj]
            by_cases hv : H.v e₂.1 ∉ S
            · simp only [hv]; exact h ▸ hnotK.2.1
            · simp only [hv, ↓reduceDIte]; exact id
        · constructor
          · simp only [L₂, mem_filter, mem_univ, true_and, rightBlock, Coset.Multigraph.quotientGraph, rightProj]
            by_cases hu : H.u e₂.1 ∉ S
            · simp only [hu]; exact h ▸ hnotK.2.2.1
            · simp only [hu, ↓reduceDIte]; exact id
          · simp only [L₂, mem_filter, mem_univ, true_and, rightBlock, Coset.Multigraph.quotientGraph, rightProj]
            by_cases hv : H.v e₂.1 ∉ S
            · simp only [hv]; exact h ▸ hnotK.2.2.2
            · simp only [hv, ↓reduceDIte]; exact id
      rcases he₂ with ⟨h, _⟩ | ⟨_, h⟩
      · exact hboth_out.1 h
      · exact hboth_out.2 h
    · left
      have houtS : H.u e₂.1 ∉ S ∧ H.v e₂.1 ∉ S := by
        rw [mem_edgesCut_iff] at hcutS
        rcases hcr with hu | hv
        · exact ⟨hu, by by_contra h; exact hcutS (Or.inr ⟨hu, h⟩)⟩
        · exact ⟨by by_contra h; exact hcutS (Or.inl ⟨h, hv⟩), hv⟩
      refine Finset.mem_inter.mpr ⟨by simp [Coset.Multigraph.edgesOut, houtS], ?_⟩
      rw [mem_edgesCut_iff]
      simp only [L₂, mem_filter, mem_univ, true_and, rightBlock, Coset.Multigraph.quotientGraph,
        rightProj, houtS.1, houtS.2, not_false_eq_true, ↓reduceDIte] at he₂
      exact he₂
  -- Neither F₁ meets L₁ nor F₂ meets L₂!
  have hF1_miss : F₁ ∩ (leftBlock H S).edgesCut L₁ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e₁ he₁
    have hm := Finset.mem_inter.mp he₁
    have heF : e₁.1 ∈ F := by
      have : e₁ ∈ H.projEdges (leftProj S) F := hp1.symm ▸ hm.1
      exact (Finset.mem_filter.mp this).2
    rcases hL1_edge e₁ hm.2 with h | h
    · have : e₁.1 ∈ F ∩ H.edgesCut K := Finset.mem_inter.mpr ⟨heF, (Finset.mem_inter.mp h).2⟩
      rw [hmiss] at this; exact Finset.notMem_empty _ this
    · exact hemiss_notF (h ▸ heF)
  have hF2_miss : F₂ ∩ (rightBlock H S).edgesCut L₂ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e₂ he₂
    have hm := Finset.mem_inter.mp he₂
    have heF : e₂.1 ∈ F := by
      have : e₂ ∈ H.projEdges (rightProj S) F := hp2.symm ▸ hm.1
      exact (Finset.mem_filter.mp this).2
    rcases hL2_edge e₂ hm.2 with h | h
    · have : e₂.1 ∈ F ∩ H.edgesCut K := Finset.mem_inter.mpr ⟨heF, (Finset.mem_inter.mp h).2⟩
      rw [hmiss] at this; exact Finset.notMem_empty _ this
    · exact hemiss_notF (h ▸ heF)
  -- So whenever L₁ (resp. L₂) is nonempty, its cut size is ≥ 5!
  have hL1_ge5 : L₁.Nonempty → 5 ≤ ((leftBlock H S).edgesCut L₁).card := by
    intro hne
    by_contra hle; push Not at hle
    have hhit := hM₁ L₁ hne hL1_nu (by omega)
    rw [hF1_miss] at hhit; exact Finset.not_nonempty_empty hhit
  have hL2_ge5 : L₂.Nonempty → 5 ≤ ((rightBlock H S).edgesCut L₂).card := by
    intro hne
    by_contra hle; push Not at hle
    have hhit := hM₂ L₂ hne hL2_nu (by omega)
    rw [hF2_miss] at hhit; exact Finset.not_nonempty_empty hhit
  -- Compare cardinalities of L₁, L₂ cuts with H.edgesCut K!
  by_cases hL1ne : L₁.Nonempty
  · by_cases hL2ne : L₂.Nonempty
    · -- Both nonempty: drop e_miss from both cuts; remaining images are disjoint in H.edgesCut K!
      have h51 := hL1_ge5 hL1ne
      have h52 := hL2_ge5 hL2ne
      let I₁ := (((leftBlock H S).edgesCut L₁).filter fun e₁ => e₁.1 ≠ e_miss).image Subtype.val
      let I₂ := (((rightBlock H S).edgesCut L₂).filter fun e₂ => e₂.1 ≠ e_miss).image Subtype.val
      have hI1_card : ((leftBlock H S).edgesCut L₁).card - 1 ≤ I₁.card := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective]
        have hsub : ((leftBlock H S).edgesCut L₁) \
            (((leftBlock H S).edgesCut L₁).filter fun e₁ => e₁.1 = e_miss) =
            ((leftBlock H S).edgesCut L₁).filter fun e₁ => e₁.1 ≠ e_miss := by
          ext e₁; simp only [mem_sdiff, mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 ⟨h1, heq⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.2⟩⟩
        have hle1 : (((leftBlock H S).edgesCut L₁).filter fun e₁ => e₁.1 = e_miss).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => Subtype.ext ?_
          exact ((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm
        rw [← hsub, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        omega
      have hI2_card : ((rightBlock H S).edgesCut L₂).card - 1 ≤ I₂.card := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective]
        have hsub : ((rightBlock H S).edgesCut L₂) \
            (((rightBlock H S).edgesCut L₂).filter fun e₂ => e₂.1 = e_miss) =
            ((rightBlock H S).edgesCut L₂).filter fun e₂ => e₂.1 ≠ e_miss := by
          ext e₂; simp only [mem_sdiff, mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 ⟨h1, heq⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.2⟩⟩
        have hle1 : (((rightBlock H S).edgesCut L₂).filter fun e₂ => e₂.1 = e_miss).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => Subtype.ext ?_
          exact ((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm
        rw [← hsub, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        omega
      have hI1_sub : I₁ ⊆ H.edgesIn S ∩ H.edgesCut K := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e₁, he₁, rfl⟩
        have hm := Finset.mem_filter.mp he₁
        exact (hL1_edge e₁ hm.1).resolve_right hm.2
      have hI2_sub : I₂ ⊆ H.edgesOut S ∩ H.edgesCut K := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e₂, he₂, rfl⟩
        have hm := Finset.mem_filter.mp he₂
        exact (hL2_edge e₂ hm.1).resolve_right hm.2
      have hdisj : Disjoint I₁ I₂ :=
        (H.disjoint_edgesIn_edgesOut S).mono
          (hI1_sub.trans Finset.inter_subset_left) (hI2_sub.trans Finset.inter_subset_left)
      have hunion_sub : I₁ ∪ I₂ ⊆ H.edgesCut K :=
        Finset.union_subset (hI1_sub.trans Finset.inter_subset_right) (hI2_sub.trans Finset.inter_subset_right)
      have hle := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj] at hle
      omega
    · -- L₂ = ∅: K ⊆ S, so EVERY edge of (leftBlock H S).edgesCut L₁ lifts to H.edgesCut K!
      have h51 := hL1_ge5 hL1ne
      have hKS : K ⊆ S := by
        intro x hx
        by_contra hxS
        exact hL2ne ⟨some ⟨x, hxS⟩, by simp [L₂, hx]⟩
      have hsub : ((leftBlock H S).edgesCut L₁).image Subtype.val ⊆ H.edgesCut K := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e₁, he₁, rfl⟩
        rcases hL1_edge e₁ he₁ with h | h
        · exact (Finset.mem_inter.mp h).2
        · -- e₁.1 = e_miss ∈ H.edgesCut S, and since K ⊆ S, its non-S endpoint is ∉ K, while its S-endpoint is in K!
          rw [mem_edgesCut_iff] at he₁ ⊢
          have hcutS : e₁.1 ∈ H.edgesCut S := h ▸ (Finset.mem_sdiff.mp hemiss_mem).1
          rw [mem_edgesCut_iff] at hcutS
          rcases hcutS with ⟨huS, hvS⟩ | ⟨huS, hvS⟩
          · have hvK : H.v e₁.1 ∉ K := fun hk => hvS (hKS hk)
            simp only [L₁, mem_filter, mem_univ, true_and, leftBlock, Coset.Multigraph.quotientGraph,
              leftProj, huS, hvS, ↓reduceDIte] at he₁
            rcases he₁ with ⟨huK, _⟩ | ⟨_, hfalse⟩
            · exact Or.inl ⟨huK, hvK⟩
            · exact absurd hfalse id
          · have huK : H.u e₁.1 ∉ K := fun hk => huS (hKS hk)
            simp only [L₁, mem_filter, mem_univ, true_and, leftBlock, Coset.Multigraph.quotientGraph,
              leftProj, huS, hvS, ↓reduceDIte] at he₁
            rcases he₁ with ⟨hfalse, _⟩ | ⟨_, hvK⟩
            · exact absurd hfalse id
            · exact Or.inr ⟨huK, hvK⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
      omega
  · -- L₁ = ∅: K ⊆ univ \ S, so L₂ must be nonempty and every edge lifts to H.edgesCut K!
    have hKout : ∀ x ∈ K, x ∉ S := fun x hx hxS =>
      hL1ne ⟨some ⟨x, hxS⟩, by simp [L₁, hx]⟩
    obtain ⟨x, hx⟩ := hKne
    have hL2ne : L₂.Nonempty := ⟨some ⟨x, hKout x hx⟩, by simp [L₂, hx]⟩
    have h52 := hL2_ge5 hL2ne
    have hsub : ((rightBlock H S).edgesCut L₂).image Subtype.val ⊆ H.edgesCut K := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e₂, he₂, rfl⟩
      rcases hL2_edge e₂ he₂ with h | h
      · exact (Finset.mem_inter.mp h).2
      · rw [mem_edgesCut_iff] at he₂ ⊢
        have hcutS : e₂.1 ∈ H.edgesCut S := h ▸ (Finset.mem_sdiff.mp hemiss_mem).1
        rw [mem_edgesCut_iff] at hcutS
        rcases hcutS with ⟨huS, hvS⟩ | ⟨huS, hvS⟩
        · have huK : H.u e₂.1 ∉ K := fun hk => hKout _ hk huS
          simp only [L₂, mem_filter, mem_univ, true_and, rightBlock, Coset.Multigraph.quotientGraph,
            rightProj, huS, hvS, not_true_eq_false, not_false_eq_true, ↓reduceDIte, false_and,
            not_false_eq_true, true_and, false_or] at he₂
          exact Or.inr ⟨huK, he₂⟩
        · have hvK : H.v e₂.1 ∉ K := fun hk => hKout _ hk hvS
          simp only [L₂, mem_filter, mem_univ, true_and, rightBlock, Coset.Multigraph.quotientGraph,
            rightProj, huS, hvS, not_true_eq_false, not_false_eq_true, ↓reduceDIte,
            and_false, and_true, or_false] at he₂
          exact Or.inl ⟨he₂, hvK⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
    omega

/-- **Prescribed Factor Theorem (Lemma 8.2):**
Every loopless 3-edge-connected cubic multigraph `H` and edge `e₀ : E` admits a 2-factor `F`
omitting `e₀` and meeting every 3-edge and 4-edge cut (`MeetsThreeFourCuts H F`). -/
theorem exists_prescribed_factor.{u, v}
    {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : Coset.Multigraph V E) (hreg : IsRegular H 3)
    (h3 : IsKEdgeConnected H 3) (e₀ : E) :
    ∃ F : Finset E, IsTwoFactor H F ∧ e₀ ∉ F ∧ MeetsThreeFourCuts H F := by
  classical
  suffices h : ∀ (n : ℕ) {V' : Type u} {E' : Type v}
      [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H' : Coset.Multigraph V' E'), Fintype.card V' = n →
      IsRegular H' 3 → IsKEdgeConnected H' 3 → ∀ e₀' : E',
      ∃ F : Finset E', IsTwoFactor H' F ∧ e₀' ∉ F ∧ MeetsThreeFourCuts H' F by
    exact h (Fintype.card V) H rfl hreg h3 e₀
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V E _ _ _ _ H hcard hreg h3 e₀
    -- Check if |V| ≤ 2 (base case: |V| = 2, Θ₃ multigraph)
    by_cases hV2 : Fintype.card V ≤ 2
    · -- Base case: |V| = 2, F = univ.erase e₀ is a 2-factor meeting every cut!
      have hne0 := H.loopless e₀
      have hcard_ge2 : 2 ≤ Fintype.card V := by
        calc 2 = ({H.u e₀, H.v e₀} : Finset V).card := (Finset.card_pair hne0).symm
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card V := Finset.card_univ
      have hVeq2 : Fintype.card V = 2 := by omega
      have hVpair : (Finset.univ : Finset V) = {H.u e₀, H.v e₀} :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_univ, hVeq2, Finset.card_pair hne0])).symm
      -- Every vertex is either H.u e₀ or H.v e₀, so every edge is incident to BOTH vertices!
      have hall_inc : ∀ (w : V) (e : E), H.u e = w ∨ H.v e = w := by
        intro w e
        have hw : w ∈ ({H.u e₀, H.v e₀} : Finset V) := hVpair ▸ Finset.mem_univ w
        have hu : H.u e ∈ ({H.u e₀, H.v e₀} : Finset V) := hVpair ▸ Finset.mem_univ (H.u e)
        have hv : H.v e ∈ ({H.u e₀, H.v e₀} : Finset V) := hVpair ▸ Finset.mem_univ (H.v e)
        have hne := H.loopless e
        simp only [mem_insert, mem_singleton] at hw hu hv
        rcases hw with rfl | rfl <;> rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact absurd (hu.trans hv.symm) hne
        · exact Or.inl hu
        · exact Or.inr hv
        · exact absurd (hu.trans hv.symm) hne
        · exact absurd (hu.trans hv.symm) hne
        · exact Or.inr hv
        · exact Or.inl hu
        · exact absurd (hu.trans hv.symm) hne
      let F : Finset E := Finset.univ.erase e₀
      have hF2 : IsTwoFactor H F := by
        intro w
        have h3w := hreg w
        unfold Coset.Multigraph.deg at h3w ⊢
        have h1 : Finset.univ.filter (fun e => H.u e = w ∨ H.v e = w) = Finset.univ := by
          ext e; simp [hall_inc w e]
        have h2 : F.filter (fun e => H.u e = w ∨ H.v e = w) = F := by
          ext e; simp [hall_inc w e]
        rw [h1, Finset.card_univ] at h3w
        rw [h2, Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ, h3w]
      refine ⟨F, hF2, by simp [F], ?_⟩
      intro S hSne hSnu _
      exact twoFactor_meets_small_cut H hreg h3 F hF2 S hSne hSnu
        (by have := Finset.card_le_univ S; omega)
    · -- Case |V| ≥ 3 (actually ≥ 4)
      -- Subcase 1: H has a proper 3-edge cut S
      by_cases h3cut : ∃ S : Finset V, IsProperThreeEdgeCut H S
      · obtain ⟨S₀, hS₀⟩ := h3cut
        -- Orient S so that e₀ has at least one endpoint in S (hence e₀ crosses leftProj S)
        have hexS : ∃ S : Finset V, IsProperThreeEdgeCut H S ∧ (H.u e₀ ∈ S ∨ H.v e₀ ∈ S) := by
          by_cases h : H.u e₀ ∈ S₀ ∨ H.v e₀ ∈ S₀
          · exact ⟨S₀, hS₀, h⟩
          · push Not at h
            exact ⟨Finset.univ \ S₀, isProperThreeEdgeCut_compl hS₀,
              Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.1⟩)⟩
        obtain ⟨S, hS, he₀S⟩ := hexS
        have hlt1 : Fintype.card (Option {x : V // x ∈ S}) < n := hcard ▸ leftBlock_card_lt hreg hS
        have hlt2 : Fintype.card (Option {x : V // x ∉ S}) < n := hcard ▸ rightBlock_card_lt hreg hS
        let e₀₁ : H.crossEdge (leftProj S) := ⟨e₀, (leftProj_cross_iff H S e₀).mpr he₀S⟩
        obtain ⟨F₁, hF₁_2, he₀₁_not, hF₁_m⟩ := ih _ hlt1 (leftBlock H S) rfl
          (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS) e₀₁
        -- At cap vertex `none` of leftBlock H S, F₁ uses 2 of the 3 edges of H.edgesCut S,
        -- leaving a unique omitted cut edge e_miss ∈ H.edgesCut S!
        have hcap_inc : ((Finset.univ : Finset (H.crossEdge (leftProj S))).filter
            fun e => (leftBlock H S).u e = none ∨ (leftBlock H S).v e = none).card = 3 :=
          leftBlock_regular hreg hS none
        have hcap_F1 : (F₁.filter
            fun e => (leftBlock H S).u e = none ∨ (leftBlock H S).v e = none).card = 2 :=
          hF₁_2 none
        have hsub_cap : (F₁.filter fun e => (leftBlock H S).u e = none ∨ (leftBlock H S).v e = none) ⊆
            (Finset.univ.filter fun e => (leftBlock H S).u e = none ∨ (leftBlock H S).v e = none) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        have hdiff_card : ((Finset.univ.filter fun e => (leftBlock H S).u e = none ∨ (leftBlock H S).v e = none) \
            (F₁.filter fun e => (leftBlock H S).u e = none ∨ (leftBlock H S).v e = none)).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub_cap, hcap_inc, hcap_F1]
        obtain ⟨em₁, hem₁_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hem₁_mem : em₁ ∈ (Finset.univ.filter fun e => (leftBlock H S).u e = none ∨ (leftBlock H S).v e = none) \
            (F₁.filter fun e => (leftBlock H S).u e = none ∨ (leftBlock H S).v e = none) := by
          rw [hem₁_eq]; simp
        have hem₁_inc : (leftBlock H S).u em₁ = none ∨ (leftBlock H S).v em₁ = none :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hem₁_mem).1).2
        have hem₁_notF1 : em₁ ∉ F₁ := fun h =>
          (Finset.mem_sdiff.mp hem₁_mem).2 (Finset.mem_filter.mpr ⟨h, hem₁_inc⟩)
        have hem₁_cut : em₁.1 ∈ H.edgesCut S := by
          have h1 := (leftProj_cross_iff H S em₁.1).mp em₁.2
          rw [mem_edgesCut_iff]
          simp only [leftBlock, Coset.Multigraph.quotientGraph, leftProj] at hem₁_inc
          rcases hem₁_inc with hu | hv
          · have huS : H.u em₁.1 ∉ S := by by_contra h; simp [h] at hu
            exact Or.inr ⟨huS, h1.resolve_left huS⟩
          · have hvS : H.v em₁.1 ∉ S := by by_contra h; simp [h] at hv
            exact Or.inl ⟨h1.resolve_right hvS, hvS⟩
        let em₂ : H.crossEdge (rightProj S) := ⟨em₁.1, (mem_edgesCut_cross_both hem₁_cut).2⟩
        obtain ⟨F₂, hF₂_2, hem₂_not, hF₂_m⟩ := ih _ hlt2 (rightBlock H S) rfl
          (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS) em₂
        -- Verify MatchingCut H S F₁ F₂!
        have hmatch : MatchingCut H S F₁ F₂ := by
          -- Both F₁ and F₂ omit em₁.1 and include the other 2 cut edges!
          have hF1_cut_iff : ∀ e : E, e ∈ H.edgesCut S →
              ((∃ h₁, (⟨e, h₁⟩ : H.crossEdge (leftProj S)) ∈ F₁) ↔ e ≠ em₁.1) := by
            intro e he
            have hcr := (mem_edgesCut_cross_both he).1
            have hinc_e : (leftBlock H S).u ⟨e, hcr⟩ = none ∨ (leftBlock H S).v ⟨e, hcr⟩ = none := by
              rw [mem_edgesCut_iff] at he
              rcases he with ⟨_, hv⟩ | ⟨hu, _⟩
              · right; simp [leftBlock, Coset.Multigraph.quotientGraph, leftProj, hv]
              · left; simp [leftBlock, Coset.Multigraph.quotientGraph, leftProj, hu]
            constructor
            · rintro ⟨h₁, hm⟩ heq
              have : (⟨e, h₁⟩ : H.crossEdge (leftProj S)) = em₁ := Subtype.ext heq
              exact hem₁_notF1 (this ▸ hm)
            · intro hne
              refine ⟨hcr, ?_⟩
              by_contra hn
              have hmem : (⟨e, hcr⟩ : H.crossEdge (leftProj S)) ∈
                  (Finset.univ.filter fun x => (leftBlock H S).u x = none ∨ (leftBlock H S).v x = none) \
                  (F₁.filter fun x => (leftBlock H S).u x = none ∨ (leftBlock H S).v x = none) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc_e⟩,
                  fun h => hn (Finset.mem_filter.mp h).1⟩
              rw [hem₁_eq, Finset.mem_singleton] at hmem
              exact hne (congrArg Subtype.val hmem)
          have hF2_cut_iff : ∀ e : E, e ∈ H.edgesCut S →
              ((∃ h₂, (⟨e, h₂⟩ : H.crossEdge (rightProj S)) ∈ F₂) ↔ e ≠ em₁.1) := by
            have hcap2_inc : ((Finset.univ : Finset (H.crossEdge (rightProj S))).filter
                fun e => (rightBlock H S).u e = none ∨ (rightBlock H S).v e = none).card = 3 :=
              rightBlock_regular hreg hS none
            have hcap2_F2 : (F₂.filter
                fun e => (rightBlock H S).u e = none ∨ (rightBlock H S).v e = none).card = 2 :=
              hF₂_2 none
            have hsub2 : (F₂.filter fun e => (rightBlock H S).u e = none ∨ (rightBlock H S).v e = none) ⊆
                (Finset.univ.filter fun e => (rightBlock H S).u e = none ∨ (rightBlock H S).v e = none) :=
              Finset.filter_subset_filter _ (Finset.subset_univ _)
            have hem2_inc : (rightBlock H S).u em₂ = none ∨ (rightBlock H S).v em₂ = none := by
              rw [mem_edgesCut_iff] at hem₁_cut
              rcases hem₁_cut with ⟨hu, _⟩ | ⟨_, hv⟩
              · left; simp [em₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj, hu]
              · right; simp [em₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj, hv]
            have hdiff2 : (Finset.univ.filter fun e => (rightBlock H S).u e = none ∨ (rightBlock H S).v e = none) \
                (F₂.filter fun e => (rightBlock H S).u e = none ∨ (rightBlock H S).v e = none) = {em₂} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · rw [Finset.singleton_subset_iff]
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hem2_inc⟩,
                  fun h => hem₂_not (Finset.mem_filter.mp h).1⟩
              · rw [Finset.card_sdiff_of_subset hsub2, hcap2_inc, hcap2_F2, Finset.card_singleton]
            intro e he
            have hcr := (mem_edgesCut_cross_both he).2
            have hinc_e : (rightBlock H S).u ⟨e, hcr⟩ = none ∨ (rightBlock H S).v ⟨e, hcr⟩ = none := by
              rw [mem_edgesCut_iff] at he
              rcases he with ⟨hu, _⟩ | ⟨_, hv⟩
              · left; simp [rightBlock, Coset.Multigraph.quotientGraph, rightProj, hu]
              · right; simp [rightBlock, Coset.Multigraph.quotientGraph, rightProj, hv]
            constructor
            · rintro ⟨h₂, hm⟩ heq
              have : (⟨e, h₂⟩ : H.crossEdge (rightProj S)) = em₂ := Subtype.ext heq
              exact hem₂_not (this ▸ hm)
            · intro hne
              refine ⟨hcr, ?_⟩
              by_contra hn
              have hmem : (⟨e, hcr⟩ : H.crossEdge (rightProj S)) ∈
                  (Finset.univ.filter fun x => (rightBlock H S).u x = none ∨ (rightBlock H S).v x = none) \
                  (F₂.filter fun x => (rightBlock H S).u x = none ∨ (rightBlock H S).v x = none) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc_e⟩,
                  fun h => hn (Finset.mem_filter.mp h).1⟩
              rw [hdiff2, Finset.mem_singleton] at hmem
              exact hne (congrArg Subtype.val hmem)
          intro e he
          rw [hF1_cut_iff e he, hF2_cut_iff e he]
        obtain ⟨hF2, hFm⟩ := glueEdges_twoFactor_meetsThreeFourCuts H hreg hS hF₁_2 hF₂_2 hF₁_m hF₂_m hmatch
        refine ⟨glueEdges H S F₁ F₂, hF2, ?_, hFm⟩
        intro hmem
        have : e₀₁ ∈ H.projEdges (leftProj S) (glueEdges H S F₁ F₂) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        rw [(proj_glueEdges_eq hmatch).1] at this
        exact he₀₁_not this
      · -- Subcase 2: H has NO proper 3-edge cut!
        push Not at h3cut
        -- Check whether H has any large 4-edge shore
        by_cases h4cut : ∃ Y : Finset V, IsLargeFourShore H Y
        · -- Subcase 2b: Choose an inclusion-minimal large 4-edge shore Y avoiding v₀ := H.u e₀!
          let v₀ : V := H.u e₀
          let C4 : Finset (Finset V) := Finset.univ.filter fun Y => IsLargeFourShore H Y ∧ v₀ ∉ Y
          have hC4ne : C4.Nonempty := by
            obtain ⟨Y₀, hY₀⟩ := h4cut
            by_cases hv : v₀ ∈ Y₀
            · exact ⟨Finset.univ \ Y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                isLargeFourShore_compl hY₀, by simp [hv]⟩⟩
            · exact ⟨Y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY₀, hv⟩⟩
          obtain ⟨Y, hYC4, hYmin⟩ := Finset.exists_min_image C4 Finset.card hC4ne
          have hY_spec := (Finset.mem_filter.mp hYC4).2
          have hY : IsLargeFourShore H Y := hY_spec.1
          have hv₀Y : v₀ ∉ Y := hY_spec.2
          let X : Finset V := Finset.univ \ Y
          have hX : IsLargeFourShore H X := isLargeFourShore_compl hY
          have hv₀X : v₀ ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv₀Y⟩
          have hge4Y := largeFourShore_card_ge_four H hreg hY
          have hcutXY : H.edgesCut X = H.edgesCut Y := BlockGluing.edgesCut_compl H Y
          have hX_lt : Fintype.card (CapFourVert X) < n := hcard ▸ capFourShore_card_lt H hreg hX
          -- Key helper: given a 2+2 split P₁ of H.edgesCut X = H.edgesCut Y,
          -- an inductive factor F_X on capFourShore H X P₁ omitting e₀,
          -- and a realization F_Y ⊆ H.edgesIn Y ∪ H.edgesCut Y matching F_X's trace on H.edgesCut Y,
          -- gluing F = liftCapFourEdges H X F_X ∪ F_Y gives a 2-factor omitting e₀ that meets
          -- every non-crossing cut K (and every crossing cut whenever all of Y is connected in F)!
          have hglue_four : ∀ (P₁ : Finset E) (hP₁sub : P₁ ⊆ H.edgesCut X) (hP₁card : P₁.card = 2)
              (F_X : Finset (CapFourEdge H X))
              (hFX2 : IsTwoFactor (capFourShore H X P₁) F_X)
              (hFXm : MeetsThreeFourCuts (capFourShore H X P₁) F_X)
              (he₀X : (some ⟨e₀, (mem_edgesIn_union_edgesCut_iff H X e₀).mpr (Or.inl hv₀X)⟩ : CapFourEdge H X) ∉ F_X)
              (F_Y : Finset E) (hFYsub : F_Y ⊆ H.edgesIn Y ∪ H.edgesCut Y)
              (hFY2 : ∀ y ∈ Y, H.deg F_Y y = 2)
              (hFY_match : F_Y ∩ H.edgesCut Y = liftCapFourEdges H X F_X ∩ H.edgesCut Y)
              (hY_conn_if_4 : Y.card = 4 → ∀ a ∈ Y, ∀ b ∈ Y,
                (H.toSimpleGraph (liftCapFourEdges H X F_X ∪ F_Y)).Reachable a b),
              IsTwoFactor H (liftCapFourEdges H X F_X ∪ F_Y) ∧
              e₀ ∉ liftCapFourEdges H X F_X ∪ F_Y ∧
              MeetsThreeFourCuts H (liftCapFourEdges H X F_X ∪ F_Y) := by
            intro P₁ hP₁sub hP₁card F_X hFX2 hFXm he₀X F_Y hFYsub hFY2 hFY_match hY_conn_if_4
            let LX := liftCapFourEdges H X F_X
            let F := LX ∪ F_Y
            have hLXsub : LX ⊆ H.edgesIn X ∪ H.edgesCut X := liftCapFourEdges_subset H X F_X
            have hdisj_inX_FY : Disjoint (H.edgesIn X) F_Y := by
              rw [Finset.disjoint_left]
              intro e heX heY
              have h1 := hFYsub heY
              simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and, X, mem_sdiff] at heX
              rcases Finset.mem_union.mp h1 with h2 | h2
              · simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and] at h2
                exact heX.1 h2.1
              · rw [mem_edgesCut_iff] at h2
                rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
                · exact heX.1 h
                · exact heX.2 h
            have hdisj_inY_LX : Disjoint (H.edgesIn Y) LX := by
              rw [Finset.disjoint_left]
              intro e heY heX
              have h1 := hLXsub heX
              simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and] at heY
              rcases Finset.mem_union.mp h1 with h2 | h2
              · simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and, X, mem_sdiff] at h2
                exact h2.1 heY.1
              · rw [hcutXY, mem_edgesCut_iff] at h2
                rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
                · exact h heY.2
                · exact h heY.1
            -- Verify IsTwoFactor H F
            have hF2 : IsTwoFactor H F := by
              intro v
              by_cases hv : v ∈ Y
              · have hfilt : F.filter (fun e => H.u e = v ∨ H.v e = v) =
                    F_Y.filter (fun e => H.u e = v ∨ H.v e = v) := by
                  ext e; simp only [F, mem_filter, mem_union]
                  constructor
                  · rintro ⟨heLX | heFY, hinc⟩
                    · have hcut : e ∈ H.edgesCut Y := by
                        rcases Finset.mem_union.mp (hLXsub heLX) with hinX | hcutX
                        · simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and, X, mem_sdiff] at hinX
                          rcases hinc with hu | hv'
                          · exact absurd (hu ▸ hv) hinX.1
                          · exact absurd (hv' ▸ hv) hinX.2
                        · exact hcutXY ▸ hcutX
                      have : e ∈ F_Y ∩ H.edgesCut Y := hFY_match.symm ▸ Finset.mem_inter.mpr ⟨heLX, hcut⟩
                      exact ⟨(Finset.mem_inter.mp this).1, hinc⟩
                    · exact ⟨heFY, hinc⟩
                  · rintro ⟨heFY, hinc⟩; exact ⟨Or.inr heFY, hinc⟩
                change (F.filter (fun e => H.u e = v ∨ H.v e = v)).card = 2
                rw [hfilt]; exact hFY2 v hv
              · have hvX : v ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
                have hfilt : F.filter (fun e => H.u e = v ∨ H.v e = v) =
                    LX.filter (fun e => H.u e = v ∨ H.v e = v) := by
                  ext e; simp only [F, mem_filter, mem_union]
                  constructor
                  · rintro ⟨heLX | heFY, hinc⟩
                    · exact ⟨heLX, hinc⟩
                    · have hcut : e ∈ H.edgesCut Y := by
                        rcases Finset.mem_union.mp (hFYsub heFY) with hinY | hcutY
                        · simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and] at hinY
                          rcases hinc with hu | hv'
                          · exact absurd (hu ▸ hinY.1) hv
                          · exact absurd (hv' ▸ hinY.2) hv
                        · exact hcutY
                      have : e ∈ LX ∩ H.edgesCut Y := hFY_match ▸ Finset.mem_inter.mpr ⟨heFY, hcut⟩
                      exact ⟨(Finset.mem_inter.mp this).1, hinc⟩
                  · rintro ⟨heLX, hinc⟩; exact ⟨Or.inl heLX, hinc⟩
                change (F.filter (fun e => H.u e = v ∨ H.v e = v)).card = 2
                rw [hfilt]
                have := capFourShore_deg_interior H X P₁ F_X ⟨v, hvX⟩
                have h2 := hFX2 (some (some ⟨v, hvX⟩))
                exact this.symm.trans h2
            -- Verify e₀ ∉ F
            have he₀_notF : e₀ ∉ F := by
              intro hmem
              have he₀_notLX : e₀ ∉ LX := by
                intro h
                obtain ⟨_, hm⟩ := (mem_liftCapFourEdges H X F_X e₀).mp h
                exact he₀X hm
              rcases Finset.mem_union.mp hmem with hLX | hFY
              · exact he₀_notLX hLX
              · have he₀_cut : e₀ ∈ H.edgesCut Y := by
                  rcases Finset.mem_union.mp (hFYsub hFY) with hinY | hcutY
                  · simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and] at hinY
                    exact absurd hinY.1 hv₀Y
                  · exact hcutY
                have : e₀ ∈ LX ∩ H.edgesCut Y := hFY_match ▸ Finset.mem_inter.mpr ⟨hFY, he₀_cut⟩
                exact he₀_notLX (Finset.mem_inter.mp this).1
            refine ⟨hF2, he₀_notF, ?_⟩
            -- Verify MeetsThreeFourCuts H F
            intro K hKne hKnu hK4
            by_cases hsmallK : K.card ≤ 2
            · exact twoFactor_meets_small_cut H hreg h3 F hF2 K hKne hKnu hsmallK
            · by_cases hsmallKc : (Finset.univ \ K).card ≤ 2
              · rw [← BlockGluing.edgesCut_compl H K]
                have hne' : (Finset.univ \ K).Nonempty := by
                  by_contra h
                  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
                  exact hKnu (Finset.Subset.antisymm (Finset.subset_univ _) h)
                have hnu' : Finset.univ \ K ≠ Finset.univ := by
                  intro h; obtain ⟨x, hx⟩ := hKne
                  have : x ∈ Finset.univ \ K := by rw [h]; exact Finset.mem_univ x
                  exact (Finset.mem_sdiff.mp this).2 hx
                exact twoFactor_meets_small_cut H hreg h3 F hF2 (Finset.univ \ K) hne' hnu' hsmallKc
              · -- Both K and univ \ K have size ≥ 3, and H has no proper 3-edge cut, so |edgesCut K| = 4!
                have hK3 : 3 ≤ (H.edgesCut K).card := h3 K hKne hKnu
                have hKeq4 : (H.edgesCut K).card = 4 := by
                  by_contra hne4
                  have h3' : (H.edgesCut K).card = 3 := by omega
                  exact h3cut K ⟨by omega, by omega, h3'⟩
                have hK_large : IsLargeFourShore H K := ⟨by omega, by omega, hKeq4⟩
                -- Case A: Y ⊆ K or Disjoint Y K (K does not split Y!)
                by_cases hno_split : Y ⊆ K ∨ Disjoint Y K
                · -- WLOG Disjoint Y K (so K ⊆ X); otherwise replace K by univ \ K
                  suffices hdesc : ∀ K' : Finset V, K'.Nonempty → K' ⊆ X → (H.edgesCut K').card ≤ 4 →
                      (F ∩ H.edgesCut K').Nonempty by
                    rcases hno_split with hYK | hdisjYK
                    · rw [← BlockGluing.edgesCut_compl H K]
                      have hne' : (Finset.univ \ K).Nonempty := Finset.card_pos.mp (by omega)
                      have hsubX : Finset.univ \ K ⊆ X := by
                        intro x hx; simp only [X, mem_sdiff, mem_univ, true_and] at hx ⊢
                        exact fun hxY => hx (hYK hxY)
                      exact hdesc (Finset.univ \ K) hne' hsubX (by rw [BlockGluing.edgesCut_compl]; exact hK4)
                    · have hsubX : K ⊆ X := by
                        intro x hx; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisjYK hx⟩
                      exact hdesc K hKne hsubX hK4
                  intro K' hK'ne hK'X hK'4
                  -- Descend K' to capFourShore H X P₁ keeping c₁, c₂ outside K_cap!
                  let K_cap : Finset (CapFourVert X) :=
                    Finset.univ.filter fun w => match w with
                      | none => False
                      | some none => False
                      | some (some x) => x.1 ∈ K'
                  obtain ⟨x₀, hx₀⟩ := hK'ne
                  have hKcap_ne : K_cap.Nonempty := ⟨some (some ⟨x₀, hK'X hx₀⟩), by simp [K_cap, hx₀]⟩
                  have hKcap_nu : K_cap ≠ Finset.univ := by
                    intro h; have : (none : CapFourVert X) ∈ K_cap := by rw [h]; exact Finset.mem_univ _
                    simp [K_cap] at this
                  have hKcap_cut : ((capFourShore H X P₁).edgesCut K_cap).card = (H.edgesCut K').card := by
                    symm
                    refine Finset.card_bij
                      (fun e he =>
                        have hmem : e ∈ H.edgesIn X ∪ H.edgesCut X := by
                          rw [mem_edgesIn_union_edgesCut_iff]
                          rw [mem_edgesCut_iff] at he
                          rcases he with ⟨hu, _⟩ | ⟨_, hv⟩
                          · exact Or.inl (hK'X hu)
                          · exact Or.inr (hK'X hv)
                        (some ⟨e, hmem⟩ : CapFourEdge H X))
                      ?_ ?_ ?_
                    · intro e he
                      rw [mem_edgesCut_iff] at he ⊢
                      dsimp only [capFourShore]
                      rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
                      · have huX := hK'X hu
                        simp only [huX, ↓reduceDIte]
                        left; refine ⟨by simp [K_cap, hu], ?_⟩
                        by_cases hvX : H.v e ∈ X
                        · simp [K_cap, hvX, hv]
                        · by_cases hp : e ∈ P₁ <;> simp [K_cap, hvX, hp]
                      · have hvX := hK'X hv
                        simp only [hvX, ↓reduceDIte]
                        right; refine ⟨?_, by simp [K_cap, hv]⟩
                        by_cases huX : H.u e ∈ X
                        · simp [K_cap, huX, hu]
                        · by_cases hp : e ∈ P₁ <;> simp [K_cap, huX, hp]
                    · intro _ _ _ _ h; exact congrArg Subtype.val (Option.some.inj h)
                    · intro ec hec
                      rw [mem_edgesCut_iff] at hec
                      cases ec with
                      | none => simp [capFourShore, K_cap] at hec
                      | some e =>
                        refine ⟨e.1, ?_, rfl⟩
                        rw [mem_edgesCut_iff]
                        dsimp only [capFourShore] at hec
                        by_cases huX : H.u e.1 ∈ X <;> by_cases hvX : H.v e.1 ∈ X
                        · simp only [huX, hvX, ↓reduceDIte, K_cap, mem_filter, mem_univ, true_and] at hec
                          exact hec
                        · have hvK' : H.v e.1 ∉ K' := fun h => hvX (hK'X h)
                          simp only [huX, hvX, ↓reduceDIte] at hec
                          by_cases hp : e.1 ∈ P₁ <;> simp [hp, K_cap] at hec <;> exact Or.inl ⟨hec, hvK'⟩
                        · have huK' : H.u e.1 ∉ K' := fun h => huX (hK'X h)
                          simp only [huX, hvX, ↓reduceDIte] at hec
                          by_cases hp : e.1 ∈ P₁ <;> simp [hp, K_cap] at hec <;> exact Or.inr ⟨huK', hec⟩
                        · exact absurd ((mem_edgesIn_union_edgesCut_iff H X e.1).mp e.2) (by simp [huX, hvX])
                  obtain ⟨ec, hec⟩ := hFXm K_cap hKcap_ne hKcap_nu (by omega)
                  have hm := Finset.mem_inter.mp hec
                  cases ec with
                  | none =>
                    have hcut := hm.2
                    rw [mem_edgesCut_iff] at hcut
                    simp [capFourShore, K_cap] at hcut
                  | some e =>
                    refine ⟨e.1, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((mem_liftCapFourEdges H X F_X e.1).mpr ⟨e.2, hm.1⟩), ?_⟩⟩
                    have hcut := hm.2
                    rw [mem_edgesCut_iff] at hcut ⊢
                    dsimp only [capFourShore] at hcut
                    by_cases huX : H.u e.1 ∈ X <;> by_cases hvX : H.v e.1 ∈ X
                    · simp only [huX, hvX, ↓reduceDIte, K_cap, mem_filter, mem_univ, true_and] at hcut
                      exact hcut
                    · have hvK' : H.v e.1 ∉ K' := fun h => hvX (hK'X h)
                      simp only [huX, hvX, ↓reduceDIte] at hcut
                      by_cases hp : e.1 ∈ P₁ <;> simp [hp, K_cap] at hcut <;> exact Or.inl ⟨hcut, hvK'⟩
                    · have huK' : H.u e.1 ∉ K' := fun h => huX (hK'X h)
                      simp only [huX, hvX, ↓reduceDIte] at hcut
                      by_cases hp : e.1 ∈ P₁ <;> simp [hp, K_cap] at hcut <;> exact Or.inr ⟨huK', hcut⟩
                    · exact absurd ((mem_edgesIn_union_edgesCut_iff H X e.1).mp e.2) (by simp [huX, hvX])
                · -- Case B: K crosses Y! Submodularity + minimality of Y force Y.card = 4!
                  push Not at hno_split
                  have hBne : (Y \ K).Nonempty := by
                    by_contra h
                    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
                    exact hno_split.1 h
                  have hAne : (K ∩ Y).Nonempty := by
                    by_contra h
                    rw [Finset.not_nonempty_iff_eq_empty] at h
                    exact hno_split.2 (Finset.disjoint_iff_inter_eq_empty.mpr (by rw [Finset.inter_comm]; exact h))
                  -- Neither K nor univ \ K can be a strict subset of Y (minimality of Y!)
                  have hCne : (K ∩ X).Nonempty := by
                    by_contra h
                    rw [Finset.not_nonempty_iff_eq_empty] at h
                    have hKY : K ⊆ Y := by
                      intro x hx; by_contra hxY
                      have : x ∈ K ∩ X := Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxY⟩⟩
                      rw [h] at this; exact Finset.notMem_empty _ this
                    have hKlt : K.card < Y.card := Finset.card_lt_card
                      (Finset.ssubset_iff_subset_ne.mpr ⟨hKY, fun heq => hno_split.1 heq.symm.subset⟩)
                    have hKC4 : K ∈ C4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK_large, fun hv => hv₀Y (hKY hv)⟩
                    have := hYmin K hKC4; omega
                  have hDne : (X \ K).Nonempty := by
                    by_contra h
                    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
                    have hKcY : Finset.univ \ K ⊆ Y := by
                      intro x hx; by_contra hxY
                      have hxX : x ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxY⟩
                      exact (Finset.mem_sdiff.mp hx).2 (h hxX)
                    have hKclt : (Finset.univ \ K).card < Y.card := Finset.card_lt_card
                      (Finset.ssubset_iff_subset_ne.mpr ⟨hKcY, fun heq => by
                        obtain ⟨a, ha⟩ := hAne
                        have haK := (Finset.mem_inter.mp ha).1
                        have haY := (Finset.mem_inter.mp ha).2
                        rw [← heq] at haY
                        exact (Finset.mem_sdiff.mp haY).2 haK⟩)
                    have hKcC4 : Finset.univ \ K ∈ C4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      isLargeFourShore_compl hK_large, fun hv => hv₀Y (hKcY hv)⟩
                    have := hYmin (Finset.univ \ K) hKcC4; omega
                  -- Let A = K ∩ Y, B = Y \ K, C = K ∩ X, D = X \ K
                  let A := K ∩ Y
                  let B := Y \ K
                  let C := K ∩ X
                  let D := X \ K
                  have hA_nu : A ≠ Finset.univ := fun h => by
                    obtain ⟨d, hd⟩ := hDne; have : d ∈ A := h ▸ Finset.mem_univ d
                    exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_inter.mp this).1
                  have hB_nu : B ≠ Finset.univ := fun h => by
                    obtain ⟨a, ha⟩ := hAne; have : a ∈ B := h ▸ Finset.mem_univ a
                    exact (Finset.mem_sdiff.mp this).2 (Finset.mem_inter.mp ha).1
                  have hC_nu : C ≠ Finset.univ := fun h => by
                    obtain ⟨a, ha⟩ := hAne; have : a ∈ C := h ▸ Finset.mem_univ a
                    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp this).2).2 (Finset.mem_inter.mp ha).2
                  have hD_nu : D ≠ Finset.univ := fun h => by
                    obtain ⟨a, ha⟩ := hAne; have : a ∈ D := h ▸ Finset.mem_univ a
                    exact (Finset.mem_sdiff.mp this).2 (Finset.mem_inter.mp ha).1
                  have hdA3 : 3 ≤ (H.edgesCut A).card := h3 A hAne hA_nu
                  have hdB3 : 3 ≤ (H.edgesCut B).card := h3 B hBne hB_nu
                  have hdC3 : 3 ≤ (H.edgesCut C).card := h3 C hCne hC_nu
                  have hdD3 : 3 ≤ (H.edgesCut D).card := h3 D hDne hD_nu
                  -- Opposite-corner submodularity: d(A) + d(D) ≤ 8 and d(B) + d(C) ≤ 8
                  have hAD8 : (H.edgesCut A).card + (H.edgesCut D).card ≤ 8 := by
                    have hsub := edgesCut_submodular H K Y
                    have hcompl : Finset.univ \ (K ∪ Y) = D := by
                      ext x; simp only [D, X, mem_sdiff, mem_univ, true_and, mem_union, not_or, and_comm]
                    rw [← BlockGluing.edgesCut_compl H (K ∪ Y), hcompl, hKeq4, hY.2.2] at hsub
                    exact hsub
                  have hBC8 : (H.edgesCut B).card + (H.edgesCut C).card ≤ 8 := by
                    have hsub := edgesCut_sdiff_submodular H Y K
                    have hCeq : K \ Y = C := by
                      ext x; simp only [C, X, mem_sdiff, mem_inter, mem_univ, true_and]
                    rw [hCeq, hY.2.2, hKeq4] at hsub
                    exact hsub
                  -- Helper: a corner S with d(S) = 3 must be a singleton, forcing its two adjacent
                  -- corners to have odd size ≥ 3, hence cut ≥ 5, contradicting sum ≤ 8!
                  have hcardAB : A.card + B.card = Y.card := by
                    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
                      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)]
                    congr 1; ext x
                    simp only [mem_union, mem_inter, mem_sdiff]
                    by_cases hxK : x ∈ K <;> simp [hxK]
                  have hcardAC : A.card + C.card = K.card := by
                    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
                      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2)]
                    congr 1; ext x
                    simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
                    by_cases hxY : x ∈ Y <;> simp [hxY]
                  have hcardBD : B.card + D.card = (Finset.univ \ K).card := by
                    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
                      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1)]
                    congr 1; ext x
                    simp only [mem_union, mem_sdiff, mem_univ, true_and]
                    by_cases hxY : x ∈ Y <;> simp [hxY]
                  have hcardCD : C.card + D.card = X.card := by
                    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
                      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)]
                    congr 1; ext x
                    simp only [mem_union, mem_inter, mem_sdiff]
                    by_cases hxK : x ∈ K <;> simp [hxK]
                  have hge4K := largeFourShore_card_ge_four H hreg hK_large
                  -- Helper: any corner S with odd size ≥ 3 and complement ≥ 2 has d(S) ≥ 5
                  have hodd_ge5 : ∀ S : Finset V, 3 ≤ S.card → 2 ≤ (Finset.univ \ S).card →
                      Odd S.card → 5 ≤ (H.edgesCut S).card := by
                    intro S hS3 hSc2 hodd
                    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
                    have hSnu : S ≠ Finset.univ := fun h => by
                      have : (Finset.univ \ S).card = 0 := by rw [h]; simp
                      omega
                    have h3S := h3 S hSne hSnu
                    have hpar := edgesCut_card_mod_two H hreg S
                    have hne3 : (H.edgesCut S).card ≠ 3 := fun h => h3cut S ⟨by omega, hSc2, h⟩
                    rcases hodd with ⟨m, hm⟩
                    omega
                  have hcardV_sum : Y.card + X.card = Fintype.card V := by
                    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_univ]
                    have := Finset.card_le_univ Y; omega
                  have hX_card_eq : X.card = (Finset.univ \ Y).card := rfl
                  have hcompl_card : ∀ S : Finset V, (Finset.univ \ S).card = Fintype.card V - S.card := fun S => by
                    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
                  have hdA4 : 4 ≤ (H.edgesCut A).card := by
                    by_contra hlt; have hA3 : (H.edgesCut A).card = 3 := by omega
                    have hA1 : A.card = 1 := by
                      have hAc2 : 2 ≤ (Finset.univ \ A).card := by rw [hcompl_card]; omega
                      have : A.card < 2 := by by_contra h; push Not at h; exact h3cut A ⟨h, hAc2, hA3⟩
                      have : 0 < A.card := Finset.card_pos.mpr hAne; omega
                    have hB5 : 5 ≤ (H.edgesCut B).card := hodd_ge5 B (by omega) (by rw [hcompl_card]; omega)
                      (by rcases hge4Y.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)
                    have hC5 : 5 ≤ (H.edgesCut C).card := hodd_ge5 C (by omega) (by rw [hcompl_card]; omega)
                      (by rcases hge4K.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)
                    omega
                  have hdD4 : 4 ≤ (H.edgesCut D).card := by
                    by_contra hlt; have hD3 : (H.edgesCut D).card = 3 := by omega
                    have hD1 : D.card = 1 := by
                      have hDc2 : 2 ≤ (Finset.univ \ D).card := by rw [hcompl_card]; omega
                      have : D.card < 2 := by by_contra h; push Not at h; exact h3cut D ⟨h, hDc2, hD3⟩
                      have : 0 < D.card := Finset.card_pos.mpr hDne; omega
                    have hB5 : 5 ≤ (H.edgesCut B).card := hodd_ge5 B (by omega) (by rw [hcompl_card]; omega)
                      (by rcases hge4K.2.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)
                    have hC5 : 5 ≤ (H.edgesCut C).card := hodd_ge5 C (by omega) (by rw [hcompl_card]; omega)
                      (by rcases hge4Y.2.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)
                    omega
                  have hdB4 : 4 ≤ (H.edgesCut B).card := by
                    by_contra hlt; have hB3 : (H.edgesCut B).card = 3 := by omega
                    have hB1 : B.card = 1 := by
                      have hBc2 : 2 ≤ (Finset.univ \ B).card := by rw [hcompl_card]; omega
                      have : B.card < 2 := by by_contra h; push Not at h; exact h3cut B ⟨h, hBc2, hB3⟩
                      have : 0 < B.card := Finset.card_pos.mpr hBne; omega
                    have hA5 : 5 ≤ (H.edgesCut A).card := hodd_ge5 A (by omega) (by rw [hcompl_card]; omega)
                      (by rcases hge4Y.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)
                    have hD5 : 5 ≤ (H.edgesCut D).card := hodd_ge5 D (by omega) (by rw [hcompl_card]; omega)
                      (by rcases hge4K.2.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)
                    omega
                  have hdC4 : 4 ≤ (H.edgesCut C).card := by
                    by_contra hlt; have hC3 : (H.edgesCut C).card = 3 := by omega
                    have hC1 : C.card = 1 := by
                      have hCc2 : 2 ≤ (Finset.univ \ C).card := by rw [hcompl_card]; omega
                      have : C.card < 2 := by by_contra h; push Not at h; exact h3cut C ⟨h, hCc2, hC3⟩
                      have : 0 < C.card := Finset.card_pos.mpr hCne; omega
                    have hA5 : 5 ≤ (H.edgesCut A).card := hodd_ge5 A (by omega) (by rw [hcompl_card]; omega)
                      (by rcases hge4K.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)
                    have hD5 : 5 ≤ (H.edgesCut D).card := hodd_ge5 D (by omega) (by rw [hcompl_card]; omega)
                      (by rcases hge4Y.2.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)
                    omega
                  have hdAeq4 : (H.edgesCut A).card = 4 := by omega
                  have hdBeq4 : (H.edgesCut B).card = 4 := by omega
                  -- Both A and B have cut 4, even size, and lie strictly inside Y (hence avoid v₀)!
                  -- By minimality of Y, A.card = 2 and B.card = 2, so Y.card = 4!
                  have hA2 : A.card = 2 := by
                    have hpar := edgesCut_card_mod_two H hreg A
                    have hpos : 0 < A.card := Finset.card_pos.mpr hAne
                    by_contra hne2
                    have hA3 : 3 ≤ A.card := by omega
                    have hAC4 : A ∈ C4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      ⟨hA3, by rw [hcompl_card]; omega, hdAeq4⟩, fun h => hv₀Y (Finset.mem_inter.mp h).2⟩
                    have hmin := hYmin A hAC4
                    have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
                    omega
                  have hB2 : B.card = 2 := by
                    have hpar := edgesCut_card_mod_two H hreg B
                    have hpos : 0 < B.card := Finset.card_pos.mpr hBne
                    by_contra hne2
                    have hB3 : 3 ≤ B.card := by omega
                    have hBC4 : B ∈ C4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      ⟨hB3, by rw [hcompl_card]; omega, hdBeq4⟩, fun h => hv₀Y (Finset.mem_sdiff.mp h).1⟩
                    have hmin := hYmin B hBC4
                    have hApos : 0 < A.card := Finset.card_pos.mpr hAne
                    omega
                  have hY4 : Y.card = 4 := by omega
                  obtain ⟨a, ha⟩ := hAne
                  obtain ⟨b, hb⟩ := hBne
                  have hrab := hY_conn_if_4 hY4 a (Finset.mem_inter.mp ha).2 b (Finset.mem_sdiff.mp hb).1
                  exact exists_edge_in_cut_of_reachable H F K
                    (Finset.mem_inter.mp ha).1 (Finset.mem_sdiff.mp hb).2 hrab
          -- Now split on Y.card = 4 vs Y.card > 4!
          by_cases hY4 : Y.card = 4
          · -- Special |Y| = 4 case: H[Y] is a 4-cycle y₀-y₁-y₂-y₃ with ports p₀,p₁,p₂,p₃!
            obtain ⟨y, c, p, hy_inj, hy_img, hc_spec, hp_inj, hp_img, hp_inc⟩ :=
              four_vertex_shore_is_square H hreg h3 h3cut hY hY4
            let P₁ : Finset E := {p 0, p 2}
            have hp02 : p 0 ≠ p 2 := fun h => by have := hp_inj h; revert this; decide
            have hP₁sub : P₁ ⊆ H.edgesCut X := by
              rw [hcutXY, ← hp_img]
              intro e he; simp only [P₁, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl <;> exact Finset.mem_image_of_mem p (Finset.mem_univ _)
            have hP₁card : P₁.card = 2 := Finset.card_pair hp02
            let HcapX := capFourShore H X P₁
            let e₀X : CapFourEdge H X := some ⟨e₀, (mem_edgesIn_union_edgesCut_iff H X e₀).mpr (Or.inl hv₀X)⟩
            obtain ⟨F_X, hFX2, he₀X, hFXm⟩ := ih _ hX_lt HcapX rfl
              (capFourShore_regular H hreg X hX.2.2 P₁ hP₁sub hP₁card)
              (capFourShore_threeEC H hreg h3 h3cut hX P₁ hP₁sub hP₁card) e₀X
            let LX := liftCapFourEdges H X F_X
            -- Helper: degree of y i in {c k} and in {p k}
            have hc_inj_pair : ∀ i j : Fin 4, i ≠ j → c i ≠ c j := by
              intro i j hij heq
              have h4V : 4 ≤ Fintype.card V := by
                have hsum : Y.card + X.card = Fintype.card V := by
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_univ]
                  have := Finset.card_le_univ Y; omega
                omega
              -- Endpoints of c i are {y i, y (i+1)}, which differ from {y j, y (j+1)} for i ≠ j!
              have hpair : s(y i, y (i + 1)) = s(y j, y (j + 1)) := by
                have h1 : s(H.u (c i), H.v (c i)) = s(y i, y (i + 1)) := by
                  rcases (hc_spec i).2 with ⟨a, b⟩ | ⟨a, b⟩
                  · simp [a, b]
                  · simp [a, b, Sym2.eq_swap]
                have h2 : s(H.u (c j), H.v (c j)) = s(y j, y (j + 1)) := by
                  rcases (hc_spec j).2 with ⟨a, b⟩ | ⟨a, b⟩
                  · simp [a, b]
                  · simp [a, b, Sym2.eq_swap]
                rw [← h1, heq, h2]
              rw [Sym2.eq_iff] at hpair
              rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact hij (hy_inj h1)
              · have hi1 := hy_inj h1; have hi2 := hy_inj h2
                revert hi1 hi2; fin_cases i <;> fin_cases j <;> decide
            have hc_not_cut : ∀ i : Fin 4, c i ∉ H.edgesCut Y := fun i =>
              Finset.disjoint_left.mp (H.disjoint_edgesIn_edgesCut Y) (hc_spec i).1
            have hc_inc_iff : ∀ (i j : Fin 4),
                (H.u (c i) = y j ∨ H.v (c i) = y j) ↔ j = i ∨ j = i + 1 := by
              intro i j
              rcases (hc_spec i).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · rw [hu, hv]; exact ⟨fun h => h.elim (fun h => Or.inl (hy_inj h).symm) (fun h => Or.inr (hy_inj h).symm),
                  fun h => h.elim (fun h => Or.inl (congrArg y h.symm)) (fun h => Or.inr (congrArg y h.symm))⟩
              · rw [hu, hv]; exact ⟨fun h => h.elim (fun h => Or.inr (hy_inj h).symm) (fun h => Or.inl (hy_inj h).symm),
                  fun h => h.elim (fun h => Or.inr (congrArg y h.symm)) (fun h => Or.inl (congrArg y h.symm))⟩
            have hp_inc_iff : ∀ (i j : Fin 4),
                (H.u (p i) = y j ∨ H.v (p i) = y j) ↔ j = i := by
              intro i j
              constructor
              · intro h
                have hcut := hp_img ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)
                have hyi : y i ∈ Y := hy_img ▸ Finset.mem_image_of_mem y (Finset.mem_univ i)
                have hyj : y j ∈ Y := hy_img ▸ Finset.mem_image_of_mem y (Finset.mem_univ j)
                rw [mem_edgesCut_iff] at hcut
                have hi := hp_inc i
                rcases hi with hu | hv <;> rcases h with hu' | hv'
                · exact hy_inj (hu'.symm.trans hu)
                · rcases hcut with ⟨_, hnv⟩ | ⟨hnu, _⟩
                  · exact absurd (hv' ▸ hyj) hnv
                  · exact absurd (hu ▸ hyi) hnu
                · rcases hcut with ⟨_, hnv⟩ | ⟨hnu, _⟩
                  · exact absurd (hv ▸ hyi) hnv
                  · exact absurd (hu' ▸ hyj) hnu
                · exact hy_inj (hv'.symm.trans hv)
              · rintro rfl; exact hp_inc _
            have hp_cut : ∀ i : Fin 4, p i ∈ H.edgesCut Y := fun i =>
              hp_img ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)
            have hP2_eq : H.edgesCut X \ P₁ = {p 1, p 3} := by
              rw [hcutXY, ← hp_img]
              ext e; simp only [P₁, mem_sdiff, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
              constructor
              · rintro ⟨⟨i, rfl⟩, hnot⟩
                fin_cases i
                · exact absurd (Or.inl rfl) hnot
                · exact Or.inl rfl
                · exact absurd (Or.inr rfl) hnot
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · refine ⟨⟨1, rfl⟩, ?_⟩
                  rintro (h | h) <;> [have := hp_inj h; have := hp_inj h] <;> revert this <;> decide
                · refine ⟨⟨3, rfl⟩, ?_⟩
                  rintro (h | h) <;> [have := hp_inj h; have := hp_inj h] <;> revert this <;> decide
            -- Case split on whether cap link `none ∈ F_X`!
            by_cases hlink : (none : CapFourEdge H X) ∈ F_X
            · -- 2-port case: exactly one of {p 0, p 2} and one of {p 1, p 3} are in LX!
              have hdeg1 : (LX ∩ P₁).card = 1 := by
                have h1 := capFourShore_deg_c1 H X P₁ hP₁sub F_X
                have h2 : (capFourShore H X P₁).deg F_X none = 2 := hFX2 none
                simp only [hlink, ↓reduceIte] at h1
                change (capFourShore H X P₁).deg F_X none = 1 + (LX ∩ P₁).card at h1
                omega
              have hdeg2 : (LX ∩ {p 1, p 3}).card = 1 := by
                have h1 := capFourShore_deg_c2 H X P₁ F_X
                have h2 : (capFourShore H X P₁).deg F_X (some none) = 2 := hFX2 (some none)
                rw [hP2_eq] at h1
                simp only [hlink, ↓reduceIte] at h1
                change (capFourShore H X P₁).deg F_X (some none) = 1 + (LX ∩ {p 1, p 3}).card at h1
                omega
              obtain ⟨q₁, hq1_eq⟩ := Finset.card_eq_one.mp hdeg1
              obtain ⟨q₂, hq2_eq⟩ := Finset.card_eq_one.mp hdeg2
              have hq1_mem : q₁ ∈ LX ∩ P₁ := by rw [hq1_eq]; simp
              have hq2_mem : q₂ ∈ LX ∩ {p 1, p 3} := by rw [hq2_eq]; simp
              -- Identify the unique index k : Fin 4 such that {q₁, q₂} = {p k, p (k + 1)}!
              have hex_k : ∃ k : Fin 4, LX ∩ H.edgesCut Y = {p k, p (k + 1)} := by
                have h1 : q₁ = p 0 ∨ q₁ = p 2 := by
                  have := (Finset.mem_inter.mp hq1_mem).2; simp [P₁] at this; exact this
                have h2 : q₂ = p 1 ∨ q₂ = p 3 := by
                  have := (Finset.mem_inter.mp hq2_mem).2; simp at this; exact this
                have htrace : LX ∩ H.edgesCut Y = {q₁, q₂} := by
                  ext e; simp only [mem_inter, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨heLX, heCut⟩
                    by_cases hp : e ∈ P₁
                    · have : e ∈ LX ∩ P₁ := Finset.mem_inter.mpr ⟨heLX, hp⟩
                      rw [hq1_eq, Finset.mem_singleton] at this; exact Or.inl this
                    · have heP2 : e ∈ ({p 1, p 3} : Finset E) := by
                        rw [← hP2_eq]; exact Finset.mem_sdiff.mpr ⟨hcutXY.symm ▸ heCut, hp⟩
                      have : e ∈ LX ∩ ({p 1, p 3} : Finset E) := Finset.mem_inter.mpr ⟨heLX, heP2⟩
                      rw [hq2_eq, Finset.mem_singleton] at this; exact Or.inr this
                  · rintro (rfl | rfl)
                    · exact ⟨(Finset.mem_inter.mp hq1_mem).1, hcutXY ▸ hP₁sub (Finset.mem_inter.mp hq1_mem).2⟩
                    · exact ⟨(Finset.mem_inter.mp hq2_mem).1,
                        hcutXY ▸ (Finset.mem_sdiff.mp (hP2_eq.symm ▸ (Finset.mem_inter.mp hq2_mem).2)).1⟩
                rw [htrace]
                rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                · exact ⟨0, rfl⟩
                · exact ⟨3, Finset.pair_comm _ _⟩
                · exact ⟨1, Finset.pair_comm _ _⟩
                · exact ⟨2, rfl⟩
              obtain ⟨k, hk_trace⟩ := hex_k
              -- Take the 3-edge spanning path {c (k+1), c (k+2), c (k+3)} plus {p k, p (k+1)}!
              let F_Y : Finset E := {c (k + 1), c (k + 2), c (k + 3), p k, p (k + 1)}
              have hFYsub : F_Y ⊆ H.edgesIn Y ∪ H.edgesCut Y := by
                intro e he; simp only [F_Y, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl
                · exact Finset.mem_union_left _ (hc_spec _).1
                · exact Finset.mem_union_left _ (hc_spec _).1
                · exact Finset.mem_union_left _ (hc_spec _).1
                · exact Finset.mem_union_right _ (hp_cut _)
                · exact Finset.mem_union_right _ (hp_cut _)
              have hFY_match : F_Y ∩ H.edgesCut Y = LX ∩ H.edgesCut Y := by
                rw [hk_trace]
                ext e; simp only [F_Y, mem_inter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl | rfl, hcut⟩
                  · exact absurd hcut (hc_not_cut _)
                  · exact absurd hcut (hc_not_cut _)
                  · exact absurd hcut (hc_not_cut _)
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hp_cut _⟩
                  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), hp_cut _⟩
              have hFY2 : ∀ v ∈ Y, H.deg F_Y v = 2 := by
                intro v hv
                rw [← hy_img] at hv
                rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
                unfold Coset.Multigraph.deg
                -- Count incident edges among the 5 distinct edges of F_Y!
                have hc_ne_p : ∀ a b : Fin 4, c a ≠ p b := fun a b h => hc_not_cut a (h ▸ hp_cut b)
                have hfin4_cases : ∀ a b : Fin 4, a = b ∨ a = b + 1 ∨ a = b + 2 ∨ a = b + 3 := by decide
                have hne_k_1 : ∀ a : Fin 4, ¬ (a = a + 1 ∨ a = a + 1 + 1) := by decide
                have hne_k_2 : ∀ a : Fin 4, ¬ (a = a + 2 ∨ a = a + 2 + 1) := by decide
                have hne_k_p1 : ∀ a : Fin 4, ¬ (a = a + 1) := by decide
                have hne_k1_2 : ∀ a : Fin 4, ¬ (a + 1 = a + 2 ∨ a + 1 = a + 2 + 1) := by decide
                have hne_k1_3 : ∀ a : Fin 4, ¬ (a + 1 = a + 3 ∨ a + 1 = a + 3 + 1) := by decide
                have hne_k1_0 : ∀ a : Fin 4, ¬ (a + 1 = a) := by decide
                have hne_k2_3 : ∀ a : Fin 4, ¬ (a + 2 = a + 3 ∨ a + 2 = a + 3 + 1) := by decide
                have hne_k2_0 : ∀ a : Fin 4, ¬ (a + 2 = a) := by decide
                have hne_k2_1 : ∀ a : Fin 4, ¬ (a + 2 = a + 1) := by decide
                have hne_k3_1 : ∀ a : Fin 4, ¬ (a + 3 = a + 1 ∨ a + 3 = a + 1 + 1) := by decide
                have hne_k3_0 : ∀ a : Fin 4, ¬ (a + 3 = a) := by decide
                have hne_k3_p1 : ∀ a : Fin 4, ¬ (a + 3 = a + 1) := by decide
                have heq_3_1 : ∀ a : Fin 4, a = a + 3 + 1 := by decide
                have heq_1_2 : ∀ a : Fin 4, a + 2 = a + 1 + 1 := by decide
                have heq_2_3 : ∀ a : Fin 4, a + 3 = a + 2 + 1 := by decide
                have hne_12 : ∀ a : Fin 4, a + 1 ≠ a + 2 := by decide
                have hne_23 : ∀ a : Fin 4, a + 2 ≠ a + 3 := by decide
                have hk_cases := hfin4_cases j k
                rcases hk_cases with hj | hj | hj | hj
                · rw [hj]
                  have hfilt : F_Y.filter (fun e => H.u e = y k ∨ H.v e = y k) = {c (k + 3), p k} := by
                    ext e; simp only [F_Y, mem_filter, mem_insert, mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hinc⟩
                      · rw [hc_inc_iff] at hinc; exact absurd hinc (hne_k_1 k)
                      · rw [hc_inc_iff] at hinc; exact absurd hinc (hne_k_2 k)
                      · exact Or.inl rfl
                      · exact Or.inr rfl
                      · rw [hp_inc_iff] at hinc; exact absurd hinc (hne_k_p1 k)
                    · rintro (rfl | rfl)
                      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), (hc_inc_iff (k + 3) k).mpr (Or.inr (heq_3_1 k))⟩
                      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hp_inc k⟩
                  rw [hfilt, Finset.card_pair (hc_ne_p _ _)]
                · rw [hj]
                  have hfilt : F_Y.filter (fun e => H.u e = y (k + 1) ∨ H.v e = y (k + 1)) = {c (k + 1), p (k + 1)} := by
                    ext e; simp only [F_Y, mem_filter, mem_insert, mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hinc⟩
                      · exact Or.inl rfl
                      · rw [hc_inc_iff] at hinc; exact absurd hinc (hne_k1_2 k)
                      · rw [hc_inc_iff] at hinc; exact absurd hinc (hne_k1_3 k)
                      · rw [hp_inc_iff] at hinc; exact absurd hinc (hne_k1_0 k)
                      · exact Or.inr rfl
                    · rintro (rfl | rfl)
                      · exact ⟨Or.inl rfl, (hc_inc_iff (k + 1) (k + 1)).mpr (Or.inl rfl)⟩
                      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), hp_inc (k + 1)⟩
                  rw [hfilt, Finset.card_pair (hc_ne_p _ _)]
                · rw [hj]
                  have hfilt : F_Y.filter (fun e => H.u e = y (k + 2) ∨ H.v e = y (k + 2)) = {c (k + 1), c (k + 2)} := by
                    ext e; simp only [F_Y, mem_filter, mem_insert, mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hinc⟩
                      · exact Or.inl rfl
                      · exact Or.inr rfl
                      · rw [hc_inc_iff] at hinc; exact absurd hinc (hne_k2_3 k)
                      · rw [hp_inc_iff] at hinc; exact absurd hinc (hne_k2_0 k)
                      · rw [hp_inc_iff] at hinc; exact absurd hinc (hne_k2_1 k)
                    · rintro (rfl | rfl)
                      · exact ⟨Or.inl rfl, (hc_inc_iff (k + 1) (k + 2)).mpr (Or.inr (heq_1_2 k))⟩
                      · exact ⟨Or.inr (Or.inl rfl), (hc_inc_iff (k + 2) (k + 2)).mpr (Or.inl rfl)⟩
                  rw [hfilt, Finset.card_pair (hc_inj_pair _ _ (hne_12 k))]
                · rw [hj]
                  have hfilt : F_Y.filter (fun e => H.u e = y (k + 3) ∨ H.v e = y (k + 3)) = {c (k + 2), c (k + 3)} := by
                    ext e; simp only [F_Y, mem_filter, mem_insert, mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hinc⟩
                      · rw [hc_inc_iff] at hinc; exact absurd hinc (hne_k3_1 k)
                      · exact Or.inl rfl
                      · exact Or.inr rfl
                      · rw [hp_inc_iff] at hinc; exact absurd hinc (hne_k3_0 k)
                      · rw [hp_inc_iff] at hinc; exact absurd hinc (hne_k3_p1 k)
                    · rintro (rfl | rfl)
                      · exact ⟨Or.inr (Or.inl rfl), (hc_inc_iff (k + 2) (k + 3)).mpr (Or.inr (heq_2_3 k))⟩
                      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), (hc_inc_iff (k + 3) (k + 3)).mpr (Or.inl rfl)⟩
                  rw [hfilt, Finset.card_pair (hc_inj_pair _ _ (hne_23 k))]
              have hY_conn : Y.card = 4 → ∀ a ∈ Y, ∀ b ∈ Y, (H.toSimpleGraph (LX ∪ F_Y)).Reachable a b := by
                intro _ a ha b hb
                rw [← hy_img] at ha hb
                rcases Finset.mem_image.mp ha with ⟨ia, _, rfl⟩
                rcases Finset.mem_image.mp hb with ⟨ib, _, rfl⟩
                have hadj_c : ∀ j : Fin 4, c j ∈ F_Y →
                    (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y j) (y (j + 1)) := fun j hj =>
                  SimpleGraph.Adj.reachable ⟨c j, Finset.mem_union_right _ hj, (hc_spec j).2⟩
                have hr1 : (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y (k + 1)) (y (k + 2)) :=
                  by simpa [add_assoc] using hadj_c (k + 1) (by simp [F_Y])
                have hr2 : (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y (k + 2)) (y (k + 3)) :=
                  by simpa [add_assoc] using hadj_c (k + 2) (by simp [F_Y])
                have hr3 : (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y (k + 3)) (y k) := by
                  have h := hadj_c (k + 3) (by simp [F_Y])
                  have hk4 : ∀ a : Fin 4, a + 3 + 1 = a := by decide
                  rwa [hk4 k] at h
                have hall : ∀ j : Fin 4, (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y (k + 1)) (y j) := by
                  intro j
                  have hfin4 : ∀ a b : Fin 4, a = b ∨ a = b + 1 ∨ a = b + 2 ∨ a = b + 3 := by decide
                  rcases hfin4 j k with rfl | rfl | rfl | rfl
                  · exact (hr1.trans hr2).trans hr3
                  · exact SimpleGraph.Reachable.refl _
                  · exact hr1
                  · exact hr1.trans hr2
                exact (hall ia).symm.trans (hall ib)
              exact ⟨LX ∪ F_Y, hglue_four P₁ hP₁sub hP₁card F_X hFX2 hFXm he₀X F_Y hFYsub hFY2 hFY_match hY_conn⟩
            · -- 4-port case: ALL 4 ports p 0, p 1, p 2, p 3 are in LX!
              have hP1_eq : LX ∩ P₁ = P₁ := by
                have h1 := capFourShore_deg_c1 H X P₁ hP₁sub F_X
                have h2 : (capFourShore H X P₁).deg F_X none = 2 := hFX2 none
                simp only [hlink, ↓reduceIte, zero_add] at h1
                change (capFourShore H X P₁).deg F_X none = (LX ∩ P₁).card at h1
                exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
              have hP2_eq' : LX ∩ {p 1, p 3} = {p 1, p 3} := by
                have h1 := capFourShore_deg_c2 H X P₁ F_X
                have h2 : (capFourShore H X P₁).deg F_X (some none) = 2 := hFX2 (some none)
                rw [hP2_eq] at h1
                simp only [hlink, ↓reduceIte, zero_add] at h1
                change (capFourShore H X P₁).deg F_X (some none) = (LX ∩ {p 1, p 3}).card at h1
                have hp13 : p 1 ≠ p 3 := fun h => by have := hp_inj h; revert this; decide
                exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                  (by rw [Finset.card_pair hp13]; omega)
              have hLX_all_ports : LX ∩ H.edgesCut Y = H.edgesCut Y := by
                ext e; simp only [mem_inter, and_iff_right_iff_imp]
                intro heCut
                by_cases hp : e ∈ P₁
                · exact (Finset.mem_inter.mp (hP1_eq.symm ▸ hp)).1
                · have heP2 : e ∈ ({p 1, p 3} : Finset E) := by rw [← hP2_eq]; exact Finset.mem_sdiff.mpr ⟨hcutXY.symm ▸ heCut, hp⟩
                  exact (Finset.mem_inter.mp (hP2_eq'.symm ▸ heP2)).1
              -- Helper for choosing matching {c 0, c 2} or {c 1, c 3} on Y
              have hmatch_FY : ∀ (b : Bool),
                  let M_Y : Finset E := if b then {c 1, c 3} else {c 0, c 2}
                  let F_Y : Finset E := M_Y ∪ H.edgesCut Y
                  F_Y ⊆ H.edgesIn Y ∪ H.edgesCut Y ∧
                  (∀ v ∈ Y, H.deg F_Y v = 2) ∧
                  F_Y ∩ H.edgesCut Y = LX ∩ H.edgesCut Y := by
                intro b
                dsimp only
                let M_Y : Finset E := if b then {c 1, c 3} else {c 0, c 2}
                have hMYsub : M_Y ⊆ H.edgesIn Y := by
                  cases b <;> intro e he <;> simp only [M_Y, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton] at he
                  · rcases he with rfl | rfl <;> exact (hc_spec _).1
                  · rcases he with rfl | rfl <;> exact (hc_spec _).1
                have hdisj : Disjoint M_Y (H.edgesCut Y) :=
                  (H.disjoint_edgesIn_edgesCut Y).mono_left hMYsub
                refine ⟨Finset.union_subset (hMYsub.trans Finset.subset_union_left) Finset.subset_union_right, ?_, ?_⟩
                · intro v hv
                  rw [← hy_img] at hv
                  rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
                  have hdeg_split : H.deg (M_Y ∪ H.edgesCut Y) (y j) =
                      H.deg M_Y (y j) + H.deg (H.edgesCut Y) (y j) := by
                    unfold Coset.Multigraph.deg
                    rw [Finset.filter_union, Finset.card_union_of_disjoint
                      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
                  rw [hdeg_split]
                  have hdeg_cut : H.deg (H.edgesCut Y) (y j) = 1 := by
                    unfold Coset.Multigraph.deg
                    have hfilt : (H.edgesCut Y).filter (fun e => H.u e = y j ∨ H.v e = y j) = {p j} := by
                      ext e; simp only [mem_filter, mem_singleton]
                      constructor
                      · rintro ⟨he, hinc⟩
                        rw [← hp_img] at he
                        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
                        rw [(hp_inc_iff i j).mp hinc]
                      · rintro rfl; exact ⟨hp_cut j, hp_inc j⟩
                    rw [hfilt, Finset.card_singleton]
                  have hdeg_MY : H.deg M_Y (y j) = 1 := by
                    unfold Coset.Multigraph.deg
                    cases b
                    · simp only [M_Y, Bool.false_eq_true, ↓reduceIte]
                      match j with
                      | 0 =>
                        have : ({c 0, c 2} : Finset E).filter (fun e => H.u e = y 0 ∨ H.v e = y 0) = {c 0} := by
                          ext e; simp only [mem_filter, mem_insert, mem_singleton]
                          constructor
                          · rintro ⟨rfl | rfl, h⟩; rfl; rw [hc_inc_iff] at h; exact absurd h (by decide)
                          · rintro rfl; exact ⟨Or.inl rfl, (hc_inc_iff 0 0).mpr (Or.inl rfl)⟩
                        rw [this, Finset.card_singleton]
                      | 1 =>
                        have : ({c 0, c 2} : Finset E).filter (fun e => H.u e = y 1 ∨ H.v e = y 1) = {c 0} := by
                          ext e; simp only [mem_filter, mem_insert, mem_singleton]
                          constructor
                          · rintro ⟨rfl | rfl, h⟩; rfl; rw [hc_inc_iff] at h; exact absurd h (by decide)
                          · rintro rfl; exact ⟨Or.inl rfl, (hc_inc_iff 0 1).mpr (by decide)⟩
                        rw [this, Finset.card_singleton]
                      | 2 =>
                        have : ({c 0, c 2} : Finset E).filter (fun e => H.u e = y 2 ∨ H.v e = y 2) = {c 2} := by
                          ext e; simp only [mem_filter, mem_insert, mem_singleton]
                          constructor
                          · rintro ⟨rfl | rfl, h⟩; rw [hc_inc_iff] at h; exact absurd h (by decide); rfl
                          · rintro rfl; exact ⟨Or.inr rfl, (hc_inc_iff 2 2).mpr (Or.inl rfl)⟩
                        rw [this, Finset.card_singleton]
                      | 3 =>
                        have : ({c 0, c 2} : Finset E).filter (fun e => H.u e = y 3 ∨ H.v e = y 3) = {c 2} := by
                          ext e; simp only [mem_filter, mem_insert, mem_singleton]
                          constructor
                          · rintro ⟨rfl | rfl, h⟩; rw [hc_inc_iff] at h; exact absurd h (by decide); rfl
                          · rintro rfl; exact ⟨Or.inr rfl, (hc_inc_iff 2 3).mpr (by decide)⟩
                        rw [this, Finset.card_singleton]
                    · simp only [M_Y, ↓reduceIte]
                      match j with
                      | 0 =>
                        have : ({c 1, c 3} : Finset E).filter (fun e => H.u e = y 0 ∨ H.v e = y 0) = {c 3} := by
                          ext e; simp only [mem_filter, mem_insert, mem_singleton]
                          constructor
                          · rintro ⟨rfl | rfl, h⟩; rw [hc_inc_iff] at h; exact absurd h (by decide); rfl
                          · rintro rfl; exact ⟨Or.inr rfl, (hc_inc_iff 3 0).mpr (by decide)⟩
                        rw [this, Finset.card_singleton]
                      | 1 =>
                        have : ({c 1, c 3} : Finset E).filter (fun e => H.u e = y 1 ∨ H.v e = y 1) = {c 1} := by
                          ext e; simp only [mem_filter, mem_insert, mem_singleton]
                          constructor
                          · rintro ⟨rfl | rfl, h⟩; rfl; rw [hc_inc_iff] at h; exact absurd h (by decide)
                          · rintro rfl; exact ⟨Or.inl rfl, (hc_inc_iff 1 1).mpr (Or.inl rfl)⟩
                        rw [this, Finset.card_singleton]
                      | 2 =>
                        have : ({c 1, c 3} : Finset E).filter (fun e => H.u e = y 2 ∨ H.v e = y 2) = {c 1} := by
                          ext e; simp only [mem_filter, mem_insert, mem_singleton]
                          constructor
                          · rintro ⟨rfl | rfl, h⟩; rfl; rw [hc_inc_iff] at h; exact absurd h (by decide)
                          · rintro rfl; exact ⟨Or.inl rfl, (hc_inc_iff 1 2).mpr (by decide)⟩
                        rw [this, Finset.card_singleton]
                      | 3 =>
                        have : ({c 1, c 3} : Finset E).filter (fun e => H.u e = y 3 ∨ H.v e = y 3) = {c 3} := by
                          ext e; simp only [mem_filter, mem_insert, mem_singleton]
                          constructor
                          · rintro ⟨rfl | rfl, h⟩; rw [hc_inc_iff] at h; exact absurd h (by decide); rfl
                          · rintro rfl; exact ⟨Or.inr rfl, (hc_inc_iff 3 3).mpr (Or.inl rfl)⟩
                        rw [this, Finset.card_singleton]
                  omega
                · rw [hLX_all_ports, Finset.union_inter_distrib_right,
                      Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.empty_union, Finset.inter_self]
              -- Choose M_B = {c 1, c 3} if y 0 ~ y 1 in LX, else M_A = {c 0, c 2}!
              by_cases hr01 : (H.toSimpleGraph LX).Reachable (y 0) (y 1)
              · let F_Y : Finset E := ({c 1, c 3} : Finset E) ∪ H.edgesCut Y
                have hm := hmatch_FY true
                have hY_conn : Y.card = 4 → ∀ a ∈ Y, ∀ b ∈ Y, (H.toSimpleGraph (LX ∪ F_Y)).Reachable a b := by
                  intro _ a ha b hb
                  rw [← hy_img] at ha hb
                  rcases Finset.mem_image.mp ha with ⟨ia, _, rfl⟩
                  rcases Finset.mem_image.mp hb with ⟨ib, _, rfl⟩
                  have hr01' : (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y 0) (y 1) :=
                    H.reachable_mono Finset.subset_union_left hr01
                  have hr12 : (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y 1) (y 2) :=
                    SimpleGraph.Adj.reachable ⟨c 1, Finset.mem_union_right _ (by simp [F_Y]), (hc_spec 1).2⟩
                  have hr30 : (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y 3) (y 0) :=
                    SimpleGraph.Adj.reachable ⟨c 3, Finset.mem_union_right _ (by simp [F_Y]), (hc_spec 3).2⟩
                  have hall : ∀ j : Fin 4, (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y 0) (y j) := fun j => by
                    fin_cases j
                    · exact SimpleGraph.Reachable.refl _
                    · exact hr01'
                    · exact hr01'.trans hr12
                    · exact hr30.symm
                  exact (hall ia).symm.trans (hall ib)
                exact ⟨LX ∪ F_Y, hglue_four P₁ hP₁sub hP₁card F_X hFX2 hFXm he₀X F_Y hm.1 hm.2.1 hm.2.2 hY_conn⟩
              · -- ¬ (y 0 ~ y 1) in LX: by handshaking on the LX-component of y 0, y 0 ~ y 2 or y 0 ~ y 3 in LX!
                have hr0_23 : (H.toSimpleGraph LX).Reachable (y 0) (y 2) ∨
                    (H.toSimpleGraph LX).Reachable (y 0) (y 3) := by
                  let C0 : Finset V := Finset.univ.filter fun w => (H.toSimpleGraph LX).Reachable (y 0) w
                  have hcut0 : (LX ∩ H.edgesCut C0).card = 0 := by
                    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                    intro f hf
                    have hm := Finset.mem_inter.mp hf
                    rcases (mem_edgesCut_iff H C0 f).mp hm.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
                    · exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        ((Finset.mem_filter.mp hu).2).trans (SimpleGraph.Adj.reachable ⟨f, hm.1, Or.inl ⟨rfl, rfl⟩⟩)⟩)
                    · exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        ((Finset.mem_filter.mp hv).2).trans (SimpleGraph.Adj.reachable ⟨f, hm.1, Or.inr ⟨rfl, rfl⟩⟩)⟩)
                  have hsum_even : Even (∑ w ∈ C0, H.deg LX w) := by
                    have hhs := sum_deg_eq_two_mul_inter_edgesIn_add_inter_edgesCut H LX C0
                    rw [hcut0, add_zero] at hhs
                    exact ⟨(LX ∩ H.edgesIn C0).card, by omega⟩
                  have hdegLX : ∀ w : V, H.deg LX w = if w ∈ Y then 1 else 2 := by
                    intro w
                    by_cases hw : w ∈ Y
                    · simp only [hw, ↓reduceIte]
                      rw [← hy_img] at hw
                      rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
                      unfold Coset.Multigraph.deg
                      have hfilt : LX.filter (fun e => H.u e = y j ∨ H.v e = y j) = {p j} := by
                        ext e; simp only [mem_filter, mem_singleton]
                        constructor
                        · rintro ⟨heLX, hinc⟩
                          have hcut : e ∈ H.edgesCut Y := by
                            rcases Finset.mem_union.mp (liftCapFourEdges_subset H X F_X heLX) with hinX | hcutX
                            · simp only [Coset.Multigraph.edgesIn, mem_filter, mem_univ, true_and, X, mem_sdiff] at hinX
                              have hyj : y j ∈ Y := hy_img ▸ Finset.mem_image_of_mem y (Finset.mem_univ j)
                              rcases hinc with hu | hv
                              · exact absurd (hu ▸ hyj) hinX.1
                              · exact absurd (hv ▸ hyj) hinX.2
                            · exact hcutXY ▸ hcutX
                          rw [← hp_img] at hcut
                          rcases Finset.mem_image.mp hcut with ⟨i, _, rfl⟩
                          rw [(hp_inc_iff i j).mp hinc]
                        · rintro rfl
                          exact ⟨(Finset.mem_inter.mp (hLX_all_ports.symm ▸ hp_cut j)).1, hp_inc j⟩
                      rw [hfilt, Finset.card_singleton]
                    · simp only [hw, ↓reduceIte]
                      have hwX : w ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩
                      exact (capFourShore_deg_interior H X P₁ F_X ⟨w, hwX⟩).symm.trans
                        (hFX2 (some (some ⟨w, hwX⟩)))
                  by_contra hneither
                  push Not at hneither
                  have hy0C : y 0 ∈ C0 := by simp [C0]
                  have hC0Y : ∀ w ∈ C0.erase (y 0), w ∉ Y := by
                    intro w hw hwY
                    rw [← hy_img] at hwY
                    rcases Finset.mem_image.mp hwY with ⟨j, _, rfl⟩
                    have hr : (H.toSimpleGraph LX).Reachable (y 0) (y j) :=
                      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
                    fin_cases j
                    · exact (Finset.mem_erase.mp hw).1 rfl
                    · exact hr01 hr
                    · exact hneither.1 hr
                    · exact hneither.2 hr
                  have hsum_odd : Odd (∑ w ∈ C0, H.deg LX w) := by
                    have hy0Y : y 0 ∈ Y := hy_img ▸ Finset.mem_image_of_mem y (Finset.mem_univ 0)
                    rw [← Finset.add_sum_erase _ _ hy0C, hdegLX (y 0)]
                    simp only [hy0Y, ↓reduceIte]
                    have hrest : ∑ w ∈ C0.erase (y 0), H.deg LX w = 2 * (C0.erase (y 0)).card := by
                      calc ∑ w ∈ C0.erase (y 0), H.deg LX w
                          = ∑ _w ∈ C0.erase (y 0), 2 :=
                            Finset.sum_congr rfl fun w hw => by rw [hdegLX w]; simp [hC0Y w hw]
                        _ = 2 * (C0.erase (y 0)).card := by simp [mul_comm]
                    rw [hrest]; exact ⟨(C0.erase (y 0)).card, by omega⟩
                  exact (Nat.not_even_iff_odd.mpr hsum_odd) hsum_even
                let F_Y : Finset E := ({c 0, c 2} : Finset E) ∪ H.edgesCut Y
                have hm := hmatch_FY false
                have hY_conn : Y.card = 4 → ∀ a ∈ Y, ∀ b ∈ Y, (H.toSimpleGraph (LX ∪ F_Y)).Reachable a b := by
                  intro _ a ha b hb
                  rw [← hy_img] at ha hb
                  rcases Finset.mem_image.mp ha with ⟨ia, _, rfl⟩
                  rcases Finset.mem_image.mp hb with ⟨ib, _, rfl⟩
                  have hr01' : (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y 0) (y 1) :=
                    SimpleGraph.Adj.reachable ⟨c 0, Finset.mem_union_right _ (by simp [F_Y]), (hc_spec 0).2⟩
                  have hr23' : (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y 2) (y 3) :=
                    SimpleGraph.Adj.reachable ⟨c 2, Finset.mem_union_right _ (by simp [F_Y]), (hc_spec 2).2⟩
                  have hr02' : (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y 0) (y 2) := by
                    rcases hr0_23 with h02 | h03
                    · exact H.reachable_mono Finset.subset_union_left h02
                    · exact (H.reachable_mono Finset.subset_union_left h03).trans hr23'.symm
                  have hall : ∀ j : Fin 4, (H.toSimpleGraph (LX ∪ F_Y)).Reachable (y 0) (y j) := fun j => by
                    fin_cases j
                    · exact SimpleGraph.Reachable.refl _
                    · exact hr01'
                    · exact hr02'
                    · exact hr02'.trans hr23'
                  exact (hall ia).symm.trans (hall ib)
                exact ⟨LX ∪ F_Y, hglue_four P₁ hP₁sub hP₁card F_X hFX2 hFXm he₀X F_Y hm.1 hm.2.1 hm.2.2 hY_conn⟩
          · -- General |Y| > 4 case: build the auxiliary 4-cycle on the 4 ports of H.edgesCut Y!
            have hcard_cut : Fintype.card (H.edgesCut Y) = 4 := by
              rw [Fintype.card_coe]; exact hY.2.2
            let eEquiv : Fin 4 ≃ {e : E // e ∈ H.edgesCut Y} :=
              (Fintype.equivFinOfCardEq hcard_cut).symm
            let port : Fin 4 → E := fun i => (eEquiv i).1
            have hport_cut : ∀ i : Fin 4, port i ∈ H.edgesCut Y := fun i => (eEquiv i).2
            have hport_inj : Function.Injective port := fun i j hij =>
              eEquiv.injective (Subtype.ext hij)
            have hport_img : Finset.univ.image port = H.edgesCut Y := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact hport_cut i
              · rw [Finset.card_image_of_injective _ hport_inj, Finset.card_univ, Fintype.card_fin, hY.2.2]
            let R : Fin 4 → Fin 4 → Prop := fun i j => i ≠ j ∧ RealizesTwoPorts H Y (port i) (port j)
            have hR_sym : ∀ i j, R i j → R j i := fun i j ⟨hne, F_Y, h1, h2, h3'⟩ =>
              ⟨hne.symm, F_Y, h1, h2, by rw [h3', Finset.pair_comm]⟩
            have hR_deg : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 4, k ≠ i ∧ k ≠ j ∧ R i k := by
              intro i j hij
              obtain ⟨e₃, he₃_cut, hne1, hne2, hreal⟩ :=
                four_port_realizable_step H hreg h3 h3cut hY (hport_cut i) (hport_cut j) (fun h => hij (hport_inj h))
              let k : Fin 4 := eEquiv.symm ⟨e₃, he₃_cut⟩
              have hpk : port k = e₃ := congrArg Subtype.val (eEquiv.apply_symm_apply ⟨e₃, he₃_cut⟩)
              refine ⟨k, fun h => hne1 (hpk.symm.trans (congrArg port h)),
                fun h => hne2 (hpk.symm.trans (congrArg port h)),
                fun h => hne1 (hpk.symm.trans (congrArg port h.symm)), hpk.symm ▸ hreal⟩
            obtain ⟨a, b, c_idx, d, hab, hac, had, hbc, hbd, hcd, hRab, hRbc, hRcd, hRda⟩ :=
              exists_four_cycle_fin4 R (fun _ h => h.1 rfl) hR_sym hR_deg
            -- Cap X with opposite pair P₁ = {port a, port c_idx}
            let P₁ : Finset E := {port a, port c_idx}
            have hP₁sub : P₁ ⊆ H.edgesCut X := by
              rw [hcutXY]
              intro e he; simp only [P₁, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl <;> exact hport_cut _
            have hP₁card : P₁.card = 2 := Finset.card_pair (fun h => hac (hport_inj h))
            have hP2_eq : H.edgesCut X \ P₁ = {port b, port d} := by
              have h4set : ({a, b, c_idx, d} : Finset (Fin 4)) = Finset.univ :=
                Finset.eq_univ_of_card _ (by
                  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
                      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
                      Finset.card_pair hcd, Fintype.card_fin])
              rw [hcutXY, ← hport_img]
              ext e; simp only [P₁, mem_sdiff, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
              constructor
              · rintro ⟨⟨i, rfl⟩, hnot⟩
                have hi_cases : i = a ∨ i = b ∨ i = c_idx ∨ i = d := by
                  have : i ∈ ({a, b, c_idx, d} : Finset (Fin 4)) := h4set ▸ Finset.mem_univ i
                  simpa only [Finset.mem_insert, Finset.mem_singleton] using this
                rcases hi_cases with rfl | rfl | rfl | rfl
                · exact absurd (Or.inl rfl) hnot
                · exact Or.inl rfl
                · exact absurd (Or.inr rfl) hnot
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨⟨b, rfl⟩, by rintro (h | h); exact hab (hport_inj h).symm; exact hbc (hport_inj h)⟩
                · exact ⟨⟨d, rfl⟩, by rintro (h | h); exact had (hport_inj h).symm; exact hcd (hport_inj h).symm⟩
            let HcapX := capFourShore H X P₁
            let e₀X : CapFourEdge H X := some ⟨e₀, (mem_edgesIn_union_edgesCut_iff H X e₀).mpr (Or.inl hv₀X)⟩
            obtain ⟨F_X, hFX2, he₀X, hFXm⟩ := ih _ hX_lt HcapX rfl
              (capFourShore_regular H hreg X hX.2.2 P₁ hP₁sub hP₁card)
              (capFourShore_threeEC H hreg h3 h3cut hX P₁ hP₁sub hP₁card) e₀X
            let LX := liftCapFourEdges H X F_X
            -- Obtain matching F_Y on Y depending on whether cap link `none ∈ F_X`!
            have hex_FY : ∃ F_Y : Finset E, F_Y ⊆ H.edgesIn Y ∪ H.edgesCut Y ∧
                (∀ y ∈ Y, H.deg F_Y y = 2) ∧ F_Y ∩ H.edgesCut Y = LX ∩ H.edgesCut Y := by
              by_cases hlink : (none : CapFourEdge H X) ∈ F_X
              · have hdeg1 : (LX ∩ P₁).card = 1 := by
                  have h1 := capFourShore_deg_c1 H X P₁ hP₁sub F_X
                  have h2 : (capFourShore H X P₁).deg F_X none = 2 := hFX2 none
                  simp only [hlink, ↓reduceIte] at h1
                  change (capFourShore H X P₁).deg F_X none = 1 + (LX ∩ P₁).card at h1
                  omega
                have hdeg2 : (LX ∩ {port b, port d}).card = 1 := by
                  have h1 := capFourShore_deg_c2 H X P₁ F_X
                  have h2 : (capFourShore H X P₁).deg F_X (some none) = 2 := hFX2 (some none)
                  rw [hP2_eq] at h1
                  simp only [hlink, ↓reduceIte] at h1
                  change (capFourShore H X P₁).deg F_X (some none) = 1 + (LX ∩ {port b, port d}).card at h1
                  omega
                obtain ⟨q₁, hq1_eq⟩ := Finset.card_eq_one.mp hdeg1
                obtain ⟨q₂, hq2_eq⟩ := Finset.card_eq_one.mp hdeg2
                have hq1_mem : q₁ ∈ LX ∩ P₁ := by rw [hq1_eq]; simp
                have hq2_mem : q₂ ∈ LX ∩ {port b, port d} := by rw [hq2_eq]; simp
                have htrace : LX ∩ H.edgesCut Y = {q₁, q₂} := by
                  ext e; simp only [mem_inter, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨heLX, heCut⟩
                    by_cases hp : e ∈ P₁
                    · have : e ∈ LX ∩ P₁ := Finset.mem_inter.mpr ⟨heLX, hp⟩
                      rw [hq1_eq, Finset.mem_singleton] at this; exact Or.inl this
                    · have heP2 : e ∈ ({port b, port d} : Finset E) := by
                        rw [← hP2_eq]; exact Finset.mem_sdiff.mpr ⟨hcutXY.symm ▸ heCut, hp⟩
                      have : e ∈ LX ∩ ({port b, port d} : Finset E) := Finset.mem_inter.mpr ⟨heLX, heP2⟩
                      rw [hq2_eq, Finset.mem_singleton] at this; exact Or.inr this
                  · rintro (rfl | rfl)
                    · exact ⟨(Finset.mem_inter.mp hq1_mem).1, hcutXY ▸ hP₁sub (Finset.mem_inter.mp hq1_mem).2⟩
                    · exact ⟨(Finset.mem_inter.mp hq2_mem).1,
                        hcutXY ▸ (Finset.mem_sdiff.mp (hP2_eq.symm ▸ (Finset.mem_inter.mp hq2_mem).2)).1⟩
                have h1 : q₁ = port a ∨ q₁ = port c_idx := by
                  have := (Finset.mem_inter.mp hq1_mem).2; simp [P₁] at this; exact this
                have h2 : q₂ = port b ∨ q₂ = port d := by
                  have := (Finset.mem_inter.mp hq2_mem).2; simp at this; exact this
                rw [htrace]
                rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                · exact hRab.2
                · obtain ⟨F_Y, h1', h2', h3'⟩ := hRda.2
                  exact ⟨F_Y, h1', h2', by rw [h3', Finset.pair_comm]⟩
                · obtain ⟨F_Y, h1', h2', h3'⟩ := hRbc.2
                  exact ⟨F_Y, h1', h2', by rw [h3', Finset.pair_comm]⟩
                · exact hRcd.2
              · -- 4-port case: all 4 ports are in LX!
                have hP1_eq : LX ∩ P₁ = P₁ := by
                  have h1 := capFourShore_deg_c1 H X P₁ hP₁sub F_X
                  have h2 : (capFourShore H X P₁).deg F_X none = 2 := hFX2 none
                  simp only [hlink, ↓reduceIte, zero_add] at h1
                  change (capFourShore H X P₁).deg F_X none = (LX ∩ P₁).card at h1
                  exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
                have hP2_eq' : LX ∩ {port b, port d} = {port b, port d} := by
                  have h1 := capFourShore_deg_c2 H X P₁ F_X
                  have h2 : (capFourShore H X P₁).deg F_X (some none) = 2 := hFX2 (some none)
                  rw [hP2_eq] at h1
                  simp only [hlink, ↓reduceIte, zero_add] at h1
                  change (capFourShore H X P₁).deg F_X (some none) = (LX ∩ {port b, port d}).card at h1
                  exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                    (by rw [Finset.card_pair (fun h => hbd (hport_inj h))]; omega)
                have hLX_all : LX ∩ H.edgesCut Y = H.edgesCut Y := by
                  ext e; simp only [mem_inter, and_iff_right_iff_imp]
                  intro heCut
                  by_cases hp : e ∈ P₁
                  · exact (Finset.mem_inter.mp (hP1_eq.symm ▸ hp)).1
                  · have heP2 : e ∈ ({port b, port d} : Finset E) := by
                      rw [← hP2_eq]; exact Finset.mem_sdiff.mpr ⟨hcutXY.symm ▸ heCut, hp⟩
                    exact (Finset.mem_inter.mp (hP2_eq'.symm ▸ heP2)).1
                obtain ⟨F_Y, h1', h2', h3'⟩ := four_port_realize_all_four H hreg h3 h3cut hY
                exact ⟨F_Y, h1', h2', h3'.trans hLX_all.symm⟩
            obtain ⟨F_Y, hFYsub, hFY2, hFY_match⟩ := hex_FY
            exact ⟨LX ∪ F_Y, hglue_four P₁ hP₁sub hP₁card F_X hFX2 hFXm he₀X F_Y hFYsub hFY2 hFY_match
              (fun h4 => absurd h4 hY4)⟩
        · -- Subcase 2a: No large 4-edge cut exists! Simply use Schönberger's 2-factor omitting e₀!
          push Not at h4cut
          obtain ⟨F, hF2, he₀F⟩ := exists_twoFactor_omit_edge H hreg
            (three_edge_connected_connected h3) (isKEdgeConnected_mono (by omega) h3) e₀
          refine ⟨F, hF2, he₀F, ?_⟩
          intro S hSne hSnu hS4
          by_cases hsmall : S.card ≤ 2
          · exact twoFactor_meets_small_cut H hreg h3 F hF2 S hSne hSnu hsmall
          · by_cases hsmallc : (Finset.univ \ S).card ≤ 2
            · rw [← BlockGluing.edgesCut_compl H S]
              have hne' : (Finset.univ \ S).Nonempty := by
                by_contra h
                rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
                exact hSnu (Finset.Subset.antisymm (Finset.subset_univ _) h)
              have hnu' : Finset.univ \ S ≠ Finset.univ := by
                intro h; obtain ⟨x, hx⟩ := hSne
                have : x ∈ Finset.univ \ S := by rw [h]; exact Finset.mem_univ x
                exact (Finset.mem_sdiff.mp this).2 hx
              exact twoFactor_meets_small_cut H hreg h3 F hF2 (Finset.univ \ S) hne' hnu' hsmallc
            · have hS3 : 3 ≤ (H.edgesCut S).card := h3 S hSne hSnu
              have hSeq4 : (H.edgesCut S).card = 4 := by
                by_contra hne4
                exact h3cut S ⟨by omega, by omega, by omega⟩
              exact absurd ⟨by omega, by omega, hSeq4⟩ (h4cut S)

end PrescribedFactorMain

/-! ## Section 5: Square Merges (Lemma 8.3) and Quotient Light-Square Exclusion -/

section SquareMerges

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Square Merges (Lemma 8.3):**
Every minimal cubic block `(B, o)` and edge `e₀` incident to `o` admits a `BlockFactor B o`
omitting `e₀` (i.e., a 2-factor meeting every 3- and 4-edge cut with no forbidden alternating
square avoiding `o`). -/
theorem exists_square_merged_factor
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (o : V) (e₀ : E) (he₀ : e₀ ∈ incidentEdges B o) :
    ∃ BF : BlockFactor B o, e₀ ∉ BF.edges := by
  classical
  -- Induct on `numComponents B F` starting from `exists_prescribed_factor`!
  suffices hstep : ∀ (k : ℕ) (F : Finset E), numComponents B F = k →
      IsTwoFactor B F → e₀ ∉ F → MeetsThreeFourCuts B F →
      ∃ BF : BlockFactor B o, e₀ ∉ BF.edges by
    obtain ⟨F, hF2, he₀F, hFm⟩ := exists_prescribed_factor B hmin.2.1 hmin.2.2.1 e₀
    exact hstep (numComponents B F) F rfl hF2 he₀F hFm
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro F hcard hF2 he₀F hFm
    by_cases hsq : HasForbiddenSquare B F o
    · obtain ⟨v, e, hv_inj, hv_neo, hedge, he0F, he2F, he1nF, he3nF, hnotReach⟩ := hsq
      -- Check e 0 ≠ e 2 and e 1 ≠ e 3
      have he02 : e 0 ≠ e 2 := by
        intro heq
        have h0 := hedge 0
        have h2 := heq ▸ hedge 2
        rcases h0 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> rcases h2 with ⟨h3', h4'⟩ | ⟨h3', h4'⟩
        · exact absurd (hv_inj (h1.symm.trans h3')) (by decide)
        · exact absurd (hv_inj (h1.symm.trans h3')) (by decide)
        · exact absurd (hv_inj (h1.symm.trans h3')) (by decide)
        · exact absurd (hv_inj (h1.symm.trans h3')) (by decide)
      have he13 : e 1 ≠ e 3 := by
        intro heq
        have h1 := hedge 1
        have h3 := heq ▸ hedge 3
        rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h3 with ⟨c, d⟩ | ⟨c, d⟩
        · exact absurd (hv_inj (a.symm.trans c)) (by decide)
        · exact absurd (hv_inj (a.symm.trans c)) (by decide)
        · exact absurd (hv_inj (a.symm.trans c)) (by decide)
        · exact absurd (hv_inj (a.symm.trans c)) (by decide)
      have he_inc_iff : ∀ (i : Fin 4) (x : V),
          (B.u (e i) = x ∨ B.v (e i) = x) ↔ x = v i ∨ x = v (i + 1) := by
        intro i x
        rcases hedge i with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv]; tauto
        · rw [hu, hv]; tauto
      let F_mid : Finset E := (F.erase (e 0)).erase (e 2)
      let F' : Finset E := insert (e 1) (insert (e 3) F_mid)
      have he1_notmid : e 1 ∉ F_mid := fun h => he1nF (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have he3_notmid : e 3 ∉ F_mid := fun h => he3nF (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      -- 1. e₀ ∉ F' (since e₀ is incident to o, while neither e 1 nor e 3 is incident to o!)
      have he₀F' : e₀ ∉ F' := by
        simp only [F', F_mid, mem_insert, mem_erase, not_or]
        refine ⟨?_, ?_, fun h => he₀F h.2.2⟩
        · rintro rfl
          have hinc := (Finset.mem_filter.mp he₀).2
          rcases (he_inc_iff 1 o).mp hinc with h | h
          · exact hv_neo 1 h.symm
          · exact hv_neo (1 + 1) h.symm
        · rintro rfl
          have hinc := (Finset.mem_filter.mp he₀).2
          rcases (he_inc_iff 3 o).mp hinc with h | h
          · exact hv_neo 3 h.symm
          · exact hv_neo (3 + 1) h.symm
      -- 2. IsTwoFactor B F'
      have hF'2 : IsTwoFactor B F' := by
        intro x
        have hinc_card : ∀ (A : Finset E) (f : E), f ∉ A →
            B.deg (insert f A) x = B.deg A x + if B.u f = x ∨ B.v f = x then 1 else 0 := by
          intro A f hf
          unfold Coset.Multigraph.deg
          by_cases h : B.u f = x ∨ B.v f = x
          · simp only [Finset.filter_insert, h, ↓reduceIte]
            exact Finset.card_insert_of_notMem (fun hm => hf (Finset.mem_filter.mp hm).1)
          · simp only [Finset.filter_insert, h, ↓reduceIte, add_zero]
        have herase_card : ∀ (A : Finset E) (f : E), f ∈ A →
            B.deg (A.erase f) x + (if B.u f = x ∨ B.v f = x then 1 else 0) = B.deg A x := by
          intro A f hf
          have h := hinc_card (A.erase f) f (Finset.notMem_erase f A)
          rw [Finset.insert_erase hf] at h; omega
        have h1 := hinc_card (insert (e 3) F_mid) (e 1) (by simp [he13, he1_notmid])
        have h2 := hinc_card F_mid (e 3) he3_notmid
        have h3' : B.deg F_mid x + (if B.u (e 2) = x ∨ B.v (e 2) = x then 1 else 0) = B.deg (F.erase (e 0)) x :=
          herase_card (F.erase (e 0)) (e 2) (Finset.mem_erase.mpr ⟨he02.symm, he2F⟩)
        have h4' := herase_card F (e 0) he0F
        have hFx : B.deg F x = 2 := hF2 x
        have hbal : (if B.u (e 1) = x ∨ B.v (e 1) = x then 1 else 0) +
            (if B.u (e 3) = x ∨ B.v (e 3) = x then 1 else 0) =
            (if B.u (e 0) = x ∨ B.v (e 0) = x then 1 else 0) +
            (if B.u (e 2) = x ∨ B.v (e 2) = x then 1 else 0) := by
          simp_rw [he_inc_iff]
          by_cases hx0 : x = v 0
          · subst hx0; simp [hv_inj.eq_iff]
          · by_cases hx1 : x = v 1
            · subst hx1; simp [hv_inj.eq_iff]
            · by_cases hx2 : x = v 2
              · subst hx2; simp [hv_inj.eq_iff]
              · by_cases hx3 : x = v 3
                · subst hx3; simp [hv_inj.eq_iff]
                · simp [hx0, hx1, hx2, hx3]
        change B.deg (insert (e 1) (insert (e 3) F_mid)) x = 2
        omega
      -- 3. Reachability coarsening: every pair reachable in F is reachable in F_mid ⊆ F'!
      have he0_reach_mid : (B.toSimpleGraph F_mid).Reachable (B.u (e 0)) (B.v (e 0)) := by
        have hr0 := reachable_erase_of_isTwoFactor B hF2 he0F
        obtain ⟨p⟩ := hr0
        -- No edge of p can be e 2 (since every vertex on p is reachable from v 0 in F,
        -- whereas B.u (e 2) ∈ {v 2, v 3} is NOT reachable from v 0 in F!)
        have hno_e2 : ∀ w : V, (B.toSimpleGraph (F.erase (e 0))).Reachable (B.u (e 0)) w →
            w ≠ B.u (e 2) ∧ w ≠ B.v (e 2) := by
          intro w hrw
          have hrF : (B.toSimpleGraph F).Reachable (v 0) w := by
            have hu0 : (B.toSimpleGraph F).Reachable (v 0) (B.u (e 0)) := by
              rcases hedge 0 with ⟨hu, _⟩ | ⟨_, hv⟩
              · rw [hu]
              · exact SimpleGraph.Adj.reachable ⟨e 0, he0F, Or.inr ⟨rfl, hv⟩⟩
            exact hu0.trans (B.reachable_mono (Finset.erase_subset _ _) hrw)
          have hnot_u2 : ¬ (B.toSimpleGraph F).Reachable (v 0) (B.u (e 2)) := by
            intro h; apply hnotReach
            rcases hedge 2 with ⟨hu, _⟩ | ⟨_, hv⟩
            · exact hu ▸ h
            · exact h.trans (SimpleGraph.Adj.reachable ⟨e 2, he2F, Or.inl ⟨rfl, hv⟩⟩)
          have hnot_v2 : ¬ (B.toSimpleGraph F).Reachable (v 0) (B.v (e 2)) := by
            intro h; apply hnotReach
            rcases hedge 2 with ⟨hu, _⟩ | ⟨_, hv⟩
            · exact h.trans (SimpleGraph.Adj.reachable ⟨e 2, he2F, Or.inr ⟨hu, rfl⟩⟩)
            · exact hv ▸ h
          exact ⟨fun h => hnot_u2 (h ▸ hrF), fun h => hnot_v2 (h ▸ hrF)⟩
        have hwalk : ∀ {a b : V} (q : (B.toSimpleGraph (F.erase (e 0))).Walk a b),
            (B.toSimpleGraph (F.erase (e 0))).Reachable (B.u (e 0)) a →
            (B.toSimpleGraph F_mid).Reachable a b := by
          intro a b q
          induction q with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons x y z hadj _ ihq =>
            intro hra
            have hne2 := hno_e2 x hra
            rcases hadj with ⟨f, hf, hpair⟩
            have hfe2 : f ≠ e 2 := by
              rintro rfl
              rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hne2.1 h1.symm
              · exact hne2.2 h2.symm
            have hfmid : f ∈ F_mid := Finset.mem_erase.mpr ⟨hfe2, hf⟩
            have hstep : (B.toSimpleGraph F_mid).Adj x y := ⟨f, hfmid, hpair⟩
            exact hstep.reachable.trans (ihq (hra.trans (SimpleGraph.Adj.reachable ⟨f, hf, hpair⟩)))
        exact hwalk p (SimpleGraph.Reachable.refl _)
      have he2_reach_mid : (B.toSimpleGraph F_mid).Reachable (B.u (e 2)) (B.v (e 2)) := by
        have hr2 := reachable_erase_of_isTwoFactor B hF2 he2F
        obtain ⟨p⟩ := hr2
        have hno_e0 : ∀ w : V, (B.toSimpleGraph (F.erase (e 2))).Reachable (B.u (e 2)) w →
            w ≠ B.u (e 0) ∧ w ≠ B.v (e 0) := by
          intro w hrw
          have hrF : (B.toSimpleGraph F).Reachable (v 2) w := by
            have hu2 : (B.toSimpleGraph F).Reachable (v 2) (B.u (e 2)) := by
              rcases hedge 2 with ⟨hu, _⟩ | ⟨_, hv⟩
              · rw [hu]
              · exact SimpleGraph.Adj.reachable ⟨e 2, he2F, Or.inr ⟨rfl, hv⟩⟩
            exact hu2.trans (B.reachable_mono (Finset.erase_subset _ _) hrw)
          have hnot_u0 : ¬ (B.toSimpleGraph F).Reachable (v 2) (B.u (e 0)) := by
            intro h; apply hnotReach
            rcases hedge 0 with ⟨hu, _⟩ | ⟨_, hv⟩
            · exact (hu ▸ h).symm
            · exact (h.trans (SimpleGraph.Adj.reachable ⟨e 0, he0F, Or.inl ⟨rfl, hv⟩⟩)).symm
          have hnot_v0 : ¬ (B.toSimpleGraph F).Reachable (v 2) (B.v (e 0)) := by
            intro h; apply hnotReach
            rcases hedge 0 with ⟨hu, _⟩ | ⟨_, hv⟩
            · exact (h.trans (SimpleGraph.Adj.reachable ⟨e 0, he0F, Or.inr ⟨hu, rfl⟩⟩)).symm
            · exact (hv ▸ h).symm
          exact ⟨fun h => hnot_u0 (h ▸ hrF), fun h => hnot_v0 (h ▸ hrF)⟩
        have hwalk : ∀ {a b : V} (q : (B.toSimpleGraph (F.erase (e 2))).Walk a b),
            (B.toSimpleGraph (F.erase (e 2))).Reachable (B.u (e 2)) a →
            (B.toSimpleGraph F_mid).Reachable a b := by
          intro a b q
          induction q with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons x y z hadj _ ihq =>
            intro hra
            have hne0 := hno_e0 x hra
            rcases hadj with ⟨f, hf, hpair⟩
            have hfe0 : f ≠ e 0 := by
              rintro rfl
              rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hne0.1 h1.symm
              · exact hne0.2 h2.symm
            have hfmid : f ∈ F_mid := by
              simp only [F_mid, mem_erase] at hf ⊢
              exact ⟨hf.1, hfe0, hf.2⟩
            have hstep : (B.toSimpleGraph F_mid).Adj x y := ⟨f, hfmid, hpair⟩
            exact hstep.reachable.trans (ihq (hra.trans (SimpleGraph.Adj.reachable ⟨f, hf, hpair⟩)))
        exact hwalk p (SimpleGraph.Reachable.refl _)
      have hcoarsen : ∀ x y : V, (B.toSimpleGraph F).Reachable x y → (B.toSimpleGraph F').Reachable x y := by
        intro x y hxy
        have hsub : F_mid ⊆ F' := fun f hf => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hf)
        obtain ⟨p⟩ := hxy
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hadj _ ihp =>
          rcases hadj with ⟨f, hfF, hpair⟩
          have hstep : (B.toSimpleGraph F').Reachable a b := by
            by_cases hf0 : f = e 0
            · subst hf0
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact B.reachable_mono hsub he0_reach_mid
              · exact B.reachable_mono hsub he0_reach_mid.symm
            · by_cases hf2 : f = e 2
              · subst hf2
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact B.reachable_mono hsub he2_reach_mid
                · exact B.reachable_mono hsub he2_reach_mid.symm
              · have hfmid : f ∈ F_mid := Finset.mem_erase.mpr ⟨hf2, Finset.mem_erase.mpr ⟨hf0, hfF⟩⟩
                exact SimpleGraph.Adj.reachable ⟨f, hsub hfmid, hpair⟩
          exact hstep.trans ihp
      -- 4. MeetsThreeFourCuts B F' follows immediately from hcoarsen!
      have hF'm : MeetsThreeFourCuts B F' := by
        intro S hSne hSnu hS4
        obtain ⟨f, hf⟩ := hFm S hSne hSnu hS4
        have hm := Finset.mem_inter.mp hf
        have hrf : (B.toSimpleGraph F).Reachable (B.u f) (B.v f) :=
          SimpleGraph.Adj.reachable ⟨f, hm.1, Or.inl ⟨rfl, rfl⟩⟩
        have hrf' := hcoarsen _ _ hrf
        rcases (mem_edgesCut_iff B S f).mp hm.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact exists_edge_in_cut_of_reachable B F' S hu hv hrf'
        · exact exists_edge_in_cut_of_reachable B F' S hv hu hrf'.symm
      -- 5. numComponents B F' < numComponents B F (since v 0 and v 2 merge in F'!)
      have hlt_comp : numComponents B F' < numComponents B F := by
        unfold numComponents
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        let φ : (B.toSimpleGraph F).ConnectedComponent → (B.toSimpleGraph F').ConnectedComponent :=
          SimpleGraph.ConnectedComponent.lift
            (fun x => (B.toSimpleGraph F').connectedComponentMk x)
            (fun x y hxy _ => SimpleGraph.ConnectedComponent.eq.mpr (hcoarsen x y hxy.reachable))
        have hsurj : Function.Surjective φ := by
          intro C'
          induction C' using SimpleGraph.ConnectedComponent.ind with
          | _ x => exact ⟨(B.toSimpleGraph F).connectedComponentMk x, rfl⟩
        have hnotinj : ¬ Function.Injective φ := by
          intro hinj
          have h01 : (B.toSimpleGraph F).Reachable (v 0) (v 1) :=
            SimpleGraph.Adj.reachable ⟨e 0, he0F, hedge 0⟩
          have h12' : (B.toSimpleGraph F').Reachable (v 1) (v 2) :=
            SimpleGraph.Adj.reachable ⟨e 1, Finset.mem_insert_self _ _, hedge 1⟩
          have h02' : (B.toSimpleGraph F').Reachable (v 0) (v 2) :=
            (hcoarsen _ _ h01).trans h12'
          have hφeq : φ ((B.toSimpleGraph F).connectedComponentMk (v 0)) =
              φ ((B.toSimpleGraph F).connectedComponentMk (v 2)) :=
            SimpleGraph.ConnectedComponent.eq.mpr h02'
          have heq := hinj hφeq
          exact hnotReach (SimpleGraph.ConnectedComponent.eq.mp heq)
        have hle := Fintype.card_le_of_surjective φ hsurj
        by_contra hge
        have heq_card : Fintype.card (B.toSimpleGraph F').ConnectedComponent =
            Fintype.card (B.toSimpleGraph F).ConnectedComponent := by omega
        exact hnotinj ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, heq_card.symm⟩).1
      exact ih (numComponents B F') (hcard ▸ hlt_comp) F' rfl hF'2 he₀F' hF'm
    · exact ⟨⟨F, hF2, hFm, hsq⟩, he₀F⟩

/-- **Quotient Light-Square Exclusion (Section 8):**
In any connected partition quotient `J = B / π` of a minimal cubic block `(B, o)` with
`p ≥ 3` parts, no four distinct degree-3 parts avoiding `π o` can form an alternating square
between two non-`F_J` edges and two `F_J` edges in distinct components of `(J, F_J)`. -/
theorem quotient_no_forbidden_light_square
    {P : Type*} [Fintype P] [DecidableEq P]
    (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (o : V) (BF : BlockFactor B o)
    (π : V → P) (hp : 3 ≤ Fintype.card P) (hcp : IsConnectedPartition B π)
    (q : Fin 4 → P) (e : Fin 4 → B.crossEdge π)
    (hq_inj : Function.Injective q)
    (hq_light : ∀ i : Fin 4, (B.quotientGraph π).deg Finset.univ (q i) = 3)
    (hq_ne_o : ∀ i : Fin 4, q i ≠ π o)
    (hedge : ∀ i : Fin 4,
      ((B.quotientGraph π).u (e i) = q i ∧ (B.quotientGraph π).v (e i) = q (i + 1)) ∨
      ((B.quotientGraph π).u (e i) = q (i + 1) ∧ (B.quotientGraph π).v (e i) = q i))
    (he0 : e 0 ∈ B.projEdges π BF.edges) (he2 : e 2 ∈ B.projEdges π BF.edges)
    (he1 : e 1 ∉ B.projEdges π BF.edges) (he3 : e 3 ∉ B.projEdges π BF.edges) :
    ((B.quotientGraph π).toSimpleGraph (B.projEdges π BF.edges)).Reachable (q 0) (q 2) := by
  by_contra hnotReach
  -- Each light part q i (degree 3 in J) must be a singleton fiber {v i} in B!
  have hfib_sing : ∀ i : Fin 4, ∃ v : V, (Finset.univ.filter fun x => π x = q i) = {v} := by
    intro i
    let S := Finset.univ.filter fun x => π x = q i
    have hSne : S.Nonempty := by
      obtain ⟨x, hx⟩ := hcp.1 (q i)
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have hcut3 : (B.edgesCut S).card = 3 := by
      have hdeg := B.deg_projEdges_eq_card_inter_edgesCut π Finset.univ (q i)
      have hproj : B.projEdges π Finset.univ = Finset.univ := by ext x; simp [Coset.Multigraph.projEdges]
      rw [hproj, Finset.univ_inter] at hdeg
      rw [← hdeg]
      exact hq_light i
    have hSc2 : 2 ≤ (Finset.univ \ S).card := by
      have hne_q : 2 ≤ (Finset.univ.erase (q i)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      choose rep hrep using hcp.1
      have hle : (Finset.univ.erase (q i)).card ≤ (Finset.univ \ S).card := by
        refine Finset.card_le_card_of_injOn rep ?_ ?_
        · intro r hr
          have hrne : r ≠ q i := (Finset.mem_erase.mp hr).1
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hrne ((Finset.mem_filter.mp h).2.symm.trans (hrep r)).symm⟩
        · intro r₁ _ r₂ _ h
          exact (hrep r₁).symm.trans ((congrArg π h).trans (hrep r₂))
      omega
    have hS1 : S.card = 1 := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hSne
      by_contra hne1
      exact hmin.2.2.2 S ⟨by omega, hSc2, hcut3⟩
    exact Finset.card_eq_one.mp hS1
  choose v hv using hfib_sing
  have hv_pi : ∀ i : Fin 4, π (v i) = q i := fun i => by
    have : v i ∈ Finset.univ.filter fun x => π x = q i := by rw [hv i]; simp
    exact (Finset.mem_filter.mp this).2
  have hv_uniq : ∀ (i : Fin 4) (x : V), π x = q i → x = v i := fun i x hx => by
    have : x ∈ Finset.univ.filter fun y => π y = q i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [hv i, Finset.mem_singleton] at this; exact this
  have hv_inj : Function.Injective v := fun i j hij =>
    hq_inj ((hv_pi i).symm.trans ((congrArg π hij).trans (hv_pi j)))
  have hv_neo : ∀ i : Fin 4, v i ≠ o := fun i h => hq_ne_o i ((hv_pi i).symm.trans (congrArg π h))
  have hedgeB : ∀ i : Fin 4,
      (B.u (e i).1 = v i ∧ B.v (e i).1 = v (i + 1)) ∨
      (B.u (e i).1 = v (i + 1) ∧ B.v (e i).1 = v i) := fun i => by
    rcases hedge i with ⟨hu, hv'⟩ | ⟨hu, hv'⟩
    · exact Or.inl ⟨hv_uniq i _ hu, hv_uniq (i + 1) _ hv'⟩
    · exact Or.inr ⟨hv_uniq (i + 1) _ hu, hv_uniq i _ hv'⟩
  have hnotReachB : ¬ (B.toSimpleGraph BF.edges).Reachable (v 0) (v 2) := by
    have hproj_reach : ∀ x y : V, (B.toSimpleGraph BF.edges).Reachable x y →
        ((B.quotientGraph π).toSimpleGraph (B.projEdges π BF.edges)).Reachable (π x) (π y) := by
      intro x y hxy
      obtain ⟨p⟩ := hxy
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj _ ihp =>
        rcases hadj with ⟨f, hfBF, hpair⟩
        by_cases hab : π a = π b
        · rw [hab]; exact ihp
        · have hcr : π (B.u f) ≠ π (B.v f) := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · exact Ne.symm hab
          have hfJ : (⟨f, hcr⟩ : B.crossEdge π) ∈ B.projEdges π BF.edges :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfBF⟩
          have hadjJ : ((B.quotientGraph π).toSimpleGraph (B.projEdges π BF.edges)).Adj (π a) (π b) := by
            refine ⟨⟨f, hcr⟩, hfJ, ?_⟩
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          exact hadjJ.reachable.trans ihp
    intro hr
    apply hnotReach
    rw [← hv_pi 0, ← hv_pi 2]
    exact hproj_reach (v 0) (v 2) hr
  exact BF.noSquare ⟨v, fun i => (e i).1, hv_inj, hv_neo, hedgeB,
    (Finset.mem_filter.mp he0).2, (Finset.mem_filter.mp he2).2,
    fun h => he1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
    fun h => he3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
    hnotReachB⟩

end SquareMerges

end CubicTSP.EightNinths
