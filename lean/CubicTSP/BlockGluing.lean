module
public import CubicTSP.MatchingComplementReduction
public import CubicTSP.PottsAndExactRationalLedger
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# Block Gluing Across Three-Edge Cuts and Rooted Completion

This module formalizes the three-edge-cut decomposition, exact cut-parity gluing,
Kruskal completion after base-component contraction, and the inductive block-gluing
interface theorem for uniform tour covers of 3-edge-connected cubic multigraphs:

1. **Three-Edge-Cut Decomposition & Capped Blocks (Section 1):**
   - Proper 3-edge cuts `IsProperThreeEdgeCut G S` in a 3-edge-connected cubic multigraph:
     both shores are connected and have odd cardinality at least `3`
     (`proper_three_edge_cut_shore_ge_three`, `proper_three_edge_cut_shore_connected`).
   - Contracting each shore to a cap vertex yields two strictly smaller 3-edge-connected
     cubic blocks `leftBlock G S` and `rightBlock G S` (`leftBlock_regular`,
     `rightBlock_regular`, `leftBlock_three_edge_connected`, `rightBlock_three_edge_connected`,
     `leftBlock_card_lt`, `rightBlock_card_lt`), together with an explicit block
     decomposition tree `BlockTree` into cyclically 4-edge-connected (minimal) cubic blocks
     (`exists_blockTree`).
   - Exact bijection between even subgraphs of `G` and cut-matching pairs of even subgraphs
     of `leftBlock G S` and `rightBlock G S` (`glueEdges_mem_coset_empty`, `proj_glueEdges_eq`).

2. **Uniform Star Parity & Exact Cut-Parity Gluing (Section 2):**
   - `star_marginal_half_iff_uniform_quarter`: at any degree-3 vertex, uniform edge
     marginals `1/2` on the three incident edges are equivalent to the uniform
     `(1/4, 1/4, 1/4, 1/4)` distribution on the four even subsets of the cut.
   - `glueDist`: conditioning independent block laws on matching the 3-cut parity preserves
     nonnegativity, total mass `1`, exact marginals on both blocks, and exact `1/2` edge
     marginals on every edge of `G` (`glueDist_marginal_left`, `glueDist_marginal_right`,
     `glueDist_isEvenProbDist`, `glueDist_hasUniformHalfMarginals`).

3. **Tree-Cut Component Identity & Cap Alignment (Section 3):**
   - `cut_gluing_kappa_nonempty`: when the 3-edge cut is nonempty in `A`,
     `κ(G, A) - 1 = (κ(B₁, A₁) - 1) + (κ(B₂, A₂) - 1)`.
   - `cut_gluing_kappa_empty`: when the 3-edge cut is empty in `A`,
     `κ(G, A) = (κ(B₁, A₁) - 1) + (κ(B₂, A₂) - 1)`.
   - `cut_gluing_ell_exact`: unconditionally for every `A ∈ G.coset ∅`,
     `ℓ(G, A) + 2 = ℓ(B₁, A₁) + ℓ(B₂, A₂)` and `ℓ(G, A) = ℓ(B₁, A₁) + ℓ(B₂ - r₂, A₂_in)`.

4. **Kruskal Completion After Base-Component Contraction & Partition Test (Section 4):**
   - Explicit Kruskal completion `kruskalCompletion G A c` disjoint from `A` producing a
     spanning tour of multiplicity at most `2`, satisfying the exact threshold component
     identity (`kruskal_threshold_count`) and price bound (`kruskal_price_bound`).
   - `price_bound_to_uniform_tour_cover`: Hahn-Banach separation converts universal
     nonnegative price bounds into a single finite-support distribution of tours with
     multiplicities in `{0, 1, 2}`, expected load at most `w` on every edge, and the exact
     given marginal distribution on the base even subgraph.
   - `exact_alpha_padding_mult_le_two_real`: real-weight multiplicity-2 padding upgrades
     expected load `≤ w` (for `w ≤ 1`) to exact expected load `= w` on every edge.

5. **Rooted Block Condition `(R)` & Main Block-Gluing Interface Theorem (Section 5):**
   - `block_gluing_price_bounds` & `block_gluing_uniform_tour_cover`: if every minimal
     (cyclically 4-edge-connected) rooted cubic block `(B, r)` satisfies the local rooted
     block condition `(R)` at parameter `w ∈ [2/3, 1]`, then every nonempty 3-edge-connected
     cubic multigraph `G` admits a `w`-uniform tour cover (with exact `= w` padded version).
   - Specializations at `w = 8/9` (`block_gluing_uniform_tour_cover_eight_ninths`) and at
     `w_* = 8/9 - 1/23040` (`block_gluing_uniform_tour_cover_strict_slack`).
-/

open Finset
open CubicTSP.Coset
open CubicTSP.Coset.Multigraph
open CubicTSP.Reduction

namespace CubicTSP.BlockGluing

open scoped Classical
open scoped Pointwise

/-! ## Section 1: Three-Edge-Cut Decomposition and Capped Blocks -/

section ThreeEdgeCuts

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A proper 3-edge cut of `G` is a vertex subset `S` with both shores of size at least `2`
and exactly `3` crossing edges. -/
def IsProperThreeEdgeCut (G : Multigraph V E) (S : Finset V) : Prop :=
  2 ≤ S.card ∧ 2 ≤ (Finset.univ \ S).card ∧ (G.edgesCut S).card = 3

/-- A minimal (cyclically 4-edge-connected) cubic block is a nonempty 3-edge-connected
cubic multigraph with no proper 3-edge cut. -/
def IsMinimalCubicBlock (G : Multigraph V E) : Prop :=
  Nonempty V ∧ IsRegular G 3 ∧ IsKEdgeConnected G 3 ∧ ∀ S : Finset V, ¬ IsProperThreeEdgeCut G S

omit [DecidableEq E] in
/-- Cut symmetry: `edgesCut (univ \ S) = edgesCut S`. -/
lemma edgesCut_compl (G : Multigraph V E) (S : Finset V) :
    G.edgesCut (Finset.univ \ S) = G.edgesCut S := by
  ext e
  simp only [edgesCut, mem_filter, mem_univ, true_and, mem_sdiff]
  tauto

omit [DecidableEq E] in
/-- Complement of a proper 3-edge cut is again a proper 3-edge cut. -/
lemma isProperThreeEdgeCut_compl {G : Multigraph V E} {S : Finset V}
    (hS : IsProperThreeEdgeCut G S) :
    IsProperThreeEdgeCut G (Finset.univ \ S) := by
  refine ⟨hS.2.1, ?_, ?_⟩
  · have hcc : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
    rw [hcc]
    exact hS.1
  · rw [edgesCut_compl]; exact hS.2.2

omit [DecidableEq E] in
/-- Every `k`-edge-connected multigraph with `k ≥ 1` is connected. -/
lemma connected_of_isKEdgeConnected {G : Multigraph V E} {k : ℕ} (hk : 1 ≤ k)
    (hconn : IsKEdgeConnected G k) : G.Connected := by
  intro x y
  let K : Finset V := Finset.univ.filter fun z => (G.toSimpleGraph Finset.univ).Reachable x z
  have hxK : x ∈ K := by
    simp only [K, mem_filter, mem_univ, true_and]
    exact SimpleGraph.Reachable.refl x
  have hK_univ : K = Finset.univ := by
    by_contra hne
    have hcut := hconn K ⟨x, hxK⟩ hne
    have hemp : G.edgesCut K = ∅ := by
      ext e
      simp only [edgesCut, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_or,
        not_and]
      have hadj : (G.toSimpleGraph Finset.univ).Adj (G.u e) (G.v e) :=
        ⟨e, Finset.mem_univ e, Or.inl ⟨rfl, rfl⟩⟩
      constructor
      · intro hu hv
        simp only [K, mem_filter, mem_univ, true_and] at hu hv
        exact hv (hu.trans hadj.reachable)
      · intro hu hv
        simp only [K, mem_filter, mem_univ, true_and] at hu hv
        exact hu (hv.trans hadj.symm.reachable)
    rw [hemp, card_empty] at hcut
    omega
  have hyK : y ∈ K := by rw [hK_univ]; exact Finset.mem_univ y
  exact (mem_filter.mp hyK).2

omit [DecidableEq E] in
/-- Every 3-edge-connected multigraph is connected. -/
theorem three_edge_connected_connected {G : Multigraph V E} (h3 : IsKEdgeConnected G 3) :
    G.Connected :=
  connected_of_isKEdgeConnected (by omega) h3

omit [Fintype V] [DecidableEq E] in
/-- In a nonempty loopless cubic multigraph, every vertex has another distinct vertex. -/
lemma exists_ne_of_regular_three {G : Multigraph V E} (hreg : IsRegular G 3) (r : V) :
    ∃ x : V, x ≠ r := by
  have hdeg : (Finset.univ.filter fun e : E => G.u e = r ∨ G.v e = r).card = 3 := hreg r
  have hne : (Finset.univ.filter fun e : E => G.u e = r ∨ G.v e = r).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨e, he⟩ := hne
  simp only [mem_filter, mem_univ, true_and] at he
  rcases he with hu | hv
  · exact ⟨G.v e, fun h => G.loopless e (hu.trans h.symm)⟩
  · exact ⟨G.u e, fun h => G.loopless e (h.trans hv.symm)⟩

/-- Deleting any single vertex from a 3-edge-connected cubic multigraph leaves a connected graph. -/
theorem deleteVertex_connected_of_three_edge_connected_cubic {G : Multigraph V E}
    (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) (r : V) :
    (G.deleteVertex r).Connected := by
  intro x y
  let H := G.deleteVertex r
  let K : Finset (delVert r) :=
    Finset.univ.filter fun z => (H.toSimpleGraph Finset.univ).Reachable x z
  have hxK : x ∈ K := by
    simp only [K, mem_filter, mem_univ, true_and]
    exact SimpleGraph.Reachable.refl x
  have hK_univ : K = Finset.univ := by
    by_contra hne
    have hK_compl_ne : (Finset.univ \ K).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hne (Finset.eq_univ_of_forall fun z => hsub (Finset.mem_univ z))
    let S₁ : Finset V := K.image Subtype.val
    let S₂ : Finset V := (Finset.univ \ K).image Subtype.val
    have hS₁_ne : S₁.Nonempty := ⟨x.1, Finset.mem_image_of_mem _ hxK⟩
    obtain ⟨w, hw⟩ := hK_compl_ne
    have hS₂_ne : S₂.Nonempty := ⟨w.1, Finset.mem_image_of_mem _ hw⟩
    have hrS₁ : r ∉ S₁ := by
      intro hr
      rcases Finset.mem_image.mp hr with ⟨z, _, hz⟩
      exact z.2 hz
    have hrS₂ : r ∉ S₂ := by
      intro hr
      rcases Finset.mem_image.mp hr with ⟨z, _, hz⟩
      exact z.2 hz
    have hS₁_ne_univ : S₁ ≠ Finset.univ := fun h => hrS₁ (h ▸ Finset.mem_univ r)
    have hS₂_ne_univ : S₂ ≠ Finset.univ := fun h => hrS₂ (h ▸ Finset.mem_univ r)
    have hdisj_S : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨z₁, hz₁, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨z₂, hz₂, hval⟩
      have heq : z₁ = z₂ := Subtype.ext hval.symm
      subst heq
      exact (Finset.mem_sdiff.mp hz₂).2 hz₁
    -- Every edge in edgesCut S₁ must be incident to r (cannot go to S₂)
    have hno_cross : ∀ e : E, ¬ ((G.u e ∈ S₁ ∧ G.v e ∈ S₂) ∨ (G.u e ∈ S₂ ∧ G.v e ∈ S₁)) := by
      intro e hcross
      have hu_ne : G.u e ≠ r := by
        rcases hcross with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact fun h => hrS₁ (h ▸ h1)
        · exact fun h => hrS₂ (h ▸ h1)
      have hv_ne : G.v e ≠ r := by
        rcases hcross with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact fun h => hrS₂ (h ▸ h2)
        · exact fun h => hrS₁ (h ▸ h2)
      have hadj : (H.toSimpleGraph Finset.univ).Adj ⟨G.u e, hu_ne⟩ ⟨G.v e, hv_ne⟩ :=
        ⟨⟨e, ⟨hu_ne, hv_ne⟩⟩, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
      rcases hcross with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
      · rcases Finset.mem_image.mp hu1 with ⟨z₁, hz₁, hval1⟩
        rcases Finset.mem_image.mp hv2 with ⟨z₂, hz₂, hval2⟩
        have hz1_eq : z₁ = ⟨G.u e, hu_ne⟩ := Subtype.ext hval1
        have hz2_eq : z₂ = ⟨G.v e, hv_ne⟩ := Subtype.ext hval2
        rw [hz1_eq] at hz₁; rw [hz2_eq] at hz₂
        have hreach : (H.toSimpleGraph Finset.univ).Reachable x ⟨G.v e, hv_ne⟩ :=
          (mem_filter.mp hz₁).2.trans hadj.reachable
        exact (Finset.mem_sdiff.mp hz₂).2 (mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
      · rcases Finset.mem_image.mp hu2 with ⟨z₂, hz₂, hval2⟩
        rcases Finset.mem_image.mp hv1 with ⟨z₁, hz₁, hval1⟩
        have hz1_eq : z₁ = ⟨G.v e, hv_ne⟩ := Subtype.ext hval1
        have hz2_eq : z₂ = ⟨G.u e, hu_ne⟩ := Subtype.ext hval2
        rw [hz1_eq] at hz₁; rw [hz2_eq] at hz₂
        have hreach : (H.toSimpleGraph Finset.univ).Reachable x ⟨G.u e, hu_ne⟩ :=
          (mem_filter.mp hz₁).2.trans hadj.symm.reachable
        exact (Finset.mem_sdiff.mp hz₂).2 (mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
    have hcover : ∀ v : V, v = r ∨ v ∈ S₁ ∨ v ∈ S₂ := by
      intro v
      by_cases hv : v = r
      · exact Or.inl hv
      · by_cases hK : (⟨v, hv⟩ : delVert r) ∈ K
        · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨⟨v, hv⟩, hK, rfl⟩))
        · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨⟨v, hv⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hK⟩, rfl⟩))
    let incR : Finset E := Finset.univ.filter fun e => G.u e = r ∨ G.v e = r
    have hsub1 : G.edgesCut S₁ ⊆ incR := by
      intro e he
      simp only [edgesCut, mem_filter, mem_univ, true_and] at he
      simp only [incR, mem_filter, mem_univ, true_and]
      rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rcases hcover (G.v e) with hr | h1 | h2
        · exact Or.inr hr
        · exact absurd h1 hv
        · exact absurd (Or.inl ⟨hu, h2⟩) (hno_cross e)
      · rcases hcover (G.u e) with hr | h1 | h2
        · exact Or.inl hr
        · exact absurd h1 hu
        · exact absurd (Or.inr ⟨h2, hv⟩) (hno_cross e)
    have hsub2 : G.edgesCut S₂ ⊆ incR := by
      intro e he
      simp only [edgesCut, mem_filter, mem_univ, true_and] at he
      simp only [incR, mem_filter, mem_univ, true_and]
      rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rcases hcover (G.v e) with hr | h1 | h2
        · exact Or.inr hr
        · exact absurd (Or.inr ⟨hu, h1⟩) (hno_cross e)
        · exact absurd h2 hv
      · rcases hcover (G.u e) with hr | h1 | h2
        · exact Or.inl hr
        · exact absurd (Or.inl ⟨h1, hv⟩) (hno_cross e)
        · exact absurd h2 hu
    have hdisj_cuts : Disjoint (G.edgesCut S₁) (G.edgesCut S₂) := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [edgesCut, mem_filter, mem_univ, true_and] at he₁ he₂
      rcases he₁ with ⟨hu1, _⟩ | ⟨_, hv1⟩ <;> rcases he₂ with ⟨hu2, _⟩ | ⟨_, hv2⟩
      · exact Finset.disjoint_left.mp hdisj_S hu1 hu2
      · exact hno_cross e (Or.inl ⟨hu1, hv2⟩)
      · exact hno_cross e (Or.inr ⟨hu2, hv1⟩)
      · exact Finset.disjoint_left.mp hdisj_S hv1 hv2
    have hle : (G.edgesCut S₁).card + (G.edgesCut S₂).card ≤ incR.card := by
      rw [← Finset.card_union_of_disjoint hdisj_cuts]
      exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    have hc1 := h3 S₁ hS₁_ne hS₁_ne_univ
    have hc2 := h3 S₂ hS₂_ne hS₂_ne_univ
    have hinc_card : incR.card = 3 := hreg r
    omega
  have hyK : y ∈ K := by rw [hK_univ]; exact Finset.mem_univ y
  exact (mem_filter.mp hyK).2

omit [DecidableEq E] in
/-- In a cubic multigraph, every proper 3-edge cut has odd shore sizes at least `3`. -/
theorem proper_three_edge_cut_shore_ge_three {G : Multigraph V E} (hreg : IsRegular G 3)
    {S : Finset V} (hS : IsProperThreeEdgeCut G S) :
    Odd S.card ∧ 3 ≤ S.card ∧ 3 ≤ (Finset.univ \ S).card := by
  have hodd : ∀ K : Finset V, (G.edgesCut K).card = 3 → Odd K.card := by
    intro K hK
    have hsum := G.sum_deg_eq_two_mul_in_add_cut Finset.univ K
    have hregK : ∑ v ∈ K, G.deg Finset.univ v = 3 * K.card := by
      rw [Finset.sum_congr rfl fun v _ => hreg v, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hregK] at hsum
    have hcut_eq : (Finset.univ.filter fun e =>
        (G.u e ∈ K ∧ G.v e ∉ K) ∨ (G.u e ∉ K ∧ G.v e ∈ K)) = G.edgesCut K := rfl
    rw [hcut_eq, hK] at hsum
    rw [Nat.odd_iff]
    omega
  have hoddS := hodd S hS.2.2
  have hoddC := hodd (Finset.univ \ S) (by rw [edgesCut_compl]; exact hS.2.2)
  refine ⟨hoddS, ?_, ?_⟩
  · rcases hoddS with ⟨k, hk⟩; have := hS.1; omega
  · rcases hoddC with ⟨k, hk⟩; have := hS.2.1; omega

/-- Each shore of a 3-edge cut in a 3-edge-connected multigraph induces a connected subgraph. -/
theorem proper_three_edge_cut_shore_connected {G : Multigraph V E} (h3 : IsKEdgeConnected G 3)
    {S : Finset V} (hS : IsProperThreeEdgeCut G S) :
    (∀ x ∈ S, ∀ y ∈ S, (G.toSimpleGraph (G.edgesIn S)).Reachable x y) ∧
    (∀ x ∉ S, ∀ y ∉ S, (G.toSimpleGraph (G.edgesOut S)).Reachable x y) := by
  have hshore : ∀ (K : Finset V), K.Nonempty → (G.edgesCut K).card = 3 →
      ∀ x ∈ K, ∀ y ∈ K, (G.toSimpleGraph (G.edgesIn K)).Reachable x y := by
    intro K _ hK x hx y hy
    let C : Finset V := K.filter fun z => (G.toSimpleGraph (G.edgesIn K)).Reachable x z
    have hxC : x ∈ C := mem_filter.mpr ⟨hx, SimpleGraph.Reachable.refl x⟩
    have hC_sub : C ⊆ K := Finset.filter_subset _ _
    have hC_eq : C = K := by
      by_contra hne
      let C' : Finset V := K \ C
      have hC'_ne : C'.Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub; exact hne (Finset.Subset.antisymm hC_sub hsub)
      have hC_ne_univ : C ≠ Finset.univ := by
        intro h
        obtain ⟨z, hz⟩ := hC'_ne
        exact (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_univ z)
      have hC'_ne_univ : C' ≠ Finset.univ := by
        intro h
        have hx' : x ∈ C' := h ▸ Finset.mem_univ x
        exact (Finset.mem_sdiff.mp hx').2 hxC
      have hno_between : ∀ e : E, ¬ ((G.u e ∈ C ∧ G.v e ∈ C') ∨ (G.u e ∈ C' ∧ G.v e ∈ C)) := by
        intro e hbt
        have heIn : e ∈ G.edgesIn K := by
          simp only [edgesIn, mem_filter, mem_univ, true_and]
          rcases hbt with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨hC_sub hu, (Finset.mem_sdiff.mp hv).1⟩
          · exact ⟨(Finset.mem_sdiff.mp hu).1, hC_sub hv⟩
        have hadj : (G.toSimpleGraph (G.edgesIn K)).Adj (G.u e) (G.v e) :=
          ⟨e, heIn, Or.inl ⟨rfl, rfl⟩⟩
        rcases hbt with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hr : (G.toSimpleGraph (G.edgesIn K)).Reachable x (G.v e) :=
            (mem_filter.mp hu).2.trans hadj.reachable
          exact (Finset.mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hr⟩)
        · have hr : (G.toSimpleGraph (G.edgesIn K)).Reachable x (G.u e) :=
            (mem_filter.mp hv).2.trans hadj.symm.reachable
          exact (Finset.mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hr⟩)
      have hsubC : G.edgesCut C ⊆ G.edgesCut K := by
        intro e he
        simp only [edgesCut, mem_filter, mem_univ, true_and] at he ⊢
        rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · left; refine ⟨hC_sub hu, fun hvK => ?_⟩
          exact hno_between e (Or.inl ⟨hu, Finset.mem_sdiff.mpr ⟨hvK, hv⟩⟩)
        · right; refine ⟨fun huK => ?_, hC_sub hv⟩
          exact hno_between e (Or.inr ⟨Finset.mem_sdiff.mpr ⟨huK, hu⟩, hv⟩)
      have hsubC' : G.edgesCut C' ⊆ G.edgesCut K := by
        intro e he
        simp only [edgesCut, mem_filter, mem_univ, true_and] at he ⊢
        rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · left; refine ⟨(Finset.mem_sdiff.mp hu).1, fun hvK => ?_⟩
          have hvC : G.v e ∈ C := by
            by_contra hnv
            exact hv (Finset.mem_sdiff.mpr ⟨hvK, hnv⟩)
          exact hno_between e (Or.inr ⟨hu, hvC⟩)
        · right; refine ⟨fun huK => ?_, (Finset.mem_sdiff.mp hv).1⟩
          have huC : G.u e ∈ C := by
            by_contra hnu
            exact hu (Finset.mem_sdiff.mpr ⟨huK, hnu⟩)
          exact hno_between e (Or.inl ⟨huC, hv⟩)
      have hdisj : Disjoint (G.edgesCut C) (G.edgesCut C') := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        simp only [edgesCut, mem_filter, mem_univ, true_and] at he₁ he₂
        rcases he₁ with ⟨hu1, _⟩ | ⟨_, hv1⟩ <;> rcases he₂ with ⟨hu2, _⟩ | ⟨_, hv2⟩
        · exact (Finset.mem_sdiff.mp hu2).2 hu1
        · exact hno_between e (Or.inl ⟨hu1, hv2⟩)
        · exact hno_between e (Or.inr ⟨hu2, hv1⟩)
        · exact (Finset.mem_sdiff.mp hv2).2 hv1
      have hle : (G.edgesCut C).card + (G.edgesCut C').card ≤ (G.edgesCut K).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hsubC hsubC')
      have hc1 := h3 C ⟨x, hxC⟩ hC_ne_univ
      have hc2 := h3 C' hC'_ne hC'_ne_univ
      omega
    have hyC : y ∈ C := hC_eq ▸ hy
    exact (mem_filter.mp hyC).2
  refine ⟨hshore S (Finset.card_pos.mp (by have := hS.1; omega)) hS.2.2, ?_⟩
  intro x hx y hy
  have hcomp_ne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by have := hS.2.1; omega)
  have hcomp_cut : (G.edgesCut (Finset.univ \ S)).card = 3 := by
    rw [edgesCut_compl]; exact hS.2.2
  have hreach := hshore (Finset.univ \ S) hcomp_ne hcomp_cut x
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
    y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩)
  have hed : G.edgesIn (Finset.univ \ S) = G.edgesOut S := by
    ext e; simp [edgesIn, edgesOut]
  rwa [hed] at hreach

/-- Projection map contracting `V \ S` to the cap vertex `none`, preserving `S`. -/
def leftProj (S : Finset V) (v : V) : Option {x : V // x ∈ S} :=
  if h : v ∈ S then some ⟨v, h⟩ else none

/-- Projection map contracting `S` to the cap vertex `none`, preserving `V \ S`. -/
def rightProj (S : Finset V) (v : V) : Option {x : V // x ∉ S} :=
  if h : v ∉ S then some ⟨v, h⟩ else none

/-- Left capped block `B₁ = G / (V \ S)` with cap vertex `none`. -/
def leftBlock (G : Multigraph V E) (S : Finset V) :
    Multigraph (Option {x : V // x ∈ S}) (G.crossEdge (leftProj S)) :=
  G.quotientGraph (leftProj S)

/-- Right capped block `B₂ = G / S` with cap vertex `none`. -/
def rightBlock (G : Multigraph V E) (S : Finset V) :
    Multigraph (Option {x : V // x ∉ S}) (G.crossEdge (rightProj S)) :=
  G.quotientGraph (rightProj S)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Crossing edges of `leftProj S` are precisely `edgesIn S ∪ edgesCut S` (i.e., not `edgesOut S`). -/
lemma leftProj_cross_iff (G : Multigraph V E) (S : Finset V) (e : E) :
    leftProj S (G.u e) ≠ leftProj S (G.v e) ↔ G.u e ∈ S ∨ G.v e ∈ S := by
  unfold leftProj
  by_cases hu : G.u e ∈ S <;> by_cases hv : G.v e ∈ S
  · simp only [hu, hv, ↓reduceDIte, ne_eq, Option.some.injEq, Subtype.mk.injEq, or_self, iff_true]
    exact G.loopless e
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Crossing edges of `rightProj S` are precisely `edgesOut S ∪ edgesCut S` (i.e., not `edgesIn S`). -/
lemma rightProj_cross_iff (G : Multigraph V E) (S : Finset V) (e : E) :
    rightProj S (G.u e) ≠ rightProj S (G.v e) ↔ G.u e ∉ S ∨ G.v e ∉ S := by
  unfold rightProj
  by_cases hu : G.u e ∈ S <;> by_cases hv : G.v e ∈ S
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp only [hu, hv, not_false_eq_true, ↓reduceDIte, ne_eq, Option.some.injEq, Subtype.mk.injEq,
      or_self, iff_true]
    exact G.loopless e

omit [Fintype V] [DecidableEq E] in
/-- Every cut edge of `S` crosses both `leftProj S` and `rightProj S`. -/
lemma mem_edgesCut_cross_both {G : Multigraph V E} {S : Finset V} {e : E}
    (he : e ∈ G.edgesCut S) :
    leftProj S (G.u e) ≠ leftProj S (G.v e) ∧ rightProj S (G.u e) ≠ rightProj S (G.v e) := by
  simp only [edgesCut, mem_filter, mem_univ, true_and] at he
  rw [leftProj_cross_iff, rightProj_cross_iff]
  rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨Or.inl hu, Or.inr hv⟩
  · exact ⟨Or.inr hv, Or.inl hu⟩

omit [DecidableEq E] in
/-- Cardinality of `leftBlock G S` is strictly smaller than `|V(G)|`. -/
theorem leftBlock_card_lt {G : Multigraph V E} (hreg : IsRegular G 3) {S : Finset V}
    (hS : IsProperThreeEdgeCut G S) :
    Fintype.card (Option {x : V // x ∈ S}) < Fintype.card V := by
  have hge := (proper_three_edge_cut_shore_ge_three hreg hS).2.2
  rw [Fintype.card_option, Fintype.card_coe]
  have hsum : S.card + (Finset.univ \ S).card = Fintype.card V := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    omega
  omega

omit [DecidableEq E] in
/-- Cardinality of `rightBlock G S` is strictly smaller than `|V(G)|`. -/
theorem rightBlock_card_lt {G : Multigraph V E} (hreg : IsRegular G 3) {S : Finset V}
    (hS : IsProperThreeEdgeCut G S) :
    Fintype.card (Option {x : V // x ∉ S}) < Fintype.card V := by
  have hge := (proper_three_edge_cut_shore_ge_three hreg hS).2.1
  rw [Fintype.card_option]
  have hcoe : Fintype.card {x : V // x ∉ S} = (Finset.univ \ S).card := by
    rw [← Fintype.card_coe (Finset.univ \ S)]
    apply Fintype.card_congr
    exact
      { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_sdiff.mp hx).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcoe]
  have hsum : S.card + (Finset.univ \ S).card = Fintype.card V := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    omega
  omega

/-- `leftBlock G S` is cubic (`IsRegular (leftBlock G S) 3`). -/
theorem leftBlock_regular {G : Multigraph V E} (hreg : IsRegular G 3) {S : Finset V}
    (hS : IsProperThreeEdgeCut G S) :
    IsRegular (leftBlock G S) 3 := by
  intro w
  have hproj : G.projEdges (leftProj S) Finset.univ = Finset.univ := by ext e; simp [projEdges]
  have hdeg := G.deg_projEdges_eq_card_inter_edgesCut (leftProj S) Finset.univ w
  rw [hproj, Finset.univ_inter] at hdeg
  change (G.quotientGraph (leftProj S)).deg Finset.univ w = 3
  rw [hdeg]
  cases w with
  | none =>
    have hfib : (Finset.univ.filter fun v => leftProj S v = none) = Finset.univ \ S := by
      ext v; simp [leftProj]
    rw [hfib, edgesCut_compl]
    exact hS.2.2
  | some x =>
    have hfib : (Finset.univ.filter fun v => leftProj S v = some x) = {x.1} := by
      ext v
      rw [Finset.mem_filter]
      simp only [mem_univ, true_and, mem_singleton, leftProj]
      by_cases hv : v ∈ S
      · simp [hv, Subtype.ext_iff]
      · simp only [hv, ↓reduceDIte]
        exact ⟨(fun h => by cases h), fun h => absurd (h ▸ x.2) hv⟩
    rw [hfib]
    have hcut_sing : G.edgesCut {x.1} = Finset.univ.filter fun e => G.u e = x.1 ∨ G.v e = x.1 := by
      ext e
      simp only [edgesCut, mem_filter, mem_univ, true_and, mem_singleton]
      have hne := G.loopless e
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact Or.inl h; exact Or.inr h]
      · rintro (h | h)
        · left; exact ⟨h, fun h' => hne (h.trans h'.symm)⟩
        · right; exact ⟨fun h' => hne (h'.trans h.symm), h⟩
    rw [hcut_sing]
    exact hreg x.1

/-- `rightBlock G S` is cubic (`IsRegular (rightBlock G S) 3`). -/
theorem rightBlock_regular {G : Multigraph V E} (hreg : IsRegular G 3) {S : Finset V}
    (hS : IsProperThreeEdgeCut G S) :
    IsRegular (rightBlock G S) 3 := by
  intro w
  have hproj : G.projEdges (rightProj S) Finset.univ = Finset.univ := by ext e; simp [projEdges]
  have hdeg := G.deg_projEdges_eq_card_inter_edgesCut (rightProj S) Finset.univ w
  rw [hproj, Finset.univ_inter] at hdeg
  change (G.quotientGraph (rightProj S)).deg Finset.univ w = 3
  rw [hdeg]
  cases w with
  | none =>
    have hfib : (Finset.univ.filter fun v => rightProj S v = none) = S := by
      ext v; simp [rightProj]
    rw [hfib]
    exact hS.2.2
  | some x =>
    have hfib : (Finset.univ.filter fun v => rightProj S v = some x) = {x.1} := by
      ext v
      rw [Finset.mem_filter]
      simp only [mem_univ, true_and, mem_singleton, rightProj]
      by_cases hv : v ∉ S
      · simp [hv, Subtype.ext_iff]
      · simp only [hv, ↓reduceDIte]
        exact ⟨(fun h => by cases h), fun h => absurd (h ▸ x.2) hv⟩
    rw [hfib]
    have hcut_sing : G.edgesCut {x.1} = Finset.univ.filter fun e => G.u e = x.1 ∨ G.v e = x.1 := by
      ext e
      simp only [edgesCut, mem_filter, mem_univ, true_and, mem_singleton]
      have hne := G.loopless e
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact Or.inl h; exact Or.inr h]
      · rintro (h | h)
        · left; exact ⟨h, fun h' => hne (h.trans h'.symm)⟩
        · right; exact ⟨fun h' => hne (h'.trans h.symm), h⟩
    rw [hcut_sing]
    exact hreg x.1

omit [DecidableEq E] in
/-- General cut-lifting lemma: any quotient `G / π` along a surjection `π` preserves
`k`-edge-connectivity. -/
lemma quotientGraph_isKEdgeConnected {I : Type*} [Fintype I] [DecidableEq I]
    {G : Multigraph V E} {k : ℕ} (hconn : IsKEdgeConnected G k)
    (π : V → I) (hsurj : Function.Surjective π) :
    IsKEdgeConnected (G.quotientGraph π) k := by
  intro X hX_ne hX_ne_univ
  let Y : Finset V := Finset.univ.filter fun v => π v ∈ X
  obtain ⟨i, hi⟩ := hX_ne
  obtain ⟨v, rfl⟩ := hsurj i
  have hY_ne : Y.Nonempty := ⟨v, mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hY_ne_univ : Y ≠ Finset.univ := by
    intro hY
    apply hX_ne_univ
    ext j
    simp only [mem_univ, iff_true]
    obtain ⟨w, rfl⟩ := hsurj j
    have hw : w ∈ Y := hY ▸ Finset.mem_univ w
    exact (mem_filter.mp hw).2
  have hcard_eq : ((G.quotientGraph π).edgesCut X).card = (G.edgesCut Y).card := by
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he
      have he' := (mem_filter.mp he).2
      refine mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [Y, quotientGraph] using he'
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      have he' := (mem_filter.mp he).2
      simp only [Y, mem_filter, mem_univ, true_and] at he'
      have hne : π (G.u e) ≠ π (G.v e) := by
        rcases he' with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · intro h; exact hv (h ▸ hu)
        · intro h; exact hu (h.symm ▸ hv)
      refine ⟨⟨e, hne⟩, mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa [quotientGraph] using he'
  rw [hcard_eq]
  exact hconn Y hY_ne hY_ne_univ

omit [DecidableEq E] in
/-- `leftBlock G S` is 3-edge-connected. -/
theorem leftBlock_three_edge_connected {G : Multigraph V E} (h3 : IsKEdgeConnected G 3)
    {S : Finset V} (hS : IsProperThreeEdgeCut G S) :
    IsKEdgeConnected (leftBlock G S) 3 := by
  apply quotientGraph_isKEdgeConnected h3 (leftProj S)
  intro w
  cases w with
  | none =>
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := hS.2.1; omega : 0 < (Finset.univ \ S).card)
    exact ⟨v, by simp [leftProj, (Finset.mem_sdiff.mp hv).2]⟩
  | some x =>
    exact ⟨x.1, by simp [leftProj, x.2]⟩

omit [DecidableEq E] in
/-- `rightBlock G S` is 3-edge-connected. -/
theorem rightBlock_three_edge_connected {G : Multigraph V E} (h3 : IsKEdgeConnected G 3)
    {S : Finset V} (hS : IsProperThreeEdgeCut G S) :
    IsKEdgeConnected (rightBlock G S) 3 := by
  apply quotientGraph_isKEdgeConnected h3 (rightProj S)
  intro w
  cases w with
  | none =>
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := hS.1; omega : 0 < S.card)
    exact ⟨v, by simp [rightProj, hv]⟩
  | some x =>
    exact ⟨x.1, by simp [rightProj, x.2]⟩

omit [DecidableEq E] in
/-- `leftBlock G S` is connected. -/
theorem leftBlock_connected {G : Multigraph V E} (h3 : IsKEdgeConnected G 3)
    {S : Finset V} (hS : IsProperThreeEdgeCut G S) :
    (leftBlock G S).Connected :=
  three_edge_connected_connected (leftBlock_three_edge_connected h3 hS)

omit [DecidableEq E] in
/-- `rightBlock G S` is connected. -/
theorem rightBlock_connected {G : Multigraph V E} (h3 : IsKEdgeConnected G 3)
    {S : Finset V} (hS : IsProperThreeEdgeCut G S) :
    (rightBlock G S).Connected :=
  three_edge_connected_connected (rightBlock_three_edge_connected h3 hS)

/-- Two block edge subsets `A₁ ⊆ E(B₁)` and `A₂ ⊆ E(B₂)` match on the 3-edge cut `δ_G(S)` if
they agree on every crossing edge `e ∈ edgesCut S`. -/
def MatchingCut (G : Multigraph V E) (S : Finset V)
    (A₁ : Finset (G.crossEdge (leftProj S))) (A₂ : Finset (G.crossEdge (rightProj S))) : Prop :=
  ∀ e : E, e ∈ G.edgesCut S → ((∃ h₁, (⟨e, h₁⟩ : G.crossEdge (leftProj S)) ∈ A₁) ↔
    (∃ h₂, (⟨e, h₂⟩ : G.crossEdge (rightProj S)) ∈ A₂))

/-- Glue a pair `(A₁, A₂)` of block edge subsets into an edge subset of `G`. -/
def glueEdges (G : Multigraph V E) (S : Finset V)
    (A₁ : Finset (G.crossEdge (leftProj S))) (A₂ : Finset (G.crossEdge (rightProj S))) :
    Finset E :=
  Finset.univ.filter fun e =>
    (∃ h₁, (⟨e, h₁⟩ : G.crossEdge (leftProj S)) ∈ A₁) ∨
    (∃ h₂, (⟨e, h₂⟩ : G.crossEdge (rightProj S)) ∈ A₂)

omit [Fintype V] in
/-- Projecting any edge subset `A ⊆ E` onto `leftBlock` and `rightBlock` and gluing back
recovers `A` identically. -/
lemma glueEdges_proj_eq (G : Multigraph V E) (S : Finset V) (A : Finset E) :
    glueEdges G S (G.projEdges (leftProj S) A) (G.projEdges (rightProj S) A) = A := by
  ext e
  simp only [glueEdges, projEdges, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨_, he⟩ | ⟨_, he⟩) <;> exact he
  · intro he
    by_cases hu : G.u e ∈ S
    · left; exact ⟨(leftProj_cross_iff G S e).mpr (Or.inl hu), he⟩
    · right; exact ⟨(rightProj_cross_iff G S e).mpr (Or.inl hu), he⟩

omit [Fintype V] in
/-- Projections of any edge subset `A` match on the 3-edge cut `δ_G(S)`. -/
lemma proj_matchingCut (G : Multigraph V E) (S : Finset V) (A : Finset E) :
    MatchingCut G S (G.projEdges (leftProj S) A) (G.projEdges (rightProj S) A) := by
  intro e he
  obtain ⟨h₁, h₂⟩ := mem_edgesCut_cross_both he
  simp only [projEdges, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => ⟨h₂, h⟩, fun ⟨_, h⟩ => ⟨h₁, h⟩⟩

omit [Fintype V] in
/-- Projecting `glueEdges G S A₁ A₂` recovers `A₁` and `A₂` whenever `MatchingCut G S A₁ A₂`. -/
theorem proj_glueEdges_eq {G : Multigraph V E} {S : Finset V}
    {A₁ : Finset (G.crossEdge (leftProj S))} {A₂ : Finset (G.crossEdge (rightProj S))}
    (hm : MatchingCut G S A₁ A₂) :
    G.projEdges (leftProj S) (glueEdges G S A₁ A₂) = A₁ ∧
    G.projEdges (rightProj S) (glueEdges G S A₁ A₂) = A₂ := by
  constructor
  · ext ⟨e, h₁⟩
    simp only [projEdges, glueEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨h₂, h⟩)
      · exact h
      · have hcut : e ∈ G.edgesCut S := by
          have h1 := (leftProj_cross_iff G S e).mp h₁
          have h2 := (rightProj_cross_iff G S e).mp h₂
          simp only [edgesCut, mem_filter, mem_univ, true_and]
          tauto
        obtain ⟨_, hmem⟩ := (hm e hcut).mpr ⟨h₂, h⟩
        exact hmem
    · intro h; exact Or.inl ⟨h₁, h⟩
  · ext ⟨e, h₂⟩
    simp only [projEdges, glueEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨h₁, h⟩ | ⟨_, h⟩)
      · have hcut : e ∈ G.edgesCut S := by
          have h1 := (leftProj_cross_iff G S e).mp h₁
          have h2 := (rightProj_cross_iff G S e).mp h₂
          simp only [edgesCut, mem_filter, mem_univ, true_and]
          tauto
        obtain ⟨_, hmem⟩ := (hm e hcut).mp ⟨h₁, h⟩
        exact hmem
      · exact h
    · intro h; exact Or.inr ⟨h₂, h⟩

/-- Gluing two cut-matching even subgraphs `A₁ ∈ B₁.coset ∅` and `A₂ ∈ B₂.coset ∅` produces
an even subgraph `A ∈ G.coset ∅`. -/
theorem glueEdges_mem_coset_empty {G : Multigraph V E} {S : Finset V}
    {A₁ : Finset (G.crossEdge (leftProj S))} {A₂ : Finset (G.crossEdge (rightProj S))}
    (hA₁ : A₁ ∈ (leftBlock G S).coset ∅) (hA₂ : A₂ ∈ (rightBlock G S).coset ∅)
    (hm : MatchingCut G S A₁ A₂) :
    glueEdges G S A₁ A₂ ∈ G.coset ∅ := by
  let A := glueEdges G S A₁ A₂
  have ⟨hp1, hp2⟩ := proj_glueEdges_eq hm
  have hbd1 : (leftBlock G S).boundary A₁ = ∅ := (mem_filter.mp hA₁).2
  have hbd2 : (rightBlock G S).boundary A₂ = ∅ := (mem_filter.mp hA₂).2
  simp only [coset, mem_filter, mem_univ, true_and]
  ext v
  simp only [mem_boundary, notMem_empty, iff_false]
  by_cases hv : v ∈ S
  · have hdeg := G.deg_projEdges_eq_card_inter_edgesCut (leftProj S) A (some ⟨v, hv⟩)
    rw [hp1] at hdeg
    have hfib : (Finset.univ.filter fun x => leftProj S x = some ⟨v, hv⟩) = {v} := by
      ext x; rw [Finset.mem_filter]
      simp only [mem_univ, true_and, mem_singleton, leftProj]
      by_cases hx : x ∈ S
      · simp [hx, Subtype.ext_iff]
      · simp only [hx, ↓reduceDIte]
        exact ⟨(fun h => by cases h), fun h => absurd (h ▸ hv) hx⟩
    rw [hfib] at hdeg
    have hinter : A ∩ G.edgesCut {v} = A.filter fun e => G.u e = v ∨ G.v e = v := by
      ext e; simp only [mem_inter, edgesCut, mem_filter, mem_univ, true_and, mem_singleton]
      have hne := G.loopless e
      constructor
      · rintro ⟨he, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> [exact ⟨he, Or.inl h⟩; exact ⟨he, Or.inr h⟩]
      · rintro ⟨he, h | h⟩
        · exact ⟨he, Or.inl ⟨h, fun h' => hne (h.trans h'.symm)⟩⟩
        · exact ⟨he, Or.inr ⟨fun h' => hne (h'.trans h.symm), h⟩⟩
    rw [hinter] at hdeg
    have hnot : ¬ Odd ((leftBlock G S).deg A₁ (some ⟨v, hv⟩)) := by
      rw [← Multigraph.mem_boundary, hbd1]; simp
    have hdeg' : G.deg A v = (leftBlock G S).deg A₁ (some ⟨v, hv⟩) := hdeg.symm
    rwa [hdeg']
  · have hdeg := G.deg_projEdges_eq_card_inter_edgesCut (rightProj S) A (some ⟨v, hv⟩)
    rw [hp2] at hdeg
    have hfib : (Finset.univ.filter fun x => rightProj S x = some ⟨v, hv⟩) = {v} := by
      ext x; rw [Finset.mem_filter]
      simp only [mem_univ, true_and, mem_singleton, rightProj]
      by_cases hx : x ∉ S
      · simp [hx, Subtype.ext_iff]
      · simp only [hx, ↓reduceDIte]
        exact ⟨(fun h => by cases h), fun h => absurd (h ▸ hv) hx⟩
    rw [hfib] at hdeg
    have hinter : A ∩ G.edgesCut {v} = A.filter fun e => G.u e = v ∨ G.v e = v := by
      ext e; simp only [mem_inter, edgesCut, mem_filter, mem_univ, true_and, mem_singleton]
      have hne := G.loopless e
      constructor
      · rintro ⟨he, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> [exact ⟨he, Or.inl h⟩; exact ⟨he, Or.inr h⟩]
      · rintro ⟨he, h | h⟩
        · exact ⟨he, Or.inl ⟨h, fun h' => hne (h.trans h'.symm)⟩⟩
        · exact ⟨he, Or.inr ⟨fun h' => hne (h'.trans h.symm), h⟩⟩
    rw [hinter] at hdeg
    have hnot : ¬ Odd ((rightBlock G S).deg A₂ (some ⟨v, hv⟩)) := by
      rw [← Multigraph.mem_boundary, hbd2]; simp
    have hdeg' : G.deg A v = (rightBlock G S).deg A₂ (some ⟨v, hv⟩) := hdeg.symm
    rwa [hdeg']

/-- Explicit hierarchical 3-edge-cut decomposition tree of a 3-edge-connected cubic multigraph
into minimal (cyclically 4-edge-connected) cubic blocks. -/
inductive BlockTree.{u} :
    ∀ {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E],
      Multigraph V E → Type (u + 1)
  | leaf {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Multigraph V E) (hmin : IsMinimalCubicBlock G) : BlockTree G
  | split {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Multigraph V E) (S : Finset V) (hS : IsProperThreeEdgeCut G S)
      (left : BlockTree (leftBlock G S)) (right : BlockTree (rightBlock G S)) :
      BlockTree G

/-- Every nonempty 3-edge-connected cubic multigraph admits a finite block decomposition tree
whose leaves are minimal (cyclically 4-edge-connected) cubic blocks. -/
theorem exists_blockTree.{u} {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (hne : Nonempty V) (hreg : IsRegular G 3)
    (h3 : IsKEdgeConnected G 3) : Nonempty (BlockTree G) := by
  suffices h : ∀ (n : ℕ) {V' E' : Type u} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (G' : Multigraph V' E'), Fintype.card V' = n → Nonempty V' → IsRegular G' 3 →
      IsKEdgeConnected G' 3 → Nonempty (BlockTree G') by
    exact h (Fintype.card V) G rfl hne hreg h3
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V' E' _ _ _ _ G' hcard hne' hreg' h3'
    by_cases hcut : ∃ S : Finset V', IsProperThreeEdgeCut G' S
    · obtain ⟨S, hS⟩ := hcut
      have hlt1 : Fintype.card (Option {x : V' // x ∈ S}) < n := hcard ▸ leftBlock_card_lt hreg' hS
      have hlt2 : Fintype.card (Option {x : V' // x ∉ S}) < n := hcard ▸ rightBlock_card_lt hreg' hS
      obtain ⟨t₁⟩ := ih _ hlt1 (leftBlock G' S) rfl ⟨none⟩
        (leftBlock_regular hreg' hS) (leftBlock_three_edge_connected h3' hS)
      obtain ⟨t₂⟩ := ih _ hlt2 (rightBlock G' S) rfl ⟨none⟩
        (rightBlock_regular hreg' hS) (rightBlock_three_edge_connected h3' hS)
      exact ⟨BlockTree.split G' S hS t₁ t₂⟩
    · push Not at hcut
      exact ⟨BlockTree.leaf G' ⟨hne', hreg', h3', hcut⟩⟩

end ThreeEdgeCuts

/-! ## Section 2: Uniform 3-Cut Star Parity and Exact Cut-Parity Gluing -/

section CutParityGluing

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A rational probability distribution on the even-subgraph cycle space `G.coset ∅`. -/
def IsEvenProbDist (G : Multigraph V E) (μ : Finset E → ℚ) : Prop :=
  (∀ A ∈ G.coset ∅, 0 ≤ μ A) ∧ (∑ A ∈ G.coset ∅, μ A = 1)

/-- Exact uniform edge marginal `1/2` on every edge of `G`. -/
def HasUniformHalfMarginals (G : Multigraph V E) (μ : Finset E → ℚ) : Prop :=
  ∀ e : E, ∑ A ∈ (G.coset ∅).filter (fun A => e ∈ A), μ A = 1 / 2

/-- The finset of edges incident to vertex `v` in `G`. -/
def incidentEdges (G : Multigraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e => G.u e = v ∨ G.v e = v

/-- Uniform `(1/4, 1/4, 1/4, 1/4)` parity distribution on the four even subsets of the
3 edges incident to `v`. -/
def HasUniformStarParity (G : Multigraph V E) (v : V) (μ : Finset E → ℚ) : Prop :=
  ∀ T : Finset E, T ⊆ incidentEdges G v → Even T.card →
    ∑ A ∈ (G.coset ∅).filter (fun A => A ∩ incidentEdges G v = T), μ A = 1 / 4

/-- At any degree-3 vertex `v` of `G`, a probability distribution on `G.coset ∅` has exact
edge marginal `1/2` on all three edges incident to `v` if and only if it induces the exact
uniform `(1/4, 1/4, 1/4, 1/4)` parity distribution on the four even subsets of those edges. -/
theorem star_marginal_half_iff_uniform_quarter (G : Multigraph V E) (v : V)
    (hdeg3 : G.deg Finset.univ v = 3) (μ : Finset E → ℚ) (hμ : IsEvenProbDist G μ) :
    (∀ e ∈ incidentEdges G v, ∑ A ∈ (G.coset ∅).filter (fun A => e ∈ A), μ A = 1 / 2) ↔
    HasUniformStarParity G v μ := by
  have hcard3 : (incidentEdges G v).card = 3 := hdeg3
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hinc_eq⟩ := Finset.card_eq_three.mp hcard3
  let I : Finset E := incidentEdges G v
  let p : Finset E → ℚ := fun T => ∑ A ∈ (G.coset ∅).filter (fun A => A ∩ I = T), μ A
  -- Every A ∈ G.coset ∅ has A ∩ I ∈ {∅, {e₁, e₂}, {e₁, e₃}, {e₂, e₃}}
  have hpat : ∀ A ∈ G.coset ∅,
      A ∩ I = ∅ ∨ A ∩ I = {e₁, e₂} ∨ A ∩ I = {e₁, e₃} ∨ A ∩ I = {e₂, e₃} := by
    intro A hA
    have hAbd : G.boundary A = ∅ := (mem_filter.mp hA).2
    have hEven : Even (A ∩ I).card := by
      have heq : A ∩ I = A.filter fun e => G.u e = v ∨ G.v e = v := by
        ext e; simp [I, incidentEdges]
      rw [heq]
      change Even (G.deg A v)
      rw [← Nat.not_odd_iff_even, ← G.mem_boundary A v, hAbd]
      simp
    have hsub : A ∩ I ⊆ {e₁, e₂, e₃} := by rw [← hinc_eq]; exact Finset.inter_subset_right
    have hle : (A ∩ I).card ≤ 3 := (Finset.card_le_card hsub).trans (by rw [← hinc_eq]; exact hcard3.le)
    have hcases : (A ∩ I).card = 0 ∨ (A ∩ I).card = 2 := by
      rcases hEven with ⟨k, hk⟩; omega
    rcases hcases with h0 | h2
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · -- A ∩ I is a 2-element subset of {e₁, e₂, e₃}
      by_cases h1 : e₁ ∈ A ∩ I <;> by_cases h2' : e₂ ∈ A ∩ I <;> by_cases h3' : e₃ ∈ A ∩ I
      · have heq : A ∩ I = {e₁, e₂, e₃} := by
          ext e; constructor
          · exact fun h => hsub h
          · intro h; simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl | rfl <;> assumption
        rw [heq, ← hinc_eq, hcard3] at h2; omega
      · right; left
        ext e; constructor
        · intro he
          have := hsub he
          simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd he h3'
        · intro he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> assumption
      · right; right; left
        ext e; constructor
        · intro he
          have := hsub he
          simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd he h2'
          · exact Or.inr rfl
        · intro he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> assumption
      · have hsub1 : A ∩ I ⊆ {e₁} := by
          intro e he
          have := hsub he; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · rfl
          · exact absurd he h2'
          · exact absurd he h3'
        have := Finset.card_le_card hsub1
        rw [Finset.card_singleton] at this; omega
      · right; right; right
        ext e; constructor
        · intro he
          have := hsub he
          simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd he h1
          · exact Or.inl rfl
          · exact Or.inr rfl
        · intro he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> assumption
      · have hsub2 : A ∩ I ⊆ {e₂} := by
          intro e he
          have := hsub he; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd he h1
          · rfl
          · exact absurd he h3'
        have := Finset.card_le_card hsub2
        rw [Finset.card_singleton] at this; omega
      · have hsub3 : A ∩ I ⊆ {e₃} := by
          intro e he
          have := hsub he; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd he h1
          · exact absurd he h2'
          · rfl
        have := Finset.card_le_card hsub3
        rw [Finset.card_singleton] at this; omega
      · have hemp : A ∩ I = ∅ := by
          ext e; simp only [notMem_empty, iff_false]
          intro he
          have := hsub he; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> contradiction
        rw [hemp, card_empty] at h2; omega
  -- Distinctness of the 4 patterns
  have hd012 : (∅ : Finset E) ≠ {e₁, e₂} := by simp
  have hd013 : (∅ : Finset E) ≠ {e₁, e₃} := by simp
  have hd023 : (∅ : Finset E) ≠ {e₂, e₃} := by simp
  have hd1213 : ({e₁, e₂} : Finset E) ≠ {e₁, e₃} := by
    intro h; have : e₂ ∈ ({e₁, e₃} : Finset E) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h'
    · exact h12 h'.symm
    · exact h23 h'
  have hd1223 : ({e₁, e₂} : Finset E) ≠ {e₂, e₃} := by
    intro h; have : e₁ ∈ ({e₂, e₃} : Finset E) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h'
    · exact h12 h'
    · exact h13 h'
  have hd1323 : ({e₁, e₃} : Finset E) ≠ {e₂, e₃} := by
    intro h; have : e₁ ∈ ({e₂, e₃} : Finset E) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h'
    · exact h12 h'
    · exact h13 h'
  -- Total mass equation: p ∅ + p {e₁, e₂} + p {e₁, e₃} + p {e₂, e₃} = 1
  have hsum_all : p ∅ + p {e₁, e₂} + p {e₁, e₃} + p {e₂, e₃} = 1 := by
    have h4 : ∑ T ∈ ({∅, {e₁, e₂}, {e₁, e₃}, {e₂, e₃}} : Finset (Finset E)), p T =
        ∑ A ∈ G.coset ∅, μ A := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext A; simp only [mem_biUnion, mem_insert, mem_singleton, mem_filter]
        constructor
        · rintro ⟨_, _, hA, _⟩; exact hA
        · intro hA
          rcases hpat A hA with h | h | h | h
          · exact ⟨∅, Or.inl rfl, hA, h⟩
          · exact ⟨{e₁, e₂}, Or.inr (Or.inl rfl), hA, h⟩
          · exact ⟨{e₁, e₃}, Or.inr (Or.inr (Or.inl rfl)), hA, h⟩
          · exact ⟨{e₂, e₃}, Or.inr (Or.inr (Or.inr rfl)), hA, h⟩
      · intro T₁ _ T₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro A hA1 hA2
        exact hne ((mem_filter.mp hA1).2.symm.trans (mem_filter.mp hA2).2)
    rw [hμ.2] at h4
    rw [Finset.sum_insert (by simp [hd012, hd013, hd023]),
        Finset.sum_insert (by simp [hd1213, hd1223]),
        Finset.sum_insert (by simp [hd1323]),
        Finset.sum_singleton] at h4
    linarith
  -- Edge marginal decompositions
  have hm1 : ∑ A ∈ (G.coset ∅).filter (fun A => e₁ ∈ A), μ A = p {e₁, e₂} + p {e₁, e₃} := by
    have hdisj : Disjoint ((G.coset ∅).filter fun A => A ∩ I = {e₁, e₂})
                          ((G.coset ∅).filter fun A => A ∩ I = {e₁, e₃}) := by
      rw [Finset.disjoint_left]; intro A h1 h2
      exact hd1213 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext A; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hA, he1⟩
      have he1I : e₁ ∈ A ∩ I := Finset.mem_inter.mpr ⟨he1, by rw [show I = {e₁, e₂, e₃} from hinc_eq]; simp⟩
      rcases hpat A hA with h | h | h | h
      · rw [h] at he1I; simp at he1I
      · exact Or.inl ⟨hA, h⟩
      · exact Or.inr ⟨hA, h⟩
      · rw [h] at he1I; simp only [mem_insert, mem_singleton] at he1I
        rcases he1I with h' | h'
        · exact absurd h' h12
        · exact absurd h' h13
    · rintro (⟨hA, h⟩ | ⟨hA, h⟩)
      · refine ⟨hA, ?_⟩
        have : e₁ ∈ A ∩ I := by rw [h]; simp
        exact (Finset.mem_inter.mp this).1
      · refine ⟨hA, ?_⟩
        have : e₁ ∈ A ∩ I := by rw [h]; simp
        exact (Finset.mem_inter.mp this).1
  have hm2 : ∑ A ∈ (G.coset ∅).filter (fun A => e₂ ∈ A), μ A = p {e₁, e₂} + p {e₂, e₃} := by
    have hdisj : Disjoint ((G.coset ∅).filter fun A => A ∩ I = {e₁, e₂})
                          ((G.coset ∅).filter fun A => A ∩ I = {e₂, e₃}) := by
      rw [Finset.disjoint_left]; intro A h1 h2
      exact hd1223 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext A; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hA, he2⟩
      have he2I : e₂ ∈ A ∩ I := Finset.mem_inter.mpr ⟨he2, by rw [show I = {e₁, e₂, e₃} from hinc_eq]; simp⟩
      rcases hpat A hA with h | h | h | h
      · rw [h] at he2I; simp at he2I
      · exact Or.inl ⟨hA, h⟩
      · rw [h] at he2I; simp only [mem_insert, mem_singleton] at he2I
        rcases he2I with h' | h'
        · exact absurd h'.symm h12
        · exact absurd h' h23
      · exact Or.inr ⟨hA, h⟩
    · rintro (⟨hA, h⟩ | ⟨hA, h⟩)
      · refine ⟨hA, ?_⟩
        have : e₂ ∈ A ∩ I := by rw [h]; simp
        exact (Finset.mem_inter.mp this).1
      · refine ⟨hA, ?_⟩
        have : e₂ ∈ A ∩ I := by rw [h]; simp
        exact (Finset.mem_inter.mp this).1
  have hm3 : ∑ A ∈ (G.coset ∅).filter (fun A => e₃ ∈ A), μ A = p {e₁, e₃} + p {e₂, e₃} := by
    have hdisj : Disjoint ((G.coset ∅).filter fun A => A ∩ I = {e₁, e₃})
                          ((G.coset ∅).filter fun A => A ∩ I = {e₂, e₃}) := by
      rw [Finset.disjoint_left]; intro A h1 h2
      exact hd1323 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext A; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hA, he3⟩
      have he3I : e₃ ∈ A ∩ I := Finset.mem_inter.mpr ⟨he3, by rw [show I = {e₁, e₂, e₃} from hinc_eq]; simp⟩
      rcases hpat A hA with h | h | h | h
      · rw [h] at he3I; simp at he3I
      · rw [h] at he3I; simp only [mem_insert, mem_singleton] at he3I
        rcases he3I with h' | h'
        · exact absurd h'.symm h13
        · exact absurd h'.symm h23
      · exact Or.inl ⟨hA, h⟩
      · exact Or.inr ⟨hA, h⟩
    · rintro (⟨hA, h⟩ | ⟨hA, h⟩)
      · refine ⟨hA, ?_⟩
        have : e₃ ∈ A ∩ I := by rw [h]; simp
        exact (Finset.mem_inter.mp this).1
      · refine ⟨hA, ?_⟩
        have : e₃ ∈ A ∩ I := by rw [h]; simp
        exact (Finset.mem_inter.mp this).1
  constructor
  · intro hhalf T hTsub hTeven
    have h1 : p {e₁, e₂} + p {e₁, e₃} = 1 / 2 := by
      rw [← hm1]; exact hhalf e₁ (by rw [hinc_eq]; simp)
    have h2 : p {e₁, e₂} + p {e₂, e₃} = 1 / 2 := by
      rw [← hm2]; exact hhalf e₂ (by rw [hinc_eq]; simp)
    have h3 : p {e₁, e₃} + p {e₂, e₃} = 1 / 2 := by
      rw [← hm3]; exact hhalf e₃ (by rw [hinc_eq]; simp)
    -- Every even subset of {e₁, e₂, e₃} is one of the 4 patterns
    have hsub3 : T ⊆ {e₁, e₂, e₃} := hinc_eq ▸ hTsub
    have hle : T.card ≤ 3 := (Finset.card_le_card hsub3).trans (by rw [← hinc_eq]; exact hcard3.le)
    have hTc : T.card = 0 ∨ T.card = 2 := by rcases hTeven with ⟨k, hk⟩; omega
    change p T = 1 / 4
    rcases hTc with h0 | h2'
    · rw [Finset.card_eq_zero.mp h0]; linarith
    · by_cases ha : e₁ ∈ T <;> by_cases hb : e₂ ∈ T <;> by_cases hc : e₃ ∈ T
      · have : T = {e₁, e₂, e₃} := by
          ext e; constructor
          · exact fun h => hsub3 h
          · intro h; simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl | rfl <;> assumption
        rw [this, ← hinc_eq, hcard3] at h2'; omega
      · have : T = {e₁, e₂} := by
          ext e; constructor
          · intro h; have := hsub3 h; simp only [mem_insert, mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd h hc
          · intro h; simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl <;> assumption
        rw [this]; linarith
      · have : T = {e₁, e₃} := by
          ext e; constructor
          · intro h; have := hsub3 h; simp only [mem_insert, mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd h hb
            · exact Or.inr rfl
          · intro h; simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl <;> assumption
        rw [this]; linarith
      · have : T ⊆ {e₁} := by
          intro e he; have := hsub3 he; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · rfl
          · exact absurd he hb
          · exact absurd he hc
        have := Finset.card_le_card this; rw [Finset.card_singleton] at this; omega
      · have : T = {e₂, e₃} := by
          ext e; constructor
          · intro h; have := hsub3 h; simp only [mem_insert, mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · exact absurd h ha
            · exact Or.inl rfl
            · exact Or.inr rfl
          · intro h; simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl <;> assumption
        rw [this]; linarith
      · have : T ⊆ {e₂} := by
          intro e he; have := hsub3 he; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd he ha
          · rfl
          · exact absurd he hc
        have := Finset.card_le_card this; rw [Finset.card_singleton] at this; omega
      · have : T ⊆ {e₃} := by
          intro e he; have := hsub3 he; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd he ha
          · exact absurd he hb
          · rfl
        have := Finset.card_le_card this; rw [Finset.card_singleton] at this; omega
      · have : T = ∅ := by
          ext e; simp only [notMem_empty, iff_false]; intro he
          have := hsub3 he; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> contradiction
        rw [this, card_empty] at h2'; omega
  · intro hstar e he
    have hp12 : p {e₁, e₂} = 1 / 4 :=
      hstar {e₁, e₂} (by rw [hinc_eq]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
        (by rw [Finset.card_pair h12]; exact ⟨1, rfl⟩)
    have hp13 : p {e₁, e₃} = 1 / 4 :=
      hstar {e₁, e₃} (by rw [hinc_eq]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
        (by rw [Finset.card_pair h13]; exact ⟨1, rfl⟩)
    have hp23 : p {e₂, e₃} = 1 / 4 :=
      hstar {e₂, e₃} (by rw [hinc_eq]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
        (by rw [Finset.card_pair h23]; exact ⟨1, rfl⟩)
    rw [hinc_eq] at he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rw [hm1, hp12, hp13]; norm_num
    · rw [hm2, hp12, hp23]; norm_num
    · rw [hm3, hp13, hp23]; norm_num

/-- Exact cut-parity glued distribution on `G.coset ∅` obtained by conditioning independent
block distributions `μ₁` (on `leftBlock G S`) and `μ₂` (on `rightBlock G S`) on matching
the 3-edge cut parity (which has uniform mass `1/4` on each of the four even patterns). -/
noncomputable def glueDist (G : Multigraph V E) (S : Finset V)
    (μ₁ : Finset (G.crossEdge (leftProj S)) → ℚ)
    (μ₂ : Finset (G.crossEdge (rightProj S)) → ℚ)
    (A : Finset E) : ℚ :=
  4 * μ₁ (G.projEdges (leftProj S) A) * μ₂ (G.projEdges (rightProj S) A)

omit [Fintype V] [DecidableEq E] in
/-- Helper: incident edges of the cap vertex `none` in `leftBlock G S` correspond exactly
to `G.edgesCut S`. -/
lemma mem_incident_left_none_iff (G : Multigraph V E) (S : Finset V)
    (e : G.crossEdge (leftProj S)) :
    e ∈ incidentEdges (leftBlock G S) none ↔ e.1 ∈ G.edgesCut S := by
  simp only [incidentEdges, leftBlock, quotientGraph, leftProj, edgesCut, mem_filter, mem_univ,
    true_and]
  by_cases hu : G.u e.1 ∈ S <;> by_cases hv : G.v e.1 ∈ S
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]
  · exfalso
    have h := (leftProj_cross_iff G S e.1).mp e.2
    tauto

omit [Fintype V] [DecidableEq E] in
/-- Helper: incident edges of the cap vertex `none` in `rightBlock G S` correspond exactly
to `G.edgesCut S`. -/
lemma mem_incident_right_none_iff (G : Multigraph V E) (S : Finset V)
    (e : G.crossEdge (rightProj S)) :
    e ∈ incidentEdges (rightBlock G S) none ↔ e.1 ∈ G.edgesCut S := by
  simp only [incidentEdges, rightBlock, quotientGraph, rightProj, edgesCut, mem_filter, mem_univ,
    true_and]
  by_cases hu : G.u e.1 ∈ S <;> by_cases hv : G.v e.1 ∈ S
  · exfalso
    have h := (rightProj_cross_iff G S e.1).mp e.2
    tauto
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

/-- Exact left marginal recovery: projecting `glueDist G S μ₁ μ₂` onto `leftBlock G S`
recovers `μ₁` pointwise on `(leftBlock G S).coset ∅`. -/
theorem glueDist_marginal_left {G : Multigraph V E} (hreg : IsRegular G 3) {S : Finset V}
    (hS : IsProperThreeEdgeCut G S)
    (μ₁ : Finset (G.crossEdge (leftProj S)) → ℚ)
    (μ₂ : Finset (G.crossEdge (rightProj S)) → ℚ)
    (hμ₂ : IsEvenProbDist (rightBlock G S) μ₂)
    (hm₂ : HasUniformHalfMarginals (rightBlock G S) μ₂)
    {A₁ : Finset (G.crossEdge (leftProj S))} (hA₁ : A₁ ∈ (leftBlock G S).coset ∅) :
    ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (leftProj S) A = A₁),
      glueDist G S μ₁ μ₂ A = μ₁ A₁ := by
  -- Translate the cap trace of A₁ into a subset T₂ of incidentEdges (rightBlock G S) none
  let T₂ : Finset (G.crossEdge (rightProj S)) :=
    (incidentEdges (rightBlock G S) none).filter fun e =>
      ∃ h₁, (⟨e.1, h₁⟩ : G.crossEdge (leftProj S)) ∈ A₁
  have hT₂_sub : T₂ ⊆ incidentEdges (rightBlock G S) none := Finset.filter_subset _ _
  have hT₂_even : Even T₂.card := by
    -- T₂ is in bijection with A₁ ∩ incidentEdges (leftBlock G S) none, whose card is deg_{A₁}(none)
    have hcard : T₂.card = (leftBlock G S).deg A₁ none := by
      unfold deg
      apply Finset.card_bij (fun e _ => ⟨e.1, (mem_edgesCut_cross_both
        ((mem_incident_right_none_iff G S e).mp (hT₂_sub (by assumption)))).1⟩)
      · intro e he
        rcases mem_filter.mp he with ⟨hinc, ⟨h₁, hmem⟩⟩
        refine mem_filter.mpr ⟨hmem, ?_⟩
        have hcut := (mem_incident_right_none_iff G S e).mp hinc
        have hinc1 := (mem_incident_left_none_iff G S ⟨e.1, h₁⟩).mpr hcut
        exact (mem_filter.mp hinc1).2
      · intro e₁ _ e₂ _ h
        exact Subtype.ext (congrArg (fun x : G.crossEdge (leftProj S) => x.1) h)
      · intro e₁ he₁
        rcases mem_filter.mp he₁ with ⟨hmem, hinc⟩
        have hinc1 : e₁ ∈ incidentEdges (leftBlock G S) none :=
          mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
        have hcut := (mem_incident_left_none_iff G S e₁).mp hinc1
        have h₂ := (mem_edgesCut_cross_both hcut).2
        refine ⟨⟨e₁.1, h₂⟩, ?_, Subtype.ext rfl⟩
        exact mem_filter.mpr ⟨(mem_incident_right_none_iff G S ⟨e₁.1, h₂⟩).mpr hcut, ⟨e₁.2, hmem⟩⟩
    rw [hcard]
    have hbd : (leftBlock G S).boundary A₁ = ∅ := (mem_filter.mp hA₁).2
    rw [← Nat.not_odd_iff_even, ← (leftBlock G S).mem_boundary A₁ none, hbd]
    simp
  -- Sum over matching A's equals 4 * μ₁ A₁ * ∑_{A₂ matching T₂} μ₂ A₂
  have hbij :
      ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (leftProj S) A = A₁),
        glueDist G S μ₁ μ₂ A =
      ∑ A₂ ∈ ((rightBlock G S).coset ∅).filter
          (fun A₂ => A₂ ∩ incidentEdges (rightBlock G S) none = T₂),
        4 * μ₁ A₁ * μ₂ A₂ := by
    apply Finset.sum_bij (fun A _ => G.projEdges (rightProj S) A)
    · intro A hA
      rcases mem_filter.mp hA with ⟨hA_cos, hp1⟩
      refine mem_filter.mpr ⟨G.projEdges_mem_coset_empty (rightProj S) hA_cos, ?_⟩
      ext e
      simp only [mem_inter, T₂, mem_filter]
      constructor
      · rintro ⟨he2, hinc⟩
        refine ⟨hinc, ?_⟩
        have hcut := (mem_incident_right_none_iff G S e).mp hinc
        have h₁ := (mem_edgesCut_cross_both hcut).1
        refine ⟨h₁, ?_⟩
        rw [← hp1]
        exact mem_filter.mpr ⟨Finset.mem_univ _, (mem_filter.mp he2).2⟩
      · rintro ⟨hinc, ⟨h₁, hmem⟩⟩
        refine ⟨?_, hinc⟩
        rw [← hp1] at hmem
        exact mem_filter.mpr ⟨Finset.mem_univ _, (mem_filter.mp hmem).2⟩
    · intro A hA B hB hp2
      rcases mem_filter.mp hA with ⟨_, hp1A⟩
      rcases mem_filter.mp hB with ⟨_, hp1B⟩
      rw [← glueEdges_proj_eq G S A, ← glueEdges_proj_eq G S B, hp1A, hp1B, hp2]
    · intro A₂ hA₂
      rcases mem_filter.mp hA₂ with ⟨hA₂_cos, htrace⟩
      have hm : MatchingCut G S A₁ A₂ := by
        intro e hcut
        obtain ⟨h₁, h₂⟩ := mem_edgesCut_cross_both hcut
        have hinc2 : (⟨e, h₂⟩ : G.crossEdge (rightProj S)) ∈ incidentEdges (rightBlock G S) none :=
          (mem_incident_right_none_iff G S ⟨e, h₂⟩).mpr hcut
        constructor
        · rintro ⟨_, hmem⟩
          have hmemT : (⟨e, h₂⟩ : G.crossEdge (rightProj S)) ∈ T₂ :=
            mem_filter.mpr ⟨hinc2, ⟨h₁, hmem⟩⟩
          rw [← htrace] at hmemT
          exact ⟨h₂, (Finset.mem_inter.mp hmemT).1⟩
        · rintro ⟨_, hmem⟩
          have hmemT : (⟨e, h₂⟩ : G.crossEdge (rightProj S)) ∈ T₂ := by
            rw [← htrace]; exact Finset.mem_inter.mpr ⟨hmem, hinc2⟩
          exact (mem_filter.mp hmemT).2
      refine ⟨glueEdges G S A₁ A₂, ?_, (proj_glueEdges_eq hm).2⟩
      exact mem_filter.mpr ⟨glueEdges_mem_coset_empty hA₁ hA₂_cos hm, (proj_glueEdges_eq hm).1⟩
    · intro A hA
      rcases mem_filter.mp hA with ⟨_, hp1⟩
      simp [glueDist, hp1]
  rw [hbij, ← Finset.mul_sum]
  have hstar := (star_marginal_half_iff_uniform_quarter (rightBlock G S) none
    (rightBlock_regular hreg hS none) μ₂ hμ₂).mp (fun e _ => hm₂ e) T₂ hT₂_sub hT₂_even
  rw [hstar]
  ring

/-- Exact right marginal recovery: projecting `glueDist G S μ₁ μ₂` onto `rightBlock G S`
recovers `μ₂` pointwise on `(rightBlock G S).coset ∅`. -/
theorem glueDist_marginal_right {G : Multigraph V E} (hreg : IsRegular G 3) {S : Finset V}
    (hS : IsProperThreeEdgeCut G S)
    (μ₁ : Finset (G.crossEdge (leftProj S)) → ℚ)
    (μ₂ : Finset (G.crossEdge (rightProj S)) → ℚ)
    (hμ₁ : IsEvenProbDist (leftBlock G S) μ₁)
    (hm₁ : HasUniformHalfMarginals (leftBlock G S) μ₁)
    {A₂ : Finset (G.crossEdge (rightProj S))} (hA₂ : A₂ ∈ (rightBlock G S).coset ∅) :
    ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (rightProj S) A = A₂),
      glueDist G S μ₁ μ₂ A = μ₂ A₂ := by
  let T₁ : Finset (G.crossEdge (leftProj S)) :=
    (incidentEdges (leftBlock G S) none).filter fun e =>
      ∃ h₂, (⟨e.1, h₂⟩ : G.crossEdge (rightProj S)) ∈ A₂
  have hT₁_sub : T₁ ⊆ incidentEdges (leftBlock G S) none := Finset.filter_subset _ _
  have hT₁_even : Even T₁.card := by
    have hcard : T₁.card = (rightBlock G S).deg A₂ none := by
      unfold deg
      apply Finset.card_bij (fun e _ => ⟨e.1, (mem_edgesCut_cross_both
        ((mem_incident_left_none_iff G S e).mp (hT₁_sub (by assumption)))).2⟩)
      · intro e he
        rcases mem_filter.mp he with ⟨hinc, ⟨h₂, hmem⟩⟩
        refine mem_filter.mpr ⟨hmem, ?_⟩
        have hcut := (mem_incident_left_none_iff G S e).mp hinc
        have hinc2 := (mem_incident_right_none_iff G S ⟨e.1, h₂⟩).mpr hcut
        exact (mem_filter.mp hinc2).2
      · intro e₁ _ e₂ _ h
        exact Subtype.ext (congrArg (fun x : G.crossEdge (rightProj S) => x.1) h)
      · intro e₂ he₂
        rcases mem_filter.mp he₂ with ⟨hmem, hinc⟩
        have hinc2 : e₂ ∈ incidentEdges (rightBlock G S) none :=
          mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
        have hcut := (mem_incident_right_none_iff G S e₂).mp hinc2
        have h₁ := (mem_edgesCut_cross_both hcut).1
        refine ⟨⟨e₂.1, h₁⟩, ?_, Subtype.ext rfl⟩
        exact mem_filter.mpr ⟨(mem_incident_left_none_iff G S ⟨e₂.1, h₁⟩).mpr hcut, ⟨e₂.2, hmem⟩⟩
    rw [hcard]
    have hbd : (rightBlock G S).boundary A₂ = ∅ := (mem_filter.mp hA₂).2
    rw [← Nat.not_odd_iff_even, ← (rightBlock G S).mem_boundary A₂ none, hbd]
    simp
  have hbij :
      ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (rightProj S) A = A₂),
        glueDist G S μ₁ μ₂ A =
      ∑ A₁ ∈ ((leftBlock G S).coset ∅).filter
          (fun A₁ => A₁ ∩ incidentEdges (leftBlock G S) none = T₁),
        4 * μ₂ A₂ * μ₁ A₁ := by
    apply Finset.sum_bij (fun A _ => G.projEdges (leftProj S) A)
    · intro A hA
      rcases mem_filter.mp hA with ⟨hA_cos, hp2⟩
      refine mem_filter.mpr ⟨G.projEdges_mem_coset_empty (leftProj S) hA_cos, ?_⟩
      ext e
      simp only [mem_inter, T₁, mem_filter]
      constructor
      · rintro ⟨he1, hinc⟩
        refine ⟨hinc, ?_⟩
        have hcut := (mem_incident_left_none_iff G S e).mp hinc
        have h₂ := (mem_edgesCut_cross_both hcut).2
        refine ⟨h₂, ?_⟩
        rw [← hp2]
        exact mem_filter.mpr ⟨Finset.mem_univ _, (mem_filter.mp he1).2⟩
      · rintro ⟨hinc, ⟨h₂, hmem⟩⟩
        refine ⟨?_, hinc⟩
        rw [← hp2] at hmem
        exact mem_filter.mpr ⟨Finset.mem_univ _, (mem_filter.mp hmem).2⟩
    · intro A hA B hB hp1
      rcases mem_filter.mp hA with ⟨_, hp2A⟩
      rcases mem_filter.mp hB with ⟨_, hp2B⟩
      rw [← glueEdges_proj_eq G S A, ← glueEdges_proj_eq G S B, hp1, hp2A, hp2B]
    · intro A₁ hA₁
      rcases mem_filter.mp hA₁ with ⟨hA₁_cos, htrace⟩
      have hm : MatchingCut G S A₁ A₂ := by
        intro e hcut
        obtain ⟨h₁, h₂⟩ := mem_edgesCut_cross_both hcut
        have hinc1 : (⟨e, h₁⟩ : G.crossEdge (leftProj S)) ∈ incidentEdges (leftBlock G S) none :=
          (mem_incident_left_none_iff G S ⟨e, h₁⟩).mpr hcut
        constructor
        · rintro ⟨_, hmem⟩
          have hmemT : (⟨e, h₁⟩ : G.crossEdge (leftProj S)) ∈ T₁ := by
            rw [← htrace]; exact Finset.mem_inter.mpr ⟨hmem, hinc1⟩
          exact (mem_filter.mp hmemT).2
        · rintro ⟨_, hmem⟩
          have hmemT : (⟨e, h₁⟩ : G.crossEdge (leftProj S)) ∈ T₁ :=
            mem_filter.mpr ⟨hinc1, ⟨h₂, hmem⟩⟩
          rw [← htrace] at hmemT
          exact ⟨h₁, (Finset.mem_inter.mp hmemT).1⟩
      refine ⟨glueEdges G S A₁ A₂, ?_, (proj_glueEdges_eq hm).1⟩
      exact mem_filter.mpr ⟨glueEdges_mem_coset_empty hA₁_cos hA₂ hm, (proj_glueEdges_eq hm).2⟩
    · intro A hA
      rcases mem_filter.mp hA with ⟨_, hp2⟩
      simp only [glueDist, hp2]; ring
  rw [hbij, ← Finset.mul_sum]
  have hstar := (star_marginal_half_iff_uniform_quarter (leftBlock G S) none
    (leftBlock_regular hreg hS none) μ₁ hμ₁).mp (fun e _ => hm₁ e) T₁ hT₁_sub hT₁_even
  rw [hstar]
  ring

/-- `glueDist G S μ₁ μ₂` is a valid probability distribution on `G.coset ∅`. -/
theorem glueDist_isEvenProbDist {G : Multigraph V E} (hreg : IsRegular G 3) {S : Finset V}
    (hS : IsProperThreeEdgeCut G S)
    (μ₁ : Finset (G.crossEdge (leftProj S)) → ℚ)
    (μ₂ : Finset (G.crossEdge (rightProj S)) → ℚ)
    (hμ₁ : IsEvenProbDist (leftBlock G S) μ₁)
    (hμ₂ : IsEvenProbDist (rightBlock G S) μ₂)
    (hm₂ : HasUniformHalfMarginals (rightBlock G S) μ₂) :
    IsEvenProbDist G (glueDist G S μ₁ μ₂) := by
  constructor
  · intro A hA
    unfold glueDist
    have h1 := hμ₁.1 _ (G.projEdges_mem_coset_empty (leftProj S) hA)
    have h2 := hμ₂.1 _ (G.projEdges_mem_coset_empty (rightProj S) hA)
    positivity
  · have hpart : ∑ A ∈ G.coset ∅, glueDist G S μ₁ μ₂ A =
        ∑ A₁ ∈ (leftBlock G S).coset ∅,
          ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (leftProj S) A = A₁),
            glueDist G S μ₁ μ₂ A := by
      exact (Finset.sum_fiberwise_of_maps_to
        (g := fun A => G.projEdges (leftProj S) A)
        (fun A hA => G.projEdges_mem_coset_empty (leftProj S) hA) _).symm
    rw [hpart]
    calc ∑ A₁ ∈ (leftBlock G S).coset ∅,
            ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (leftProj S) A = A₁),
              glueDist G S μ₁ μ₂ A
        = ∑ A₁ ∈ (leftBlock G S).coset ∅, μ₁ A₁ :=
          Finset.sum_congr rfl fun A₁ hA₁ => glueDist_marginal_left hreg hS μ₁ μ₂ hμ₂ hm₂ hA₁
      _ = 1 := hμ₁.2

/-- Exact expectation transfer along the left projection under `glueDist`. -/
lemma glueDist_expectation_left {G : Multigraph V E} (hreg : IsRegular G 3) {S : Finset V}
    (hS : IsProperThreeEdgeCut G S)
    (μ₁ : Finset (G.crossEdge (leftProj S)) → ℚ)
    (μ₂ : Finset (G.crossEdge (rightProj S)) → ℚ)
    (hμ₂ : IsEvenProbDist (rightBlock G S) μ₂)
    (hm₂ : HasUniformHalfMarginals (rightBlock G S) μ₂)
    (F : Finset (G.crossEdge (leftProj S)) → ℝ) :
    ∑ A ∈ G.coset ∅, (glueDist G S μ₁ μ₂ A : ℝ) * F (G.projEdges (leftProj S) A) =
      ∑ A₁ ∈ (leftBlock G S).coset ∅, (μ₁ A₁ : ℝ) * F A₁ := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun A => G.projEdges (leftProj S) A)
    (fun A hA => G.projEdges_mem_coset_empty (leftProj S) hA)]
  refine Finset.sum_congr rfl fun A₁ hA₁ => ?_
  have hconst : ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (leftProj S) A = A₁),
      (glueDist G S μ₁ μ₂ A : ℝ) * F (G.projEdges (leftProj S) A) =
      (∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (leftProj S) A = A₁),
        (glueDist G S μ₁ μ₂ A : ℝ)) * F A₁ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [(mem_filter.mp hA).2]
  rw [hconst, ← Rat.cast_sum, glueDist_marginal_left hreg hS μ₁ μ₂ hμ₂ hm₂ hA₁]

/-- Exact expectation transfer along the right projection under `glueDist`. -/
lemma glueDist_expectation_right {G : Multigraph V E} (hreg : IsRegular G 3) {S : Finset V}
    (hS : IsProperThreeEdgeCut G S)
    (μ₁ : Finset (G.crossEdge (leftProj S)) → ℚ)
    (μ₂ : Finset (G.crossEdge (rightProj S)) → ℚ)
    (hμ₁ : IsEvenProbDist (leftBlock G S) μ₁)
    (hm₁ : HasUniformHalfMarginals (leftBlock G S) μ₁)
    (F : Finset (G.crossEdge (rightProj S)) → ℝ) :
    ∑ A ∈ G.coset ∅, (glueDist G S μ₁ μ₂ A : ℝ) * F (G.projEdges (rightProj S) A) =
      ∑ A₂ ∈ (rightBlock G S).coset ∅, (μ₂ A₂ : ℝ) * F A₂ := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun A => G.projEdges (rightProj S) A)
    (fun A hA => G.projEdges_mem_coset_empty (rightProj S) hA)]
  refine Finset.sum_congr rfl fun A₂ hA₂ => ?_
  have hconst : ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (rightProj S) A = A₂),
      (glueDist G S μ₁ μ₂ A : ℝ) * F (G.projEdges (rightProj S) A) =
      (∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (rightProj S) A = A₂),
        (glueDist G S μ₁ μ₂ A : ℝ)) * F A₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [(mem_filter.mp hA).2]
  rw [hconst, ← Rat.cast_sum, glueDist_marginal_right hreg hS μ₁ μ₂ hμ₁ hm₁ hA₂]

/-- `glueDist G S μ₁ μ₂` preserves exact uniform `1/2` edge marginals on EVERY edge of `G`. -/
theorem glueDist_hasUniformHalfMarginals {G : Multigraph V E} (hreg : IsRegular G 3) {S : Finset V}
    (hS : IsProperThreeEdgeCut G S)
    (μ₁ : Finset (G.crossEdge (leftProj S)) → ℚ)
    (μ₂ : Finset (G.crossEdge (rightProj S)) → ℚ)
    (hμ₁ : IsEvenProbDist (leftBlock G S) μ₁)
    (hμ₂ : IsEvenProbDist (rightBlock G S) μ₂)
    (hm₁ : HasUniformHalfMarginals (leftBlock G S) μ₁)
    (hm₂ : HasUniformHalfMarginals (rightBlock G S) μ₂) :
    HasUniformHalfMarginals G (glueDist G S μ₁ μ₂) := by
  intro e
  by_cases h1 : leftProj S (G.u e) ≠ leftProj S (G.v e)
  · let e₁ : G.crossEdge (leftProj S) := ⟨e, h1⟩
    have hfib : ∑ A ∈ (G.coset ∅).filter (fun A => e ∈ A), glueDist G S μ₁ μ₂ A =
        ∑ A₁ ∈ ((leftBlock G S).coset ∅).filter (fun A₁ => e₁ ∈ A₁),
          ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (leftProj S) A = A₁),
            glueDist G S μ₁ μ₂ A := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext A; simp only [mem_filter, mem_biUnion]
        constructor
        · rintro ⟨hA, he⟩
          exact ⟨G.projEdges (leftProj S) A,
            ⟨G.projEdges_mem_coset_empty (leftProj S) hA, by simp [e₁, projEdges, he]⟩,
            hA, rfl⟩
        · rintro ⟨A₁, ⟨_, he₁⟩, hA, rfl⟩
          exact ⟨hA, (mem_filter.mp he₁).2⟩
      · intro A₁ _ B₁ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro A hA hB
        exact hne ((mem_filter.mp hA).2.symm.trans (mem_filter.mp hB).2)
    rw [hfib]
    calc ∑ A₁ ∈ ((leftBlock G S).coset ∅).filter (fun A₁ => e₁ ∈ A₁),
            ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (leftProj S) A = A₁),
              glueDist G S μ₁ μ₂ A
        = ∑ A₁ ∈ ((leftBlock G S).coset ∅).filter (fun A₁ => e₁ ∈ A₁), μ₁ A₁ :=
          Finset.sum_congr rfl fun A₁ hA₁ =>
            glueDist_marginal_left hreg hS μ₁ μ₂ hμ₂ hm₂ (mem_filter.mp hA₁).1
      _ = 1 / 2 := hm₁ e₁
  · have h2 : rightProj S (G.u e) ≠ rightProj S (G.v e) := by
      rw [leftProj_cross_iff] at h1
      rw [rightProj_cross_iff]
      tauto
    let e₂ : G.crossEdge (rightProj S) := ⟨e, h2⟩
    have hfib : ∑ A ∈ (G.coset ∅).filter (fun A => e ∈ A), glueDist G S μ₁ μ₂ A =
        ∑ A₂ ∈ ((rightBlock G S).coset ∅).filter (fun A₂ => e₂ ∈ A₂),
          ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (rightProj S) A = A₂),
            glueDist G S μ₁ μ₂ A := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext A; simp only [mem_filter, mem_biUnion]
        constructor
        · rintro ⟨hA, he⟩
          exact ⟨G.projEdges (rightProj S) A,
            ⟨G.projEdges_mem_coset_empty (rightProj S) hA, by simp [e₂, projEdges, he]⟩,
            hA, rfl⟩
        · rintro ⟨A₂, ⟨_, he₂⟩, hA, rfl⟩
          exact ⟨hA, (mem_filter.mp he₂).2⟩
      · intro A₂ _ B₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro A hA hB
        exact hne ((mem_filter.mp hA).2.symm.trans (mem_filter.mp hB).2)
    rw [hfib]
    calc ∑ A₂ ∈ ((rightBlock G S).coset ∅).filter (fun A₂ => e₂ ∈ A₂),
            ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges (rightProj S) A = A₂),
              glueDist G S μ₁ μ₂ A
        = ∑ A₂ ∈ ((rightBlock G S).coset ∅).filter (fun A₂ => e₂ ∈ A₂), μ₂ A₂ :=
          Finset.sum_congr rfl fun A₂ hA₂ =>
            glueDist_marginal_right hreg hS μ₁ μ₂ hμ₁ hm₁ (mem_filter.mp hA₂).1
      _ = 1 / 2 := hm₂ e₂

end CutParityGluing

/-! ## Section 3: Tree-Cut Component Identity and Blackboard Cap Alignment -/

section TreeCutComponentIdentity

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Graph isomorphism helper: two multigraphs with vertex/edge equivalences preserving endpoints
have equal component counts `kappa` and partition costs `ell`. -/
lemma kappa_eq_of_equiv {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
    [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    (G₁ : Multigraph V₁ E₁) (G₂ : Multigraph V₂ E₂)
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (hu : ∀ e, eV (G₁.u e) = G₂.u (eE e)) (hv : ∀ e, eV (G₁.v e) = G₂.v (eE e))
    (A₁ : Finset E₁) (A₂ : Finset E₂) (hA : ∀ e, e ∈ A₁ ↔ eE e ∈ A₂) :
    G₁.kappa A₁ = G₂.kappa A₂ ∧ A₁.card = A₂.card := by
  have hreach : ∀ x y : V₁,
      (G₁.toSimpleGraph A₁).Reachable x y ↔ (G₂.toSimpleGraph A₂).Reachable (eV x) (eV y) := by
    intro x y
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj p ih =>
        rcases hadj with ⟨e, he, hab⟩
        have hadj2 : (G₂.toSimpleGraph A₂).Adj (eV a) (eV b) := by
          refine ⟨eE e, (hA e).mp he, ?_⟩
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨(hu e).symm, (hv e).symm⟩
          · exact Or.inr ⟨(hu e).symm, (hv e).symm⟩
        exact hadj2.reachable.trans ih
    · rintro ⟨w⟩
      have hback : ∀ x' y' : V₂, (G₂.toSimpleGraph A₂).Walk x' y' →
          (G₁.toSimpleGraph A₁).Reachable (eV.symm x') (eV.symm y') := by
        intro x' y' w'
        induction w' with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hadj p ih =>
          rcases hadj with ⟨e₂, he₂, hab⟩
          let e₁ := eE.symm e₂
          have he₁ : e₁ ∈ A₁ := (hA e₁).mpr (by simpa [e₁] using he₂)
          have hu' : G₁.u e₁ = eV.symm (G₂.u e₂) := by
            apply eV.injective; rw [hu, eE.apply_symm_apply, eV.apply_symm_apply]
          have hv' : G₁.v e₁ = eV.symm (G₂.v e₂) := by
            apply eV.injective; rw [hv, eE.apply_symm_apply, eV.apply_symm_apply]
          have hadj1 : (G₁.toSimpleGraph A₁).Adj (eV.symm a) (eV.symm b) := by
            refine ⟨e₁, he₁, ?_⟩
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hu', hv'⟩
            · exact Or.inr ⟨hu', hv'⟩
          exact hadj1.reachable.trans ih
      simpa using hback (eV x) (eV y) w
  refine ⟨?_, ?_⟩
  · unfold kappa
    apply Fintype.card_congr
    exact
      { toFun := Quot.lift (fun x => (G₂.toSimpleGraph A₂).connectedComponentMk (eV x))
          (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr ((hreach _ _).mp hr))
        invFun := Quot.lift (fun x' => (G₁.toSimpleGraph A₁).connectedComponentMk (eV.symm x'))
          (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr
            ((hreach _ _).mpr (by simpa using hr)))
        left_inv := fun c => by
          obtain ⟨x, rfl⟩ := c.exists_rep
          change (G₁.toSimpleGraph A₁).connectedComponentMk (eV.symm (eV x)) =
            (G₁.toSimpleGraph A₁).connectedComponentMk x
          simp
        right_inv := fun c => by
          obtain ⟨x', rfl⟩ := c.exists_rep
          change (G₂.toSimpleGraph A₂).connectedComponentMk (eV (eV.symm x')) =
            (G₂.toSimpleGraph A₂).connectedComponentMk x'
          simp }
  · apply Finset.card_bij (fun e _ => eE e)
    · intro e he; exact (hA e).mp he
    · intro _ _ _ _ h; exact eE.injective h
    · intro e₂ he₂; exact ⟨eE.symm e₂, (hA _).mpr (by simpa using he₂), eE.apply_symm_apply e₂⟩

/-- Extract the underlying value from a non-`none` element of `Option α`. -/
def delNoneVal {α : Type*} (x : delVert (none : Option α)) : α :=
  match hx : x.1 with
  | none => absurd hx x.2
  | some a => a

@[simp]
lemma delNoneVal_some {α : Type*} (a : α) :
    delNoneVal ⟨some a, Option.some_ne_none a⟩ = a := rfl

lemma delNoneVal_eq_of_eq_some {α : Type*} {x : delVert (none : Option α)} {a : α}
    (h : x.1 = some a) : delNoneVal x = a := by
  rcases x with ⟨o, ho⟩
  simp only at h
  subst h
  rfl

omit [Fintype V] in
/-- Lift reachability from `(leftBlock G S).deleteVertex none` into `(G, A)`. -/
lemma lift_reach_leftDel {G : Multigraph V E} {S : Finset V} {A : Finset E}
    {x y : delVert (none : Option {v : V // v ∈ S})}
    (hr : (((leftBlock G S).deleteVertex none).toSimpleGraph
      ((leftBlock G S).restrictDel none (G.projEdges (leftProj S) A))).Reachable x y) :
    (G.toSimpleGraph A).Reachable (delNoneVal x).1 (delNoneVal y).1 := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj p ih =>
    rcases hadj with ⟨e, he, hab⟩
    have heA : e.1.1 ∈ A := (mem_filter.mp (mem_filter.mp he).2).2
    have huS : G.u e.1.1 ∈ S := by
      have hne := e.2.1; simp only [leftBlock, quotientGraph, leftProj] at hne
      by_contra h; simp [h] at hne
    have hvS : G.v e.1.1 ∈ S := by
      have hne := e.2.2; simp only [leftBlock, quotientGraph, leftProj] at hne
      by_contra h; simp [h] at hne
    have hbu : (leftBlock G S).u e.1 = some ⟨G.u e.1.1, huS⟩ := by
      simp [leftBlock, quotientGraph, leftProj, huS]
    have hbv : (leftBlock G S).v e.1 = some ⟨G.v e.1.1, hvS⟩ := by
      simp [leftBlock, quotientGraph, leftProj, hvS]
    have hadjG : (G.toSimpleGraph A).Adj (delNoneVal a).1 (delNoneVal b).1 := by
      refine ⟨e.1.1, heA, ?_⟩
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have ha' : a.1 = some ⟨G.u e.1.1, huS⟩ := (congrArg Subtype.val h1).symm.trans hbu
        have hb' : b.1 = some ⟨G.v e.1.1, hvS⟩ := (congrArg Subtype.val h2).symm.trans hbv
        rw [delNoneVal_eq_of_eq_some ha', delNoneVal_eq_of_eq_some hb']
        exact ⟨rfl, rfl⟩
      · right
        have hb' : b.1 = some ⟨G.u e.1.1, huS⟩ := (congrArg Subtype.val h1).symm.trans hbu
        have ha' : a.1 = some ⟨G.v e.1.1, hvS⟩ := (congrArg Subtype.val h2).symm.trans hbv
        rw [delNoneVal_eq_of_eq_some ha', delNoneVal_eq_of_eq_some hb']
        exact ⟨rfl, rfl⟩
    exact hadjG.reachable.trans ih

omit [Fintype V] in
/-- Lift reachability from `(rightBlock G S).deleteVertex none` into `(G, A)`. -/
lemma lift_reach_rightDel {G : Multigraph V E} {S : Finset V} {A : Finset E}
    {x y : delVert (none : Option {v : V // v ∉ S})}
    (hr : (((rightBlock G S).deleteVertex none).toSimpleGraph
      ((rightBlock G S).restrictDel none (G.projEdges (rightProj S) A))).Reachable x y) :
    (G.toSimpleGraph A).Reachable (delNoneVal x).1 (delNoneVal y).1 := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj p ih =>
    rcases hadj with ⟨e, he, hab⟩
    have heA : e.1.1 ∈ A := (mem_filter.mp (mem_filter.mp he).2).2
    have huS : G.u e.1.1 ∉ S := by
      have hne := e.2.1; simp only [rightBlock, quotientGraph, rightProj] at hne
      by_contra h; simp [h] at hne
    have hvS : G.v e.1.1 ∉ S := by
      have hne := e.2.2; simp only [rightBlock, quotientGraph, rightProj] at hne
      by_contra h; simp [h] at hne
    have hbu : (rightBlock G S).u e.1 = some ⟨G.u e.1.1, huS⟩ := by
      simp [rightBlock, quotientGraph, rightProj, huS]
    have hbv : (rightBlock G S).v e.1 = some ⟨G.v e.1.1, hvS⟩ := by
      simp [rightBlock, quotientGraph, rightProj, hvS]
    have hadjG : (G.toSimpleGraph A).Adj (delNoneVal a).1 (delNoneVal b).1 := by
      refine ⟨e.1.1, heA, ?_⟩
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have ha' : a.1 = some ⟨G.u e.1.1, huS⟩ := (congrArg Subtype.val h1).symm.trans hbu
        have hb' : b.1 = some ⟨G.v e.1.1, hvS⟩ := (congrArg Subtype.val h2).symm.trans hbv
        rw [delNoneVal_eq_of_eq_some ha', delNoneVal_eq_of_eq_some hb']
        exact ⟨rfl, rfl⟩
      · right
        have hb' : b.1 = some ⟨G.u e.1.1, huS⟩ := (congrArg Subtype.val h1).symm.trans hbu
        have ha' : a.1 = some ⟨G.v e.1.1, hvS⟩ := (congrArg Subtype.val h2).symm.trans hbv
        rw [delNoneVal_eq_of_eq_some ha', delNoneVal_eq_of_eq_some hb']
        exact ⟨rfl, rfl⟩
    exact hadjG.reachable.trans ih

omit [Fintype V] in
/-- Exact edge-count identity across a cut `S`: `|A| + |A ∩ edgesCut S| = |A₁| + |A₂|`. -/
lemma card_add_cut_eq_proj_add {G : Multigraph V E} (S : Finset V) (A : Finset E) :
    A.card + (A ∩ G.edgesCut S).card =
      (G.projEdges (leftProj S) A).card + (G.projEdges (rightProj S) A).card := by
  have hA1 : (G.projEdges (leftProj S) A).card = (A.filter fun e => G.u e ∈ S ∨ G.v e ∈ S).card := by
    unfold projEdges
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he; exact mem_filter.mpr ⟨(mem_filter.mp he).2, (leftProj_cross_iff G S e.1).mp e.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro e he
      rcases mem_filter.mp he with ⟨heA, hor⟩
      exact ⟨⟨e, (leftProj_cross_iff G S e).mpr hor⟩, mem_filter.mpr ⟨Finset.mem_univ _, heA⟩, rfl⟩
  have hA2 : (G.projEdges (rightProj S) A).card = (A.filter fun e => G.u e ∉ S ∨ G.v e ∉ S).card := by
    unfold projEdges
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he; exact mem_filter.mpr ⟨(mem_filter.mp he).2, (rightProj_cross_iff G S e.1).mp e.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro e he
      rcases mem_filter.mp he with ⟨heA, hor⟩
      exact ⟨⟨e, (rightProj_cross_iff G S e).mpr hor⟩, mem_filter.mpr ⟨Finset.mem_univ _, heA⟩, rfl⟩
  rw [hA1, hA2]
  have hunion : (A.filter fun e => G.u e ∈ S ∨ G.v e ∈ S) ∪
                (A.filter fun e => G.u e ∉ S ∨ G.v e ∉ S) = A := by
    ext e; simp only [mem_union, mem_filter]; tauto
  have hinter : (A.filter fun e => G.u e ∈ S ∨ G.v e ∈ S) ∩
                (A.filter fun e => G.u e ∉ S ∨ G.v e ∉ S) = A ∩ G.edgesCut S := by
    ext e; simp only [mem_inter, mem_filter, edgesCut, mem_univ, true_and]; tauto
  have hcu := Finset.card_union_add_card_inter
    (A.filter fun e => G.u e ∈ S ∨ G.v e ∈ S)
    (A.filter fun e => G.u e ∉ S ∨ G.v e ∉ S)
  rw [hunion, hinter] at hcu
  exact hcu

/-- Helper: when `A ∩ edgesCut S = ∅`, `κ(G, A) = κ(B₁ - none, A₁_in) + κ(B₂ - none, A₂_in)`. -/
lemma kappa_eq_sum_del_of_empty_cut {G : Multigraph V E} {S : Finset V} {A : Finset E}
    (hemp : A ∩ G.edgesCut S = ∅) :
    G.kappa A =
      ((leftBlock G S).deleteVertex none).kappa
        ((leftBlock G S).restrictDel none (G.projEdges (leftProj S) A)) +
      ((rightBlock G S).deleteVertex none).kappa
        ((rightBlock G S).restrictDel none (G.projEdges (rightProj S) A)) := by
  let B₁ := leftBlock G S
  let B₂ := rightBlock G S
  let H₁ := B₁.deleteVertex none
  let H₂ := B₂.deleteVertex none
  let A₁_in := B₁.restrictDel none (G.projEdges (leftProj S) A)
  let A₂_in := B₂.restrictDel none (G.projEdges (rightProj S) A)
  have hno_cross : ∀ e ∈ A, (G.u e ∈ S ∧ G.v e ∈ S) ∨ (G.u e ∉ S ∧ G.v e ∉ S) := by
    intro e heA
    have hnot : e ∉ A ∩ G.edgesCut S := by rw [hemp]; simp
    have hnc : e ∉ G.edgesCut S := fun h => hnot (Finset.mem_inter.mpr ⟨heA, h⟩)
    simp only [edgesCut, mem_filter, mem_univ, true_and, not_or, not_and] at hnc
    by_cases hu : G.u e ∈ S <;> by_cases hv : G.v e ∈ S
    · exact Or.inl ⟨hu, hv⟩
    · exact absurd hv (hnc.1 hu)
    · exact absurd hv (hnc.2 hu)
    · exact Or.inr ⟨hu, hv⟩
  have hreach_split : ∀ {x y : V}, (G.toSimpleGraph A).Reachable x y →
      (∃ (hx : x ∈ S) (hy : y ∈ S),
        (H₁.toSimpleGraph A₁_in).Reachable ⟨some ⟨x, hx⟩, by simp⟩ ⟨some ⟨y, hy⟩, by simp⟩) ∨
      (∃ (hx : x ∉ S) (hy : y ∉ S),
        (H₂.toSimpleGraph A₂_in).Reachable ⟨some ⟨x, hx⟩, by simp⟩ ⟨some ⟨y, hy⟩, by simp⟩) := by
    intro x y ⟨w⟩
    induction w with
    | @nil z =>
      by_cases hz : z ∈ S
      · exact Or.inl ⟨hz, hz, SimpleGraph.Reachable.refl _⟩
      · exact Or.inr ⟨hz, hz, SimpleGraph.Reachable.refl _⟩
    | @cons a b c hadj p ih =>
      rcases hadj with ⟨e, heA, hab⟩
      rcases hno_cross e heA with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have ha : a ∈ S := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hb : b ∈ S := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        rcases ih with ⟨_, hc, hbc⟩ | ⟨hnb, _, _⟩
        · refine Or.inl ⟨ha, hc, ?_⟩
          have hcross : leftProj S (G.u e) ≠ leftProj S (G.v e) :=
            (leftProj_cross_iff G S e).mpr (Or.inl hu)
          have hdel : B₁.u ⟨e, hcross⟩ ≠ none ∧ B₁.v ⟨e, hcross⟩ ≠ none := by
            simp [B₁, leftBlock, quotientGraph, leftProj, hu, hv]
          have hadj1 : (H₁.toSimpleGraph A₁_in).Adj
              ⟨some ⟨a, ha⟩, by simp⟩ ⟨some ⟨b, hb⟩, by simp⟩ := by
            refine ⟨⟨⟨e, hcross⟩, hdel⟩, by simp [A₁_in, restrictDel, projEdges, heA], ?_⟩
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; constructor <;> (apply Subtype.ext; simp [H₁, deleteVertex, B₁, leftBlock, quotientGraph, leftProj, hu, hv])
            · right; constructor <;> (apply Subtype.ext; simp [H₁, deleteVertex, B₁, leftBlock, quotientGraph, leftProj, hu, hv])
          exact hadj1.reachable.trans hbc
        · exact absurd hb hnb
      · have ha : a ∉ S := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hb : b ∉ S := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        rcases ih with ⟨hbS, _, _⟩ | ⟨_, hc, hbc⟩
        · exact absurd hbS hb
        · refine Or.inr ⟨ha, hc, ?_⟩
          have hcross : rightProj S (G.u e) ≠ rightProj S (G.v e) :=
            (rightProj_cross_iff G S e).mpr (Or.inl hu)
          have hdel : B₂.u ⟨e, hcross⟩ ≠ none ∧ B₂.v ⟨e, hcross⟩ ≠ none := by
            simp [B₂, rightBlock, quotientGraph, rightProj, hu, hv]
          have hadj2 : (H₂.toSimpleGraph A₂_in).Adj
              ⟨some ⟨a, ha⟩, by simp⟩ ⟨some ⟨b, hb⟩, by simp⟩ := by
            refine ⟨⟨⟨e, hcross⟩, hdel⟩, by simp [A₂_in, restrictDel, projEdges, heA], ?_⟩
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; constructor <;> (apply Subtype.ext; simp [H₂, deleteVertex, B₂, rightBlock, quotientGraph, rightProj, hu, hv])
            · right; constructor <;> (apply Subtype.ext; simp [H₂, deleteVertex, B₂, rightBlock, quotientGraph, rightProj, hu, hv])
          exact hadj2.reachable.trans hbc
  unfold kappa
  rw [← Fintype.card_sum]
  apply Fintype.card_congr
  exact
    { toFun := Quot.lift
        (fun v => if h : v ∈ S then
            Sum.inl ((H₁.toSimpleGraph A₁_in).connectedComponentMk ⟨some ⟨v, h⟩, by simp⟩)
          else
            Sum.inr ((H₂.toSimpleGraph A₂_in).connectedComponentMk ⟨some ⟨v, h⟩, by simp⟩))
        (fun x y hr => by
          rcases hreach_split hr with ⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩
          · simp only [hx, hy, ↓reduceDIte]
            exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.eq.mpr hxy)
          · simp only [hx, hy, ↓reduceDIte]
            exact congrArg Sum.inr (SimpleGraph.ConnectedComponent.eq.mpr hxy))
      invFun := Sum.elim
        (Quot.lift (fun x => (G.toSimpleGraph A).connectedComponentMk (delNoneVal x).1)
          (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr (lift_reach_leftDel hr)))
        (Quot.lift (fun x => (G.toSimpleGraph A).connectedComponentMk (delNoneVal x).1)
          (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr (lift_reach_rightDel hr)))
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := c.exists_rep
        change Sum.elim _ _ (if h : x ∈ S then _ else _) = (G.toSimpleGraph A).connectedComponentMk x
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceDIte]; rfl
        · simp only [hx, ↓reduceDIte]; rfl
      right_inv := fun s => by
        rcases s with c₁ | c₂
        · obtain ⟨⟨o, ho⟩, rfl⟩ := c₁.exists_rep
          cases o with
          | none => exact absurd rfl ho
          | some x =>
            change (if h : x.1 ∈ S then _ else _) = Sum.inl _
            simp only [x.2, ↓reduceDIte]; rfl
        · obtain ⟨⟨o, ho⟩, rfl⟩ := c₂.exists_rep
          cases o with
          | none => exact absurd rfl ho
          | some x =>
            change (if h : x.1 ∈ S then _ else _) = Sum.inr _
            simp only [x.2, ↓reduceDIte]; rfl }

/-- Helper: in any multigraph `M` with a vertex `u₀` of degree `2` in an even subgraph `A`,
the two neighbors of `u₀` along the two incident edges of `A` are reachable in `M - u₀`. -/
lemma deg_two_neighbors_reachable_in_del {W F : Type*} [Fintype W] [Fintype F]
    [DecidableEq W] [DecidableEq F]
    (M : Multigraph W F) (u₀ : W) {A : Finset F} (hA : A ∈ M.coset ∅)
    {e₁ e₂ : F} (he12 : e₁ ≠ e₂)
    (hinc : A.filter (fun e => M.u e = u₀ ∨ M.v e = u₀) = {e₁, e₂})
    {a b : W} (ha : a ≠ u₀) (hb : b ≠ u₀)
    (hp1 : ({M.u e₁, M.v e₁} : Finset W) = {u₀, a})
    (hp2 : ({M.u e₂, M.v e₂} : Finset W) = {u₀, b}) :
    ((M.deleteVertex u₀).toSimpleGraph (M.restrictDel u₀ A)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  by_cases hab : a = b
  · have hsub : (⟨a, ha⟩ : delVert u₀) = ⟨b, hb⟩ := Subtype.ext hab
    rw [hsub]
  · have he₁_in : e₁ ∈ A.filter (fun e => M.u e = u₀ ∨ M.v e = u₀) := by rw [hinc]; simp
    have he₂_in : e₂ ∈ A.filter (fun e => M.u e = u₀ ∨ M.v e = u₀) := by rw [hinc]; simp
    have he₁A : e₁ ∈ A := (mem_filter.mp he₁_in).1
    have he₂A : e₂ ∈ A := (mem_filter.mp he₂_in).1
    let A' : Finset F := A \ {e₁, e₂}
    have hbd : M.boundary A' = {a, b} := by
      have hsd : A' = symmDiff A {e₁, e₂} := by
        ext e; simp only [A', mem_sdiff, mem_symmDiff, mem_insert, mem_singleton]
        constructor
        · exact fun h => Or.inl h
        · rintro (h | ⟨rfl | rfl, hna⟩)
          · exact h
          · exact absurd he₁A hna
          · exact absurd he₂A hna
      have hpair_sd : ({e₁, e₂} : Finset F) = symmDiff {e₁} {e₂} := by
        ext e; simp only [mem_insert, mem_singleton, mem_symmDiff]
        by_cases h1 : e = e₁ <;> by_cases h2 : e = e₂ <;> simp [h1, h2]
        · exact absurd (h1.symm.trans h2) he12
        · subst h1; exact he12
        · subst h2; exact he12.symm
      rw [hsd, M.boundary_symmDiff, (mem_filter.mp hA).2, ← Finset.bot_eq_empty, bot_symmDiff,
          hpair_sd, M.boundary_symmDiff, M.boundary_singleton, M.boundary_singleton, hp1, hp2]
      ext x; simp only [mem_symmDiff, mem_insert, mem_singleton]
      by_cases hxu : x = u₀
      · subst hxu; simp [ha.symm, hb.symm]
      · by_cases hxa : x = a
        · subst hxa; simp [ha, hab]
        · by_cases hxb : x = b
          · subst hxb; simp [hb, Ne.symm hab]
          · simp [hxu, hxa, hxb]
    have hNT := M.NT_eq_one_of_card_two (Finset.card_pair hab)
      (mem_filter.mpr ⟨Finset.mem_univ _, hbd⟩)
    unfold NT at hNT
    have himg : ({a, b} : Finset W).image (M.toSimpleGraph A').connectedComponentMk =
        {(M.toSimpleGraph A').connectedComponentMk a,
         (M.toSimpleGraph A').connectedComponentMk b} := by ext c; simp
    rw [himg] at hNT
    have hmk : (M.toSimpleGraph A').connectedComponentMk a =
        (M.toSimpleGraph A').connectedComponentMk b := by
      by_contra hne; rw [Finset.card_pair hne] at hNT; omega
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hmk
    have hno : ∀ e ∈ A', M.u e ≠ u₀ ∧ M.v e ≠ u₀ := by
      intro e he
      rcases mem_sdiff.mp he with ⟨heA, hnot⟩
      have hnm : e ∉ A.filter (fun e => M.u e = u₀ ∨ M.v e = u₀) := by rw [hinc]; exact hnot
      simp only [mem_filter, heA, true_and, not_or] at hnm
      exact hnm
    have hwalk : ∀ {p q : W} (hp : p ≠ u₀) (hq : q ≠ u₀), (M.toSimpleGraph A').Walk p q →
        ((M.deleteVertex u₀).toSimpleGraph (M.restrictDel u₀ A)).Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
      intro p q hp hq w'
      induction w' with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj rest ih =>
        rcases hadj with ⟨e, he', hxy⟩
        have hne := hno e he'
        have hy : y ≠ u₀ := by rcases hxy with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hne.2; exact hne.1]
        have hadj1 : ((M.deleteVertex u₀).toSimpleGraph (M.restrictDel u₀ A)).Adj ⟨x, hp⟩ ⟨y, hy⟩ := by
          refine ⟨⟨e, hne⟩, mem_filter.mpr ⟨Finset.mem_univ _, (mem_sdiff.mp he').1⟩, ?_⟩
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        exact hadj1.reachable.trans (ih hy hq)
    exact hwalk ha hb w

/-- Helper: when `|A ∩ edgesCut S| = 2`, `κ(G, A) = κ(B₁ - none, A₁_in) + (κ(B₂ - none, A₂_in) - 1)`. -/
lemma kappa_eq_sum_del_sub_one_of_two_cut {G : Multigraph V E} {S : Finset V} {A : Finset E}
    (hA : A ∈ G.coset ∅) (h2 : (A ∩ G.edgesCut S).card = 2) :
    G.kappa A =
      ((leftBlock G S).deleteVertex none).kappa
        ((leftBlock G S).restrictDel none (G.projEdges (leftProj S) A)) +
      (((rightBlock G S).deleteVertex none).kappa
        ((rightBlock G S).restrictDel none (G.projEdges (rightProj S) A)) - 1) := by
  let B₁ := leftBlock G S
  let B₂ := rightBlock G S
  let A₁ := G.projEdges (leftProj S) A
  let A₂ := G.projEdges (rightProj S) A
  let H₁ := B₁.deleteVertex none
  let H₂ := B₂.deleteVertex none
  let A₁_in := B₁.restrictDel none A₁
  let A₂_in := B₂.restrictDel none A₂
  have hA₁_cos : A₁ ∈ B₁.coset ∅ := G.projEdges_mem_coset_empty (leftProj S) hA
  have hA₂_cos : A₂ ∈ B₂.coset ∅ := G.projEdges_mem_coset_empty (rightProj S) hA
  obtain ⟨e₁, e₂, he12, hcut_eq⟩ := Finset.card_eq_two.mp h2
  have he₁_mem : e₁ ∈ A ∩ G.edgesCut S := by rw [hcut_eq]; simp
  have he₂_mem : e₂ ∈ A ∩ G.edgesCut S := by rw [hcut_eq]; simp
  have he₁A : e₁ ∈ A := (Finset.mem_inter.mp he₁_mem).1
  have he₂A : e₂ ∈ A := (Finset.mem_inter.mp he₂_mem).1
  have he₁C : e₁ ∈ G.edgesCut S := (Finset.mem_inter.mp he₁_mem).2
  have he₂C : e₂ ∈ G.edgesCut S := (Finset.mem_inter.mp he₂_mem).2
  let a₁ : V := if G.u e₁ ∈ S then G.u e₁ else G.v e₁
  let b₁ : V := if G.u e₁ ∈ S then G.v e₁ else G.u e₁
  let a₂ : V := if G.u e₂ ∈ S then G.u e₂ else G.v e₂
  let b₂ : V := if G.u e₂ ∈ S then G.v e₂ else G.u e₂
  have ha₁S : a₁ ∈ S := by
    dsimp only [a₁]; split_ifs with h
    · exact h
    · rcases (mem_filter.mp he₁C).2 with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact absurd hu h
      · exact hv
  have hb₁S : b₁ ∉ S := by
    dsimp only [b₁]; split_ifs with h
    · rcases (mem_filter.mp he₁C).2 with ⟨_, hv⟩ | ⟨hu, _⟩
      · exact hv
      · exact absurd h hu
    · exact h
  have ha₂S : a₂ ∈ S := by
    dsimp only [a₂]; split_ifs with h
    · exact h
    · rcases (mem_filter.mp he₂C).2 with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact absurd hu h
      · exact hv
  have hb₂S : b₂ ∉ S := by
    dsimp only [b₂]; split_ifs with h
    · rcases (mem_filter.mp he₂C).2 with ⟨_, hv⟩ | ⟨hu, _⟩
      · exact hv
      · exact absurd h hu
    · exact h
  have he₁_adj : (G.toSimpleGraph A).Adj a₁ b₁ := by
    refine ⟨e₁, he₁A, ?_⟩
    dsimp only [a₁, b₁]; split_ifs <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
  -- Endpoints of e₁, e₂ in B₁ and B₂
  let e₁L : G.crossEdge (leftProj S) := ⟨e₁, (mem_edgesCut_cross_both he₁C).1⟩
  let e₂L : G.crossEdge (leftProj S) := ⟨e₂, (mem_edgesCut_cross_both he₂C).1⟩
  let e₁R : G.crossEdge (rightProj S) := ⟨e₁, (mem_edgesCut_cross_both he₁C).2⟩
  let e₂R : G.crossEdge (rightProj S) := ⟨e₂, (mem_edgesCut_cross_both he₂C).2⟩
  have ha12_reach : (H₁.toSimpleGraph A₁_in).Reachable
      ⟨some ⟨a₁, ha₁S⟩, by simp⟩ ⟨some ⟨a₂, ha₂S⟩, by simp⟩ := by
    apply deg_two_neighbors_reachable_in_del B₁ none hA₁_cos (e₁ := e₁L) (e₂ := e₂L)
      (fun h => he12 (congrArg Subtype.val h))
    · ext e; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨heA1, hinc⟩
        have hcut : e.1 ∈ A ∩ G.edgesCut S :=
          Finset.mem_inter.mpr ⟨(mem_filter.mp heA1).2,
            (mem_incident_left_none_iff G S e).mp (mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩)⟩
        rw [hcut_eq] at hcut; simp only [mem_insert, mem_singleton] at hcut
        rcases hcut with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
      · rintro (rfl | rfl)
        · exact ⟨mem_filter.mpr ⟨Finset.mem_univ _, he₁A⟩,
            (mem_filter.mp ((mem_incident_left_none_iff G S e₁L).mpr he₁C)).2⟩
        · exact ⟨mem_filter.mpr ⟨Finset.mem_univ _, he₂A⟩,
            (mem_filter.mp ((mem_incident_left_none_iff G S e₂L).mpr he₂C)).2⟩
    · dsimp only [B₁, leftBlock, quotientGraph, leftProj, e₁L, a₁]
      by_cases hu : G.u e₁ ∈ S
      · have hv : G.v e₁ ∉ S := by
          rcases (mem_filter.mp he₁C).2 with ⟨_, hv⟩ | ⟨hnu, _⟩ <;> [exact hv; exact absurd hu hnu]
        simp only [hu, hv, ↓reduceDIte]; ext x; simp [or_comm]
      · have hv : G.v e₁ ∈ S := by
          rcases (mem_filter.mp he₁C).2 with ⟨h, _⟩ | ⟨_, hv⟩ <;> [exact absurd h hu; exact hv]
        simp only [hu, hv, ↓reduceDIte]; rfl
    · dsimp only [B₁, leftBlock, quotientGraph, leftProj, e₂L, a₂]
      by_cases hu : G.u e₂ ∈ S
      · have hv : G.v e₂ ∉ S := by
          rcases (mem_filter.mp he₂C).2 with ⟨_, hv⟩ | ⟨hnu, _⟩ <;> [exact hv; exact absurd hu hnu]
        simp only [hu, hv, ↓reduceDIte]; ext x; simp [or_comm]
      · have hv : G.v e₂ ∈ S := by
          rcases (mem_filter.mp he₂C).2 with ⟨h, _⟩ | ⟨_, hv⟩ <;> [exact absurd h hu; exact hv]
        simp only [hu, hv, ↓reduceDIte]; rfl
  have hb12_reach : (H₂.toSimpleGraph A₂_in).Reachable
      ⟨some ⟨b₁, hb₁S⟩, by simp⟩ ⟨some ⟨b₂, hb₂S⟩, by simp⟩ := by
    apply deg_two_neighbors_reachable_in_del B₂ none hA₂_cos (e₁ := e₁R) (e₂ := e₂R)
      (fun h => he12 (congrArg Subtype.val h))
    · ext e; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨heA2, hinc⟩
        have hcut : e.1 ∈ A ∩ G.edgesCut S :=
          Finset.mem_inter.mpr ⟨(mem_filter.mp heA2).2,
            (mem_incident_right_none_iff G S e).mp (mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩)⟩
        rw [hcut_eq] at hcut; simp only [mem_insert, mem_singleton] at hcut
        rcases hcut with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
      · rintro (rfl | rfl)
        · exact ⟨mem_filter.mpr ⟨Finset.mem_univ _, he₁A⟩,
            (mem_filter.mp ((mem_incident_right_none_iff G S e₁R).mpr he₁C)).2⟩
        · exact ⟨mem_filter.mpr ⟨Finset.mem_univ _, he₂A⟩,
            (mem_filter.mp ((mem_incident_right_none_iff G S e₂R).mpr he₂C)).2⟩
    · dsimp only [B₂, rightBlock, quotientGraph, rightProj, e₁R, b₁]
      by_cases hu : G.u e₁ ∈ S
      · have hv : G.v e₁ ∉ S := by
          rcases (mem_filter.mp he₁C).2 with ⟨_, hv⟩ | ⟨hnu, _⟩ <;> [exact hv; exact absurd hu hnu]
        simp only [hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceDIte]; rfl
      · have hv : G.v e₁ ∈ S := by
          rcases (mem_filter.mp he₁C).2 with ⟨h, _⟩ | ⟨_, hv⟩ <;> [exact absurd h hu; exact hv]
        simp only [hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceDIte]
        ext x; simp [or_comm]
    · dsimp only [B₂, rightBlock, quotientGraph, rightProj, e₂R, b₂]
      by_cases hu : G.u e₂ ∈ S
      · have hv : G.v e₂ ∉ S := by
          rcases (mem_filter.mp he₂C).2 with ⟨_, hv⟩ | ⟨hnu, _⟩ <;> [exact hv; exact absurd hu hnu]
        simp only [hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceDIte]; rfl
      · have hv : G.v e₂ ∈ S := by
          rcases (mem_filter.mp he₂C).2 with ⟨h, _⟩ | ⟨_, hv⟩ <;> [exact absurd h hu; exact hv]
        simp only [hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceDIte]
        ext x; simp [or_comm]
  let cA₁ : (H₁.toSimpleGraph A₁_in).ConnectedComponent :=
    (H₁.toSimpleGraph A₁_in).connectedComponentMk ⟨some ⟨a₁, ha₁S⟩, by simp⟩
  let cB₁ : (H₂.toSimpleGraph A₂_in).ConnectedComponent :=
    (H₂.toSimpleGraph A₂_in).connectedComponentMk ⟨some ⟨b₁, hb₁S⟩, by simp⟩
  let target := Sum (H₁.toSimpleGraph A₁_in).ConnectedComponent
                    {c : (H₂.toSimpleGraph A₂_in).ConnectedComponent // c ≠ cB₁}
  let f : V → target := fun v =>
    if h : v ∈ S then
      Sum.inl ((H₁.toSimpleGraph A₁_in).connectedComponentMk ⟨some ⟨v, h⟩, by simp⟩)
    else
      let c := (H₂.toSimpleGraph A₂_in).connectedComponentMk ⟨some ⟨v, h⟩, by simp⟩
      if hc : c = cB₁ then Sum.inl cA₁ else Sum.inr ⟨c, hc⟩
  have hf_const : ∀ {x y : V}, (G.toSimpleGraph A).Reachable x y → f x = f y := by
    intro x y ⟨w⟩
    induction w with
    | nil => rfl
    | @cons p q r hadj rest ih =>
      rw [← ih]
      rcases hadj with ⟨e, heA, hpq⟩
      by_cases hcut : e ∈ G.edgesCut S
      · have he_in : e ∈ ({e₁, e₂} : Finset E) := by
          rw [← hcut_eq]; exact Finset.mem_inter.mpr ⟨heA, hcut⟩
        have hf_end : ∀ z, z = G.u e ∨ z = G.v e → f z = Sum.inl cA₁ := by
          intro z hz
          rcases mem_insert.mp he_in with rfl | h2'
          · have hz' : z = a₁ ∨ z = b₁ := by dsimp only [a₁, b₁]; split_ifs <;> tauto
            rcases hz' with rfl | rfl
            · simp [f, ha₁S, cA₁]
            · simp [f, hb₁S, cB₁]
          · rw [mem_singleton.mp h2'] at hz
            have hz' : z = a₂ ∨ z = b₂ := by dsimp only [a₂, b₂]; split_ifs <;> tauto
            rcases hz' with rfl | rfl
            · simp only [f, ha₂S, ↓reduceDIte]
              exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.eq.mpr ha12_reach.symm)
            · have hc : (H₂.toSimpleGraph A₂_in).connectedComponentMk ⟨some ⟨b₂, hb₂S⟩, by simp⟩ = cB₁ :=
                SimpleGraph.ConnectedComponent.eq.mpr hb12_reach.symm
              simp [f, hb₂S, hc]
        rw [hf_end p (by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto),
            hf_end q (by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)]
      · simp only [edgesCut, mem_filter, mem_univ, true_and, not_or, not_and] at hcut
        by_cases hu : G.u e ∈ S
        · have hv : G.v e ∈ S := by by_contra hnv; exact hcut.1 hu hnv
          have hpS : p ∈ S := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hqS : q ∈ S := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          simp only [f, hpS, hqS, ↓reduceDIte]
          apply congrArg Sum.inl
          apply SimpleGraph.ConnectedComponent.eq.mpr
          have hcross : leftProj S (G.u e) ≠ leftProj S (G.v e) :=
            (leftProj_cross_iff G S e).mpr (Or.inl hu)
          have hdel : B₁.u ⟨e, hcross⟩ ≠ none ∧ B₁.v ⟨e, hcross⟩ ≠ none := by
            simp [B₁, leftBlock, quotientGraph, leftProj, hu, hv]
          have hadj1 : (H₁.toSimpleGraph A₁_in).Adj
              ⟨some ⟨p, hpS⟩, by simp⟩ ⟨some ⟨q, hqS⟩, by simp⟩ := by
            refine ⟨⟨⟨e, hcross⟩, hdel⟩, by simp [A₁_in, restrictDel, A₁, projEdges, heA], ?_⟩
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; constructor <;> (apply Subtype.ext; simp [H₁, deleteVertex, B₁, leftBlock, quotientGraph, leftProj, hu, hv])
            · right; constructor <;> (apply Subtype.ext; simp [H₁, deleteVertex, B₁, leftBlock, quotientGraph, leftProj, hu, hv])
          exact hadj1.reachable
        · have hv : G.v e ∉ S := fun hvS => hcut.2 hu hvS
          have hpS : p ∉ S := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hqS : q ∉ S := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hcross : rightProj S (G.u e) ≠ rightProj S (G.v e) :=
            (rightProj_cross_iff G S e).mpr (Or.inl hu)
          have hdel : B₂.u ⟨e, hcross⟩ ≠ none ∧ B₂.v ⟨e, hcross⟩ ≠ none := by
            simp [B₂, rightBlock, quotientGraph, rightProj, hu, hv]
          have hadj2 : (H₂.toSimpleGraph A₂_in).Adj
              ⟨some ⟨p, hpS⟩, by simp⟩ ⟨some ⟨q, hqS⟩, by simp⟩ := by
            refine ⟨⟨⟨e, hcross⟩, hdel⟩, by simp [A₂_in, restrictDel, A₂, projEdges, heA], ?_⟩
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; constructor <;> (apply Subtype.ext; simp [H₂, deleteVertex, B₂, rightBlock, quotientGraph, rightProj, hu, hv])
            · right; constructor <;> (apply Subtype.ext; simp [H₂, deleteVertex, B₂, rightBlock, quotientGraph, rightProj, hu, hv])
          have hceq : (H₂.toSimpleGraph A₂_in).connectedComponentMk ⟨some ⟨p, hpS⟩, by simp⟩ =
              (H₂.toSimpleGraph A₂_in).connectedComponentMk ⟨some ⟨q, hqS⟩, by simp⟩ :=
            SimpleGraph.ConnectedComponent.eq.mpr hadj2.reachable
          simp only [f, hpS, hqS, ↓reduceDIte, hceq]
  have hcard_t : Fintype.card target = H₁.kappa A₁_in + (H₂.kappa A₂_in - 1) := by
    dsimp only [target]
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rfl
  rw [← hcard_t]
  unfold kappa
  apply Fintype.card_congr
  exact
    { toFun := Quot.lift f (fun _ _ hr => hf_const hr)
      invFun := Sum.elim
        (Quot.lift (fun x => (G.toSimpleGraph A).connectedComponentMk (delNoneVal x).1)
          (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr (lift_reach_leftDel hr)))
        (fun c => Quot.lift (fun x => (G.toSimpleGraph A).connectedComponentMk (delNoneVal x).1)
          (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr (lift_reach_rightDel hr)) c.1)
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := c.exists_rep
        change Sum.elim _ _ (f x) = (G.toSimpleGraph A).connectedComponentMk x
        by_cases hx : x ∈ S
        · simp only [f, hx, ↓reduceDIte]; rfl
        · simp only [f, hx, ↓reduceDIte]
          split_ifs with hc
          · change (G.toSimpleGraph A).connectedComponentMk a₁ =
              (G.toSimpleGraph A).connectedComponentMk x
            have hxb1 : (H₂.toSimpleGraph A₂_in).Reachable
                ⟨some ⟨x, hx⟩, by simp⟩ ⟨some ⟨b₁, hb₁S⟩, by simp⟩ :=
              SimpleGraph.ConnectedComponent.exact hc
            have hxb1G : (G.toSimpleGraph A).Reachable x b₁ := lift_reach_rightDel hxb1
            exact SimpleGraph.ConnectedComponent.eq.mpr (he₁_adj.reachable.trans hxb1G.symm)
          · rfl
      right_inv := fun s => by
        rcases s with c₁ | ⟨c₂, hc₂⟩
        · obtain ⟨⟨o, ho⟩, rfl⟩ := c₁.exists_rep
          cases o with
          | none => exact absurd rfl ho
          | some x =>
            change f x.1 = Sum.inl _
            simp only [f, x.2, ↓reduceDIte]; rfl
        · obtain ⟨⟨o, ho⟩, rfl⟩ := c₂.exists_rep
          cases o with
          | none => exact absurd rfl ho
          | some x =>
            change f x.1 = Sum.inr ⟨_, hc₂⟩
            dsimp only [f]
            split_ifs with h1 h2
            · exact absurd h1 x.2
            · exact absurd h2 hc₂
            · rfl }

/-- Exact component count of an even subgraph `A ∈ G.coset ∅` across a 3-edge cut `S`:
- When `A ∩ edgesCut S = ∅` (empty cut):
  `κ(G, A) = (κ(B₁, A₁) - 1) + (κ(B₂, A₂) - 1)`.
- When `(A ∩ edgesCut S).Nonempty` (nonempty cut, i.e., `|A ∩ edgesCut S| = 2`):
  `κ(G, A) - 1 = (κ(B₁, A₁) - 1) + (κ(B₂, A₂) - 1)`. -/
theorem cut_gluing_kappa_cases {G : Multigraph V E} {S : Finset V}
    (hS : IsProperThreeEdgeCut G S) {A : Finset E} (hA : A ∈ G.coset ∅) :
    let B₁ := leftBlock G S
    let B₂ := rightBlock G S
    let A₁ := G.projEdges (leftProj S) A
    let A₂ := G.projEdges (rightProj S) A
    ((A ∩ G.edgesCut S).Nonempty → G.kappa A - 1 = (B₁.kappa A₁ - 1) + (B₂.kappa A₂ - 1)) ∧
    (A ∩ G.edgesCut S = ∅ → G.kappa A = (B₁.kappa A₁ - 1) + (B₂.kappa A₂ - 1)) ∧
    G.ell A + 2 = B₁.ell A₁ + B₂.ell A₂ := by
  intro B₁ B₂ A₁ A₂
  have hA₁_cos : A₁ ∈ B₁.coset ∅ := G.projEdges_mem_coset_empty (leftProj S) hA
  have hA₂_cos : A₂ ∈ B₂.coset ∅ := G.projEdges_mem_coset_empty (rightProj S) hA
  have hdeg_cap1 : B₁.deg Finset.univ none = 3 := by
    have hproj : G.projEdges (leftProj S) Finset.univ = Finset.univ := by ext e; simp [projEdges]
    have h := G.deg_projEdges_eq_card_inter_edgesCut (leftProj S) Finset.univ none
    rw [hproj, Finset.univ_inter] at h
    have hfib : (Finset.univ.filter fun v => leftProj S v = none) = Finset.univ \ S := by
      ext v; simp [leftProj]
    rw [hfib, edgesCut_compl] at h
    exact h.trans hS.2.2
  have hdeg_cap2 : B₂.deg Finset.univ none = 3 := by
    have hproj : G.projEdges (rightProj S) Finset.univ = Finset.univ := by ext e; simp [projEdges]
    have h := G.deg_projEdges_eq_card_inter_edgesCut (rightProj S) Finset.univ none
    rw [hproj, Finset.univ_inter] at h
    have hfib : (Finset.univ.filter fun v => rightProj S v = none) = S := by
      ext v; simp [rightProj]
    rw [hfib] at h
    exact h.trans hS.2.2
  have hcut_deg1 : B₁.deg A₁ none = (A ∩ G.edgesCut S).card := by
    have h := G.deg_projEdges_eq_card_inter_edgesCut (leftProj S) A none
    have hfib : (Finset.univ.filter fun v => leftProj S v = none) = Finset.univ \ S := by
      ext v; simp [leftProj]
    rw [hfib, edgesCut_compl] at h
    exact h
  have hcut_deg2 : B₂.deg A₂ none = (A ∩ G.edgesCut S).card := by
    have h := G.deg_projEdges_eq_card_inter_edgesCut (rightProj S) A none
    have hfib : (Finset.univ.filter fun v => rightProj S v = none) = S := by
      ext v; simp [rightProj]
    rw [hfib] at h
    exact h
  have hcut_even : Even (A ∩ G.edgesCut S).card := by
    rw [← hcut_deg1]
    have hbd : B₁.boundary A₁ = ∅ := (mem_filter.mp hA₁_cos).2
    rw [← Nat.not_odd_iff_even, ← B₁.mem_boundary A₁ none, hbd]; simp
  have hcut_le3 : (A ∩ G.edgesCut S).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hS.2.2.le
  have hcut_cases : (A ∩ G.edgesCut S).card = 0 ∨ (A ∩ G.edgesCut S).card = 2 := by
    rcases hcut_even with ⟨k, hk⟩; omega
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by have := hS.1; omega : 0 < S.card)
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by have := hS.2.1; omega : 0 < (Finset.univ \ S).card)
  have ht₀' : t₀ ∉ S := (Finset.mem_sdiff.mp ht₀).2
  have : Nonempty V := ⟨s₀⟩
  have hother1 : ∃ w : Option {x : V // x ∈ S}, w ≠ none := ⟨some ⟨s₀, hs₀⟩, by simp⟩
  have hother2 : ∃ w : Option {x : V // x ∉ S}, w ≠ none := ⟨some ⟨t₀, ht₀'⟩, by simp⟩
  have hcap1 := B₁.cap_identity_quotient none hother1 hdeg_cap1.le hA₁_cos
  have hcap2 := B₂.cap_identity_quotient none hother2 hdeg_cap2.le hA₂_cos
  have hsplit1 := B₁.card_eq_card_restrictDel_add_deg none A₁
  have hsplit2 := B₂.card_eq_card_restrictDel_add_deg none A₂
  have hcard_A : A.card + (A ∩ G.edgesCut S).card = A₁.card + A₂.card :=
    card_add_cut_eq_proj_add (G := G) S A
  have hkG_pos : 1 ≤ G.kappa A := G.one_le_kappa_of_nonempty A
  have hk1_pos : 1 ≤ B₁.kappa A₁ := B₁.one_le_kappa_of_nonempty A₁
  have hk2_pos : 1 ≤ B₂.kappa A₂ := B₂.one_le_kappa_of_nonempty A₂
  have : Nonempty (delVert (none : Option {x : V // x ∈ S})) := ⟨⟨some ⟨s₀, hs₀⟩, by simp⟩⟩
  have : Nonempty (delVert (none : Option {x : V // x ∉ S})) := ⟨⟨some ⟨t₀, ht₀'⟩, by simp⟩⟩
  have hk1in_pos : 1 ≤ (B₁.deleteVertex none).kappa (B₁.restrictDel none A₁) :=
    (B₁.deleteVertex none).one_le_kappa_of_nonempty _
  have hk2in_pos : 1 ≤ (B₂.deleteVertex none).kappa (B₂.restrictDel none A₂) :=
    (B₂.deleteVertex none).one_le_kappa_of_nonempty _
  unfold ell at hcap1 hcap2
  rcases hcut_cases with h0 | h2
  · have hemp : A ∩ G.edgesCut S = ∅ := Finset.card_eq_zero.mp h0
    have hkG : G.kappa A = (B₁.deleteVertex none).kappa (B₁.restrictDel none A₁) +
        (B₂.deleteVertex none).kappa (B₂.restrictDel none A₂) :=
      kappa_eq_sum_del_of_empty_cut hemp
    refine ⟨fun hne => absurd hemp (Finset.ne_empty_iff_nonempty.mpr hne), ?_, ?_⟩
    · intro _; omega
    · unfold ell; omega
  · have hkG : G.kappa A = (B₁.deleteVertex none).kappa (B₁.restrictDel none A₁) +
        ((B₂.deleteVertex none).kappa (B₂.restrictDel none A₂) - 1) :=
      kappa_eq_sum_del_sub_one_of_two_cut hA h2
    refine ⟨?_, fun hemp => by rw [hemp, card_empty] at h2; omega, ?_⟩
    · intro _; omega
    · unfold ell; omega

/-- **Tree-Cut Component Identity (Nonempty Cut):**
When an even subgraph `A ∈ G.coset ∅` crosses a proper 3-edge cut `S`,
`κ(G, A) - 1 = (κ(B₁, A₁) - 1) + (κ(B₂, A₂) - 1)`. -/
theorem cut_gluing_kappa_nonempty {G : Multigraph V E} {S : Finset V}
    (hS : IsProperThreeEdgeCut G S) {A : Finset E} (hA : A ∈ G.coset ∅)
    (hne : (A ∩ G.edgesCut S).Nonempty) :
    G.kappa A - 1 =
      ((leftBlock G S).kappa (G.projEdges (leftProj S) A) - 1) +
      ((rightBlock G S).kappa (G.projEdges (rightProj S) A) - 1) :=
  (cut_gluing_kappa_cases hS hA).1 hne

/-- **Tree-Cut Component Identity (Empty Cut):**
When an even subgraph `A ∈ G.coset ∅` misses a proper 3-edge cut `S`,
`κ(G, A) = (κ(B₁, A₁) - 1) + (κ(B₂, A₂) - 1)`. -/
theorem cut_gluing_kappa_empty {G : Multigraph V E} {S : Finset V}
    (hS : IsProperThreeEdgeCut G S) {A : Finset E} (hA : A ∈ G.coset ∅)
    (hemp : A ∩ G.edgesCut S = ∅) :
    G.kappa A =
      ((leftBlock G S).kappa (G.projEdges (leftProj S) A) - 1) +
      ((rightBlock G S).kappa (G.projEdges (rightProj S) A) - 1) :=
  (cut_gluing_kappa_cases hS hA).2.1 hemp

/-- **Exact Gluing Cost Identity & Blackboard Cap Alignment:**
Unconditionally for every even subgraph `A ∈ G.coset ∅` across any proper 3-edge cut `S`:
`ℓ(G, A) + 2 = ℓ(B₁, A₁) + ℓ(B₂, A₂)` and `ℓ(G, A) = ℓ(B₁, A₁) + ℓ(B₂ - none, A₂_in)`. -/
theorem cut_gluing_ell_exact {G : Multigraph V E} {S : Finset V}
    (hS : IsProperThreeEdgeCut G S) {A : Finset E} (hA : A ∈ G.coset ∅) :
    G.ell A + 2 =
      (leftBlock G S).ell (G.projEdges (leftProj S) A) +
      (rightBlock G S).ell (G.projEdges (rightProj S) A) ∧
    G.ell A =
      (leftBlock G S).ell (G.projEdges (leftProj S) A) +
      ((rightBlock G S).deleteVertex none).ell
        ((rightBlock G S).restrictDel none (G.projEdges (rightProj S) A)) := by
  have h1 := (cut_gluing_kappa_cases hS hA).2.2
  have hdeg2 : (rightBlock G S).deg Finset.univ none ≤ 3 := by
    have hproj : G.projEdges (rightProj S) Finset.univ = Finset.univ := by ext e; simp [projEdges]
    have h := G.deg_projEdges_eq_card_inter_edgesCut (rightProj S) Finset.univ none
    rw [hproj, Finset.univ_inter] at h
    have hfib : (Finset.univ.filter fun v => rightProj S v = none) = S := by
      ext v; simp [rightProj]
    rw [hfib] at h
    exact (h.trans hS.2.2).le
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by have := hS.2.1; omega : 0 < (Finset.univ \ S).card)
  have hother2 : ∃ w : Option {x : V // x ∉ S}, w ≠ none :=
    ⟨some ⟨t₀, (Finset.mem_sdiff.mp ht₀).2⟩, by simp⟩
  have hcap2 := (rightBlock G S).cap_identity_quotient none hother2 hdeg2
    (G.projEdges_mem_coset_empty (rightProj S) hA)
  exact ⟨h1, by omega⟩

end TreeCutComponentIdentity

/-! ## Section 4: Kruskal Completion After Base-Component Contraction & Partition Test -/

section KruskalAndPartitionTest

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A partition map `π : V → I` is a connected partition of `G` if every part is nonempty and
induces a connected subgraph of `G`. -/
def IsConnectedPartition {I : Type*} [DecidableEq I] (G : Multigraph V E) (π : V → I) : Prop :=
  (∀ i : I, ∃ v : V, π v = i) ∧
  (∀ x y : V, π x = π y → (G.toSimpleGraph (G.internalEdges π)).Reachable x y)

/-- Multiplicity vector `1_A + 2 · 1_D` formed by completing base edge set `A` with doubled
connector edges `D`. -/
def completionMult (A D : Finset E) (e : E) : ℕ :=
  (if e ∈ A then 1 else 0) + 2 * (if e ∈ D then 1 else 0)

/-- If `A ∈ G.coset ∅`, `Disjoint D A`, and `A ∪ D` is spanning connected, then
`1_A + 2 · 1_D` is a tour of `G` with all edge multiplicities in `{0, 1, 2}`. -/
theorem completionMult_isTour {G : Multigraph V E} {A D : Finset E}
    (hA : A ∈ G.coset ∅) (hdisj : Disjoint D A)
    (hconn : (G.toSimpleGraph (A ∪ D)).Preconnected) :
    IsTour G (completionMult A D) ∧ ∀ e : E, completionMult A D e ≤ 2 := by
  have hle : ∀ e, completionMult A D e ≤ 2 := by
    intro e
    unfold completionMult
    by_cases h1 : e ∈ A <;> by_cases h2 : e ∈ D
    · exact absurd h1 (Finset.disjoint_left.mp hdisj h2)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  refine ⟨⟨?_, ?_⟩, hle⟩
  · intro v
    unfold multDeg completionMult
    rw [Finset.sum_add_distrib]
    refine Even.add ?_ ?_
    · have hsumA : ∑ e ∈ Finset.univ.filter (fun e => G.u e = v ∨ G.v e = v),
          (if e ∈ A then 1 else 0) = G.deg A v := by
        rw [← Finset.card_filter]
        unfold deg
        congr 1; ext e; simp [and_comm]
      rw [hsumA]
      have hbd : G.boundary A = ∅ := (mem_filter.mp hA).2
      rw [← Nat.not_odd_iff_even, ← G.mem_boundary A v, hbd]; simp
    · refine Finset.even_sum _ fun e _ => ?_
      exact ⟨if e ∈ D then 1 else 0, by ring⟩
  · have hsupp : supportEdges (completionMult A D) = A ∪ D := by
      ext e; simp only [supportEdges, completionMult, mem_union]
      by_cases h1 : e ∈ A <;> by_cases h2 : e ∈ D <;> simp [h1, h2]
    rw [hsupp]
    exact hconn

/-- Greedy Kruskal fold over a list of candidate edges, adding an edge `e` iff its endpoints
are not yet connected in `A ∪ D`. -/
noncomputable def kruskalFold (G : Multigraph V E) (A : Finset E) (D₀ : Finset E) :
    List E → Finset E
  | [] => D₀
  | e :: rest =>
    let D₁ := if (G.toSimpleGraph (A ∪ D₀)).Reachable (G.u e) (G.v e) then D₀ else insert e D₀
    kruskalFold G A D₁ rest

omit [Fintype E] [DecidableEq V] in
/-- Inserting a single edge between two unreachable vertices decreases `kappa` by exactly `1`. -/
lemma kappa_insert_of_not_reachable (G : Multigraph V E) (S : Finset E) (e : E)
    (hnot : ¬ (G.toSimpleGraph S).Reachable (G.u e) (G.v e)) :
    G.kappa (insert e S) + 1 = G.kappa S := by
  let cU := (G.toSimpleGraph S).connectedComponentMk (G.u e)
  let cV := (G.toSimpleGraph S).connectedComponentMk (G.v e)
  have hcne : cU ≠ cV := fun h => hnot (SimpleGraph.ConnectedComponent.exact h)
  -- Reachability in insert e S
  have hreach_iff : ∀ x y : V,
      (G.toSimpleGraph (insert e S)).Reachable x y ↔
      (G.toSimpleGraph S).Reachable x y ∨
      ((G.toSimpleGraph S).Reachable x (G.u e) ∧ (G.toSimpleGraph S).Reachable (G.v e) y) ∨
      ((G.toSimpleGraph S).Reachable x (G.v e) ∧ (G.toSimpleGraph S).Reachable (G.u e) y) := by
    intro x y
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
      | @cons a b c hadj p ih =>
        rcases hadj with ⟨e', he', hab⟩
        rcases mem_insert.mp he' with heq | heS
        · rw [heq] at hab
          have hab' : (a = G.u e ∧ b = G.v e) ∨ (a = G.v e ∧ b = G.u e) := by
            rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h1.symm, h2.symm⟩; exact Or.inr ⟨h2.symm, h1.symm⟩]
          rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
            · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
            · exact Or.inl h2
          · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
            · exact Or.inl h2
            · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
        · have hadjS : (G.toSimpleGraph S).Adj a b := ⟨e', heS, hab⟩
          rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (hadjS.reachable.trans h)
          · exact Or.inr (Or.inl ⟨hadjS.reachable.trans h1, h2⟩)
          · exact Or.inr (Or.inr ⟨hadjS.reachable.trans h1, h2⟩)
    · have hsub : S ⊆ insert e S := Finset.subset_insert e S
      have he_adj : (G.toSimpleGraph (insert e S)).Adj (G.u e) (G.v e) :=
        ⟨e, Finset.mem_insert_self e S, Or.inl ⟨rfl, rfl⟩⟩
      rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact G.reachable_mono hsub h
      · exact (G.reachable_mono hsub h1).trans (he_adj.reachable.trans (G.reachable_mono hsub h2))
      · exact (G.reachable_mono hsub h1).trans (he_adj.symm.reachable.trans (G.reachable_mono hsub h2))
  -- Bijection between Comp(insert e S) and {c : Comp(S) // c ≠ cV}
  have hcard : G.kappa (insert e S) = Fintype.card {c : (G.toSimpleGraph S).ConnectedComponent // c ≠ cV} := by
    unfold kappa
    apply Fintype.card_congr
    let f : V → {c : (G.toSimpleGraph S).ConnectedComponent // c ≠ cV} := fun x =>
      let cx := (G.toSimpleGraph S).connectedComponentMk x
      if h : cx = cV then ⟨cU, hcne⟩ else ⟨cx, h⟩
    have hf : ∀ x y : V, (G.toSimpleGraph (insert e S)).Reachable x y → f x = f y := by
      intro x y hr
      rcases (hreach_iff x y).mp hr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hmk := SimpleGraph.ConnectedComponent.eq.mpr h
        simp only [f, hmk]
      · have hx : (G.toSimpleGraph S).connectedComponentMk x = cU :=
          SimpleGraph.ConnectedComponent.eq.mpr h1
        have hy : (G.toSimpleGraph S).connectedComponentMk y = cV :=
          SimpleGraph.ConnectedComponent.eq.mpr h2.symm
        simp [f, hx, hy, hcne]
      · have hx : (G.toSimpleGraph S).connectedComponentMk x = cV :=
          SimpleGraph.ConnectedComponent.eq.mpr h1
        have hy : (G.toSimpleGraph S).connectedComponentMk y = cU :=
          SimpleGraph.ConnectedComponent.eq.mpr h2.symm
        simp [f, hx, hy, hcne]
    exact
      { toFun := Quot.lift f (fun _ _ hr => hf _ _ hr)
        invFun := fun c => Quot.lift (fun x => (G.toSimpleGraph (insert e S)).connectedComponentMk x)
          (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr (G.reachable_mono (Finset.subset_insert e S) hr)) c.1
        left_inv := fun c => by
          obtain ⟨x, rfl⟩ := c.exists_rep
          change Quot.lift _ _ (f x).1 = _
          by_cases hx : (G.toSimpleGraph S).connectedComponentMk x = cV
          · simp only [f, hx, ↓reduceDIte]
            change (G.toSimpleGraph (insert e S)).connectedComponentMk (G.u e) =
              (G.toSimpleGraph (insert e S)).connectedComponentMk x
            apply SimpleGraph.ConnectedComponent.eq.mpr
            have hxv : (G.toSimpleGraph S).Reachable x (G.v e) := SimpleGraph.ConnectedComponent.exact hx
            have he_adj : (G.toSimpleGraph (insert e S)).Adj (G.u e) (G.v e) :=
              ⟨e, Finset.mem_insert_self e S, Or.inl ⟨rfl, rfl⟩⟩
            exact he_adj.reachable.trans (G.reachable_mono (Finset.subset_insert e S) hxv.symm)
          · simp only [f, hx, ↓reduceDIte]
            rfl
        right_inv := fun ⟨c, hc⟩ => by
          obtain ⟨x, rfl⟩ := c.exists_rep
          change f x = ⟨_, hc⟩
          dsimp only [f]
          split_ifs with h1
          · exact absurd h1 hc
          · rfl }
  rw [hcard, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : Nonempty V := ⟨G.u e⟩
  have hpos : 1 ≤ G.kappa S := G.one_le_kappa_of_nonempty S
  unfold kappa at hpos ⊢
  omega

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- Inserting an edge whose endpoints are already reachable leaves reachability unchanged. -/
lemma reachable_insert_of_reachable (G : Multigraph V E) (S : Finset E) (e : E)
    (hr : (G.toSimpleGraph S).Reachable (G.u e) (G.v e)) :
    ∀ x y : V, (G.toSimpleGraph (insert e S)).Reachable x y ↔ (G.toSimpleGraph S).Reachable x y := by
  intro x y
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj p ih =>
      rcases hadj with ⟨e', he', hab⟩
      rcases mem_insert.mp he' with rfl | heS
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hr.trans ih
        · exact hr.symm.trans ih
      · have hadjS : (G.toSimpleGraph S).Adj a b := ⟨e', heS, hab⟩
        exact hadjS.reachable.trans ih
  · exact G.reachable_mono (Finset.subset_insert e S)

omit [Fintype E] [DecidableEq V] in
/-- Core invariants of `kruskalFold`:
1. `D₀ ⊆ D_final ⊆ D₀ ∪ L.toFinset`;
2. `A ∪ D_final` has the exact same reachability relation as `A ∪ D₀ ∪ L.toFinset`;
3. If `L.Nodup` and `∀ e ∈ L, e ∉ D₀` and `∀ e ∈ L, e ∉ A`, then
   `D_final.card + G.kappa (A ∪ D_final) = D₀.card + G.kappa (A ∪ D₀)`. -/
lemma kruskalFold_spec (G : Multigraph V E) (A : Finset E) :
    ∀ (L : List E) (D₀ : Finset E),
      (D₀ ⊆ kruskalFold G A D₀ L ∧ kruskalFold G A D₀ L ⊆ D₀ ∪ L.toFinset) ∧
      (∀ x y : V, (G.toSimpleGraph (A ∪ kruskalFold G A D₀ L)).Reachable x y ↔
        (G.toSimpleGraph (A ∪ D₀ ∪ L.toFinset)).Reachable x y) ∧
      (L.Nodup → (∀ e ∈ L, e ∉ D₀) → (∀ e ∈ L, e ∉ A) →
        (kruskalFold G A D₀ L).card + G.kappa (A ∪ kruskalFold G A D₀ L) =
        D₀.card + G.kappa (A ∪ D₀))
  | [], D₀ => by
    refine ⟨⟨Finset.Subset.refl _, by simp [kruskalFold]⟩, ?_, ?_⟩
    · intro x y; simp [kruskalFold]
    · intro _ _ _; simp [kruskalFold]
  | e :: rest, D₀ => by
    let D₁ := if (G.toSimpleGraph (A ∪ D₀)).Reachable (G.u e) (G.v e) then D₀ else insert e D₀
    have ih := kruskalFold_spec G A rest D₁
    have hD₁_sub : D₀ ⊆ D₁ := by
      dsimp only [D₁]; split_ifs
      · exact Finset.Subset.refl _
      · exact Finset.subset_insert _ _
    have hD₁_le : D₁ ⊆ insert e D₀ := by
      dsimp only [D₁]; split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _
    have hstep_reach : ∀ x y : V,
        (G.toSimpleGraph (A ∪ D₁)).Reachable x y ↔
        (G.toSimpleGraph (insert e (A ∪ D₀))).Reachable x y := by
      intro x y
      dsimp only [D₁]
      split_ifs with hr
      · exact (reachable_insert_of_reachable G (A ∪ D₀) e hr x y).symm
      · rw [Finset.union_insert]
    have hsame_union : ∀ x y : V,
        (G.toSimpleGraph (A ∪ D₁ ∪ rest.toFinset)).Reachable x y ↔
        (G.toSimpleGraph (A ∪ D₀ ∪ (e :: rest).toFinset)).Reachable x y := by
      have hset : A ∪ D₀ ∪ (e :: rest).toFinset = insert e (A ∪ D₀) ∪ rest.toFinset := by
        ext z; simp
      rw [hset]
      -- Same reachability on base + same extra edge set implies same reachability on union
      have hlift : ∀ S₁ S₂ T : Finset E,
          (∀ a b, (G.toSimpleGraph S₁).Reachable a b ↔ (G.toSimpleGraph S₂).Reachable a b) →
          ∀ a b, (G.toSimpleGraph (S₁ ∪ T)).Reachable a b → (G.toSimpleGraph (S₂ ∪ T)).Reachable a b := by
        intro S₁ S₂ T heq a b ⟨w⟩
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q r hadj restw ihw =>
          rcases hadj with ⟨e', he', hpq⟩
          rcases Finset.mem_union.mp he' with h1 | h2
          · have hS1 : (G.toSimpleGraph S₁).Reachable p q :=
              SimpleGraph.Adj.reachable ⟨e', h1, hpq⟩
            exact (G.reachable_mono Finset.subset_union_left ((heq p q).mp hS1)).trans ihw
          · have hadj2 : (G.toSimpleGraph (S₂ ∪ T)).Adj p q :=
              ⟨e', Finset.mem_union_right _ h2, hpq⟩
            exact hadj2.reachable.trans ihw
      intro x y
      exact ⟨hlift _ _ _ hstep_reach x y, hlift _ _ _ (fun a b => (hstep_reach a b).symm) x y⟩
    refine ⟨⟨hD₁_sub.trans ih.1.1, ?_⟩, ?_, ?_⟩
    · refine ih.1.2.trans ?_
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rcases Finset.mem_insert.mp (hD₁_le h1) with rfl | h0
        · exact Finset.mem_union_right _ (by simp)
        · exact Finset.mem_union_left _ h0
      · exact Finset.mem_union_right _ (by simp [List.mem_toFinset.mp h2])
    · intro x y
      change (G.toSimpleGraph (A ∪ kruskalFold G A D₁ rest)).Reachable x y ↔ _
      rw [ih.2.1 x y, hsame_union x y]
    · intro hnodup hnotD₀ hnotA
      rw [List.nodup_cons] at hnodup
      have hnotD₁ : ∀ e' ∈ rest, e' ∉ D₁ := by
        intro e' he' hmem
        have h1 := hD₁_le hmem
        rcases Finset.mem_insert.mp h1 with rfl | h0
        · exact hnodup.1 he'
        · exact hnotD₀ e' (List.mem_cons_of_mem e he') h0
      have hnotA' : ∀ e' ∈ rest, e' ∉ A := fun e' he' => hnotA e' (List.mem_cons_of_mem e he')
      have hstep_inv : D₁.card + G.kappa (A ∪ D₁) = D₀.card + G.kappa (A ∪ D₀) := by
        dsimp only [D₁]
        split_ifs with hr
        · rfl
        · have heD₀ : e ∉ D₀ := hnotD₀ e List.mem_cons_self
          rw [Finset.card_insert_of_notMem heD₀, Finset.union_insert]
          have hk := kappa_insert_of_not_reachable G (A ∪ D₀) e hr
          omega
      change (kruskalFold G A D₁ rest).card + G.kappa (A ∪ kruskalFold G A D₁ rest) = _
      rw [ih.2.2 hnodup.2 hnotD₁ hnotA', hstep_inv]

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- `kruskalFold` distributes over list append `L₁ ++ L₂`. -/
lemma kruskalFold_append (G : Multigraph V E) (A : Finset E) (D₀ : Finset E) (L₁ L₂ : List E) :
    kruskalFold G A D₀ (L₁ ++ L₂) = kruskalFold G A (kruskalFold G A D₀ L₁) L₂ := by
  induction L₁ generalizing D₀ with
  | nil => rfl
  | cons e rest ih => exact ih _

/-- Nondecreasingly sorted list of `E \ A` under price vector `c : E → ℝ`. -/
noncomputable def sortedCandEdges (A : Finset E) (c : E → ℝ) : List E :=
  ((Finset.univ \ A).toList).mergeSort (fun e₁ e₂ => decide (c e₁ ≤ c e₂))

lemma sortedCandEdges_perm (A : Finset E) (c : E → ℝ) :
    (sortedCandEdges A c).Perm (Finset.univ \ A).toList :=
  List.mergeSort_perm _ _

lemma sortedCandEdges_nodup (A : Finset E) (c : E → ℝ) :
    (sortedCandEdges A c).Nodup :=
  (sortedCandEdges_perm A c).nodup_iff.mpr (Finset.nodup_toList _)

lemma sortedCandEdges_toFinset (A : Finset E) (c : E → ℝ) :
    (sortedCandEdges A c).toFinset = Finset.univ \ A := by
  ext e
  rw [List.mem_toFinset, (sortedCandEdges_perm A c).mem_iff, Finset.mem_toList]

lemma sortedCandEdges_sorted (A : Finset E) (c : E → ℝ) :
    (sortedCandEdges A c).Pairwise (fun e₁ e₂ => c e₁ ≤ c e₂) := by
  have h := List.pairwise_mergeSort (le := fun e₁ e₂ => decide (c e₁ ≤ c e₂))
    (by intro a b c' h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (c a) (c b))
    ((Finset.univ \ A).toList)
  exact h.imp fun h => decide_eq_true_eq.mp h

/-- **Kruskal Completion After Base-Component Contraction:**
Given a base edge set `A ⊆ E` and edge prices `c : E → ℝ`, contract the components of `(V, A)`
and run Kruskal's algorithm on `E \ A` in nondecreasing order of `c`. -/
noncomputable def kruskalCompletion (G : Multigraph V E) (A : Finset E) (c : E → ℝ) : Finset E :=
  kruskalFold G A ∅ (sortedCandEdges A c)

omit [DecidableEq V] in
/-- Kruskal completion is always disjoint from the base edge set `A`. -/
theorem kruskalCompletion_disjoint (G : Multigraph V E) (A : Finset E) (c : E → ℝ) :
    Disjoint (kruskalCompletion G A c) A := by
  have hsub := (kruskalFold_spec G A (sortedCandEdges A c) ∅).1.2
  rw [Finset.empty_union, sortedCandEdges_toFinset] at hsub
  exact Finset.sdiff_disjoint.mono_left hsub

omit [DecidableEq V] in
/-- When `G` is connected, `A ∪ kruskalCompletion G A c` is spanning connected. -/
theorem kruskalCompletion_connected {G : Multigraph V E} (hconn : G.Connected)
    (A : Finset E) (c : E → ℝ) :
    (G.toSimpleGraph (A ∪ kruskalCompletion G A c)).Preconnected := by
  intro x y
  unfold kruskalCompletion
  rw [(kruskalFold_spec G A (sortedCandEdges A c) ∅).2.1 x y]
  rw [Finset.union_empty, sortedCandEdges_toFinset, Finset.union_sdiff_of_subset (Finset.subset_univ A)]
  exact hconn x y

/-- Threshold edge set `E_t = {e ∈ E | c e ≤ t}`. -/
noncomputable def thresholdEdges (c : E → ℝ) (t : ℝ) : Finset E :=
  Finset.univ.filter fun e => c e ≤ t

/-- Connected-component partition `P_t` of `(V, {e | c e ≤ t})`. -/
noncomputable def thresholdProj (G : Multigraph V E) (c : E → ℝ) (t : ℝ) :
    V → (G.toSimpleGraph (thresholdEdges c t)).ConnectedComponent :=
  (G.toSimpleGraph (thresholdEdges c t)).connectedComponentMk

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- `thresholdProj G c t` is always a connected partition of `G`. -/
lemma thresholdProj_isConnectedPartition (G : Multigraph V E) (c : E → ℝ) (t : ℝ) :
    IsConnectedPartition G (thresholdProj G c t) := by
  refine ⟨fun i => i.exists_rep, fun x y hxy => ?_⟩
  have hr := SimpleGraph.ConnectedComponent.exact hxy
  refine G.reachable_mono ?_ hr
  intro e he
  simp only [internalEdges, mem_filter, mem_univ, true_and]
  exact SimpleGraph.ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- Every crossing edge of `P_t` has strictly higher price `t < c e`. -/
lemma thresholdProj_cross_gt (G : Multigraph V E) (c : E → ℝ) (t : ℝ)
    (e : G.crossEdge (thresholdProj G c t)) : t < c e.1 := by
  by_contra hle
  push Not at hle
  have he : e.1 ∈ thresholdEdges c t := mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
  exact e.2 (SimpleGraph.ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable ⟨e.1, he, Or.inl ⟨rfl, rfl⟩⟩))

omit [DecidableEq V] in
/-- Quotient component count equals base-plus-threshold component count:
`κ(G / P_t, projEdges P_t A) = κ(G, A ∪ {e | c e ≤ t})`. -/
lemma kappa_thresholdProj_eq (G : Multigraph V E) (A : Finset E) (c : E → ℝ) (t : ℝ) :
    (G.quotientGraph (thresholdProj G c t)).kappa (G.projEdges (thresholdProj G c t) A) =
      G.kappa (A ∪ thresholdEdges c t) := by
  let π := thresholdProj G c t
  let Et := thresholdEdges c t
  have hreach : ∀ x y : V,
      ((G.quotientGraph π).toSimpleGraph (G.projEdges π A)).Reachable (π x) (π y) ↔
      (G.toSimpleGraph (A ∪ Et)).Reachable x y := by
    intro x y
    constructor
    · rintro ⟨w⟩
      have hlift : ∀ {i j : (G.toSimpleGraph Et).ConnectedComponent},
          ((G.quotientGraph π).toSimpleGraph (G.projEdges π A)).Walk i j →
          ∀ a b : V, π a = i → π b = j → (G.toSimpleGraph (A ∪ Et)).Reachable a b := by
        intro i j w'
        induction w' with
        | @nil k =>
          intro a b ha hb
          have hab : (G.toSimpleGraph Et).Reachable a b :=
            SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
          exact G.reachable_mono Finset.subset_union_right hab
        | @cons i₁ i₂ i₃ hadj rest ih =>
          intro a b ha hb
          rcases hadj with ⟨e, heA, h12⟩
          have heA' : e.1 ∈ A := (mem_filter.mp heA).2
          have hadj_e : (G.toSimpleGraph (A ∪ Et)).Adj (G.u e.1) (G.v e.1) :=
            ⟨e.1, Finset.mem_union_left _ heA', Or.inl ⟨rfl, rfl⟩⟩
          rcases h12 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · have ha_u : (G.toSimpleGraph (A ∪ Et)).Reachable a (G.u e.1) :=
              G.reachable_mono Finset.subset_union_right
                (SimpleGraph.ConnectedComponent.exact (ha.trans hu.symm))
            exact ha_u.trans (hadj_e.reachable.trans (ih (G.v e.1) b hv hb))
          · have ha_v : (G.toSimpleGraph (A ∪ Et)).Reachable a (G.v e.1) :=
              G.reachable_mono Finset.subset_union_right
                (SimpleGraph.ConnectedComponent.exact (ha.trans hv.symm))
            exact ha_v.trans (hadj_e.symm.reachable.trans (ih (G.u e.1) b hu hb))
      exact hlift w x y rfl rfl
    · rintro ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b d hadj rest ih =>
        rcases hadj with ⟨e, he, hab⟩
        by_cases heq : π (G.u e) = π (G.v e)
        · have hab' : π a = π b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact heq; exact heq.symm]
          rw [hab']; exact ih
        · have heA : e ∈ A := by
            rcases Finset.mem_union.mp he with hA | hEt
            · exact hA
            · exfalso
              exact heq (SimpleGraph.ConnectedComponent.eq.mpr
                (SimpleGraph.Adj.reachable ⟨e, hEt, Or.inl ⟨rfl, rfl⟩⟩))
          have hadjq : ((G.quotientGraph π).toSimpleGraph (G.projEdges π A)).Adj (π a) (π b) := by
            refine ⟨⟨e, heq⟩, mem_filter.mpr ⟨Finset.mem_univ _, heA⟩, ?_⟩
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          exact hadjq.reachable.trans ih
  unfold kappa
  apply Fintype.card_congr
  exact
    { toFun := Quot.lift
        (Quot.lift (fun x => (G.toSimpleGraph (A ∪ Et)).connectedComponentMk x)
          (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr
            (G.reachable_mono Finset.subset_union_right hr)))
        (fun i j hr => by
          obtain ⟨x, rfl⟩ := i.exists_rep
          obtain ⟨y, rfl⟩ := j.exists_rep
          exact SimpleGraph.ConnectedComponent.eq.mpr ((hreach x y).mp hr))
      invFun := Quot.lift
        (fun x => ((G.quotientGraph π).toSimpleGraph (G.projEdges π A)).connectedComponentMk (π x))
        (fun x y hr => SimpleGraph.ConnectedComponent.eq.mpr ((hreach x y).mpr hr))
      left_inv := fun c => by
        obtain ⟨i, rfl⟩ := c.exists_rep
        obtain ⟨x, rfl⟩ := i.exists_rep
        rfl
      right_inv := fun c => by
        obtain ⟨x, rfl⟩ := c.exists_rep
        rfl }

omit [DecidableEq V] in
/-- **Kruskal Threshold-Count Identity (Lemma `lem:kruskal`):**
For any connected multigraph `G`, base edge set `A`, prices `c : E → ℝ`, and threshold `t : ℝ`,
the number of Kruskal completion edges of price strictly above `t` equals `κ(P_t, A) - 1`. -/
theorem kruskal_threshold_count {G : Multigraph V E} (hconn : G.Connected) [Nonempty V]
    (A : Finset E) (c : E → ℝ) (t : ℝ) :
    ((kruskalCompletion G A c).filter fun e => t < c e).card =
      (G.quotientGraph (thresholdProj G c t)).kappa (G.projEdges (thresholdProj G c t) A) - 1 := by
  let L := sortedCandEdges A c
  let L_le := L.takeWhile fun e => decide (c e ≤ t)
  let L_gt := L.dropWhile fun e => decide (c e ≤ t)
  have hsplit : L = L_le ++ L_gt := (List.takeWhile_append_dropWhile).symm
  have hnodup : L.Nodup := sortedCandEdges_nodup A c
  have hsorted : L.Pairwise (fun e₁ e₂ => c e₁ ≤ c e₂) := sortedCandEdges_sorted A c
  have hle_prop : ∀ e ∈ L_le, c e ≤ t := by
    have htw : ∀ (l : List E) (e : E), e ∈ l.takeWhile (fun e => decide (c e ≤ t)) → c e ≤ t := by
      intro l
      induction l with
      | nil => intro e he; cases he
      | cons a as ih =>
        intro e he
        simp only [List.takeWhile_cons] at he
        split_ifs at he with ha
        · rcases List.mem_cons.mp he with rfl | has
          · exact decide_eq_true_eq.mp ha
          · exact ih e has
        · cases he
    exact htw L
  have hgt_prop : ∀ e ∈ L_gt, t < c e := by
    cases hLgt : L_gt with
    | nil => intro e he; cases he
    | cons hd tl =>
      have hhd_not : ¬ (c hd ≤ t) := by
        have hfalse : decide (c hd ≤ t) = false := by
          have hdw : ∀ (l : List E),
              l.dropWhile (fun e => decide (c e ≤ t)) = hd :: tl → decide (c hd ≤ t) = false := by
            intro l
            induction l with
            | nil => intro h; cases h
            | cons a as ih =>
              intro h
              simp only [List.dropWhile_cons] at h
              split_ifs at h with ha
              · exact ih h
              · injection h with h1 _
                subst h1; exact Bool.eq_false_iff.mpr ha
          exact hdw L hLgt
        exact decide_eq_false_iff_not.mp hfalse
      have hpw_gt : (hd :: tl).Pairwise (fun e₁ e₂ => c e₁ ≤ c e₂) := by
        rw [hsplit, hLgt] at hsorted
        exact (List.pairwise_append.mp hsorted).2.1
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · linarith
      · have hle_hd := (List.pairwise_cons.mp hpw_gt).1 e htl
        linarith
  let D_le := kruskalFold G A ∅ L_le
  let D := kruskalCompletion G A c
  have hD_eq : D = kruskalFold G A D_le L_gt := by
    unfold D kruskalCompletion
    rw [show sortedCandEdges A c = L from rfl, hsplit, kruskalFold_append]
  have hnodup_split := List.nodup_append.mp (hsplit ▸ hnodup)
  have hD_le_sub : D_le ⊆ L_le.toFinset := by
    have h := (kruskalFold_spec G A L_le ∅).1.2
    rwa [Finset.empty_union] at h
  have hD_sub_gt : D ⊆ D_le ∪ L_gt.toFinset := by
    rw [hD_eq]; exact (kruskalFold_spec G A L_gt D_le).1.2
  have hD_le_le_D : D_le ⊆ D := by
    rw [hD_eq]; exact (kruskalFold_spec G A L_gt D_le).1.1
  have hfilt : D.filter (fun e => t < c e) = D \ D_le := by
    ext e
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨heD, hgt⟩
      refine ⟨heD, fun heLe => ?_⟩
      have hle := hle_prop e (List.mem_toFinset.mp (hD_le_sub heLe))
      linarith
    · rintro ⟨heD, hnotLe⟩
      refine ⟨heD, ?_⟩
      rcases Finset.mem_union.mp (hD_sub_gt heD) with h1 | h2
      · exact absurd h1 hnotLe
      · exact hgt_prop e (List.mem_toFinset.mp h2)
  rw [hfilt, Finset.card_sdiff_of_subset hD_le_le_D]
  -- Apply invariant on L_gt starting from D_le
  have hnot_D_le : ∀ e ∈ L_gt, e ∉ D_le := fun e he hmem =>
    hnodup_split.2.2 e (List.mem_toFinset.mp (hD_le_sub hmem)) e he rfl
  have hnot_A_gt : ∀ e ∈ L_gt, e ∉ A := by
    intro e he
    have heL : e ∈ L := hsplit ▸ List.mem_append_right _ he
    have heS : e ∈ Finset.univ \ A := by
      rw [← sortedCandEdges_toFinset A c]; exact List.mem_toFinset.mpr heL
    exact (Finset.mem_sdiff.mp heS).2
  have hinv := (kruskalFold_spec G A L_gt D_le).2.2 hnodup_split.2.1 hnot_D_le hnot_A_gt
  rw [← hD_eq] at hinv
  -- G.kappa (A ∪ D) = 1 since A ∪ D is connected
  have hk_one : G.kappa (A ∪ D) = 1 := by
    have hc := kruskalCompletion_connected hconn A c
    obtain ⟨v₀⟩ := ‹Nonempty V›
    unfold kappa
    exact Fintype.card_eq_one_iff.mpr
      ⟨(G.toSimpleGraph (A ∪ D)).connectedComponentMk v₀, fun c' => by
        obtain ⟨v, rfl⟩ := c'.exists_rep
        exact SimpleGraph.ConnectedComponent.eq.mpr (hc v v₀)⟩
  -- G.kappa (A ∪ D_le) = G.kappa (A ∪ thresholdEdges c t)
  have hk_le : G.kappa (A ∪ D_le) = G.kappa (A ∪ thresholdEdges c t) := by
    have hset : A ∪ ∅ ∪ L_le.toFinset = A ∪ thresholdEdges c t := by
      ext e
      simp only [Finset.union_empty, mem_union, List.mem_toFinset, thresholdEdges, mem_filter,
        mem_univ, true_and]
      constructor
      · rintro (hA | heLe)
        · exact Or.inl hA
        · exact Or.inr (hle_prop e heLe)
      · rintro (hA | hle)
        · exact Or.inl hA
        · by_cases heA : e ∈ A
          · exact Or.inl heA
          · right
            have heL : e ∈ L := by
              rw [← List.mem_toFinset, sortedCandEdges_toFinset]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heA⟩
            rw [hsplit] at heL
            rcases List.mem_append.mp heL with h1 | h2
            · exact h1
            · exfalso; linarith [hgt_prop e h2]
    have hreach := (kruskalFold_spec G A L_le ∅).2.1
    rw [hset] at hreach
    unfold kappa
    apply Fintype.card_congr
    exact
      { toFun := Quot.lift (fun x => (G.toSimpleGraph (A ∪ thresholdEdges c t)).connectedComponentMk x)
          (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr ((hreach _ _).mp hr))
        invFun := Quot.lift (fun x => (G.toSimpleGraph (A ∪ D_le)).connectedComponentMk x)
          (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr ((hreach _ _).mpr hr))
        left_inv := fun c' => by obtain ⟨x, rfl⟩ := c'.exists_rep; rfl
        right_inv := fun c' => by obtain ⟨x, rfl⟩ := c'.exists_rep; rfl }
  rw [kappa_thresholdProj_eq, ← hk_le]
  omega

omit [DecidableEq E] in
/-- Finite layer-cake telescoping identity for any nonnegative function `c : E → ℝ`:
there exists a finite list of threshold intervals `(t_k, Δ_k)` with `Δ_k ≥ 0` such that
for every `e : E`, `c e = ∑ k, Δ_k * 1_{t_k < c e}`. -/
lemma exists_layer_cake (c : E → ℝ) (hc : ∀ e : E, 0 ≤ c e) :
    ∃ (n : ℕ) (t : Fin n → ℝ) (Δ : Fin n → ℝ),
      (∀ k, 0 ≤ Δ k) ∧
      (∀ e : E, c e = ∑ k : Fin n, if t k < c e then Δ k else 0) := by
  let S : Finset ℝ := insert 0 (Finset.univ.image c)
  let L : List ℝ := S.sort (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hmem : ∀ x : ℝ, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ L := (hmem 0).mpr (Finset.mem_insert_self 0 _)
  have hne : L ≠ [] := List.ne_nil_of_mem h0_mem
  have hlen : 1 ≤ L.length := List.length_pos_of_ne_nil hne
  -- Note: every element of S is ≥ 0, so L[0] = 0
  have hL0 : L[0]'(by omega) = 0 := by
    have hge0 : ∀ x ∈ L, 0 ≤ x := by
      intro x hx
      rcases Finset.mem_insert.mp ((hmem x).mp hx) with rfl | himg
      · exact le_rfl
      · rcases Finset.mem_image.mp himg with ⟨e, _, rfl⟩; exact hc e
    have hle0 : L[0]'(by omega) ≤ 0 := by
      obtain ⟨j, hj, hj0⟩ := List.getElem_of_mem h0_mem
      by_cases h0j : 0 = j
      · subst h0j; exact hj0.le
      · rw [← hj0]
        exact List.pairwise_iff_getElem.mp hsorted 0 j (by omega) hj (by omega)
    exact le_antisymm hle0 (hge0 _ (List.getElem_mem _))
  refine ⟨L.length - 1,
    fun k => L[k.1]'(by omega),
    fun k => L[k.1 + 1]'(by omega) - L[k.1]'(by omega), ?_, ?_⟩
  · intro k
    have hle := List.pairwise_iff_getElem.mp hsorted k.1 (k.1 + 1) (by omega) (by omega) (by omega)
    linarith
  · intro e
    have hce_mem : c e ∈ L := (hmem (c e)).mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ e)))
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hce_mem
    -- Strictly increasing since L is nodup and pairwise ≤
    have hnodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hstrict : ∀ a b : ℕ, (ha : a < L.length) → (hb : b < L.length) → a < b → L[a] < L[b] := by
      intro a b ha hb hab
      have hle := List.pairwise_iff_getElem.mp hsorted a b ha hb hab
      have hne' : L[a] ≠ L[b] := fun heq => by
        have := (List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq
        simp at this; omega
      exact lt_of_le_of_ne hle hne'
    have hiff : ∀ k : Fin (L.length - 1), L[k.1]'(by omega) < c e ↔ k.1 < j := by
      intro k
      rw [← hj_eq]
      constructor
      · intro hlt
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact lt_irrefl _ hlt
        · linarith [hstrict j k.1 hj (by omega) hgt]
      · intro hlt; exact hstrict k.1 j (by omega) hj hlt
    have htele : ∀ (m : ℕ) (hm : m < L.length),
        (∑ k : Fin (L.length - 1),
          if k.1 < m then L[k.1 + 1]'(by omega) - L[k.1]'(by omega) else 0) =
        L[m]'hm - L[0]'(by omega) := by
      intro m
      induction m with
      | zero =>
        intro hm
        simp
      | succ m ih =>
        intro hm
        have hstep : (∑ k : Fin (L.length - 1),
            if k.1 < m + 1 then L[k.1 + 1]'(by omega) - L[k.1]'(by omega) else 0) =
            (∑ k : Fin (L.length - 1),
              if k.1 < m then L[k.1 + 1]'(by omega) - L[k.1]'(by omega) else 0) +
            (L[m + 1]'hm - L[m]'(by omega)) := by
          have hm_lt : m < L.length - 1 := by omega
          let km : Fin (L.length - 1) := ⟨m, hm_lt⟩
          calc ∑ k : Fin (L.length - 1),
                (if k.1 < m + 1 then L[k.1 + 1]'(by omega) - L[k.1]'(by omega) else 0)
              = ∑ k : Fin (L.length - 1),
                  ((if k.1 < m then L[k.1 + 1]'(by omega) - L[k.1]'(by omega) else 0) +
                   (if k = km then L[m + 1]'hm - L[m]'(by omega) else 0)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hkm : k = km
                · subst hkm; simp [km]
                · have hne : k.1 ≠ m := fun h => hkm (Fin.ext h)
                  have hiff' : k.1 < m + 1 ↔ k.1 < m := by omega
                  simp [hkm, hiff']
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
                simp
        rw [hstep, ih (by omega)]
        ring
    calc c e = L[j]'hj - L[0]'(by omega) := by rw [hj_eq, hL0, sub_zero]
      _ = ∑ k : Fin (L.length - 1),
            if k.1 < j then L[k.1 + 1]'(by omega) - L[k.1]'(by omega) else 0 := (htele j hj).symm
      _ = ∑ k : Fin (L.length - 1),
            if L[k.1]'(by omega) < c e then L[k.1 + 1]'(by omega) - L[k.1]'(by omega) else 0 := by
          refine Finset.sum_congr rfl fun k _ => by simp only [hiff k]

/-- **Kruskal Completion Price Bound (Proposition `prop:test`(a)):**
For any connected nonempty multigraph `G`, any finite-support rational probability space
`(Ω, p, X : Ω → Finset E)` with edge marginals `Pr(e ∈ X) ≤ w` and partition cost bound
`L_X(π) ≤ w |δ_G π|` for every connected partition `π : V → I` (in the same universe as `V`)
with at least `2` parts:
for every nonnegative edge price vector `c : E → ℝ`, Kruskal completion after base-component
contraction achieves expected cost `E[c · (1_X + 2 · 1_{D(X, c)})] ≤ w · ∑_e c_e`. -/
theorem kruskal_price_bound.{u} {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) [Nonempty V] (hconn : G.Connected)
    {Ω : Type*} [Fintype Ω] (p : Ω → ℚ) (_hp_nonneg : ∀ ω, 0 ≤ p ω) (_hp_sum : ∑ ω, p ω = 1)
    (X : Ω → Finset E) (w : ℚ)
    (hmarg : ∀ e : E, ∑ ω ∈ Finset.univ.filter (fun ω => e ∈ X ω), p ω ≤ w)
    (hpart : ∀ {I : Type u} [Fintype I] [DecidableEq I] (π : V → I),
      2 ≤ Fintype.card I → IsConnectedPartition G π →
      ∑ ω : Ω, p ω * ((G.quotientGraph π).ell (G.projEdges π (X ω)) : ℚ) ≤
        w * (Fintype.card (G.crossEdge π) : ℚ))
    (c : E → ℝ) (hc : ∀ e : E, 0 ≤ c e) :
    ∑ ω : Ω, (p ω : ℝ) *
        ∑ e : E, c e * (completionMult (X ω) (kruskalCompletion G (X ω) c) e : ℝ) ≤
      (w : ℝ) * ∑ e : E, c e := by
  obtain ⟨n, t, Δ, hΔ_nonneg, hcake⟩ := exists_layer_cake c hc
  -- Expand both sides via layer-cake
  have hLHS : ∑ ω : Ω, (p ω : ℝ) *
        ∑ e : E, c e * (completionMult (X ω) (kruskalCompletion G (X ω) c) e : ℝ) =
      ∑ k : Fin n, Δ k *
        ∑ ω : Ω, (p ω : ℝ) *
          (((X ω).filter fun e => t k < c e).card +
            2 * ((kruskalCompletion G (X ω) c).filter fun e => t k < c e).card : ℝ) := by
    have hinner : ∀ ω : Ω,
        ∑ e : E, c e * (completionMult (X ω) (kruskalCompletion G (X ω) c) e : ℝ) =
        ∑ k : Fin n, Δ k *
          (((X ω).filter fun e => t k < c e).card +
            2 * ((kruskalCompletion G (X ω) c).filter fun e => t k < c e).card : ℝ) := by
      intro ω
      have h1 : ∀ e : E, c e * (completionMult (X ω) (kruskalCompletion G (X ω) c) e : ℝ) =
          ∑ k : Fin n, (if t k < c e then Δ k else 0) *
            (completionMult (X ω) (kruskalCompletion G (X ω) c) e : ℝ) := by
        intro e; conv_lhs => rw [hcake e]
        rw [Finset.sum_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsplit : ∀ e : E,
          (if t k < c e then Δ k else 0) *
            (completionMult (X ω) (kruskalCompletion G (X ω) c) e : ℝ) =
          Δ k * ((if e ∈ X ω ∧ t k < c e then (1 : ℝ) else 0) +
                 2 * (if e ∈ kruskalCompletion G (X ω) c ∧ t k < c e then (1 : ℝ) else 0)) := by
        intro e
        unfold completionMult
        (by_cases ht : t k < c e <;> by_cases hA : e ∈ X ω <;>
          by_cases hD : e ∈ kruskalCompletion G (X ω) c <;> simp [ht, hA, hD])
        exact Or.inl (by norm_num)
      simp_rw [hsplit]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      have hc1 : (∑ e : E, if e ∈ X ω ∧ t k < c e then (1 : ℝ) else 0) =
          (((X ω).filter fun e => t k < c e).card : ℝ) := by
        rw [Finset.sum_boole]
        congr 1; congr 1; ext e; simp
      have hc2 : (∑ e : E, if e ∈ kruskalCompletion G (X ω) c ∧ t k < c e then (1 : ℝ) else 0) =
          (((kruskalCompletion G (X ω) c).filter fun e => t k < c e).card : ℝ) := by
        rw [Finset.sum_boole]
        congr 1; congr 1; ext e; simp
      rw [hc1, hc2]
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun ω _ => by ring
  have hRHS : (w : ℝ) * ∑ e : E, c e =
      ∑ k : Fin n, Δ k * ((w : ℝ) * ((Finset.univ.filter fun e : E => t k < c e).card : ℝ)) := by
    have hsum : ∑ e : E, c e =
        ∑ k : Fin n, Δ k * ((Finset.univ.filter fun e : E => t k < c e).card : ℝ) := by
      calc ∑ e : E, c e = ∑ e : E, ∑ k : Fin n, if t k < c e then Δ k else 0 :=
              Finset.sum_congr rfl fun e _ => hcake e
        _ = ∑ k : Fin n, ∑ e : E, if t k < c e then Δ k else 0 := Finset.sum_comm
        _ = ∑ k : Fin n, Δ k * ((Finset.univ.filter fun e : E => t k < c e).card : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
                  mul_comm]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hΔ_nonneg k)
  -- At threshold t k, split into crossing edges of π_k and internal expensive edges
  let π := thresholdProj G c (t k)
  let I := (G.toSimpleGraph (thresholdEdges c (t k))).ConnectedComponent
  have hcross_sub : G.crossingEdges π ⊆ Finset.univ.filter (fun e : E => t k < c e) := by
    intro e he
    simp only [crossingEdges, mem_filter, mem_univ, true_and] at he ⊢
    exact thresholdProj_cross_gt G c (t k) ⟨e, he⟩
  -- For every ω, |{e ∈ X ω : t k < c e}| + 2 |{e ∈ D : t k < c e}| =
  --   ell(G / π, projEdges π (X ω)) + |{e ∈ X ω \ crossingEdges π : t k < c e}|
  have hpt : ∀ ω : Ω,
      (((X ω).filter fun e => t k < c e).card +
        2 * ((kruskalCompletion G (X ω) c).filter fun e => t k < c e).card : ℝ) =
      (((G.quotientGraph π).ell (G.projEdges π (X ω)) : ℚ) : ℝ) +
      (((X ω \ G.crossingEdges π).filter fun e => t k < c e).card : ℝ) := by
    intro ω
    rw [kruskal_threshold_count hconn (X ω) c (t k)]
    have hproj_card : (G.projEdges π (X ω)).card = (X ω ∩ G.crossingEdges π).card := by
      unfold projEdges crossingEdges
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he; exact Finset.mem_inter.mpr ⟨(mem_filter.mp he).2, mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro e he
        rcases Finset.mem_inter.mp he with ⟨heX, heC⟩
        exact ⟨⟨e, (mem_filter.mp heC).2⟩, mem_filter.mpr ⟨Finset.mem_univ _, heX⟩, rfl⟩
    have hsplit_X : ((X ω).filter fun e => t k < c e).card =
        (X ω ∩ G.crossingEdges π).card + ((X ω \ G.crossingEdges π).filter fun e => t k < c e).card := by
      have hunion : (X ω ∩ G.crossingEdges π) ∪ ((X ω \ G.crossingEdges π).filter fun e => t k < c e) =
          (X ω).filter fun e => t k < c e := by
        ext e; simp only [mem_union, mem_inter, mem_filter, mem_sdiff]
        constructor
        · rintro (⟨heX, heC⟩ | ⟨⟨heX, _⟩, hgt⟩)
          · exact ⟨heX, (mem_filter.mp (hcross_sub heC)).2⟩
          · exact ⟨heX, hgt⟩
        · rintro ⟨heX, hgt⟩
          by_cases heC : e ∈ G.crossingEdges π
          · exact Or.inl ⟨heX, heC⟩
          · exact Or.inr ⟨⟨heX, heC⟩, hgt⟩
      have hdisj : Disjoint (X ω ∩ G.crossingEdges π)
          ((X ω \ G.crossingEdges π).filter fun e => t k < c e) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_sdiff.mp (mem_filter.mp h2).1).2 (Finset.mem_inter.mp h1).2
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    rw [hsplit_X, ← hproj_card]
    unfold ell
    push_cast
    ring
  simp_rw [hpt, mul_add, Finset.sum_add_distrib]
  -- Bound Part 1: E[ell(G / π, projEdges π (X ω))] ≤ w * |crossEdge π|
  have hbound1 : ∑ ω : Ω, (p ω : ℝ) * (((G.quotientGraph π).ell (G.projEdges π (X ω)) : ℚ) : ℝ) ≤
      (w : ℝ) * (Fintype.card (G.crossEdge π) : ℝ) := by
    have hq : ∑ ω : Ω, p ω * ((G.quotientGraph π).ell (G.projEdges π (X ω)) : ℚ) ≤
        w * (Fintype.card (G.crossEdge π) : ℚ) := by
      by_cases h2 : 2 ≤ Fintype.card I
      · exact hpart π h2 (thresholdProj_isConnectedPartition G c (t k))
      · -- Only 1 part: crossEdge π is empty and ell = 0!
        have : Nonempty I := ⟨π (Classical.arbitrary V)⟩
        have hcard1 : Fintype.card I = 1 := by
          have := Fintype.card_pos (α := I); omega
        have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hemp_cross : IsEmpty (G.crossEdge π) := ⟨fun e => e.2 (Subsingleton.elim _ _)⟩
        have hcard0 : Fintype.card (G.crossEdge π) = 0 := Fintype.card_eq_zero
        have hell0 : ∀ ω : Ω, (G.quotientGraph π).ell (G.projEdges π (X ω)) = 0 := by
          intro ω
          have hempA : G.projEdges π (X ω) = ∅ := Finset.eq_empty_of_isEmpty _
          have hk1 : (G.quotientGraph π).kappa (G.projEdges π (X ω)) = 1 := by
            unfold kappa
            exact Fintype.card_eq_one_iff.mpr
              ⟨((G.quotientGraph π).toSimpleGraph _).connectedComponentMk (Classical.arbitrary I),
                fun c' => by
                  obtain ⟨i, rfl⟩ := c'.exists_rep
                  exact SimpleGraph.ConnectedComponent.eq.mpr
                    (by rw [Subsingleton.elim i (Classical.arbitrary I)])⟩
          unfold ell; rw [hk1, hempA, card_empty]
        simp_rw [hell0, Nat.cast_zero, mul_zero, Finset.sum_const_zero, hcard0, Nat.cast_zero, mul_zero, le_rfl]
    have hcast := (Rat.cast_le (K := ℝ)).mpr hq
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] using hcast
  -- Bound Part 2: E[|{e ∈ X ω \ crossingEdges π : t k < c e}|] ≤ w * |{e ∉ crossingEdges π : t k < c e}|
  let remEdges : Finset E := (Finset.univ \ G.crossingEdges π).filter fun e => t k < c e
  have hbound2 : ∑ ω : Ω, (p ω : ℝ) *
        (((X ω \ G.crossingEdges π).filter fun e => t k < c e).card : ℝ) ≤
      (w : ℝ) * (remEdges.card : ℝ) := by
    have hswap : ∑ ω : Ω, (p ω : ℝ) *
          (((X ω \ G.crossingEdges π).filter fun e => t k < c e).card : ℝ) =
        ∑ e ∈ remEdges, (∑ ω ∈ Finset.univ.filter (fun ω => e ∈ X ω), (p ω : ℝ)) := by
      have hcard_sum : ∀ ω : Ω,
          (((X ω \ G.crossingEdges π).filter fun e => t k < c e).card : ℝ) =
          ∑ e ∈ remEdges, if e ∈ X ω then (1 : ℝ) else 0 := by
        intro ω
        rw [Finset.sum_boole]
        congr 1; congr 1; ext e
        simp only [remEdges, mem_filter, mem_sdiff, mem_univ, true_and]
        tauto
      simp_rw [hcard_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
    rw [hswap]
    calc ∑ e ∈ remEdges, (∑ ω ∈ Finset.univ.filter (fun ω => e ∈ X ω), (p ω : ℝ))
        ≤ ∑ _e ∈ remEdges, (w : ℝ) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have h := (Rat.cast_le (K := ℝ)).mpr (hmarg e)
          simpa only [Rat.cast_sum] using h
      _ = (w : ℝ) * (remEdges.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Combine Part 1 + Part 2 using |crossEdge π| + |remEdges| = |{e : t k < c e}|
  have hcard_cross : Fintype.card (G.crossEdge π) = (G.crossingEdges π).card := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun e _ => e.1)
    · intro e _; exact mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro e he; exact ⟨⟨e, (mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
  have hcard_tot : (G.crossingEdges π).card + remEdges.card =
      (Finset.univ.filter fun e : E => t k < c e).card := by
    have hunion : G.crossingEdges π ∪ remEdges = Finset.univ.filter fun e : E => t k < c e := by
      ext e; simp only [mem_union, remEdges, mem_filter, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro (heC | ⟨_, hgt⟩)
        · exact (mem_filter.mp (hcross_sub heC)).2
        · exact hgt
      · intro hgt
        by_cases heC : e ∈ G.crossingEdges π
        · exact Or.inl heC
        · exact Or.inr ⟨heC, hgt⟩
    have hdisj : Disjoint (G.crossingEdges π) remEdges := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_sdiff.mp (mem_filter.mp h2).1).2 h1
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hsum_cast : (Fintype.card (G.crossEdge π) : ℝ) + (remEdges.card : ℝ) =
      ((Finset.univ.filter fun e : E => t k < c e).card : ℝ) := by
    rw [hcard_cross]; exact_mod_cast hcard_tot
  calc (∑ ω : Ω, (p ω : ℝ) * (((G.quotientGraph π).ell (G.projEdges π (X ω)) : ℚ) : ℝ)) +
        (∑ ω : Ω, (p ω : ℝ) *
          (((X ω \ G.crossingEdges π).filter fun e => t k < c e).card : ℝ))
      ≤ (w : ℝ) * (Fintype.card (G.crossEdge π) : ℝ) + (w : ℝ) * (remEdges.card : ℝ) :=
        add_le_add hbound1 hbound2
    _ = (w : ℝ) * ((Fintype.card (G.crossEdge π) : ℝ) + (remEdges.card : ℝ)) := by ring
    _ = (w : ℝ) * ((Finset.univ.filter fun e : E => t k < c e).card : ℝ) := by rw [hsum_cast]

omit [DecidableEq E] in
/-- Compact + closed is closed in the finite-dimensional space `E → ℝ`. -/
lemma isClosed_add_of_isCompact_isClosed {K C : Set (E → ℝ)}
    (hK : IsCompact K) (hC : IsClosed C) : IsClosed (K + C) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hlim
  choose k hk c hc hkc using hu
  obtain ⟨k₀, hk₀, φ, hφ_mono, hk_lim⟩ := hK.isSeqCompact hk
  have hc_lim : Filter.Tendsto (fun n => c (φ n)) Filter.atTop (nhds (x - k₀)) := by
    have hsub : (fun n => c (φ n)) = fun n => u (φ n) - k (φ n) := by
      funext n; exact eq_sub_of_add_eq' (hkc (φ n))
    rw [hsub]
    exact (hlim.comp hφ_mono.tendsto_atTop).sub hk_lim
  have hc₀ : x - k₀ ∈ C := hC.isSeqClosed (fun n => hc (φ n)) hc_lim
  exact ⟨k₀, hk₀, x - k₀, hc₀, by abel_nf⟩

/-- **Hyperplane Separation: Price Bounds to a Single `w`-Uniform Tour Cover (Proposition `prop:test`(b)):**
Given a connected multigraph `G`, an even-subgraph probability distribution `μ` on `G.coset ∅`,
and a target `w : ℚ` such that for EVERY nonnegative price vector `c : E → ℝ` there exists a
deterministic completion `D : Finset E → Finset E` (disjoint from `A`, making `A ∪ D A` spanning
connected) with expected price `E_μ[c · (1_A + 2 · 1_{D A})] ≤ w · ∑_e c_e`:
there exists a SINGLE finite-support probability distribution `(Ω, p, A_ω, D_ω)` of tours
`W ω = 1_{A_ω} + 2 · 1_{D_ω}` with multiplicities in `{0, 1, 2}`, exact marginal law `μ` on
`A_ω`, and expected edge load `E[W_e] ≤ w` for EVERY edge `e : E`. -/
theorem price_bound_to_uniform_tour_cover (G : Multigraph V E) (hconn : G.Connected)
    (μ : Finset E → ℚ) (hμ : IsEvenProbDist G μ) (w : ℚ)
    (hprice : ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
      ∃ D : Finset E → Finset E,
        (∀ A ∈ G.coset ∅, Disjoint (D A) A ∧ (G.toSimpleGraph (A ∪ D A)).Preconnected) ∧
        ∑ A ∈ G.coset ∅, (μ A : ℝ) * ∑ e : E, c e * (completionMult A (D A) e : ℝ) ≤
          (w : ℝ) * ∑ e : E, c e) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (Aω Dω : Ω → Finset E),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, Aω ω ∈ G.coset ∅ ∧ Disjoint (Dω ω) (Aω ω) ∧
        IsTour G (completionMult (Aω ω) (Dω ω)) ∧
        ∀ e : E, completionMult (Aω ω) (Dω ω) e ≤ 2) ∧
      (∀ A ∈ G.coset ∅, ∑ ω ∈ Finset.univ.filter (fun ω => Aω ω = A), p ω = (μ A : ℝ)) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (completionMult (Aω ω) (Dω ω) e : ℝ) ≤ (w : ℝ)) := by
  -- Finite type of valid deterministic completion maps on G.coset ∅
  let ValidMap := {f : {A : Finset E // A ∈ G.coset ∅} → Finset E //
    ∀ A, Disjoint (f A) A.1 ∧ (G.toSimpleGraph (A.1 ∪ f A)).Preconnected}
  -- Mean load vector y(f) : E → ℝ
  let y : ValidMap → (E → ℝ) := fun f e =>
    ∑ A : {A : Finset E // A ∈ G.coset ∅}, (μ A.1 : ℝ) * (completionMult A.1 (f.1 A) e : ℝ)
  let K : Set (E → ℝ) := convexHull ℝ (Set.range y)
  let Orth : Set (E → ℝ) := {z : E → ℝ | ∀ e : E, 0 ≤ z e}
  have hK_compact : IsCompact K := (Set.finite_range y).isCompact_convexHull ℝ
  have hK_convex : Convex ℝ K := convex_convexHull ℝ _
  have hOrth_closed : IsClosed Orth := by
    have heq : Orth = ⋂ e : E, {z : E → ℝ | 0 ≤ z e} := by ext z; simp [Orth]
    rw [heq]
    exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
  have hOrth_convex : Convex ℝ Orth := by
    intro x hx y' hy' a b ha hb _ e
    exact add_nonneg (mul_nonneg ha (hx e)) (mul_nonneg hb (hy' e))
  have hKO_closed : IsClosed (K + Orth) := isClosed_add_of_isCompact_isClosed hK_compact hOrth_closed
  have hKO_convex : Convex ℝ (K + Orth) := hK_convex.add hOrth_convex
  -- Show the constant target vector (fun _ => (w : ℝ)) belongs to K + Orth
  have hw_mem : (fun _ : E => (w : ℝ)) ∈ K + Orth := by
    by_contra hnot
    obtain ⟨L, u, hLu_lt, hLu_gt⟩ :=
      geometric_hahn_banach_point_closed hKO_convex hKO_closed hnot
    -- Extract edge prices c e := L (Pi.single e 1)
    let c : E → ℝ := fun e => L (Pi.single e 1)
    have hL_eq : ∀ z : E → ℝ, L z = ∑ e : E, c e * z e := by
      intro z
      have hdecomp : z = ∑ e : E, z e • Pi.single e (1 : ℝ) := by
        ext e'; simp [Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    -- First show ValidMap is nonempty (since G is connected, D A = univ \ A works)
    have hValid_ne : Nonempty ValidMap := by
      refine ⟨⟨fun A => Finset.univ \ A.1, fun A => ⟨Finset.sdiff_disjoint, ?_⟩⟩⟩
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ A.1)]
      exact hconn
    obtain ⟨f₀⟩ := hValid_ne
    have hy₀_mem : y f₀ ∈ K := subset_convexHull ℝ _ ⟨f₀, rfl⟩
    -- Nonnegativity of c e from the orthant ray y f₀ + t • single e 1 ∈ K + Orth
    have hc_nonneg : ∀ e : E, 0 ≤ c e := by
      intro e
      by_contra hneg
      push Not at hneg
      let t : ℝ := (|u| + |L (y f₀)| + 1) / (-c e)
      have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
      have horth : t • Pi.single e (1 : ℝ) ∈ Orth := by
        intro e'
        by_cases he : e' = e
        · subst he; simp [ht_pos.le]
        · simp [he]
      have hmem : y f₀ + t • Pi.single e (1 : ℝ) ∈ K + Orth :=
        Set.add_mem_add hy₀_mem horth
      have hgt := hLu_gt _ hmem
      rw [map_add, map_smul, smul_eq_mul] at hgt
      have hcalc : t * c e = -(|u| + |L (y f₀)| + 1) := by
        have hne0 : c e ≠ 0 := ne_of_lt hneg
        dsimp only [t]
        field_simp [hne0]
      have habs1 : u ≥ -|u| := neg_abs_le u
      have habs2 : L (y f₀) ≤ |L (y f₀)| := le_abs_self _
      linarith
    -- Apply hprice to c to get a valid completion map f ∈ ValidMap contradicting hLu_lt / hLu_gt
    obtain ⟨D, hD_valid, hD_bound⟩ := hprice c hc_nonneg
    let f : ValidMap := ⟨fun A => D A.1, fun A => hD_valid A.1 A.2⟩
    have hyf_mem : y f ∈ K + Orth := by
      refine ⟨y f, subset_convexHull ℝ _ ⟨f, rfl⟩, 0, fun _ => le_rfl, add_zero _⟩
    have hstrict : L (fun _ => (w : ℝ)) < L (y f) := hLu_lt.trans (hLu_gt _ hyf_mem)
    rw [hL_eq, hL_eq] at hstrict
    have hLw : ∑ e : E, c e * (w : ℝ) = (w : ℝ) * ∑ e : E, c e := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => mul_comm _ _
    have hLyf : ∑ e : E, c e * y f e =
        ∑ A ∈ G.coset ∅, (μ A : ℝ) * ∑ e : E, c e * (completionMult A (D A) e : ℝ) := by
      calc ∑ e : E, c e * y f e
          = ∑ e : E, ∑ A : {A : Finset E // A ∈ G.coset ∅},
              c e * ((μ A.1 : ℝ) * (completionMult A.1 (D A.1) e : ℝ)) := by
            refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]
        _ = ∑ A : {A : Finset E // A ∈ G.coset ∅},
              ∑ e : E, c e * ((μ A.1 : ℝ) * (completionMult A.1 (D A.1) e : ℝ)) := Finset.sum_comm
        _ = ∑ A : {A : Finset E // A ∈ G.coset ∅},
              (μ A.1 : ℝ) * ∑ e : E, c e * (completionMult A.1 (D A.1) e : ℝ) := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by ring
        _ = ∑ A ∈ G.coset ∅, (μ A : ℝ) * ∑ e : E, c e * (completionMult A (D A) e : ℝ) := by
            exact Finset.sum_coe_sort (G.coset ∅) (fun A => (μ A : ℝ) * ∑ e : E, c e * (completionMult A (D A) e : ℝ))
    rw [hLw, hLyf] at hstrict
    linarith
  -- Extract y* ∈ K with y* ≤ w
  rcases hw_mem with ⟨yStar, hyStar_K, z, hz_orth, hyz⟩
  have hyStar_le : ∀ e : E, yStar e ≤ (w : ℝ) := by
    intro e
    have h := congrFun hyz e
    dsimp at h
    linarith [hz_orth e]
  -- Express yStar as a finite convex combination of points y(f_i) using convexHull_range_eq_exists_affineCombination
  dsimp only [K] at hyStar_K
  rw [convexHull_range_eq_exists_affineCombination] at hyStar_K
  rcases hyStar_K with ⟨s, lam, hlam_nonneg, hlam_sum, haff⟩
  have hsum_y : ∑ f ∈ s, lam f • y f = yStar := by
    rw [← haff, Finset.affineCombination_eq_linear_combination s y lam hlam_sum]
  -- Build the finite product sample space Ω = (Fin s.card) × (Fin (G.coset ∅).card)
  let eqF : Fin s.card ≃ {f // f ∈ s} := (Fintype.equivOfCardEq (by simp)).symm
  let eqA : Fin (G.coset ∅).card ≃ {A // A ∈ G.coset ∅} := (Fintype.equivOfCardEq (by simp)).symm
  refine ⟨Fin s.card × Fin (G.coset ∅).card, inferInstance,
    fun ω => lam (eqF ω.1).1 * (μ (eqA ω.2).1 : ℝ),
    fun ω => (eqA ω.2).1,
    fun ω => (eqF ω.1).1.1 (eqA ω.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    exact mul_nonneg (hlam_nonneg _ (eqF ω.1).2) (Rat.cast_nonneg.mpr (hμ.1 _ (eqA ω.2).2))
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin s.card,
        ∑ j : Fin (G.coset ∅).card, lam (eqF i).1 * (μ (eqA j).1 : ℝ) = lam (eqF i).1 := by
      intro i
      rw [← Finset.mul_sum]
      have hμ_sum : ∑ j : Fin (G.coset ∅).card, (μ (eqA j).1 : ℝ) = 1 := by
        rw [Equiv.sum_comp eqA (fun A : {A // A ∈ G.coset ∅} => (μ A.1 : ℝ)),
            Finset.sum_coe_sort (G.coset ∅) (fun A => (μ A : ℝ)), ← Rat.cast_sum, hμ.2, Rat.cast_one]
      rw [hμ_sum, mul_one]
    simp_rw [h1]
    rw [Equiv.sum_comp eqF (fun f : {f // f ∈ s} => lam f.1), Finset.sum_coe_sort s lam]
    exact hlam_sum
  · intro ω
    have hvalid := (eqF ω.1).1.2 (eqA ω.2)
    have htour := completionMult_isTour (eqA ω.2).2 hvalid.1 hvalid.2
    exact ⟨(eqA ω.2).2, hvalid.1, htour.1, htour.2⟩
  · intro A hA
    let j₀ : Fin (G.coset ∅).card := eqA.symm ⟨A, hA⟩
    have hfilt : Finset.univ.filter (fun ω : Fin s.card × Fin (G.coset ∅).card => (eqA ω.2).1 = A) =
        Finset.univ.image (fun i : Fin s.card => (i, j₀)) := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · intro hj
        refine ⟨i, rfl, ?_⟩
        apply eqA.injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext hj.symm
      · rintro ⟨i', rfl, rfl⟩
        simp [j₀]
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    have hj₀ : (eqA j₀).1 = A := by simp [j₀]
    simp_rw [hj₀, ← Finset.sum_mul]
    rw [Equiv.sum_comp eqF (fun f : {f // f ∈ s} => lam f.1), Finset.sum_coe_sort s lam, hlam_sum,
        one_mul]
  · intro e
    rw [Fintype.sum_prod_type]
    have heq : ∑ i : Fin s.card, ∑ j : Fin (G.coset ∅).card,
          lam (eqF i).1 * (μ (eqA j).1 : ℝ) *
            (completionMult (eqA j).1 ((eqF i).1.1 (eqA j)) e : ℝ) = yStar e := by
      have hinner : ∀ i : Fin s.card,
          ∑ j : Fin (G.coset ∅).card,
            lam (eqF i).1 * (μ (eqA j).1 : ℝ) *
              (completionMult (eqA j).1 ((eqF i).1.1 (eqA j)) e : ℝ) =
          lam (eqF i).1 * y (eqF i).1 e := by
        intro i
        have hrew : ∀ j : Fin (G.coset ∅).card,
            lam (eqF i).1 * (μ (eqA j).1 : ℝ) *
              (completionMult (eqA j).1 ((eqF i).1.1 (eqA j)) e : ℝ) =
            lam (eqF i).1 * ((μ (eqA j).1 : ℝ) *
              (completionMult (eqA j).1 ((eqF i).1.1 (eqA j)) e : ℝ)) := fun _ => mul_assoc _ _ _
        simp_rw [hrew, ← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp eqA
          (fun A : {A // A ∈ G.coset ∅} => (μ A.1 : ℝ) * (completionMult A.1 ((eqF i).1.1 A) e : ℝ))
      simp_rw [hinner]
      rw [Equiv.sum_comp eqF (fun f : {f // f ∈ s} => lam f.1 * y f.1 e),
          Finset.sum_coe_sort s (fun f => lam f * y f e)]
      have hfun := congrFun hsum_y e
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hfun
    rw [heq]
    exact hyStar_le e

/-- Product-sum identity for independent Bernoulli flips over `ℝ`. -/
lemma sum_bool_prod_eq_prod_add_real (f : E → Bool → ℝ) :
    ∑ b : E → Bool, ∏ e : E, f e (b e) = ∏ e : E, (f e true + f e false) := by
  rw [← Fintype.prod_sum (fun e b => f e b)]
  refine Finset.prod_congr rfl fun e _ => by simp

lemma sum_bool_bernoulli_eq_one_real (q : E → ℝ) :
    ∑ b : E → Bool, ∏ e : E, (if b e then q e else 1 - q e) = 1 := by
  rw [sum_bool_prod_eq_prod_add_real (fun e b => if b then q e else 1 - q e)]
  refine Finset.prod_eq_one fun e _ => by simp

lemma sum_bool_ite_prod_eq_real (q : E → ℝ) (e₀ : E) :
    ∑ b : E → Bool, (if b e₀ then (∏ e : E, if b e then q e else 1 - q e) else 0) = q e₀ := by
  let f : E → Bool → ℝ := fun e b =>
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
  rw [sum_bool_prod_eq_prod_add_real, Finset.prod_eq_single e₀]
  · simp [f]
  · intro e _ he; simp [f, he]
  · intro h; exact absurd (Finset.mem_univ e₀) h

omit [Fintype V] in
/-- **Real-Weight Exact Multiplicity-2 Padding Lemma:**
Given any finite-support real probability distribution of tours `W` of `G` with edge
multiplicities `W e ∈ {0, 1, 2}` and expected loads `E[W_e] ≤ α` for some target `α ≤ 1`,
there exists a finite-support real probability distribution of tours `W'` of `G` with
`W' e ∈ {0, 1, 2}` and **exact** expected load `E[W'_e] = α` for every edge `e : E`. -/
theorem exact_alpha_padding_mult_le_two_real (G : Multigraph V E)
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (W : Ω → E → ℕ) (hTour : ∀ ω, IsTour G (W ω)) (hW_le : ∀ ω e, W ω e ≤ 2)
    (α : ℝ) (hα_le_one : α ≤ 1)
    (hmean : ∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) ≤ α) :
    ∃ (p' : Ω × (E → Bool) → ℝ) (W' : Ω × (E → Bool) → E → ℕ),
      (∀ ω', 0 ≤ p' ω') ∧
      (∑ ω' : Ω × (E → Bool), p' ω' = 1) ∧
      (∀ ω', IsTour G (W' ω')) ∧
      (∀ ω' e, W' ω' e ≤ 2) ∧
      (∀ e : E, ∑ ω' : Ω × (E → Bool), p' ω' * (W' ω' e : ℝ) = α) := by
  let μ : E → ℝ := fun e => ∑ ω : Ω, p ω * (W ω e : ℝ)
  let z : E → ℝ := fun e => ∑ ω ∈ Finset.univ.filter (fun ω => W ω e = 0), p ω
  let q : E → ℝ := fun e => if z e = 0 then 0 else (α - μ e) / (2 * z e)
  have hz_nonneg : ∀ e, 0 ≤ z e := fun e => Finset.sum_nonneg fun ω _ => hp_nonneg ω
  have hmean_ge_one : ∀ e, (1 : ℝ) ≤ μ e + 2 * z e := by
    intro e
    have hid : μ e + 2 * z e = 2 - ∑ ω ∈ Finset.univ.filter (fun ω => W ω e = 1), p ω := by
      dsimp only [μ, z]
      rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hpt : ∀ ω : Ω,
          p ω * (W ω e : ℝ) + 2 * (if W ω e = 0 then p ω else 0) =
            2 * p ω - (if W ω e = 1 then p ω else 0) := by
        intro ω
        have hle := hW_le ω e
        generalize hval : W ω e = v at hle ⊢
        interval_cases v <;> simp <;> ring
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]
    have hpr1 : ∑ ω ∈ Finset.univ.filter (fun ω => W ω e = 1), p ω ≤ 1 := by
      calc ∑ ω ∈ Finset.univ.filter (fun ω => W ω e = 1), p ω
          ≤ ∑ ω : Ω, p ω := Finset.sum_le_univ_sum_of_nonneg hp_nonneg
        _ = 1 := hp_sum
    linarith
  have hq_bounds : ∀ e, 0 ≤ q e ∧ q e ≤ 1 := by
    intro e
    dsimp only [q]
    split_ifs with hz0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hz_pos : 0 < z e := lt_of_le_of_ne (hz_nonneg e) (Ne.symm hz0)
      have hnum_nonneg : 0 ≤ α - μ e := sub_nonneg.mpr (hmean e)
      have hnum_le : α - μ e ≤ 2 * z e := by linarith [hmean_ge_one e]
      exact ⟨div_nonneg hnum_nonneg (by linarith), (div_le_one (by linarith)).mpr hnum_le⟩
  let p' : Ω × (E → Bool) → ℝ := fun ω' =>
    p ω'.1 * ∏ e : E, if ω'.2 e then q e else 1 - q e
  let W' : Ω × (E → Bool) → E → ℕ := fun ω' e =>
    if W ω'.1 e = 0 ∧ ω'.2 e then 2 else W ω'.1 e
  refine ⟨p', W', ?_, ?_, ?_, ?_, ?_⟩
  · intro ω'
    refine mul_nonneg (hp_nonneg ω'.1) (Finset.prod_nonneg fun e _ => ?_)
    split_ifs
    · exact (hq_bounds e).1
    · linarith [(hq_bounds e).2]
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ ω : Ω, ∑ b : E → Bool, p' (ω, b) = p ω := fun ω => by
      dsimp only [p']
      rw [← Finset.mul_sum, sum_bool_bernoulli_eq_one_real, mul_one]
    simp_rw [hinner]
    exact hp_sum
  · intro ω'; exact (pad_unused_edges_isTour G (W ω'.1) (hTour ω'.1) (hW_le ω'.1) ω'.2).1
  · intro ω' e; exact (pad_unused_edges_isTour G (W ω'.1) (hTour ω'.1) (hW_le ω'.1) ω'.2).2 e
  · intro e
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ ω : Ω,
        ∑ b : E → Bool, p' (ω, b) * (W' (ω, b) e : ℝ) =
        p ω * (W ω e : ℝ) + (if W ω e = 0 then p ω * (2 * q e) else 0) := by
      intro ω
      have hterm : ∀ b : E → Bool,
          p' (ω, b) * (W' (ω, b) e : ℝ) =
          p ω * (W ω e : ℝ) * (∏ e' : E, if b e' then q e' else 1 - q e') +
          (if W ω e = 0 then 2 * p ω * (if b e then (∏ e' : E, if b e' then q e' else 1 - q e') else 0)
           else 0) := by
        intro b
        dsimp only [p', W']
        by_cases hw0 : W ω e = 0 <;> by_cases hb : b e = true <;> simp [hw0, hb] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_bool_bernoulli_eq_one_real,
        mul_one]
      congr 1
      by_cases hw0 : W ω e = 0
      · simp only [hw0, ↓reduceIte, ← Finset.mul_sum, sum_bool_ite_prod_eq_real]
        ring
      · simp [hw0]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hz_term : ∑ ω : Ω, (if W ω e = 0 then p ω * (2 * q e) else 0) = z e * (2 * q e) := by
      rw [← Finset.sum_filter, ← Finset.sum_mul]
    rw [hz_term]
    change μ e + z e * (2 * q e) = α
    by_cases hz0 : z e = 0
    · have hge : (1 : ℝ) ≤ μ e := by linarith [hmean_ge_one e]
      have hle : μ e ≤ α := hmean e
      have hα1 : α = 1 := le_antisymm hα_le_one (hge.trans hle)
      have hμ1 : μ e = 1 := le_antisymm (hle.trans hα_le_one) hge
      rw [hz0, zero_mul, add_zero, hμ1, hα1]
    · dsimp only [q]
      rw [ite_eq_right_iff.mpr fun h => absurd h hz0]
      field_simp [hz0]
      ring

end KruskalAndPartitionTest

/-! ## Section 5: Rooted Block Condition `(R)` and Main Block-Gluing Interface Theorem -/

section MainBlockGluingTheorem

/-- **Local Rooted Block Condition `(R)` at Parameter `w`:**
A rooted block `(B, r)` satisfies condition `(R)` at parameter `w : ℚ` if it carries an even
subgraph probability distribution `μ` on `B.coset ∅` such that:
1. Every edge of `B` has exact uniform marginal `1/2` (equivalently, at every cubic vertex
   including the root `r`, the three incident edges carry the exact uniform `(1/4, 1/4, 1/4, 1/4)`
   parity distribution on the four even subsets);
2. **Unrooted partition inequality:** for every connected partition `π : V → I` of `B` with at
   least `2` parts, `L_μ(π) ≤ w · |δ_B π|`;
3. **Rooted cap partition inequality (`eq:rooted`):** for every connected partition `π : V → I`
   of `B` keeping `{r}` as a singleton part (`∀ x, π x = π r ↔ x = r`) with at least `2` inner
   parts (`3 ≤ Fintype.card I`), `w · |δ_B π| - L_μ(π) ≥ 3w - 2`. -/
def RootedBlockCondition.{u} {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (B : Multigraph V E) (r : V) (w : ℚ) : Prop :=
  ∃ μ : Finset E → ℚ,
    IsEvenProbDist B μ ∧
    HasUniformHalfMarginals B μ ∧
    (∀ {I : Type u} [Fintype I] [DecidableEq I] (π : V → I),
      2 ≤ Fintype.card I → IsConnectedPartition B π →
      ∑ A ∈ B.coset ∅, μ A * ((B.quotientGraph π).ell (B.projEdges π A) : ℚ) ≤
        w * (Fintype.card (B.crossEdge π) : ℚ)) ∧
    (∀ {I : Type u} [Fintype I] [DecidableEq I] (π : V → I),
      3 ≤ Fintype.card I → IsConnectedPartition B π → (∀ x : V, π x = π r ↔ x = r) →
      3 * w - 2 ≤
        w * (Fintype.card (B.crossEdge π) : ℚ) -
          ∑ A ∈ B.coset ∅, μ A * ((B.quotientGraph π).ell (B.projEdges π A) : ℚ))

/-- Extend a partition `π_in : delVert r → J` of `B - r` to a partition of `B` by adding the
singleton cap part `{r}` mapped to `none`. -/
noncomputable def extendRootPartition {V J : Type*} (r : V) (π_in : delVert r → J) (x : V) :
    Option J :=
  if h : x = r then none else some (π_in ⟨x, h⟩)

/-- If `π_in` is a connected partition of `B - r`, then `extendRootPartition r π_in` is a
connected partition of `B` keeping `{r}` as a singleton part. -/
lemma extendRootPartition_isConnectedPartition {V E J : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [DecidableEq J]
    (B : Multigraph V E) (r : V) (π_in : delVert r → J)
    (hconn : IsConnectedPartition (B.deleteVertex r) π_in) :
    IsConnectedPartition B (extendRootPartition r π_in) ∧
    (∀ x : V, extendRootPartition r π_in x = extendRootPartition r π_in r ↔ x = r) := by
  have hcap : ∀ x : V, extendRootPartition r π_in x = extendRootPartition r π_in r ↔ x = r := by
    intro x
    unfold extendRootPartition
    by_cases hx : x = r <;> simp [hx]
  refine ⟨⟨?_, ?_⟩, hcap⟩
  · intro o
    cases o with
    | none => exact ⟨r, by simp [extendRootPartition]⟩
    | some j =>
      obtain ⟨⟨v, hv⟩, hvj⟩ := hconn.1 j
      exact ⟨v, by simp [extendRootPartition, hv, hvj]⟩
  · intro x y hxy
    by_cases hx : x = r
    · have hy : y = r := (hcap y).mp (hx ▸ hxy.symm)
      rw [hx, hy]
    · have hy : y ≠ r := fun h => hx ((hcap x).mp (hxy.trans (by rw [h])))
      have hpin : π_in ⟨x, hx⟩ = π_in ⟨y, hy⟩ := by
        unfold extendRootPartition at hxy
        simp only [hx, hy, ↓reduceDIte, Option.some.injEq] at hxy
        exact hxy
      obtain ⟨w⟩ := hconn.2 ⟨x, hx⟩ ⟨y, hy⟩ hpin
      have hwalk : ∀ {a b : delVert r},
          ((B.deleteVertex r).toSimpleGraph ((B.deleteVertex r).internalEdges π_in)).Walk a b →
          (B.toSimpleGraph (B.internalEdges (extendRootPartition r π_in))).Reachable a.1 b.1 := by
        intro a b w'
        induction w' with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hadj rest ih =>
          rcases hadj with ⟨e, he, hab⟩
          have he_int : e.1 ∈ B.internalEdges (extendRootPartition r π_in) := by
            simp only [internalEdges, mem_filter, mem_univ, true_and] at he ⊢
            unfold extendRootPartition
            simp only [e.2.1, e.2.2, ↓reduceDIte, Option.some.injEq]
            exact he
          have hadjB : (B.toSimpleGraph (B.internalEdges (extendRootPartition r π_in))).Adj a.1 b.1 := by
            refine ⟨e.1, he_int, ?_⟩
            rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
          exact hadjB.reachable.trans ih
      exact hwalk w

/-- From `RootedBlockCondition B r w`, the Blackboard Cap Identity (`cap_identity_budget_equiv`)
and Kruskal completion immediately yield BOTH:
1. the unrooted Kruskal price bound on `B`, AND
2. the rooted inner Kruskal price bound on `B - r`! -/
theorem rooted_block_kruskal_bounds.{u} {V E : Type u} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (B : Multigraph V E) (r : V) (hreg : IsRegular B 3) (h3 : IsKEdgeConnected B 3)
    {w : ℚ} (hw : (2 : ℚ) / 3 ≤ w) (hR : RootedBlockCondition B r w) :
    ∃ μ : Finset E → ℚ,
      IsEvenProbDist B μ ∧
      HasUniformHalfMarginals B μ ∧
      (∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
        ∃ D : Finset E → Finset E,
          (∀ A ∈ B.coset ∅, Disjoint (D A) A ∧ (B.toSimpleGraph (A ∪ D A)).Preconnected) ∧
          ∑ A ∈ B.coset ∅, (μ A : ℝ) * ∑ e : E, c e * (completionMult A (D A) e : ℝ) ≤
            (w : ℝ) * ∑ e : E, c e) ∧
      (∀ c : B.delEdge r → ℝ, (∀ e, 0 ≤ c e) →
        ∃ D_in : Finset E → Finset (B.delEdge r),
          (∀ A ∈ B.coset ∅,
            Disjoint (D_in A) (B.restrictDel r A) ∧
            ((B.deleteVertex r).toSimpleGraph (B.restrictDel r A ∪ D_in A)).Preconnected) ∧
          ∑ A ∈ B.coset ∅, (μ A : ℝ) *
              ∑ e : B.delEdge r, c e * (completionMult (B.restrictDel r A) (D_in A) e : ℝ) ≤
            (w : ℝ) * ∑ e : B.delEdge r, c e) := by
  obtain ⟨μ, hμ, hhalf, hunroot, hrooted⟩ := hR
  have : Nonempty V := ⟨r⟩
  have hother : ∃ x : V, x ≠ r := exists_ne_of_regular_three hreg r
  have ⟨x₀, hx₀⟩ := hother
  have : Nonempty (delVert r) := ⟨⟨x₀, hx₀⟩⟩
  have hconnB : B.Connected := three_edge_connected_connected h3
  have hconnDel : (B.deleteVertex r).Connected :=
    deleteVertex_connected_of_three_edge_connected_cubic hreg h3 r
  refine ⟨μ, hμ, hhalf, ?_, ?_⟩
  · -- Unrooted Kruskal price bound on B
    intro c hc
    refine ⟨fun A => kruskalCompletion B A c,
      fun A _ => ⟨kruskalCompletion_disjoint B A c, kruskalCompletion_connected hconnB A c⟩, ?_⟩
    have h := kruskal_price_bound B hconnB
      (Ω := {A : Finset E // A ∈ B.coset ∅})
      (p := fun A => μ A.1)
      (fun A => hμ.1 A.1 A.2)
      (by rw [Finset.sum_coe_sort (B.coset ∅) μ]; exact hμ.2)
      (X := fun A => A.1)
      w
      (fun e => by
        have hrew : ∑ A ∈ Finset.univ.filter (fun A : {A : Finset E // A ∈ B.coset ∅} => e ∈ A.1),
            μ A.1 = ∑ A ∈ (B.coset ∅).filter (fun A => e ∈ A), μ A := by
          rw [Finset.sum_filter, Finset.sum_coe_sort (B.coset ∅) (fun A => if e ∈ A then μ A else 0),
              Finset.sum_filter]
        rw [hrew, hhalf e]; linarith)
      (fun {I} _ _ π h2 hcp => by
        rw [Finset.sum_coe_sort (B.coset ∅) (fun A => μ A * ((B.quotientGraph π).ell (B.projEdges π A) : ℚ))]
        exact hunroot π h2 hcp)
      c hc
    have hrew_sum : (∑ ω : {A : Finset E // A ∈ B.coset ∅},
          (μ ω.1 : ℝ) * ∑ e : E, c e * (completionMult ω.1 (kruskalCompletion B ω.1 c) e : ℝ)) =
        ∑ A ∈ B.coset ∅, (μ A : ℝ) * ∑ e : E, c e * (completionMult A (kruskalCompletion B A c) e : ℝ) :=
      Finset.sum_coe_sort (B.coset ∅) (fun A => (μ A : ℝ) * ∑ e : E, c e * (completionMult A (kruskalCompletion B A c) e : ℝ))
    rwa [hrew_sum] at h
  · -- Rooted inner Kruskal price bound on B - r via cap_identity_budget_equiv
    intro c hc
    refine ⟨fun A => kruskalCompletion (B.deleteVertex r) (B.restrictDel r A) c,
      fun A _ => ⟨kruskalCompletion_disjoint (B.deleteVertex r) (B.restrictDel r A) c,
        kruskalCompletion_connected hconnDel (B.restrictDel r A) c⟩, ?_⟩
    have h := kruskal_price_bound (B.deleteVertex r) hconnDel
      (Ω := {A : Finset E // A ∈ B.coset ∅})
      (p := fun A => μ A.1)
      (fun A => hμ.1 A.1 A.2)
      (by rw [Finset.sum_coe_sort (B.coset ∅) μ]; exact hμ.2)
      (X := fun A => B.restrictDel r A.1)
      w
      (fun e => by
        have hrew : ∑ A ∈ Finset.univ.filter
            (fun A : {A : Finset E // A ∈ B.coset ∅} => e ∈ B.restrictDel r A.1), μ A.1 =
            ∑ A ∈ (B.coset ∅).filter (fun A => e.1 ∈ A), μ A := by
          rw [Finset.sum_filter,
              Finset.sum_coe_sort (B.coset ∅) (fun A => if e ∈ B.restrictDel r A then μ A else 0),
              Finset.sum_filter]
          refine Finset.sum_congr rfl fun A _ => by simp [restrictDel]
        rw [hrew, hhalf e.1]; linarith)
      (fun {J} _ _ π_in h2 hcp_in => by
        -- Extend π_in to π = extendRootPartition r π_in on B
        let π := extendRootPartition r π_in
        have ⟨hcp, hcap⟩ := extendRootPartition_isConnectedPartition B r π_in hcp_in
        have hcard3 : 3 ≤ Fintype.card (Option J) := by rw [Fintype.card_option]; omega
        have hroot_ineq := hrooted π hcard3 hcp hcap
        have hcap_equiv := (B.cap_identity_budget_equiv r hother (hreg r) π hcap μ hμ.2 w).mpr hroot_ineq
        -- Relate ((B.quotientGraph π).deleteVertex (π r)) to ((B.deleteVertex r).quotientGraph π_in)
        have hπr : π r = none := by simp [π, extendRootPartition]
        -- Build vertex & edge equivalences!
        let eV : delVert (π r) ≃ J :=
          { toFun := fun o => Option.get o.1 (Option.isSome_iff_ne_none.mpr (hπr ▸ o.2))
            invFun := fun j => ⟨some j, by rw [hπr]; simp⟩
            left_inv := fun ⟨o, ho⟩ => by
              cases o with
              | none => exact absurd hπr.symm ho
              | some j => rfl
            right_inv := fun j => rfl }
        let eE : (B.quotientGraph π).delEdge (π r) ≃ (B.deleteVertex r).crossEdge π_in :=
          { toFun := fun e =>
              have hu : B.u e.1.1 ≠ r := fun h => e.2.1 ((hcap (B.u e.1.1)).mpr h)
              have hv : B.v e.1.1 ≠ r := fun h => e.2.2 ((hcap (B.v e.1.1)).mpr h)
              ⟨⟨e.1.1, ⟨hu, hv⟩⟩, fun heq => e.1.2 (by
                change extendRootPartition r π_in (B.u e.1.1) = extendRootPartition r π_in (B.v e.1.1)
                dsimp only [extendRootPartition]
                split_ifs <;> first | contradiction | exact congrArg some heq)⟩
            invFun := fun e =>
              have hne : π (B.u e.1.1) ≠ π (B.v e.1.1) := by
                change extendRootPartition r π_in (B.u e.1.1) ≠ extendRootPartition r π_in (B.v e.1.1)
                have hu := e.1.2.1; have hv := e.1.2.2
                dsimp only [extendRootPartition]
                split_ifs <;> first | contradiction | exact fun h => e.2 (Option.some.inj h)
              ⟨⟨e.1.1, hne⟩,
                ⟨fun h => e.1.2.1 ((hcap (B.u e.1.1)).mp h),
                 fun h => e.1.2.2 ((hcap (B.v e.1.1)).mp h)⟩⟩
            left_inv := fun ⟨⟨e, h1⟩, h2⟩ => rfl
            right_inv := fun ⟨⟨e, h1⟩, h2⟩ => rfl }
        have hcard_eq : Fintype.card ((B.quotientGraph π).delEdge (π r)) =
            Fintype.card ((B.deleteVertex r).crossEdge π_in) := Fintype.card_congr eE
        have hell_eq : ∀ A : Finset E,
            ((B.quotientGraph π).deleteVertex (π r)).ell
              ((B.quotientGraph π).restrictDel (π r) (B.projEdges π A)) =
            ((B.deleteVertex r).quotientGraph π_in).ell
              ((B.deleteVertex r).projEdges π_in (B.restrictDel r A)) := by
          intro A
          have hke := kappa_eq_of_equiv
            ((B.quotientGraph π).deleteVertex (π r))
            ((B.deleteVertex r).quotientGraph π_in)
            eV eE
            (fun e => by
              have hu : B.u e.1.1 ≠ r := fun h => e.2.1 ((hcap (B.u e.1.1)).mpr h)
              change Option.get (extendRootPartition r π_in (B.u e.1.1)) _ = π_in ⟨B.u e.1.1, hu⟩
              simp [extendRootPartition, hu])
            (fun e => by
              have hv : B.v e.1.1 ≠ r := fun h => e.2.2 ((hcap (B.v e.1.1)).mpr h)
              change Option.get (extendRootPartition r π_in (B.v e.1.1)) _ = π_in ⟨B.v e.1.1, hv⟩
              simp [extendRootPartition, hv])
            ((B.quotientGraph π).restrictDel (π r) (B.projEdges π A))
            ((B.deleteVertex r).projEdges π_in (B.restrictDel r A))
            (fun e => by simp [restrictDel, projEdges, eE])
          unfold ell
          rw [hke.1, hke.2]
        rw [Finset.sum_coe_sort (B.coset ∅) (fun A => μ A * (((B.deleteVertex r).quotientGraph π_in).ell ((B.deleteVertex r).projEdges π_in (B.restrictDel r A)) : ℚ))]
        simpa [hell_eq, hcard_eq] using hcap_equiv)
      c hc
    have hrew_in : (∑ ω : {A : Finset E // A ∈ B.coset ∅},
          (μ ω.1 : ℝ) * ∑ e : B.delEdge r,
            c e * (completionMult (B.restrictDel r ω.1) (kruskalCompletion (B.deleteVertex r) (B.restrictDel r ω.1) c) e : ℝ)) =
        ∑ A ∈ B.coset ∅, (μ A : ℝ) * ∑ e : B.delEdge r,
            c e * (completionMult (B.restrictDel r A) (kruskalCompletion (B.deleteVertex r) (B.restrictDel r A) c) e : ℝ) :=
      Finset.sum_coe_sort (B.coset ∅) (fun A => (μ A : ℝ) * ∑ e : B.delEdge r,
            c e * (completionMult (B.restrictDel r A) (kruskalCompletion (B.deleteVertex r) (B.restrictDel r A) c) e : ℝ))
    rwa [hrew_in] at h

/-- **Contraction Connectivity Lifting Lemma:**
Suppose `S ⊆ V` is a proper 3-edge cut of `G` and `E_tot ⊆ E` is an edge subset such that:
1. Its projection onto `leftBlock G S` is spanning connected on `leftBlock G S`; AND
2. Its restriction to `(rightBlock G S).deleteVertex none` (i.e., inside `V \ S`) is spanning
   connected on `V \ S`.
Then `(V, E_tot)` is spanning connected on `G`! -/
lemma contraction_connected_lift {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (S : Finset V) (Etot : Finset E)
    (hL : ((leftBlock G S).toSimpleGraph (G.projEdges (leftProj S) Etot)).Preconnected)
    (hR : (((rightBlock G S).deleteVertex none).toSimpleGraph
      ((rightBlock G S).restrictDel none (G.projEdges (rightProj S) Etot))).Preconnected) :
    (G.toSimpleGraph Etot).Preconnected := by
  -- Helper 1: any two vertices in V \ S are reachable in (G, Etot)
  have hR_lift : ∀ {a b : V}, a ∉ S → b ∉ S → (G.toSimpleGraph Etot).Reachable a b := fun {a b} ha hb =>
    lift_reach_rightDel (hR ⟨some ⟨a, ha⟩, by simp⟩ ⟨some ⟨b, hb⟩, by simp⟩)
  -- Helper 2: any two vertices with the same leftProj S image are reachable in (G, Etot)
  have hfib : ∀ {a b : V}, leftProj S a = leftProj S b → (G.toSimpleGraph Etot).Reachable a b := by
    intro a b hab
    unfold leftProj at hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp only [ha, hb, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hab
      rw [hab]
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · exact hR_lift ha hb
  -- Lift any walk in leftBlock G S to (G, Etot)
  intro x y
  obtain ⟨w⟩ := hL (leftProj S x) (leftProj S y)
  have hlift : ∀ {p q : Option {v : V // v ∈ S}},
      ((leftBlock G S).toSimpleGraph (G.projEdges (leftProj S) Etot)).Walk p q →
      ∀ a b : V, leftProj S a = p → leftProj S b = q → (G.toSimpleGraph Etot).Reachable a b := by
    intro p q w'
    induction w' with
    | nil =>
      intro a b ha hb; exact hfib (ha.trans hb.symm)
    | @cons p₁ p₂ p₃ hadj rest ih =>
      intro a b ha hb
      rcases hadj with ⟨e, he, h12⟩
      have heE : e.1 ∈ Etot := (mem_filter.mp he).2
      have hadjG : (G.toSimpleGraph Etot).Adj (G.u e.1) (G.v e.1) :=
        ⟨e.1, heE, Or.inl ⟨rfl, rfl⟩⟩
      rcases h12 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact (hfib (ha.trans hu.symm)).trans (hadjG.reachable.trans (ih (G.v e.1) b hv hb))
      · exact (hfib (ha.trans hv.symm)).trans (hadjG.symm.reachable.trans (ih (G.u e.1) b hu hb))
  exact hlift w x y rfl rfl

/-- **Rooted Contraction Connectivity Lifting Lemma:**
When `r ∈ S` (`rTilde = some ⟨r, hr⟩` in `leftBlock G S`), if `E_in ⊆ E(G - r)` connects
`leftBlock G S - rTilde` AND connects `rightBlock G S - none`, then `E_in` connects `G - r`! -/
lemma contraction_connected_lift_rooted {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (S : Finset V) (r : V) (hr : r ∈ S)
    (Ein : Finset (G.delEdge r))
    (hL : (((leftBlock G S).deleteVertex (some ⟨r, hr⟩)).toSimpleGraph
      ((leftBlock G S).restrictDel (some ⟨r, hr⟩)
        (G.projEdges (leftProj S) (Ein.image Subtype.val)))).Preconnected)
    (hR : (((rightBlock G S).deleteVertex none).toSimpleGraph
      ((rightBlock G S).restrictDel none
        (G.projEdges (rightProj S) (Ein.image Subtype.val)))).Preconnected) :
    ((G.deleteVertex r).toSimpleGraph Ein).Preconnected := by
  let Etot : Finset E := Ein.image Subtype.val
  have hEtot_no_r : ∀ e ∈ Etot, G.u e ≠ r ∧ G.v e ≠ r := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
    exact e'.2
  -- Helper 1: any two vertices in V \ S (which are automatically ≠ r!) are reachable in (G - r, Ein)
  have hR_lift : ∀ {a b : delVert r}, a.1 ∉ S → b.1 ∉ S →
      ((G.deleteVertex r).toSimpleGraph Ein).Reachable a b := by
    intro a b ha hb
    obtain ⟨w⟩ := hR ⟨some ⟨a.1, ha⟩, by simp⟩ ⟨some ⟨b.1, hb⟩, by simp⟩
    have hwalk : ∀ {p q : delVert (none : Option {x : V // x ∉ S})},
        (((rightBlock G S).deleteVertex none).toSimpleGraph
          ((rightBlock G S).restrictDel none (G.projEdges (rightProj S) Etot))).Walk p q →
        ∀ (hp : (delNoneVal p).1 ≠ r) (hq : (delNoneVal q).1 ≠ r),
        ((G.deleteVertex r).toSimpleGraph Ein).Reachable ⟨(delNoneVal p).1, hp⟩ ⟨(delNoneVal q).1, hq⟩ := by
      intro p q w'
      induction w' with
      | nil => intro hp hq; exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj rest ih =>
        intro hx hy
        rcases hadj with ⟨e, he, hxy⟩
        have heE : e.1.1 ∈ Etot := (mem_filter.mp (mem_filter.mp he).2).2
        rcases Finset.mem_image.mp heE with ⟨e', he'Ein, he'val⟩
        have huS : G.u e.1.1 ∉ S := by
          have hne := e.2.1; simp only [rightBlock, quotientGraph, rightProj] at hne
          by_contra h; simp [h] at hne
        have hvS : G.v e.1.1 ∉ S := by
          have hne := e.2.2; simp only [rightBlock, quotientGraph, rightProj] at hne
          by_contra h; simp [h] at hne
        have hbu : (rightBlock G S).u e.1 = some ⟨G.u e.1.1, huS⟩ := by
          simp [rightBlock, quotientGraph, rightProj, huS]
        have hbv : (rightBlock G S).v e.1 = some ⟨G.v e.1.1, hvS⟩ := by
          simp [rightBlock, quotientGraph, rightProj, hvS]
        have hy_ne : (delNoneVal y).1 ≠ r := fun h => (delNoneVal y).2 (h ▸ hr)
        have hadjG : ((G.deleteVertex r).toSimpleGraph Ein).Adj
            ⟨(delNoneVal x).1, hx⟩ ⟨(delNoneVal y).1, hy_ne⟩ := by
          refine ⟨e', he'Ein, ?_⟩
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            have hx' : x.1 = some ⟨G.u e.1.1, huS⟩ := (congrArg Subtype.val h1).symm.trans hbu
            have hy' : y.1 = some ⟨G.v e.1.1, hvS⟩ := (congrArg Subtype.val h2).symm.trans hbv
            constructor <;> apply Subtype.ext
            · change G.u e'.1 = (delNoneVal x).1; rw [delNoneVal_eq_of_eq_some hx', he'val]
            · change G.v e'.1 = (delNoneVal y).1; rw [delNoneVal_eq_of_eq_some hy', he'val]
          · right
            have hy' : y.1 = some ⟨G.u e.1.1, huS⟩ := (congrArg Subtype.val h1).symm.trans hbu
            have hx' : x.1 = some ⟨G.v e.1.1, hvS⟩ := (congrArg Subtype.val h2).symm.trans hbv
            constructor <;> apply Subtype.ext
            · change G.u e'.1 = (delNoneVal y).1; rw [delNoneVal_eq_of_eq_some hy', he'val]
            · change G.v e'.1 = (delNoneVal x).1; rw [delNoneVal_eq_of_eq_some hx', he'val]
        exact hadjG.reachable.trans (ih hy_ne hy)
    exact hwalk w a.2 b.2
  have hfib : ∀ {a b : delVert r}, leftProj S a.1 = leftProj S b.1 →
      ((G.deleteVertex r).toSimpleGraph Ein).Reachable a b := by
    intro a b hab
    unfold leftProj at hab
    by_cases ha : a.1 ∈ S <;> by_cases hb : b.1 ∈ S
    · simp only [ha, hb, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hab
      rw [Subtype.ext hab]
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · exact hR_lift ha hb
  intro x y
  have hxL : leftProj S x.1 ≠ some ⟨r, hr⟩ := by
    unfold leftProj; split_ifs with h
    · intro heq; exact x.2 (congrArg Subtype.val (Option.some.inj heq))
    · simp
  have hyL : leftProj S y.1 ≠ some ⟨r, hr⟩ := by
    unfold leftProj; split_ifs with h
    · intro heq; exact y.2 (congrArg Subtype.val (Option.some.inj heq))
    · simp
  obtain ⟨w⟩ := hL ⟨leftProj S x.1, hxL⟩ ⟨leftProj S y.1, hyL⟩
  have hlift : ∀ {p q : delVert (some ⟨r, hr⟩ : Option {v : V // v ∈ S})},
      (((leftBlock G S).deleteVertex (some ⟨r, hr⟩)).toSimpleGraph
        ((leftBlock G S).restrictDel (some ⟨r, hr⟩) (G.projEdges (leftProj S) Etot))).Walk p q →
      ∀ a b : delVert r, leftProj S a.1 = p.1 → leftProj S b.1 = q.1 →
      ((G.deleteVertex r).toSimpleGraph Ein).Reachable a b := by
    intro p q w'
    induction w' with
    | nil => intro a b ha hb; exact hfib (ha.trans hb.symm)
    | @cons p₁ p₂ p₃ hadj rest ih =>
      intro a b ha hb
      rcases hadj with ⟨e, he, h12⟩
      have heE : e.1.1 ∈ Etot := (mem_filter.mp (mem_filter.mp he).2).2
      rcases Finset.mem_image.mp heE with ⟨e', he'Ein, he'val⟩
      have hadjG : ((G.deleteVertex r).toSimpleGraph Ein).Adj
          ⟨G.u e'.1, e'.2.1⟩ ⟨G.v e'.1, e'.2.2⟩ :=
        ⟨e', he'Ein, Or.inl ⟨rfl, rfl⟩⟩
      rcases h12 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hu' : leftProj S (G.u e'.1) = p₁.1 := he'val.symm ▸ congrArg Subtype.val hu
        have hv' : leftProj S (G.v e'.1) = p₂.1 := he'val.symm ▸ congrArg Subtype.val hv
        exact (hfib (ha.trans hu'.symm)).trans
          (hadjG.reachable.trans (ih ⟨G.v e'.1, e'.2.2⟩ b hv' hb))
      · have hu' : leftProj S (G.u e'.1) = p₂.1 := he'val.symm ▸ congrArg Subtype.val hu
        have hv' : leftProj S (G.v e'.1) = p₁.1 := he'val.symm ▸ congrArg Subtype.val hv
        exact (hfib (ha.trans hv'.symm)).trans
          (hadjG.symm.reachable.trans (ih ⟨G.u e'.1, e'.2.1⟩ b hu' hb))
  exact hlift w x y rfl rfl

/-- **Inductive Block-Gluing Price-Bound Theorem:**
Let `w : ℚ` satisfy `2/3 ≤ w`. Assume EVERY minimal (cyclically 4-edge-connected) cubic block
`(B, r)` satisfies the local rooted block condition `(R)` (`RootedBlockCondition B r w`).
Then for EVERY nonempty 3-edge-connected cubic multigraph `G` and EVERY root vertex `r : V`,
there exists an even-subgraph probability distribution `μ` on `G.coset ∅` with exact uniform `1/2`
edge marginals satisfying BOTH:
1. the unrooted Kruskal tour-completion price bound on `G` at load `w`, AND
2. the rooted inner completion price bound on `G - r` at load `w`. -/
theorem block_gluing_price_bounds.{u} {w : ℚ} (hw : (2 : ℚ) / 3 ≤ w)
    (hLocal : ∀ {V' E' : Type u} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (B : Multigraph V' E') (r : V'), IsMinimalCubicBlock B → RootedBlockCondition B r w) :
    ∀ {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Multigraph V E) (r : V), IsRegular G 3 → IsKEdgeConnected G 3 →
      ∃ μ : Finset E → ℚ,
        IsEvenProbDist G μ ∧
        HasUniformHalfMarginals G μ ∧
        (∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
          ∃ D : Finset E → Finset E,
            (∀ A ∈ G.coset ∅, Disjoint (D A) A ∧ (G.toSimpleGraph (A ∪ D A)).Preconnected) ∧
            ∑ A ∈ G.coset ∅, (μ A : ℝ) * ∑ e : E, c e * (completionMult A (D A) e : ℝ) ≤
              (w : ℝ) * ∑ e : E, c e) ∧
        (∀ c : G.delEdge r → ℝ, (∀ e, 0 ≤ c e) →
          ∃ D_in : Finset E → Finset (G.delEdge r),
            (∀ A ∈ G.coset ∅,
              Disjoint (D_in A) (G.restrictDel r A) ∧
              ((G.deleteVertex r).toSimpleGraph (G.restrictDel r A ∪ D_in A)).Preconnected) ∧
            ∑ A ∈ G.coset ∅, (μ A : ℝ) *
                ∑ e : G.delEdge r, c e * (completionMult (G.restrictDel r A) (D_in A) e : ℝ) ≤
              (w : ℝ) * ∑ e : G.delEdge r, c e) := by
  suffices h : ∀ (n : ℕ) {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Multigraph V E) (r : V), Fintype.card V = n → IsRegular G 3 → IsKEdgeConnected G 3 →
      ∃ μ : Finset E → ℚ,
        IsEvenProbDist G μ ∧
        HasUniformHalfMarginals G μ ∧
        (∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
          ∃ D : Finset E → Finset E,
            (∀ A ∈ G.coset ∅, Disjoint (D A) A ∧ (G.toSimpleGraph (A ∪ D A)).Preconnected) ∧
            ∑ A ∈ G.coset ∅, (μ A : ℝ) * ∑ e : E, c e * (completionMult A (D A) e : ℝ) ≤
              (w : ℝ) * ∑ e : E, c e) ∧
        (∀ c : G.delEdge r → ℝ, (∀ e, 0 ≤ c e) →
          ∃ D_in : Finset E → Finset (G.delEdge r),
            (∀ A ∈ G.coset ∅,
              Disjoint (D_in A) (G.restrictDel r A) ∧
              ((G.deleteVertex r).toSimpleGraph (G.restrictDel r A ∪ D_in A)).Preconnected) ∧
            ∑ A ∈ G.coset ∅, (μ A : ℝ) *
                ∑ e : G.delEdge r, c e * (completionMult (G.restrictDel r A) (D_in A) e : ℝ) ≤
              (w : ℝ) * ∑ e : G.delEdge r, c e) by
    intro V E _ _ _ _ G r hreg h3
    exact h (Fintype.card V) G r rfl hreg h3
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V E _ _ _ _ G r hcard hreg h3
    by_cases hcut : ∃ S : Finset V, IsProperThreeEdgeCut G S
    · -- Inductive step: split along a proper 3-edge cut S with r ∈ S
      obtain ⟨S₀, hS₀⟩ := hcut
      have hcut_r : ∃ S : Finset V, IsProperThreeEdgeCut G S ∧ r ∈ S := by
        by_cases hr : r ∈ S₀
        · exact ⟨S₀, hS₀, hr⟩
        · exact ⟨Finset.univ \ S₀, isProperThreeEdgeCut_compl hS₀,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩
      obtain ⟨S, hS, hrS⟩ := hcut_r
      let B₁ := leftBlock G S
      let B₂ := rightBlock G S
      let r₁ : Option {x : V // x ∈ S} := some ⟨r, hrS⟩
      have hlt1 : Fintype.card (Option {x : V // x ∈ S}) < n := hcard ▸ leftBlock_card_lt hreg hS
      have hlt2 : Fintype.card (Option {x : V // x ∉ S}) < n := hcard ▸ rightBlock_card_lt hreg hS
      obtain ⟨μ₁, hμ₁, hm₁, hP₁_unroot, hP₁_root⟩ := ih _ hlt1 B₁ r₁ rfl
        (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS)
      obtain ⟨μ₂, hμ₂, hm₂, _, hP₂_root⟩ := ih _ hlt2 B₂ none rfl
        (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS)
      -- Glue μ₁ and μ₂ via exact cut-parity conditioning
      let μ := glueDist G S μ₁ μ₂
      have hμ : IsEvenProbDist G μ := glueDist_isEvenProbDist hreg hS μ₁ μ₂ hμ₁ hμ₂ hm₂
      have hm : HasUniformHalfMarginals G μ :=
        glueDist_hasUniformHalfMarginals hreg hS μ₁ μ₂ hμ₁ hμ₂ hm₁ hm₂
      refine ⟨μ, hμ, hm, ?_, ?_⟩
      · -- (1) Unrooted price bound on G using E(G) = E(B₁) ⊔ E(B₂ - none)
        intro c hc
        let c₁ : G.crossEdge (leftProj S) → ℝ := fun e => c e.1
        let c₂ : B₂.delEdge none → ℝ := fun e => c e.1.1
        obtain ⟨D₁, hD₁_valid, hD₁_bound⟩ := hP₁_unroot c₁ (fun e => hc e.1)
        obtain ⟨D₂, hD₂_valid, hD₂_bound⟩ := hP₂_root c₂ (fun e => hc e.1.1)
        -- Map D₁ and D₂ back into Finset E
        let D : Finset E → Finset E := fun A =>
          (D₁ (G.projEdges (leftProj S) A)).image Subtype.val ∪
          (D₂ (G.projEdges (rightProj S) A)).image (fun e => e.1.1)
        -- Helper: edges of B₂.delEdge none are disjoint from edges of B₁ (crossEdge (leftProj S))!
        have hdisj_sides : ∀ (e₁ : G.crossEdge (leftProj S)) (e₂ : B₂.delEdge none), e₁.1 ≠ e₂.1.1 := by
          intro e₁ e₂ heq
          have hu : G.u e₂.1.1 ∉ S := by
            have hne := e₂.2.1; simp only [B₂, rightBlock, quotientGraph, rightProj] at hne
            by_contra h; simp [h] at hne
          have hv : G.v e₂.1.1 ∉ S := by
            have hne := e₂.2.2; simp only [B₂, rightBlock, quotientGraph, rightProj] at hne
            by_contra h; simp [h] at hne
          have h1 := (leftProj_cross_iff G S e₁.1).mp e₁.2
          rw [heq] at h1
          tauto
        -- Exact partition of E into B₁-edges and (B₂ - none)-edges
        have hsum_split : ∀ g : E → ℝ,
            ∑ e : E, g e =
            (∑ e : G.crossEdge (leftProj S), g e.1) + (∑ e : B₂.delEdge none, g e.1.1) := by
          intro g
          let E₁ : Finset E := Finset.univ.filter fun e => G.u e ∈ S ∨ G.v e ∈ S
          let E₂ : Finset E := Finset.univ.filter fun e => G.u e ∉ S ∧ G.v e ∉ S
          have hpart : E₁ ∪ E₂ = Finset.univ := by
            ext e; simp only [E₁, E₂, mem_union, mem_filter, mem_univ, true_and]; tauto
          have hdisj : Disjoint E₁ E₂ := by
            rw [Finset.disjoint_left]; intro e h1 h2
            simp only [E₁, E₂, mem_filter, mem_univ, true_and] at h1 h2; tauto
          have hsum1 : ∑ e : G.crossEdge (leftProj S), g e.1 = ∑ e ∈ E₁, g e := by
            symm
            apply Finset.sum_bij (fun e he => ⟨e, (leftProj_cross_iff G S e).mpr (mem_filter.mp he).2⟩)
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro e _; exact ⟨e.1, mem_filter.mpr ⟨Finset.mem_univ _, (leftProj_cross_iff G S e.1).mp e.2⟩, rfl⟩
            · intro _ _; rfl
          have hsum2 : ∑ e : B₂.delEdge none, g e.1.1 = ∑ e ∈ E₂, g e := by
            symm
            apply Finset.sum_bij (fun e he =>
              have hboth := (mem_filter.mp he).2
              ⟨⟨e, (rightProj_cross_iff G S e).mpr (Or.inl hboth.1)⟩,
                by simp [B₂, rightBlock, quotientGraph, rightProj, hboth.1, hboth.2]⟩)
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact congrArg (fun x => x.1.1) h
            · intro e _
              have hu : G.u e.1.1 ∉ S := by
                have hne := e.2.1; simp only [B₂, rightBlock, quotientGraph, rightProj] at hne
                by_contra h; simp [h] at hne
              have hv : G.v e.1.1 ∉ S := by
                have hne := e.2.2; simp only [B₂, rightBlock, quotientGraph, rightProj] at hne
                by_contra h; simp [h] at hne
              exact ⟨e.1.1, mem_filter.mpr ⟨Finset.mem_univ _, ⟨hu, hv⟩⟩, rfl⟩
            · intro _ _; rfl
          rw [hsum1, hsum2, ← Finset.sum_union hdisj, hpart]
        refine ⟨D, ?_, ?_⟩
        · intro A hA
          have hA₁_cos := G.projEdges_mem_coset_empty (leftProj S) hA
          have hA₂_cos := G.projEdges_mem_coset_empty (rightProj S) hA
          have hv1 := hD₁_valid _ hA₁_cos
          have hv2 := hD₂_valid _ hA₂_cos
          refine ⟨?_, ?_⟩
          · -- Disjoint (D A) A
            rw [Finset.disjoint_left]
            intro e heD heA
            rcases Finset.mem_union.mp heD with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
              exact Finset.disjoint_left.mp hv1.1 he₁ (mem_filter.mpr ⟨Finset.mem_univ _, heA⟩)
            · rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, rfl⟩
              exact Finset.disjoint_left.mp hv2.1 he₂
                (mem_filter.mpr ⟨Finset.mem_univ _, mem_filter.mpr ⟨Finset.mem_univ _, heA⟩⟩)
          · -- Connected on G via contraction_connected_lift
            apply contraction_connected_lift G S (A ∪ D A)
            · intro x y
              refine B₁.reachable_mono ?_ (hv1.2 x y)
              intro e₁ he₁
              simp only [projEdges, mem_filter, mem_univ, true_and, mem_union]
              rcases Finset.mem_union.mp he₁ with hA1 | hD1
              · exact Or.inl (mem_filter.mp hA1).2
              · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hD1))
            · intro x y
              refine (B₂.deleteVertex none).reachable_mono ?_ (hv2.2 x y)
              intro e₂ he₂
              simp only [restrictDel, projEdges, mem_filter, mem_univ, true_and, mem_union]
              rcases Finset.mem_union.mp he₂ with hA2 | hD2
              · exact Or.inl (mem_filter.mp (mem_filter.mp hA2).2).2
              · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hD2))
        · -- Price bound via glueDist_expectation_left + glueDist_expectation_right!
          have hcost_split : ∀ A : Finset E,
              ∑ e : E, c e * (completionMult A (D A) e : ℝ) =
              (∑ e : G.crossEdge (leftProj S),
                c₁ e * (completionMult (G.projEdges (leftProj S) A)
                  (D₁ (G.projEdges (leftProj S) A)) e : ℝ)) +
              (∑ e : B₂.delEdge none,
                c₂ e * (completionMult (B₂.restrictDel none (G.projEdges (rightProj S) A))
                  (D₂ (G.projEdges (rightProj S) A)) e : ℝ)) := by
            intro A
            rw [hsum_split]
            congr 1
            · refine Finset.sum_congr rfl fun e _ => ?_
              congr 1
              have hmA : e.1 ∈ A ↔ e ∈ G.projEdges (leftProj S) A := by simp [projEdges]
              have hmD : e.1 ∈ D A ↔ e ∈ D₁ (G.projEdges (leftProj S) A) := by
                simp only [D, mem_union, mem_image]
                constructor
                · rintro (⟨e₁, he₁, heq⟩ | ⟨e₂, _, heq⟩)
                  · exact (Subtype.ext heq) ▸ he₁
                  · exact absurd heq.symm (hdisj_sides e e₂)
                · intro h; exact Or.inl ⟨e, h, rfl⟩
              simp [completionMult, hmA, hmD]
            · refine Finset.sum_congr rfl fun e _ => ?_
              congr 1
              have hmA : e.1.1 ∈ A ↔ e ∈ B₂.restrictDel none (G.projEdges (rightProj S) A) := by
                simp [restrictDel, projEdges]
              have hmD : e.1.1 ∈ D A ↔ e ∈ D₂ (G.projEdges (rightProj S) A) := by
                simp only [D, mem_union, mem_image]
                constructor
                · rintro (⟨e₁, _, heq⟩ | ⟨e₂, he₂, heq⟩)
                  · exact absurd heq (hdisj_sides e₁ e)
                  · exact (Subtype.ext (Subtype.ext heq)) ▸ he₂
                · intro h; exact Or.inr ⟨e, h, rfl⟩
              simp [completionMult, hmA, hmD]
          simp_rw [hcost_split, mul_add, Finset.sum_add_distrib]
          dsimp only [μ]
          rw [glueDist_expectation_left hreg hS μ₁ μ₂ hμ₂ hm₂
                (F := fun A₁ => ∑ e : G.crossEdge (leftProj S),
                  c₁ e * (completionMult A₁ (D₁ A₁) e : ℝ)),
              glueDist_expectation_right hreg hS μ₁ μ₂ hμ₁ hm₁
                (F := fun A₂ => ∑ e : B₂.delEdge none,
                  c₂ e * (completionMult (B₂.restrictDel none A₂) (D₂ A₂) e : ℝ)),
              hsum_split c, mul_add]
          exact add_le_add hD₁_bound hD₂_bound
      · -- (2) Rooted inner price bound on G - r using E(G - r) = E(B₁ - r₁) ⊔ E(B₂ - none)
        intro c hc
        -- Helper: every edge of B₁ - r₁ and every edge of B₂ - none has neither endpoint equal to r
        have hB₁_no_r : ∀ e : B₁.delEdge r₁, G.u e.1.1 ≠ r ∧ G.v e.1.1 ≠ r := by
          intro e
          constructor
          · intro h; exact e.2.1 (by change leftProj S (G.u e.1.1) = r₁; simp [leftProj, h, hrS, r₁])
          · intro h; exact e.2.2 (by change leftProj S (G.v e.1.1) = r₁; simp [leftProj, h, hrS, r₁])
        have hB₂_no_r : ∀ e : B₂.delEdge none, G.u e.1.1 ≠ r ∧ G.v e.1.1 ≠ r := by
          intro e
          have hu : G.u e.1.1 ∉ S := by
            have hne := e.2.1; simp only [B₂, rightBlock, quotientGraph, rightProj] at hne
            by_contra h; simp [h] at hne
          have hv : G.v e.1.1 ∉ S := by
            have hne := e.2.2; simp only [B₂, rightBlock, quotientGraph, rightProj] at hne
            by_contra h; simp [h] at hne
          exact ⟨fun h => hu (h ▸ hrS), fun h => hv (h ▸ hrS)⟩
        let c₁ : B₁.delEdge r₁ → ℝ := fun e => c ⟨e.1.1, hB₁_no_r e⟩
        let c₂ : B₂.delEdge none → ℝ := fun e => c ⟨e.1.1, hB₂_no_r e⟩
        obtain ⟨D₁, hD₁_valid, hD₁_bound⟩ := hP₁_root c₁ (fun e => hc _)
        obtain ⟨D₂, hD₂_valid, hD₂_bound⟩ := hP₂_root c₂ (fun e => hc _)
        let D_in : Finset E → Finset (G.delEdge r) := fun A =>
          (D₁ (G.projEdges (leftProj S) A)).image (fun e => ⟨e.1.1, hB₁_no_r e⟩) ∪
          (D₂ (G.projEdges (rightProj S) A)).image (fun e => ⟨e.1.1, hB₂_no_r e⟩)
        have hdisj_sides : ∀ (e₁ : B₁.delEdge r₁) (e₂ : B₂.delEdge none), e₁.1.1 ≠ e₂.1.1 := by
          intro e₁ e₂ heq
          have hu : G.u e₂.1.1 ∉ S := by
            have hne := e₂.2.1; simp only [B₂, rightBlock, quotientGraph, rightProj] at hne
            by_contra h; simp [h] at hne
          have hv : G.v e₂.1.1 ∉ S := by
            have hne := e₂.2.2; simp only [B₂, rightBlock, quotientGraph, rightProj] at hne
            by_contra h; simp [h] at hne
          have h1 := (leftProj_cross_iff G S e₁.1.1).mp e₁.1.2
          rw [heq] at h1
          tauto
        have hsum_split : ∀ g : G.delEdge r → ℝ,
            ∑ e : G.delEdge r, g e =
            (∑ e : B₁.delEdge r₁, g ⟨e.1.1, hB₁_no_r e⟩) +
            (∑ e : B₂.delEdge none, g ⟨e.1.1, hB₂_no_r e⟩) := by
          intro g
          let E₁ : Finset (G.delEdge r) := Finset.univ.filter fun e => G.u e.1 ∈ S ∨ G.v e.1 ∈ S
          let E₂ : Finset (G.delEdge r) := Finset.univ.filter fun e => G.u e.1 ∉ S ∧ G.v e.1 ∉ S
          have hpart : E₁ ∪ E₂ = Finset.univ := by
            ext e; simp only [E₁, E₂, mem_union, mem_filter, mem_univ, true_and]; tauto
          have hdisj : Disjoint E₁ E₂ := by
            rw [Finset.disjoint_left]; intro e h1 h2
            simp only [E₁, E₂, mem_filter, mem_univ, true_and] at h1 h2; tauto
          have hsum1 : ∑ e : B₁.delEdge r₁, g ⟨e.1.1, hB₁_no_r e⟩ = ∑ e ∈ E₁, g e := by
            symm
            apply Finset.sum_bij (fun e he =>
              ⟨⟨e.1, (leftProj_cross_iff G S e.1).mpr (mem_filter.mp he).2⟩,
                ⟨by
                  change leftProj S (G.u e.1) ≠ r₁
                  unfold leftProj; split_ifs with h
                  · intro heq; exact e.2.1 (congrArg Subtype.val (Option.some.inj heq))
                  · simp [r₁],
                 by
                  change leftProj S (G.v e.1) ≠ r₁
                  unfold leftProj; split_ifs with h
                  · intro heq; exact e.2.2 (congrArg Subtype.val (Option.some.inj heq))
                  · simp [r₁]⟩⟩)
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun x => x.1.1) h)
            · intro e _
              exact ⟨⟨e.1.1, hB₁_no_r e⟩,
                mem_filter.mpr ⟨Finset.mem_univ _, (leftProj_cross_iff G S e.1.1).mp e.1.2⟩, rfl⟩
            · intro _ _; rfl
          have hsum2 : ∑ e : B₂.delEdge none, g ⟨e.1.1, hB₂_no_r e⟩ = ∑ e ∈ E₂, g e := by
            symm
            apply Finset.sum_bij (fun e he =>
              have hboth := (mem_filter.mp he).2
              ⟨⟨e.1, (rightProj_cross_iff G S e.1).mpr (Or.inl hboth.1)⟩,
                by simp [B₂, rightBlock, quotientGraph, rightProj, hboth.1, hboth.2]⟩)
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun x => x.1.1) h)
            · intro e _
              have hu : G.u e.1.1 ∉ S := by
                have hne := e.2.1; simp only [B₂, rightBlock, quotientGraph, rightProj] at hne
                by_contra h; simp [h] at hne
              have hv : G.v e.1.1 ∉ S := by
                have hne := e.2.2; simp only [B₂, rightBlock, quotientGraph, rightProj] at hne
                by_contra h; simp [h] at hne
              exact ⟨⟨e.1.1, hB₂_no_r e⟩, mem_filter.mpr ⟨Finset.mem_univ _, ⟨hu, hv⟩⟩, rfl⟩
            · intro _ _; rfl
          rw [hsum1, hsum2, ← Finset.sum_union hdisj, hpart]
        refine ⟨D_in, ?_, ?_⟩
        · intro A hA
          have hA₁_cos := G.projEdges_mem_coset_empty (leftProj S) hA
          have hA₂_cos := G.projEdges_mem_coset_empty (rightProj S) hA
          have hv1 := hD₁_valid _ hA₁_cos
          have hv2 := hD₂_valid _ hA₂_cos
          refine ⟨?_, ?_⟩
          · -- Disjoint (D_in A) (G.restrictDel r A)
            rw [Finset.disjoint_left]
            intro e heD heA
            have heA' : e.1 ∈ A := (mem_filter.mp heA).2
            rcases Finset.mem_union.mp heD with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, heq⟩
              have hval : e₁.1.1 ∈ A := (congrArg Subtype.val heq) ▸ heA'
              exact Finset.disjoint_left.mp hv1.1 he₁
                (mem_filter.mpr ⟨Finset.mem_univ _, mem_filter.mpr ⟨Finset.mem_univ _, hval⟩⟩)
            · rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, heq⟩
              have hval : e₂.1.1 ∈ A := (congrArg Subtype.val heq) ▸ heA'
              exact Finset.disjoint_left.mp hv2.1 he₂
                (mem_filter.mpr ⟨Finset.mem_univ _, mem_filter.mpr ⟨Finset.mem_univ _, hval⟩⟩)
          · -- Connected on G - r via contraction_connected_lift_rooted
            apply contraction_connected_lift_rooted G S r hrS (G.restrictDel r A ∪ D_in A)
            · intro x y
              refine (B₁.deleteVertex r₁).reachable_mono ?_ (hv1.2 x y)
              intro e₁ he₁
              simp only [restrictDel, projEdges, mem_filter, mem_univ, true_and, mem_image, mem_union]
              rcases Finset.mem_union.mp he₁ with hA1 | hD1
              · refine ⟨⟨e₁.1.1, hB₁_no_r e₁⟩, Or.inl (mem_filter.mp (mem_filter.mp hA1).2).2, rfl⟩
              · refine ⟨⟨e₁.1.1, hB₁_no_r e₁⟩, Or.inr (Finset.mem_union_left _
                  (Finset.mem_image_of_mem _ hD1)), rfl⟩
            · intro x y
              refine (B₂.deleteVertex none).reachable_mono ?_ (hv2.2 x y)
              intro e₂ he₂
              simp only [restrictDel, projEdges, mem_filter, mem_univ, true_and, mem_image, mem_union]
              rcases Finset.mem_union.mp he₂ with hA2 | hD2
              · refine ⟨⟨e₂.1.1, hB₂_no_r e₂⟩, Or.inl (mem_filter.mp (mem_filter.mp hA2).2).2, rfl⟩
              · refine ⟨⟨e₂.1.1, hB₂_no_r e₂⟩, Or.inr (Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ hD2)), rfl⟩
        · -- Price bound on G - r
          have hcost_split : ∀ A : Finset E,
              ∑ e : G.delEdge r, c e * (completionMult (G.restrictDel r A) (D_in A) e : ℝ) =
              (∑ e : B₁.delEdge r₁,
                c₁ e * (completionMult (B₁.restrictDel r₁ (G.projEdges (leftProj S) A))
                  (D₁ (G.projEdges (leftProj S) A)) e : ℝ)) +
              (∑ e : B₂.delEdge none,
                c₂ e * (completionMult (B₂.restrictDel none (G.projEdges (rightProj S) A))
                  (D₂ (G.projEdges (rightProj S) A)) e : ℝ)) := by
            intro A
            rw [hsum_split]
            congr 1
            · refine Finset.sum_congr rfl fun e _ => ?_
              congr 1
              have hmA : (⟨e.1.1, hB₁_no_r e⟩ : G.delEdge r) ∈ G.restrictDel r A ↔
                  e ∈ B₁.restrictDel r₁ (G.projEdges (leftProj S) A) := by
                simp [restrictDel, projEdges]
              have hmD : (⟨e.1.1, hB₁_no_r e⟩ : G.delEdge r) ∈ D_in A ↔
                  e ∈ D₁ (G.projEdges (leftProj S) A) := by
                simp only [D_in, mem_union, mem_image]
                constructor
                · rintro (⟨e₁, he₁, heq⟩ | ⟨e₂, _, heq⟩)
                  · have hval : e₁.1.1 = e.1.1 := congrArg (fun x : G.delEdge r => x.1) heq
                    exact (Subtype.ext (Subtype.ext hval) : e₁ = e) ▸ he₁
                  · exact absurd (congrArg Subtype.val heq).symm (hdisj_sides e e₂)
                · intro h; exact Or.inl ⟨e, h, rfl⟩
              simp [completionMult, hmA, hmD]
            · refine Finset.sum_congr rfl fun e _ => ?_
              congr 1
              have hmA : (⟨e.1.1, hB₂_no_r e⟩ : G.delEdge r) ∈ G.restrictDel r A ↔
                  e ∈ B₂.restrictDel none (G.projEdges (rightProj S) A) := by
                simp [restrictDel, projEdges]
              have hmD : (⟨e.1.1, hB₂_no_r e⟩ : G.delEdge r) ∈ D_in A ↔
                  e ∈ D₂ (G.projEdges (rightProj S) A) := by
                simp only [D_in, mem_union, mem_image]
                constructor
                · rintro (⟨e₁, _, heq⟩ | ⟨e₂, he₂, heq⟩)
                  · exact absurd (congrArg Subtype.val heq) (hdisj_sides e₁ e)
                  · have hval : e₂.1.1 = e.1.1 := congrArg (fun x : G.delEdge r => x.1) heq
                    exact (Subtype.ext (Subtype.ext hval) : e₂ = e) ▸ he₂
                · intro h; exact Or.inr ⟨e, h, rfl⟩
              simp [completionMult, hmA, hmD]
          simp_rw [hcost_split, mul_add, Finset.sum_add_distrib]
          dsimp only [μ]
          rw [glueDist_expectation_left hreg hS μ₁ μ₂ hμ₂ hm₂
                (F := fun A₁ => ∑ e : B₁.delEdge r₁,
                  c₁ e * (completionMult (B₁.restrictDel r₁ A₁) (D₁ A₁) e : ℝ)),
              glueDist_expectation_right hreg hS μ₁ μ₂ hμ₁ hm₁
                (F := fun A₂ => ∑ e : B₂.delEdge none,
                  c₂ e * (completionMult (B₂.restrictDel none A₂) (D₂ A₂) e : ℝ)),
              hsum_split c, mul_add]
          exact add_le_add hD₁_bound hD₂_bound
    · -- Base case: G is minimal (no proper 3-edge cut)
      push Not at hcut
      exact rooted_block_kruskal_bounds G r hreg h3 hw (hLocal G r ⟨⟨r⟩, hreg, h3, hcut⟩)

/-- **Main Block-Gluing Interface Theorem (`block_gluing_uniform_tour_cover`):**
For ANY rational parameter `w` with `2/3 ≤ w`:
If every minimal (cyclically 4-edge-connected) rooted cubic block `(B, r)` satisfies the local
rooted block condition `(R)` (`RootedBlockCondition B r w`), then EVERY nonempty 3-edge-connected
cubic multigraph `G` admits a **`w`-uniform tour cover**: a finite-support probability distribution
of tours `W = 1_A + 2 · 1_D` with edge multiplicities in `{0, 1, 2}`, exact uniform `1/2` base
even-subgraph marginals, and expected edge load `E[W_e] ≤ w` on every edge `e : E`. -/
theorem block_gluing_uniform_tour_cover.{u} {w : ℚ} (hw : (2 : ℚ) / 3 ≤ w)
    (hLocal : ∀ {V' E' : Type u} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (B : Multigraph V' E') (r : V'), IsMinimalCubicBlock B → RootedBlockCondition B r w)
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (hne : Nonempty V) (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) :
    ∃ (μ : Finset E → ℚ) (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (Aω Dω : Ω → Finset E),
      IsEvenProbDist G μ ∧
      HasUniformHalfMarginals G μ ∧
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, Aω ω ∈ G.coset ∅ ∧ Disjoint (Dω ω) (Aω ω) ∧
        IsTour G (completionMult (Aω ω) (Dω ω)) ∧
        ∀ e : E, completionMult (Aω ω) (Dω ω) e ≤ 2) ∧
      (∀ A ∈ G.coset ∅, ∑ ω ∈ Finset.univ.filter (fun ω => Aω ω = A), p ω = (μ A : ℝ)) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (completionMult (Aω ω) (Dω ω) e : ℝ) ≤ (w : ℝ)) := by
  obtain ⟨r⟩ := hne
  obtain ⟨μ, hμ, hhalf, hprice, _⟩ := block_gluing_price_bounds hw hLocal G r hreg h3
  obtain ⟨Ω, inst, p, Aω, Dω, hp_nn, hp_sum, htour, hmarg, hload⟩ :=
    price_bound_to_uniform_tour_cover G (three_edge_connected_connected h3) μ hμ w hprice
  exact ⟨μ, Ω, inst, p, Aω, Dω, hμ, hhalf, hp_nn, hp_sum, htour, hmarg, hload⟩

/-- **Exact-Load Padded Block-Gluing Theorem:**
For ANY rational parameter `w ∈ [2/3, 1]`, if every minimal rooted cubic block `(B, r)` satisfies
`RootedBlockCondition B r w`, then every nonempty 3-edge-connected cubic multigraph `G` admits a
finite-support distribution of multiplicity-`≤ 2` tours with **exact** expected load `E[W_e] = w`
on every edge `e : E`. -/
theorem block_gluing_exact_uniform_tour_cover.{u} {w : ℚ}
    (hw_lo : (2 : ℚ) / 3 ≤ w) (hw_hi : w ≤ 1)
    (hLocal : ∀ {V' E' : Type u} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (B : Multigraph V' E') (r : V'), IsMinimalCubicBlock B → RootedBlockCondition B r w)
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (hne : Nonempty V) (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (w : ℝ)) := by
  obtain ⟨_, Ω₀, inst₀, p₀, Aω, Dω, _, _, hp_nn, hp_sum, htour, _, hload⟩ :=
    block_gluing_uniform_tour_cover hw_lo hLocal G hne hreg h3
  let _ := inst₀
  have hα : (w : ℝ) ≤ 1 := by exact_mod_cast hw_hi
  obtain ⟨p', W', hp'_nn, hp'_sum, hW'_tour, hW'_le, hW'_exact⟩ :=
    exact_alpha_padding_mult_le_two_real G p₀ hp_nn hp_sum
      (fun ω => completionMult (Aω ω) (Dω ω))
      (fun ω => (htour ω).2.2.1)
      (fun ω => (htour ω).2.2.2)
      (w : ℝ) hα hload
  refine ⟨ULift.{u} Ω₀ × (E → Bool), inferInstance,
    fun ω => p' (ω.1.down, ω.2),
    fun ω => W' (ω.1.down, ω.2),
    fun ω => hp'_nn (ω.1.down, ω.2), ?_,
    fun ω => hW'_tour (ω.1.down, ω.2),
    fun ω => hW'_le (ω.1.down, ω.2), ?_⟩
  · let eEquiv : ULift.{u} Ω₀ × (E → Bool) ≃ Ω₀ × (E → Bool) :=
      Equiv.prodCongr Equiv.ulift (Equiv.refl _)
    change ∑ ω, p' (eEquiv ω) = 1
    rw [Equiv.sum_comp eEquiv p']
    exact hp'_sum
  · intro e
    let eEquiv : ULift.{u} Ω₀ × (E → Bool) ≃ Ω₀ × (E → Bool) :=
      Equiv.prodCongr Equiv.ulift (Equiv.refl _)
    change ∑ ω, p' (eEquiv ω) * (W' (eEquiv ω) e : ℝ) = (w : ℝ)
    rw [Equiv.sum_comp eEquiv (fun x => p' x * (W' x e : ℝ))]
    exact hW'_exact e

/-- **Instantiation at `w = 8/9` (`3w - 2 = 2/3`):**
If every minimal (cyclically 4-edge-connected) rooted cubic block satisfies condition `(R)` at
`w = 8/9`, then every nonempty 3-edge-connected cubic multigraph admits an `8/9`-uniform tour
cover (and exact `= 8/9` multiplicity-2 padded tour cover). -/
theorem block_gluing_uniform_tour_cover_eight_ninths.{u}
    (hLocal : ∀ {V' E' : Type u} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (B : Multigraph V' E') (r : V'), IsMinimalCubicBlock B → RootedBlockCondition B r (8 / 9))
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (hne : Nonempty V) (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) :
    (3 * ((8 : ℚ) / 9) - 2 = 2 / 3) ∧
    (∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (8 / 9 : ℝ))) := by
  refine ⟨by norm_num, ?_⟩
  obtain ⟨Ω, inst, p, W, h1, h2, h3', h4, h5⟩ :=
    block_gluing_exact_uniform_tour_cover (w := 8 / 9) (by norm_num) (by norm_num)
      hLocal G hne hreg h3
  refine ⟨Ω, inst, p, W, h1, h2, h3', h4, fun e => ?_⟩
  simpa using h5 e

/-- Strict-slack load parameter `w_* = 8/9 - 1/23040 = 20479/23040`. -/
def wStrict : ℚ := 8 / 9 - 1 / 23040

/-- **Instantiation at Strict Slack `w_* = 8/9 - 1/23040`:**
If every minimal (cyclically 4-edge-connected) rooted cubic block satisfies condition `(R)` at
`w_* = 8/9 - 1/23040`, then every nonempty 3-edge-connected cubic multigraph admits a
`w_*`-uniform tour cover (with exact `= w_*` multiplicity-2 padded tour cover and cap threshold
`3 w_* - 2 = 5119/7680`). -/
theorem block_gluing_uniform_tour_cover_strict_slack.{u}
    (hLocal : ∀ {V' E' : Type u} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (B : Multigraph V' E') (r : V'), IsMinimalCubicBlock B → RootedBlockCondition B r wStrict)
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (hne : Nonempty V) (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) :
    (wStrict = 20479 / 23040 ∧ 3 * wStrict - 2 = 5119 / 7680) ∧
    (∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (wStrict : ℝ))) := by
  refine ⟨⟨by norm_num [wStrict], by norm_num [wStrict]⟩, ?_⟩
  exact block_gluing_exact_uniform_tour_cover (w := wStrict)
    (by norm_num [wStrict]) (by norm_num [wStrict]) hLocal G hne hreg h3

end MainBlockGluingTheorem

end CubicTSP.BlockGluing

