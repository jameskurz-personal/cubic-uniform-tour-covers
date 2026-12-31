module
public import CubicTSP.PrescribedFactor

@[expose] public section

/-!
# Rooted Block Trees, Global Even-Law Block Gluing, and Factor Splicing (Section 7)

This module formalizes the three global-to-block structural bridges of Section 7 of
*Random Even Subgraphs and the Four-Thirds Conjecture for `2/3`-Uniform Points*:
1. **`exists_rootedBlockTree`**: Hierarchical 3-edge-cut decomposition `RootedBlockTree G ρ`
   keeping the global root `ρ` in the left shore at every split and tracking the cap vertex
   `none` of every child block.
2. **`global_block_gluing_price_bounds`** (Lemma 7.2, lifting `BlockGluing`'s
   `HasUniformHalfMarginals` restriction): Given ONE global even-subgraph law `μ` on
   `G.coset ∅` with `edgeMarginal G μ e ≤ w` satisfying the root unrooted partition bound and
   every child block's rooted cap-identity partition bound along `T : RootedBlockTree G ρ`,
   every nonnegative cost `c : E → ℝ` admits a spanning completion `D` with expected load
   `≤ w · ∑ e, c e`. Immediate corollaries `global_block_gluing_uniform_tour_cover` and
   `global_block_gluing_exact_uniform_tour_cover` follow directly from
   `BlockGluing.price_bound_to_uniform_tour_cover` and `BlockGluing.exact_alpha_padding_mult_le_two_real`.
3. **`splice_global_factor_on_tree`** (Section 7.3): Top-down recursion along
   `T : RootedBlockTree G ρ` applying `exists_square_merged_factor` at every minimal block and
   splicing across every 3-edge cut into ONE global 2-factor `F` on `G` whose projection to
   every leaf block `(B, o)` is a valid `BlockFactor B o` (`IsSplicedBlockFactor T F`).
-/

open Finset BigOperators
open CubicTSP.Coset
open CubicTSP.Coset.Multigraph
open CubicTSP.Reduction
open CubicTSP.BlockGluing

namespace CubicTSP.EightNinths

/-! ## Section 1: Existence of Rooted Block Decomposition Trees -/

section RootedTree

/-- Every 3-edge-connected cubic multigraph `G` with designated root vertex `ρ : V` admits
a finite `RootedBlockTree G ρ` keeping `ρ` in the left shore at every split and assigning
the cap vertex `none` to every right child. -/
theorem exists_rootedBlockTree.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (ρ : V) (hreg : IsRegular G 3)
    (h3 : IsKEdgeConnected G 3) : Nonempty (RootedBlockTree G ρ) := by
  suffices h : ∀ (n : ℕ) {V' E' : Type u} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (G' : Coset.Multigraph V' E') (o : V'), Fintype.card V' = n →
      IsRegular G' 3 → IsKEdgeConnected G' 3 → Nonempty (RootedBlockTree G' o) by
    exact h (Fintype.card V) G ρ rfl hreg h3
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V' E' _ _ _ _ G' o hcard hreg' h3'
    by_cases hcut : ∃ S : Finset V', IsProperThreeEdgeCut G' S
    · obtain ⟨S₀, hS₀⟩ := hcut
      have hcut_o : ∃ S : Finset V', IsProperThreeEdgeCut G' S ∧ o ∈ S := by
        by_cases ho : o ∈ S₀
        · exact ⟨S₀, hS₀, ho⟩
        · exact ⟨Finset.univ \ S₀, isProperThreeEdgeCut_compl hS₀,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ho⟩⟩
      obtain ⟨S, hS, hoS⟩ := hcut_o
      have hlt1 : Fintype.card (Option {x : V' // x ∈ S}) < n := hcard ▸ leftBlock_card_lt hreg' hS
      have hlt2 : Fintype.card (Option {x : V' // x ∉ S}) < n := hcard ▸ rightBlock_card_lt hreg' hS
      obtain ⟨t₁⟩ := ih _ hlt1 (leftBlock G' S) (some ⟨o, hoS⟩) rfl
        (leftBlock_regular hreg' hS) (leftBlock_three_edge_connected h3' hS)
      obtain ⟨t₂⟩ := ih _ hlt2 (rightBlock G' S) none rfl
        (rightBlock_regular hreg' hS) (rightBlock_three_edge_connected h3' hS)
      exact ⟨RootedBlockTree.split G' o S hoS hS t₁ t₂⟩
    · push Not at hcut
      exact ⟨RootedBlockTree.leaf G' o ⟨⟨o⟩, hreg', h3', hcut⟩⟩

end RootedTree

/-! ## Section 2: Pushforward Projections of Global Even-Subgraph Distributions -/

section PushforwardDist

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
  [DecidableEq V] [DecidableEq E] [DecidableEq I]

/-- Pushforward distribution of `μ` from `G.coset ∅` to `(G.quotientGraph π).coset ∅`
along a vertex projection `π : V → I`. -/
noncomputable def projDist (G : Coset.Multigraph V E) (π : V → I) (μ : Finset E → ℚ) :
    Finset (G.crossEdge π) → ℚ := fun A' =>
  ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges π A = A'), μ A

/-- Rational expectation under `projDist G π μ` equals expectation of the composed function
under `μ`. -/
lemma projDist_expectation_rat (G : Coset.Multigraph V E) (π : V → I)
    (μ : Finset E → ℚ) (f : Finset (G.crossEdge π) → ℚ) :
    ∑ A' ∈ (G.quotientGraph π).coset ∅, projDist G π μ A' * f A' =
      ∑ A ∈ G.coset ∅, μ A * f (G.projEdges π A) := by
  have h1 : ∀ A' ∈ (G.quotientGraph π).coset ∅,
      projDist G π μ A' * f A' =
        ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges π A = A'), μ A * f (G.projEdges π A) := by
    intro A' _
    unfold projDist
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [(Finset.mem_filter.mp hA).2]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise_of_maps_to
    (g := G.projEdges π)
    (fun A hA => G.projEdges_mem_coset_empty π hA)]

/-- Real expectation under `projDist G π μ` equals expectation of the composed function
under `μ`. -/
lemma projDist_expectation_real (G : Coset.Multigraph V E) (π : V → I)
    (μ : Finset E → ℚ) (f : Finset (G.crossEdge π) → ℝ) :
    ∑ A' ∈ (G.quotientGraph π).coset ∅, (projDist G π μ A' : ℝ) * f A' =
      ∑ A ∈ G.coset ∅, (μ A : ℝ) * f (G.projEdges π A) := by
  have h1 : ∀ A' ∈ (G.quotientGraph π).coset ∅,
      (projDist G π μ A' : ℝ) * f A' =
        ∑ A ∈ (G.coset ∅).filter (fun A => G.projEdges π A = A'),
          (μ A : ℝ) * f (G.projEdges π A) := by
    intro A' _
    unfold projDist
    rw [Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [(Finset.mem_filter.mp hA).2]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise_of_maps_to
    (g := G.projEdges π)
    (fun A hA => G.projEdges_mem_coset_empty π hA)]

/-- Pushforward preserves `IsEvenProbDist`. -/
lemma projDist_isEvenProbDist (G : Coset.Multigraph V E) (π : V → I)
    (μ : Finset E → ℚ) (hμ : IsEvenProbDist G μ) :
    IsEvenProbDist (G.quotientGraph π) (projDist G π μ) := by
  refine ⟨?_, ?_⟩
  · intro A' _
    exact Finset.sum_nonneg fun A hA => hμ.1 A (Finset.mem_filter.mp hA).1
  · have h := projDist_expectation_rat G π μ (fun _ => 1)
    simp only [mul_one] at h
    rw [h, hμ.2]

/-- Pushforward preserves exact edge marginals on every surviving crossing edge. -/
lemma projDist_edgeMarginal (G : Coset.Multigraph V E) (π : V → I)
    (μ : Finset E → ℚ) (e : G.crossEdge π) :
    edgeMarginal (G.quotientGraph π) (projDist G π μ) e = edgeMarginal G μ e.1 := by
  unfold edgeMarginal
  have h1 : ∑ A' ∈ ((G.quotientGraph π).coset ∅).filter (fun A' => e ∈ A'), projDist G π μ A' =
      ∑ A' ∈ (G.quotientGraph π).coset ∅, projDist G π μ A' * (if e ∈ A' then 1 else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A' _ => by split_ifs <;> simp
  have h2 : ∑ A ∈ (G.coset ∅).filter (fun A => e.1 ∈ A), μ A =
      ∑ A ∈ G.coset ∅, μ A * (if e ∈ G.projEdges π A then 1 else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => by
      have hm : e ∈ G.projEdges π A ↔ e.1 ∈ A := by simp [Coset.Multigraph.projEdges]
      simp [hm]
  rw [h1, h2, projDist_expectation_rat]

end PushforwardDist

/-! ## Section 3: Global-Law Block Gluing (Lemma 7.2) -/

section GlobalBlockGluing

/-- Unrooted partition cost bound on a block `B` for an even-subgraph distribution `μ`
at target load `w`: `L_μ(π) ≤ w · |δ_B π|` for every connected partition `π` with `≥ 2` parts. -/
def SatisfiesUnrootedBound.{u} {V E : Type u} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (B : Coset.Multigraph V E) (μ : Finset E → ℚ) (w : ℚ) : Prop :=
  ∀ {I : Type u} [Fintype I] [DecidableEq I] (π : V → I),
    2 ≤ Fintype.card I → IsConnectedPartition B π →
    ∑ A ∈ B.coset ∅, μ A * ((B.quotientGraph π).ell (B.projEdges π A) : ℚ) ≤
      w * (Fintype.card (B.crossEdge π) : ℚ)

/-- Rooted partition cost bound on a child block `(B, o)` for an even-subgraph distribution `μ`
at target load `w`: `w · |δ_B π| - L_μ(π) ≥ 3w - 2` for every connected partition `π` keeping
`{o}` as a singleton part with `≥ 3` total parts (`≥ 2` inner parts). -/
def SatisfiesRootedBound.{u} {V E : Type u} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (B : Coset.Multigraph V E) (o : V) (μ : Finset E → ℚ) (w : ℚ) : Prop :=
  ∀ {I : Type u} [Fintype I] [DecidableEq I] (π : V → I),
    3 ≤ Fintype.card I → IsConnectedPartition B π → (∀ x : V, π x = π o ↔ x = o) →
    3 * w - 2 ≤
      w * (Fintype.card (B.crossEdge π) : ℚ) -
        ∑ A ∈ B.coset ∅, μ A * ((B.quotientGraph π).ell (B.projEdges π A) : ℚ)

/-- Recursive block-bound hypothesis along a `RootedBlockTree G o`:
- When `isRoot = true`, the unique root leaf (containing `ρ`) needs `SatisfiesUnrootedBound`,
  while every right child (and all of its descendants) needs `SatisfiesRootedBound`.
- When `isRoot = false`, every leaf in the subtree is a child block and needs `SatisfiesRootedBound`. -/
def SatisfiesTreeBounds.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Coset.Multigraph V E} {o : V}
    (T : RootedBlockTree G o) : Bool → (Finset E → ℚ) → ℚ → Prop :=
  RootedBlockTree.rec
    (motive := fun {_ E'} _ _ _ _ _ _ _ => Bool → (Finset E' → ℚ) → ℚ → Prop)
    (fun B o _ isRoot μ w =>
      if isRoot then SatisfiesUnrootedBound B μ w else SatisfiesRootedBound B o μ w)
    (fun G _ S _ _ _ _ ihL ihR isRoot μ w =>
      ihL isRoot (projDist G (leftProj S) μ) w ∧
      ihR false (projDist G (rightProj S) μ) w)
    T

/-- Convenience wrapper for the full tree rooted at `ρ` (`isRoot = true`). -/
abbrev SatisfiesAllBlockBounds.{u} {V E : Type u} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Coset.Multigraph V E} {ρ : V}
    (T : RootedBlockTree G ρ) (μ : Finset E → ℚ) (w : ℚ) : Prop :=
  SatisfiesTreeBounds T true μ w

/-- Leaf unrooted Kruskal price bound on a block `B` without requiring `HasUniformHalfMarginals`:
only `edgeMarginal B μ e ≤ w` and `SatisfiesUnrootedBound B μ w` are needed. -/
lemma leaf_unrooted_kruskal_bound.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (B : Coset.Multigraph V E) [Nonempty V] (h3 : IsKEdgeConnected B 3)
    (μ : Finset E → ℚ) (hμ : IsEvenProbDist B μ) (w : ℚ)
    (hmarg : ∀ e : E, edgeMarginal B μ e ≤ w)
    (hunroot : SatisfiesUnrootedBound B μ w) :
    ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
      ∃ D : Finset E → Finset E,
        (∀ A ∈ B.coset ∅, Disjoint (D A) A ∧ (B.toSimpleGraph (A ∪ D A)).Preconnected) ∧
        ∑ A ∈ B.coset ∅, (μ A : ℝ) * ∑ e : E, c e * (completionMult A (D A) e : ℝ) ≤
          (w : ℝ) * ∑ e : E, c e := by
  intro c hc
  have hconnB : B.Connected := three_edge_connected_connected h3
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
          μ A.1 = edgeMarginal B μ e := by
        unfold edgeMarginal
        rw [Finset.sum_filter,
            Finset.sum_coe_sort (B.coset ∅) (fun A => if e ∈ A then μ A else 0),
            Finset.sum_filter]
      rw [hrew]
      exact hmarg e)
    (fun {I} _ _ π h2 hcp => by
      rw [Finset.sum_coe_sort (B.coset ∅) (fun A => μ A * ((B.quotientGraph π).ell (B.projEdges π A) : ℚ))]
      exact hunroot π h2 hcp)
    c hc
  have hrew_sum : (∑ ω : {A : Finset E // A ∈ B.coset ∅},
        (μ ω.1 : ℝ) * ∑ e : E, c e * (completionMult ω.1 (kruskalCompletion B ω.1 c) e : ℝ)) =
      ∑ A ∈ B.coset ∅, (μ A : ℝ) * ∑ e : E, c e * (completionMult A (kruskalCompletion B A c) e : ℝ) :=
    Finset.sum_coe_sort (B.coset ∅)
      (fun A => (μ A : ℝ) * ∑ e : E, c e * (completionMult A (kruskalCompletion B A c) e : ℝ))
  rwa [hrew_sum] at h

/-- Leaf rooted inner Kruskal price bound on `B - r` without requiring `HasUniformHalfMarginals`:
only `edgeMarginal B μ e ≤ w` and `SatisfiesRootedBound B r μ w` are needed. -/
lemma leaf_rooted_kruskal_bound.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (B : Coset.Multigraph V E) (r : V) (hreg : IsRegular B 3) (h3 : IsKEdgeConnected B 3)
    (μ : Finset E → ℚ) (hμ : IsEvenProbDist B μ) (w : ℚ)
    (hmarg : ∀ e : E, edgeMarginal B μ e ≤ w)
    (hrooted : SatisfiesRootedBound B r μ w) :
    ∀ c : B.delEdge r → ℝ, (∀ e, 0 ≤ c e) →
      ∃ D_in : Finset E → Finset (B.delEdge r),
        (∀ A ∈ B.coset ∅,
          Disjoint (D_in A) (B.restrictDel r A) ∧
          ((B.deleteVertex r).toSimpleGraph (B.restrictDel r A ∪ D_in A)).Preconnected) ∧
        ∑ A ∈ B.coset ∅, (μ A : ℝ) *
            ∑ e : B.delEdge r, c e * (completionMult (B.restrictDel r A) (D_in A) e : ℝ) ≤
          (w : ℝ) * ∑ e : B.delEdge r, c e := by
  intro c hc
  have hother : ∃ x : V, x ≠ r := exists_ne_of_regular_three hreg r
  have ⟨x₀, hx₀⟩ := hother
  have : Nonempty (delVert r) := ⟨⟨x₀, hx₀⟩⟩
  have hconnDel : (B.deleteVertex r).Connected :=
    deleteVertex_connected_of_three_edge_connected_cubic hreg h3 r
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
          edgeMarginal B μ e.1 := by
        unfold edgeMarginal
        rw [Finset.sum_filter,
            Finset.sum_coe_sort (B.coset ∅) (fun A => if e ∈ B.restrictDel r A then μ A else 0),
            Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ => by simp [Coset.Multigraph.restrictDel]
      rw [hrew]
      exact hmarg e.1)
    (fun {J} _ _ π_in h2 hcp_in => by
      let π := extendRootPartition r π_in
      have ⟨hcp, hcap⟩ := extendRootPartition_isConnectedPartition B r π_in hcp_in
      have hcard3 : 3 ≤ Fintype.card (Option J) := by rw [Fintype.card_option]; omega
      have hroot_ineq := hrooted π hcard3 hcp hcap
      have hcap_equiv := (B.cap_identity_budget_equiv r hother (hreg r) π hcap μ hμ.2 w).mpr hroot_ineq
      have hπr : π r = none := by simp [π, extendRootPartition]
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
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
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
          (fun e => by simp [Coset.Multigraph.restrictDel, Coset.Multigraph.projEdges, eE])
        unfold Coset.Multigraph.ell
        rw [hke.1, hke.2]
      rw [Finset.sum_coe_sort (B.coset ∅)
        (fun A => μ A * (((B.deleteVertex r).quotientGraph π_in).ell
          ((B.deleteVertex r).projEdges π_in (B.restrictDel r A)) : ℚ))]
      rw [← hcard_eq]
      have hsum_eq : ∑ A ∈ B.coset ∅, μ A *
            (((B.deleteVertex r).quotientGraph π_in).ell
              ((B.deleteVertex r).projEdges π_in (B.restrictDel r A)) : ℚ) =
          ∑ A ∈ B.coset ∅, μ A *
            (((B.quotientGraph π).deleteVertex (π r)).ell
              ((B.quotientGraph π).restrictDel (π r) (B.projEdges π A)) : ℚ) := by
        refine Finset.sum_congr rfl fun A _ => by rw [hell_eq A]
      rw [hsum_eq]
      exact hcap_equiv)
    c hc
  have hrew_sum : (∑ ω : {A : Finset E // A ∈ B.coset ∅},
        (μ ω.1 : ℝ) * ∑ e : B.delEdge r,
          c e * (completionMult (B.restrictDel r ω.1)
            (kruskalCompletion (B.deleteVertex r) (B.restrictDel r ω.1) c) e : ℝ)) =
      ∑ A ∈ B.coset ∅, (μ A : ℝ) * ∑ e : B.delEdge r,
        c e * (completionMult (B.restrictDel r A)
          (kruskalCompletion (B.deleteVertex r) (B.restrictDel r A) c) e : ℝ) :=
    Finset.sum_coe_sort (B.coset ∅)
      (fun A => (μ A : ℝ) * ∑ e : B.delEdge r,
        c e * (completionMult (B.restrictDel r A)
          (kruskalCompletion (B.deleteVertex r) (B.restrictDel r A) c) e : ℝ))
  rwa [hrew_sum] at h

/-- Mutual structural induction along `T : RootedBlockTree G o`:
- `isRoot = true` yields the unrooted price bound on `G`;
- `isRoot = false` yields the rooted inner price bound on `G - o`. -/
lemma global_block_gluing_price_bounds_aux.{u} {w : ℚ}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Coset.Multigraph V E} {o : V}
    (T : RootedBlockTree G o) :
    ∀ (isRoot : Bool), IsRegular G 3 → IsKEdgeConnected G 3 →
      ∀ (μ : Finset E → ℚ), IsEvenProbDist G μ →
      (∀ e : E, edgeMarginal G μ e ≤ w) →
      SatisfiesTreeBounds T isRoot μ w →
      if isRoot then
        (∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
          ∃ D : Finset E → Finset E,
            (∀ A ∈ G.coset ∅, Disjoint (D A) A ∧ (G.toSimpleGraph (A ∪ D A)).Preconnected) ∧
            ∑ A ∈ G.coset ∅, (μ A : ℝ) * ∑ e : E, c e * (completionMult A (D A) e : ℝ) ≤
              (w : ℝ) * ∑ e : E, c e)
      else
        (∀ c : G.delEdge o → ℝ, (∀ e, 0 ≤ c e) →
          ∃ D_in : Finset E → Finset (G.delEdge o),
            (∀ A ∈ G.coset ∅,
              Disjoint (D_in A) (G.restrictDel o A) ∧
              ((G.deleteVertex o).toSimpleGraph (G.restrictDel o A ∪ D_in A)).Preconnected) ∧
            ∑ A ∈ G.coset ∅, (μ A : ℝ) *
                ∑ e : G.delEdge o, c e * (completionMult (G.restrictDel o A) (D_in A) e : ℝ) ≤
              (w : ℝ) * ∑ e : G.delEdge o, c e) := by
  induction T with
  | leaf B o hmin =>
    intro isRoot hreg h3 μ hμ hmarg hT
    cases isRoot
    · simp only [SatisfiesTreeBounds, Bool.false_eq_true, ↓reduceIte] at hT ⊢
      exact leaf_rooted_kruskal_bound B o hreg h3 μ hμ w hmarg hT
    · simp only [SatisfiesTreeBounds, ↓reduceIte] at hT ⊢
      have : Nonempty _ := ⟨o⟩
      exact leaf_unrooted_kruskal_bound B h3 μ hμ w hmarg hT
  | split G o S ho hS left right ihL ihR =>
    intro isRoot hreg h3 μ hμ hmarg hT
    let B₁ := leftBlock G S
    let B₂ := rightBlock G S
    let r₁ : Option {x // x ∈ S} := some ⟨o, ho⟩
    let μ₁ := projDist G (leftProj S) μ
    let μ₂ := projDist G (rightProj S) μ
    have hμ₁ : IsEvenProbDist B₁ μ₁ := projDist_isEvenProbDist G (leftProj S) μ hμ
    have hμ₂ : IsEvenProbDist B₂ μ₂ := projDist_isEvenProbDist G (rightProj S) μ hμ
    have hmarg₁ : ∀ e, edgeMarginal B₁ μ₁ e ≤ w := fun e => by
      dsimp only [B₁, μ₁, leftBlock]; rw [projDist_edgeMarginal]; exact hmarg e.1
    have hmarg₂ : ∀ e, edgeMarginal B₂ μ₂ e ≤ w := fun e => by
      dsimp only [B₂, μ₂, rightBlock]; rw [projDist_edgeMarginal]; exact hmarg e.1
    have hT' : SatisfiesTreeBounds left isRoot μ₁ w ∧ SatisfiesTreeBounds right false μ₂ w := hT
    have hP₂_root := ihR false (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS)
      μ₂ hμ₂ hmarg₂ hT'.2
    simp only [Bool.false_eq_true, ↓reduceIte] at hP₂_root
    cases isRoot
    · -- isRoot = false: rooted inner price bound on G - o using E(G - o) = E(B₁ - r₁) ⊔ E(B₂ - none)
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hP₁_root := ihL false (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS)
        μ₁ hμ₁ hmarg₁ hT'.1
      simp only [Bool.false_eq_true, ↓reduceIte] at hP₁_root
      intro c hc
      have hB₁_no_r : ∀ e : B₁.delEdge r₁, G.u e.1.1 ≠ o ∧ G.v e.1.1 ≠ o := by
        intro e
        constructor
        · intro h; exact e.2.1 (by change leftProj S (G.u e.1.1) = r₁; simp [leftProj, h, ho, r₁])
        · intro h; exact e.2.2 (by change leftProj S (G.v e.1.1) = r₁; simp [leftProj, h, ho, r₁])
      have hB₂_no_r : ∀ e : B₂.delEdge none, G.u e.1.1 ≠ o ∧ G.v e.1.1 ≠ o := by
        intro e
        have hu : G.u e.1.1 ∉ S := by
          have hne := e.2.1; simp only [B₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj] at hne
          by_contra h; simp [h] at hne
        have hv : G.v e.1.1 ∉ S := by
          have hne := e.2.2; simp only [B₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj] at hne
          by_contra h; simp [h] at hne
        exact ⟨fun h => hu (h ▸ ho), fun h => hv (h ▸ ho)⟩
      let c₁ : B₁.delEdge r₁ → ℝ := fun e => c ⟨e.1.1, hB₁_no_r e⟩
      let c₂ : B₂.delEdge none → ℝ := fun e => c ⟨e.1.1, hB₂_no_r e⟩
      obtain ⟨D₁, hD₁_valid, hD₁_bound⟩ := hP₁_root c₁ (fun e => hc _)
      obtain ⟨D₂, hD₂_valid, hD₂_bound⟩ := hP₂_root c₂ (fun e => hc _)
      let D_in : Finset _ → Finset (G.delEdge o) := fun A =>
        (D₁ (G.projEdges (leftProj S) A)).image (fun e => ⟨e.1.1, hB₁_no_r e⟩) ∪
        (D₂ (G.projEdges (rightProj S) A)).image (fun e => ⟨e.1.1, hB₂_no_r e⟩)
      have hdisj_sides : ∀ (e₁ : B₁.delEdge r₁) (e₂ : B₂.delEdge none), e₁.1.1 ≠ e₂.1.1 := by
        intro e₁ e₂ heq
        have hu : G.u e₂.1.1 ∉ S := by
          have hne := e₂.2.1; simp only [B₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj] at hne
          by_contra h; simp [h] at hne
        have hv : G.v e₂.1.1 ∉ S := by
          have hne := e₂.2.2; simp only [B₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj] at hne
          by_contra h; simp [h] at hne
        have h1 := (leftProj_cross_iff G S e₁.1.1).mp e₁.1.2
        rw [heq] at h1
        exact h1.elim hu hv
      have hsum_split : ∀ g : G.delEdge o → ℝ,
          ∑ e : G.delEdge o, g e =
          (∑ e : B₁.delEdge r₁, g ⟨e.1.1, hB₁_no_r e⟩) +
          (∑ e : B₂.delEdge none, g ⟨e.1.1, hB₂_no_r e⟩) := by
        intro g
        let E₁ : Finset (G.delEdge o) := Finset.univ.filter fun e => G.u e.1 ∈ S ∨ G.v e.1 ∈ S
        let E₂ : Finset (G.delEdge o) := Finset.univ.filter fun e => G.u e.1 ∉ S ∧ G.v e.1 ∉ S
        have hpart : E₁ ∪ E₂ = Finset.univ := by
          ext e; simp only [E₁, E₂, mem_union, mem_filter, mem_univ, true_and]; tauto
        have hdisj : Disjoint E₁ E₂ := by
          rw [Finset.disjoint_left]; intro e h1 h2
          simp only [E₁, E₂, mem_filter, mem_univ, true_and] at h1 h2; tauto
        have hsum1 : ∑ e : B₁.delEdge r₁, g ⟨e.1.1, hB₁_no_r e⟩ = ∑ e ∈ E₁, g e := by
          symm
          apply Finset.sum_bij (fun e he =>
            ⟨⟨e.1, (leftProj_cross_iff G S e.1).mpr (mem_filter.mp he).2⟩,
              ⟨fun h => e.2.1 (by
                change leftProj S (G.u e.1) = some ⟨o, ho⟩ at h
                unfold leftProj at h; split_ifs at h
                exact congrArg Subtype.val (Option.some.inj h)),
               fun h => e.2.2 (by
                change leftProj S (G.v e.1) = some ⟨o, ho⟩ at h
                unfold leftProj at h; split_ifs at h
                exact congrArg Subtype.val (Option.some.inj h))⟩⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun x : B₁.delEdge r₁ => x.1.1) h)
          · intro e _
            exact ⟨⟨e.1.1, hB₁_no_r e⟩,
              mem_filter.mpr ⟨Finset.mem_univ _, (leftProj_cross_iff G S e.1.1).mp e.1.2⟩, rfl⟩
          · intro _ _; rfl
        have hsum2 : ∑ e : B₂.delEdge none, g ⟨e.1.1, hB₂_no_r e⟩ = ∑ e ∈ E₂, g e := by
          symm
          apply Finset.sum_bij (fun e he =>
            have hboth := (mem_filter.mp he).2
            ⟨⟨e.1, (rightProj_cross_iff G S e.1).mpr (Or.inl hboth.1)⟩,
              by simp [B₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj, hboth.1, hboth.2]⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun x : B₂.delEdge none => x.1.1) h)
          · intro e _
            have hu : G.u e.1.1 ∉ S := by
              have hne := e.2.1; simp only [B₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj] at hne
              by_contra h; simp [h] at hne
            have hv : G.v e.1.1 ∉ S := by
              have hne := e.2.2; simp only [B₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj] at hne
              by_contra h; simp [h] at hne
            exact ⟨⟨e.1.1, hB₂_no_r e⟩, mem_filter.mpr ⟨Finset.mem_univ _, ⟨hu, hv⟩⟩, rfl⟩
          · intro _ _; rfl
        rw [hsum1, hsum2, ← Finset.sum_union hdisj, hpart]
      refine ⟨D_in, ?_, ?_⟩
      · intro A hA
        have hv1 := hD₁_valid _ (G.projEdges_mem_coset_empty (leftProj S) hA)
        have hv2 := hD₂_valid _ (G.projEdges_mem_coset_empty (rightProj S) hA)
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro e heD heA
          have heA' : e.1 ∈ A := (mem_filter.mp heA).2
          rcases Finset.mem_union.mp heD with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, heq⟩
            have hval : e₁.1.1 = e.1 := congrArg Subtype.val heq
            exact Finset.disjoint_left.mp hv1.1 he₁
              (mem_filter.mpr ⟨Finset.mem_univ _, mem_filter.mpr ⟨Finset.mem_univ _, hval ▸ heA'⟩⟩)
          · rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, heq⟩
            have hval : e₂.1.1 = e.1 := congrArg Subtype.val heq
            exact Finset.disjoint_left.mp hv2.1 he₂
              (mem_filter.mpr ⟨Finset.mem_univ _, mem_filter.mpr ⟨Finset.mem_univ _, hval ▸ heA'⟩⟩)
        · apply contraction_connected_lift_rooted G S o ho (G.restrictDel o A ∪ D_in A)
          · intro x y
            refine (B₁.deleteVertex r₁).reachable_mono ?_ (hv1.2 x y)
            intro e₁ he₁
            simp only [Coset.Multigraph.restrictDel, Coset.Multigraph.projEdges,
              mem_filter, mem_univ, true_and, mem_image, mem_union]
            rcases Finset.mem_union.mp he₁ with hA1 | hD1
            · refine ⟨⟨e₁.1.1, hB₁_no_r e₁⟩, Or.inl (mem_filter.mp (mem_filter.mp hA1).2).2, rfl⟩
            · refine ⟨⟨e₁.1.1, hB₁_no_r e₁⟩, Or.inr (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ hD1)), rfl⟩
          · intro x y
            refine (B₂.deleteVertex none).reachable_mono ?_ (hv2.2 x y)
            intro e₂ he₂
            simp only [Coset.Multigraph.restrictDel, Coset.Multigraph.projEdges,
              mem_filter, mem_univ, true_and, mem_image, mem_union]
            rcases Finset.mem_union.mp he₂ with hA2 | hD2
            · refine ⟨⟨e₂.1.1, hB₂_no_r e₂⟩, Or.inl (mem_filter.mp (mem_filter.mp hA2).2).2, rfl⟩
            · refine ⟨⟨e₂.1.1, hB₂_no_r e₂⟩, Or.inr (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ hD2)), rfl⟩
      · have hcost_split : ∀ A : Finset _,
            ∑ e : G.delEdge o, c e * (completionMult (G.restrictDel o A) (D_in A) e : ℝ) =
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
            have hmA : (⟨e.1.1, hB₁_no_r e⟩ : G.delEdge o) ∈ G.restrictDel o A ↔
                e ∈ B₁.restrictDel r₁ (G.projEdges (leftProj S) A) := by
              simp [Coset.Multigraph.restrictDel, Coset.Multigraph.projEdges]
            have hmD : (⟨e.1.1, hB₁_no_r e⟩ : G.delEdge o) ∈ D_in A ↔
                e ∈ D₁ (G.projEdges (leftProj S) A) := by
              simp only [D_in, mem_union, mem_image]
              constructor
              · rintro (⟨e₁, he₁, heq⟩ | ⟨e₂, _, heq⟩)
                · have hval : e₁.1.1 = e.1.1 := congrArg (fun x : G.delEdge o => x.1) heq
                  exact (Subtype.ext (Subtype.ext hval) : e₁ = e) ▸ he₁
                · exact absurd (congrArg Subtype.val heq).symm (hdisj_sides e e₂)
              · intro h; exact Or.inl ⟨e, h, rfl⟩
            simp [completionMult, hmA, hmD]
          · refine Finset.sum_congr rfl fun e _ => ?_
            congr 1
            have hmA : (⟨e.1.1, hB₂_no_r e⟩ : G.delEdge o) ∈ G.restrictDel o A ↔
                e ∈ B₂.restrictDel none (G.projEdges (rightProj S) A) := by
              simp [Coset.Multigraph.restrictDel, Coset.Multigraph.projEdges]
            have hmD : (⟨e.1.1, hB₂_no_r e⟩ : G.delEdge o) ∈ D_in A ↔
                e ∈ D₂ (G.projEdges (rightProj S) A) := by
              simp only [D_in, mem_union, mem_image]
              constructor
              · rintro (⟨e₁, _, heq⟩ | ⟨e₂, he₂, heq⟩)
                · exact absurd (congrArg Subtype.val heq) (hdisj_sides e₁ e)
                · have hval : e₂.1.1 = e.1.1 := congrArg (fun x : G.delEdge o => x.1) heq
                  exact (Subtype.ext (Subtype.ext hval) : e₂ = e) ▸ he₂
              · intro h; exact Or.inr ⟨e, h, rfl⟩
            simp [completionMult, hmA, hmD]
        simp_rw [hcost_split, mul_add, Finset.sum_add_distrib]
        rw [← projDist_expectation_real G (leftProj S) μ
              (f := fun A₁ => ∑ e : B₁.delEdge r₁,
                c₁ e * (completionMult (B₁.restrictDel r₁ A₁) (D₁ A₁) e : ℝ)),
            ← projDist_expectation_real G (rightProj S) μ
              (f := fun A₂ => ∑ e : B₂.delEdge none,
                c₂ e * (completionMult (B₂.restrictDel none A₂) (D₂ A₂) e : ℝ)),
            hsum_split c, mul_add]
        exact add_le_add hD₁_bound hD₂_bound
    · -- isRoot = true: unrooted price bound on G using E(G) = E(B₁) ⊔ E(B₂ - none)
      simp only [↓reduceIte]
      have hP₁_unroot := ihL true (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS)
        μ₁ hμ₁ hmarg₁ hT'.1
      simp only [↓reduceIte] at hP₁_unroot
      intro c hc
      let c₁ : G.crossEdge (leftProj S) → ℝ := fun e => c e.1
      let c₂ : B₂.delEdge none → ℝ := fun e => c e.1.1
      obtain ⟨D₁, hD₁_valid, hD₁_bound⟩ := hP₁_unroot c₁ (fun e => hc e.1)
      obtain ⟨D₂, hD₂_valid, hD₂_bound⟩ := hP₂_root c₂ (fun e => hc e.1.1)
      let D : Finset _ → Finset _ := fun A =>
        (D₁ (G.projEdges (leftProj S) A)).image Subtype.val ∪
        (D₂ (G.projEdges (rightProj S) A)).image (fun e => e.1.1)
      have hdisj_sides : ∀ (e₁ : G.crossEdge (leftProj S)) (e₂ : B₂.delEdge none), e₁.1 ≠ e₂.1.1 := by
        intro e₁ e₂ heq
        have hu : G.u e₂.1.1 ∉ S := by
          have hne := e₂.2.1; simp only [B₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj] at hne
          by_contra h; simp [h] at hne
        have hv : G.v e₂.1.1 ∉ S := by
          have hne := e₂.2.2; simp only [B₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj] at hne
          by_contra h; simp [h] at hne
        have h1 := (leftProj_cross_iff G S e₁.1).mp e₁.2
        rw [heq] at h1
        exact h1.elim hu hv
      have hsum_split : ∀ g : _ → ℝ,
          ∑ e, g e =
          (∑ e : G.crossEdge (leftProj S), g e.1) + (∑ e : B₂.delEdge none, g e.1.1) := by
        intro g
        let E₁ : Finset _ := Finset.univ.filter fun e => G.u e ∈ S ∨ G.v e ∈ S
        let E₂ : Finset _ := Finset.univ.filter fun e => G.u e ∉ S ∧ G.v e ∉ S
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
              by simp [B₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj, hboth.1, hboth.2]⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg (fun x => x.1.1) h
          · intro e _
            have hu : G.u e.1.1 ∉ S := by
              have hne := e.2.1; simp only [B₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj] at hne
              by_contra h; simp [h] at hne
            have hv : G.v e.1.1 ∉ S := by
              have hne := e.2.2; simp only [B₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj] at hne
              by_contra h; simp [h] at hne
            exact ⟨e.1.1, mem_filter.mpr ⟨Finset.mem_univ _, ⟨hu, hv⟩⟩, rfl⟩
          · intro _ _; rfl
        rw [hsum1, hsum2, ← Finset.sum_union hdisj, hpart]
      refine ⟨D, ?_, ?_⟩
      · intro A hA
        have hv1 := hD₁_valid _ (G.projEdges_mem_coset_empty (leftProj S) hA)
        have hv2 := hD₂_valid _ (G.projEdges_mem_coset_empty (rightProj S) hA)
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro e heD heA
          rcases Finset.mem_union.mp heD with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
            exact Finset.disjoint_left.mp hv1.1 he₁ (mem_filter.mpr ⟨Finset.mem_univ _, heA⟩)
          · rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, rfl⟩
            exact Finset.disjoint_left.mp hv2.1 he₂
              (mem_filter.mpr ⟨Finset.mem_univ _, mem_filter.mpr ⟨Finset.mem_univ _, heA⟩⟩)
        · apply contraction_connected_lift G S (A ∪ D A)
          · intro x y
            refine B₁.reachable_mono ?_ (hv1.2 x y)
            intro e₁ he₁
            simp only [Coset.Multigraph.projEdges, mem_filter, mem_univ, true_and, mem_union]
            rcases Finset.mem_union.mp he₁ with hA1 | hD1
            · exact Or.inl (mem_filter.mp hA1).2
            · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hD1))
          · intro x y
            refine (B₂.deleteVertex none).reachable_mono ?_ (hv2.2 x y)
            intro e₂ he₂
            simp only [Coset.Multigraph.restrictDel, Coset.Multigraph.projEdges,
              mem_filter, mem_univ, true_and, mem_union]
            rcases Finset.mem_union.mp he₂ with hA2 | hD2
            · exact Or.inl (mem_filter.mp (mem_filter.mp hA2).2).2
            · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hD2))
      · have hcost_split : ∀ A : Finset _,
            ∑ e, c e * (completionMult A (D A) e : ℝ) =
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
            have hmA : e.1 ∈ A ↔ e ∈ G.projEdges (leftProj S) A := by simp [Coset.Multigraph.projEdges]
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
              simp [Coset.Multigraph.restrictDel, Coset.Multigraph.projEdges]
            have hmD : e.1.1 ∈ D A ↔ e ∈ D₂ (G.projEdges (rightProj S) A) := by
              simp only [D, mem_union, mem_image]
              constructor
              · rintro (⟨e₁, _, heq⟩ | ⟨e₂, he₂, heq⟩)
                · exact absurd heq (hdisj_sides e₁ e)
                · exact (Subtype.ext (Subtype.ext heq)) ▸ he₂
              · intro h; exact Or.inr ⟨e, h, rfl⟩
            simp [completionMult, hmA, hmD]
        simp_rw [hcost_split, mul_add, Finset.sum_add_distrib]
        rw [← projDist_expectation_real G (leftProj S) μ
              (f := fun A₁ => ∑ e : G.crossEdge (leftProj S),
                c₁ e * (completionMult A₁ (D₁ A₁) e : ℝ)),
            ← projDist_expectation_real G (rightProj S) μ
              (f := fun A₂ => ∑ e : B₂.delEdge none,
                c₂ e * (completionMult (B₂.restrictDel none A₂) (D₂ A₂) e : ℝ)),
            hsum_split c, mul_add]
        exact add_le_add hD₁_bound hD₂_bound

/-- **Global-Law Block Gluing Price Bounds (Lemma 7.2):**
Given ONE global even-subgraph probability distribution `μ` on `G.coset ∅` with
`edgeMarginal G μ e ≤ w` satisfying the root unrooted partition bound and every child
block's rooted partition bound along `T : RootedBlockTree G ρ`, for every nonnegative cost
`c : E → ℝ` there is a spanning tour completion `D` disjoint from `A` with expected load
`≤ w · ∑ e, c e`. -/
theorem global_block_gluing_price_bounds.{u} {w : ℚ} (_hw : (2 : ℚ) / 3 ≤ w)
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (ρ : V) (hreg : IsRegular G 3)
    (h3 : IsKEdgeConnected G 3)
    (T : RootedBlockTree G ρ) (μ : Finset E → ℚ)
    (hμ : IsEvenProbDist G μ)
    (hmarg : ∀ e : E, edgeMarginal G μ e ≤ w)
    (hBlocks : SatisfiesAllBlockBounds T μ w) :
    ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
      ∃ D : Finset E → Finset E,
        (∀ A ∈ G.coset ∅, Disjoint (D A) A ∧ (G.toSimpleGraph (A ∪ D A)).Preconnected) ∧
        ∑ A ∈ G.coset ∅, (μ A : ℝ) * ∑ e : E, c e * (completionMult A (D A) e : ℝ) ≤
          (w : ℝ) * ∑ e : E, c e := by
  have h := global_block_gluing_price_bounds_aux (w := w) T true hreg h3 μ hμ hmarg hBlocks
  simpa using h

/-- **Global-Law Uniform Tour Cover (Lemma 7.2, second assertion):**
Converts `global_block_gluing_price_bounds` via Hahn–Banach separation
(`BlockGluing.price_bound_to_uniform_tour_cover`) into a single finite-support distribution
of tours of multiplicity `≤ 2`, with base marginal `μ` and expected edge load `≤ w`. -/
theorem global_block_gluing_uniform_tour_cover.{u} {w : ℚ} (hw : (2 : ℚ) / 3 ≤ w)
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (ρ : V) (hreg : IsRegular G 3)
    (h3 : IsKEdgeConnected G 3)
    (T : RootedBlockTree G ρ) (μ : Finset E → ℚ)
    (hμ : IsEvenProbDist G μ)
    (hmarg : ∀ e : E, edgeMarginal G μ e ≤ w)
    (hBlocks : SatisfiesAllBlockBounds T μ w) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (Aω Dω : Ω → Finset E),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, Aω ω ∈ G.coset ∅ ∧ Disjoint (Dω ω) (Aω ω) ∧
        IsTour G (completionMult (Aω ω) (Dω ω)) ∧
        ∀ e : E, completionMult (Aω ω) (Dω ω) e ≤ 2) ∧
      (∀ A ∈ G.coset ∅, ∑ ω ∈ Finset.univ.filter (fun ω => Aω ω = A), p ω = (μ A : ℝ)) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (completionMult (Aω ω) (Dω ω) e : ℝ) ≤ (w : ℝ)) :=
  price_bound_to_uniform_tour_cover G (three_edge_connected_connected h3) μ hμ w
    (global_block_gluing_price_bounds hw G ρ hreg h3 T μ hμ hmarg hBlocks)

/-- **Exact `= w` Multiplicity-2 Global-Law Tour Cover:**
For any `w ∈ [2/3, 1]`, upgrades `global_block_gluing_uniform_tour_cover` via
`BlockGluing.exact_alpha_padding_mult_le_two_real` to exact expected edge load `= w` on
every edge `e : E`. -/
theorem global_block_gluing_exact_uniform_tour_cover.{u} {w : ℚ}
    (hw : (2 : ℚ) / 3 ≤ w) (hw1 : w ≤ 1)
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Coset.Multigraph V E) (ρ : V) (hreg : IsRegular G 3)
    (h3 : IsKEdgeConnected G 3)
    (T : RootedBlockTree G ρ) (μ : Finset E → ℚ)
    (hμ : IsEvenProbDist G μ)
    (hmarg : ∀ e : E, edgeMarginal G μ e ≤ w)
    (hBlocks : SatisfiesAllBlockBounds T μ w) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (p : Ω → ℝ) (W : Ω → E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧
      (∑ ω : Ω, p ω = 1) ∧
      (∀ ω, IsTour G (W ω)) ∧
      (∀ ω e, W ω e ≤ 2) ∧
      (∀ e : E, ∑ ω : Ω, p ω * (W ω e : ℝ) = (w : ℝ)) := by
  obtain ⟨Ω₀, inst₀, p₀, Aω, Dω, hp₀_nn, hp₀_sum, hvalid, _, hload⟩ :=
    global_block_gluing_uniform_tour_cover hw G ρ hreg h3 T μ hμ hmarg hBlocks
  let _ : Fintype Ω₀ := inst₀
  let W₀ : Ω₀ → E → ℕ := fun ω => completionMult (Aω ω) (Dω ω)
  have hw1R : (w : ℝ) ≤ 1 := by exact_mod_cast hw1
  obtain ⟨p', W', hp'_nn, hp'_sum, hTour', hle2', hexact⟩ :=
    exact_alpha_padding_mult_le_two_real G p₀ hp₀_nn hp₀_sum W₀
      (fun ω => (hvalid ω).2.2.1) (fun ω e => (hvalid ω).2.2.2 e) (w : ℝ) hw1R hload
  refine ⟨ULift.{u} Ω₀ × (E → Bool), inferInstance,
    fun x => p' (x.1.down, x.2), fun x => W' (x.1.down, x.2),
    fun x => hp'_nn (x.1.down, x.2), ?_, fun x => hTour' (x.1.down, x.2),
    fun x e => hle2' (x.1.down, x.2) e, ?_⟩
  · let eEquiv : ULift.{u} Ω₀ × (E → Bool) ≃ Ω₀ × (E → Bool) :=
      Equiv.prodCongr Equiv.ulift (Equiv.refl _)
    exact (Fintype.sum_equiv eEquiv (fun x => p' (x.1.down, x.2)) p' (fun _ => rfl)).trans hp'_sum
  · intro e
    let eEquiv : ULift.{u} Ω₀ × (E → Bool) ≃ Ω₀ × (E → Bool) :=
      Equiv.prodCongr Equiv.ulift (Equiv.refl _)
    exact (Fintype.sum_equiv eEquiv (fun x => p' (x.1.down, x.2) * (W' (x.1.down, x.2) e : ℝ))
      (fun y => p' y * (W' y e : ℝ)) (fun _ => rfl)).trans (hexact e)

end GlobalBlockGluing

/-! ## Section 4: Top-Down Global 2-Factor Splicing on `RootedBlockTree` -/

section GlobalFactorSplicing

/-- Recursive specification that a global edge set `F` projects to a valid square-merged
`BlockFactor B o` at every leaf block of `T : RootedBlockTree G o`. -/
def IsSplicedBlockFactor.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Coset.Multigraph V E} {o : V}
    (T : RootedBlockTree G o) : Finset E → Prop :=
  RootedBlockTree.rec
    (motive := fun {_ E'} _ _ _ _ _ _ _ => Finset E' → Prop)
    (fun B o _ F => IsTwoFactor B F ∧ MeetsThreeFourCuts B F ∧ ¬ HasForbiddenSquare B F o)
    (fun G _ S _ _ _ _ ihL ihR F =>
      ihL (G.projEdges (leftProj S) F) ∧ ihR (G.projEdges (rightProj S) F))
    T

/-- **Top-Down Global Factor Splicing (`splice_global_factor_on_tree`, Section 7.3):**
Given any `T : RootedBlockTree G o` and any edge `e₀` incident to `o`, top-down recursion
applying `exists_square_merged_factor` at every leaf block and gluing across every 3-edge cut
constructs ONE global 2-factor `F` of `G` omitting `e₀`, meeting every 3- and 4-edge cut of
`G`, and projecting to a valid `BlockFactor B o_B` at every leaf block of `T`. -/
theorem splice_global_factor_on_tree.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Coset.Multigraph V E} {o : V}
    (T : RootedBlockTree G o) :
    IsRegular G 3 → IsKEdgeConnected G 3 →
      ∀ (e₀ : E), e₀ ∈ incidentEdges G o →
      ∃ F : Finset E,
        IsTwoFactor G F ∧
        e₀ ∉ F ∧
        MeetsThreeFourCuts G F ∧
        IsSplicedBlockFactor T F := by
  induction T with
  | leaf B o hmin =>
    intro _ _ e₀ he₀
    obtain ⟨BF, he₀_not⟩ := exists_square_merged_factor B hmin o e₀ he₀
    exact ⟨BF.edges, BF.isTwoFactor, he₀_not, BF.meetsCuts,
      ⟨BF.isTwoFactor, BF.meetsCuts, BF.noSquare⟩⟩
  | split G o S ho hS left right ihL ihR =>
    intro hreg h3 e₀ he₀
    have he₀_inc : G.u e₀ = o ∨ G.v e₀ = o := (Finset.mem_filter.mp he₀).2
    have he₀_inS : G.u e₀ ∈ S ∨ G.v e₀ ∈ S :=
      he₀_inc.elim (fun h => Or.inl (h ▸ ho)) (fun h => Or.inr (h ▸ ho))
    let e₀₁ : G.crossEdge (leftProj S) := ⟨e₀, (leftProj_cross_iff G S e₀).mpr he₀_inS⟩
    have he₀₁_inc : e₀₁ ∈ incidentEdges (leftBlock G S) (some ⟨o, ho⟩) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases he₀_inc with hu | hv
      · left; simp [e₀₁, leftBlock, Coset.Multigraph.quotientGraph, leftProj, hu, ho]
      · right; simp [e₀₁, leftBlock, Coset.Multigraph.quotientGraph, leftProj, hv, ho]
    obtain ⟨F₁, hF₁_2, he₀₁_not, hF₁_m, hSpl₁⟩ :=
      ihL (leftBlock_regular hreg hS) (leftBlock_three_edge_connected h3 hS) e₀₁ he₀₁_inc
    -- Find the unique cut edge em₁ ∈ G.edgesCut S omitted by F₁ at cap vertex `none` of leftBlock G S
    have hcap_inc : ((Finset.univ : Finset (G.crossEdge (leftProj S))).filter
        fun e => (leftBlock G S).u e = none ∨ (leftBlock G S).v e = none).card = 3 :=
      leftBlock_regular hreg hS none
    have hcap_F1 : (F₁.filter
        fun e => (leftBlock G S).u e = none ∨ (leftBlock G S).v e = none).card = 2 :=
      hF₁_2 none
    have hsub_cap : (F₁.filter fun e => (leftBlock G S).u e = none ∨ (leftBlock G S).v e = none) ⊆
        (Finset.univ.filter fun e => (leftBlock G S).u e = none ∨ (leftBlock G S).v e = none) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hdiff_card : ((Finset.univ.filter fun e => (leftBlock G S).u e = none ∨ (leftBlock G S).v e = none) \
        (F₁.filter fun e => (leftBlock G S).u e = none ∨ (leftBlock G S).v e = none)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub_cap, hcap_inc, hcap_F1]
    obtain ⟨em₁, hem₁_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hem₁_mem : em₁ ∈ (Finset.univ.filter fun e => (leftBlock G S).u e = none ∨ (leftBlock G S).v e = none) \
        (F₁.filter fun e => (leftBlock G S).u e = none ∨ (leftBlock G S).v e = none) := by
      rw [hem₁_eq]; simp
    have hem₁_inc : (leftBlock G S).u em₁ = none ∨ (leftBlock G S).v em₁ = none :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hem₁_mem).1).2
    have hem₁_notF1 : em₁ ∉ F₁ := fun h =>
      (Finset.mem_sdiff.mp hem₁_mem).2 (Finset.mem_filter.mpr ⟨h, hem₁_inc⟩)
    have hem₁_cut : em₁.1 ∈ G.edgesCut S := by
      have h1 := (leftProj_cross_iff G S em₁.1).mp em₁.2
      rw [mem_edgesCut_iff]
      simp only [leftBlock, Coset.Multigraph.quotientGraph, leftProj] at hem₁_inc
      rcases hem₁_inc with hu | hv
      · have huS : G.u em₁.1 ∉ S := by by_contra h; simp [h] at hu
        exact Or.inr ⟨huS, h1.resolve_left huS⟩
      · have hvS : G.v em₁.1 ∉ S := by by_contra h; simp [h] at hv
        exact Or.inl ⟨h1.resolve_right hvS, hvS⟩
    let em₂ : G.crossEdge (rightProj S) := ⟨em₁.1, (mem_edgesCut_cross_both hem₁_cut).2⟩
    have hem₂_inc : em₂ ∈ incidentEdges (rightBlock G S) none := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [mem_edgesCut_iff] at hem₁_cut
      rcases hem₁_cut with ⟨hu, _⟩ | ⟨_, hv⟩
      · left; simp [em₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj, hu]
      · right; simp [em₂, rightBlock, Coset.Multigraph.quotientGraph, rightProj, hv]
    obtain ⟨F₂, hF₂_2, hem₂_not, hF₂_m, hSpl₂⟩ :=
      ihR (rightBlock_regular hreg hS) (rightBlock_three_edge_connected h3 hS) em₂ hem₂_inc
    -- Verify MatchingCut G S F₁ F₂
    have hmatch : MatchingCut G S F₁ F₂ := by
      have hF1_cut_iff : ∀ e, e ∈ G.edgesCut S →
          ((∃ h₁, (⟨e, h₁⟩ : G.crossEdge (leftProj S)) ∈ F₁) ↔ e ≠ em₁.1) := by
        intro e he
        have hcr := (mem_edgesCut_cross_both he).1
        have hinc_e : (leftBlock G S).u ⟨e, hcr⟩ = none ∨ (leftBlock G S).v ⟨e, hcr⟩ = none := by
          rw [mem_edgesCut_iff] at he
          rcases he with ⟨_, hv⟩ | ⟨hu, _⟩
          · right; simp [leftBlock, Coset.Multigraph.quotientGraph, leftProj, hv]
          · left; simp [leftBlock, Coset.Multigraph.quotientGraph, leftProj, hu]
        constructor
        · rintro ⟨h₁, hm⟩ heq
          have : (⟨e, h₁⟩ : G.crossEdge (leftProj S)) = em₁ := Subtype.ext heq
          exact hem₁_notF1 (this ▸ hm)
        · intro hne
          refine ⟨hcr, ?_⟩
          by_contra hn
          have hmem : (⟨e, hcr⟩ : G.crossEdge (leftProj S)) ∈
              (Finset.univ.filter fun x => (leftBlock G S).u x = none ∨ (leftBlock G S).v x = none) \
              (F₁.filter fun x => (leftBlock G S).u x = none ∨ (leftBlock G S).v x = none) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc_e⟩,
              fun h => hn (Finset.mem_filter.mp h).1⟩
          rw [hem₁_eq, Finset.mem_singleton] at hmem
          exact hne (congrArg Subtype.val hmem)
      have hF2_cut_iff : ∀ e, e ∈ G.edgesCut S →
          ((∃ h₂, (⟨e, h₂⟩ : G.crossEdge (rightProj S)) ∈ F₂) ↔ e ≠ em₁.1) := by
        have hcap2_inc : ((Finset.univ : Finset (G.crossEdge (rightProj S))).filter
            fun e => (rightBlock G S).u e = none ∨ (rightBlock G S).v e = none).card = 3 :=
          rightBlock_regular hreg hS none
        have hcap2_F2 : (F₂.filter
            fun e => (rightBlock G S).u e = none ∨ (rightBlock G S).v e = none).card = 2 :=
          hF₂_2 none
        have hsub2 : (F₂.filter fun e => (rightBlock G S).u e = none ∨ (rightBlock G S).v e = none) ⊆
            (Finset.univ.filter fun e => (rightBlock G S).u e = none ∨ (rightBlock G S).v e = none) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        have hdiff2 : (Finset.univ.filter fun e => (rightBlock G S).u e = none ∨ (rightBlock G S).v e = none) \
            (F₂.filter fun e => (rightBlock G S).u e = none ∨ (rightBlock G S).v e = none) = {em₂} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · rw [Finset.singleton_subset_iff]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hem₂_inc).2⟩,
              fun h => hem₂_not (Finset.mem_filter.mp h).1⟩
          · rw [Finset.card_sdiff_of_subset hsub2, hcap2_inc, hcap2_F2, Finset.card_singleton]
        intro e he
        have hcr := (mem_edgesCut_cross_both he).2
        have hinc_e : (rightBlock G S).u ⟨e, hcr⟩ = none ∨ (rightBlock G S).v ⟨e, hcr⟩ = none := by
          rw [mem_edgesCut_iff] at he
          rcases he with ⟨hu, _⟩ | ⟨_, hv⟩
          · left; simp [rightBlock, Coset.Multigraph.quotientGraph, rightProj, hu]
          · right; simp [rightBlock, Coset.Multigraph.quotientGraph, rightProj, hv]
        constructor
        · rintro ⟨h₂, hm⟩ heq
          have : (⟨e, h₂⟩ : G.crossEdge (rightProj S)) = em₂ := Subtype.ext heq
          exact hem₂_not (this ▸ hm)
        · intro hne
          refine ⟨hcr, ?_⟩
          by_contra hn
          have hmem : (⟨e, hcr⟩ : G.crossEdge (rightProj S)) ∈
              (Finset.univ.filter fun x => (rightBlock G S).u x = none ∨ (rightBlock G S).v x = none) \
              (F₂.filter fun x => (rightBlock G S).u x = none ∨ (rightBlock G S).v x = none) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc_e⟩,
              fun h => hn (Finset.mem_filter.mp h).1⟩
          rw [hdiff2, Finset.mem_singleton] at hmem
          exact hne (congrArg Subtype.val hmem)
      intro e he
      rw [hF1_cut_iff e he, hF2_cut_iff e he]
    obtain ⟨hF2, hFm⟩ := glueEdges_twoFactor_meetsThreeFourCuts G hreg hS hF₁_2 hF₂_2 hF₁_m hF₂_m hmatch
    have ⟨hp1, hp2⟩ := proj_glueEdges_eq hmatch
    refine ⟨glueEdges G S F₁ F₂, hF2, ?_, hFm, ?_, ?_⟩
    · intro hmem
      have : e₀₁ ∈ G.projEdges (leftProj S) (glueEdges G S F₁ F₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      rw [hp1] at this
      exact he₀₁_not this
    · rwa [hp1]
    · rwa [hp2]

/-- Convenience wrapper constructing a spliced global 2-factor on `T : RootedBlockTree G ρ`
without specifying an omitted root edge upfront. -/
theorem exists_spliced_global_factor_on_tree.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Coset.Multigraph V E} {ρ : V}
    (T : RootedBlockTree G ρ) (hreg : IsRegular G 3) (h3 : IsKEdgeConnected G 3) :
    ∃ F : Finset E,
      IsTwoFactor G F ∧
      MeetsThreeFourCuts G F ∧
      IsSplicedBlockFactor T F := by
  have hpos : 0 < (incidentEdges G ρ).card := by
    have h3ρ : G.deg Finset.univ ρ = 3 := hreg ρ
    unfold incidentEdges Coset.Multigraph.deg at *
    omega
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
  obtain ⟨F, hF2, _, hFm, hSpl⟩ := splice_global_factor_on_tree T hreg h3 e₀ he₀
  exact ⟨F, hF2, hFm, hSpl⟩

end GlobalFactorSplicing

end CubicTSP.EightNinths
