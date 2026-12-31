module
public import CubicTSP.EightNinthsDefs
public import CubicTSP.CubicExpansion

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Finset
open scoped BigOperators Classical
open CubicTSP.Coset
open CubicTSP.Reduction
open CubicTSP.BlockGluing
open CubicTSP.EightNinths

namespace CubicTSP.GroupExpansion

/-!
# Group-Preserving Cubic Expansion and Petal/Circuit Group Structure (Section 9.2)

This module constructs the group-preserving cubic expansion `J ↦ B*` of a 3-edge-connected
multigraph `J` equipped with an even subgraph `F ∈ J.coset ∅`:
1. `replace_zero_factor_vertex_threeEC`: replaces an `f = 0` vertex `v` of degree `d ≥ 3`
   by a `d`-circuit with interlaced ports across components of `J - v`, preserving
   3-edge-connectivity and keeping all expanded groups connected and bridgeless.
2. `split_pos_factor_vertex_threeEC`: splits an `f > 0, d ≥ 4` vertex `v` into a degree-3
   vertex and a remainder joined by a link while preserving 3-edge-connectivity and
   connected bridgeless groups (via cut submodularity on `J - v`).
3. `exists_group_cubic_expansion` & `C_J_le_C_Bstar`: iterates both operations to build a
   loopless 3-edge-connected cubic multigraph `B*` of order `2m - 2p + 2h` contracting onto `J`
   with connected bridgeless groups and `C(J) ≤ C(B*)`.
4. `pure_circuit_structure` & `petal_group_structure`: establishes chordlessness of pure
   pentagons/hexagons and petal groups, rules out 1-light returns, shows petal run sizes lie
   in `{(2, 3), (2, 4), (3, 3)}`, and extracts the short 4- or 5-circuit in `B*`.
-/

/-! ## Section 1: `Coset.Multigraph` Helpers, Cut Submodularity, and Isomorphism -/

section Helpers

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Rational expected number of nonempty connected components `C(G)` under the uniform
distribution on the cycle space `G.coset ∅`. -/
def C_rat (G : Coset.Multigraph V E) : ℚ :=
  (∑ A ∈ G.coset ∅, (G.cPlus A : ℚ)) / ((G.coset ∅).card : ℚ)

/-- Cut submodularity for `Coset.Multigraph`:
`|δ(X ∩ Y)| + |δ(X ∪ Y)| ≤ |δ(X)| + |δ(Y)|`. -/
theorem edgesCut_submodular (G : Coset.Multigraph V E) (X Y : Finset V) :
    (G.edgesCut (X ∩ Y)).card + (G.edgesCut (X ∪ Y)).card ≤
      (G.edgesCut X).card + (G.edgesCut Y).card := by
  have hcard (S : Finset V) : (G.edgesCut S).card = ∑ e : E, if e ∈ G.edgesCut S then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext e; simp
  rw [hcard, hcard, hcard, hcard, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  simp only [Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and, mem_inter, mem_union]
  by_cases huX : G.u e ∈ X <;> by_cases hvX : G.v e ∈ X <;>
    by_cases huY : G.u e ∈ Y <;> by_cases hvY : G.v e ∈ Y <;>
    simp [huX, hvX, huY, hvY]

/-- Cut of a singleton equals the star at that vertex. -/
lemma edgesCut_singleton (G : Coset.Multigraph V E) (v : V) :
    G.edgesCut {v} = G.starAt v := by
  ext e
  simp only [Coset.Multigraph.edgesCut, Coset.Multigraph.starAt, mem_filter, mem_univ, true_and,
    mem_singleton]
  have hne := G.loopless e
  constructor
  · rintro (⟨hu, _⟩ | ⟨_, hv⟩)
    · exact Or.inl hu
    · exact Or.inr hv
  · rintro (hu | hv)
    · exact Or.inl ⟨hu, fun hv => hne (hu.trans hv.symm)⟩
    · exact Or.inr ⟨fun hu => hne (hu.trans hv.symm), hv⟩

/-- In a 3-edge-connected multigraph on `≥ 2` vertices, every vertex has degree at least `3`. -/
lemma deg_ge_three_of_threeEC (G : Coset.Multigraph V E) (h3 : IsKEdgeConnected G 3)
    (hcard : 2 ≤ Fintype.card V) (v : V) :
    3 ≤ G.deg Finset.univ v := by
  have hne : ({v} : Finset V).Nonempty := singleton_nonempty v
  have hnu : ({v} : Finset V) ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    rw [card_singleton, card_univ] at this
    omega
  have hcut := h3 {v} hne hnu
  rwa [edgesCut_singleton, G.card_starAt v] at hcut

/-- Handshaking lemma over all vertices of a `Coset.Multigraph`: `∑ v, deg univ v = 2 * |E|`. -/
lemma sum_deg_univ (G : Coset.Multigraph V E) :
    ∑ v : V, G.deg Finset.univ v = 2 * Fintype.card E := by
  have hh := G.handshake_subset Finset.univ Finset.univ
  have hcut0 : G.edgesCut Finset.univ = ∅ := by
    ext e; simp [Coset.Multigraph.edgesCut]
  have hin : G.edgesIn Finset.univ = Finset.univ := by
    ext e; simp [Coset.Multigraph.edgesIn]
  rw [hin, hcut0, inter_univ, inter_empty, card_empty, add_zero, card_univ] at hh
  exact hh

/-- Every walk from `x ∈ S` to `y ∉ S` in `(V, A)` uses an edge of `A ∩ edgesCut S`. -/
lemma exists_edge_cut_of_reachable (G : Coset.Multigraph V E) {A : Finset E} {S : Finset V}
    {x y : V} (hx : x ∈ S) (hy : y ∉ S) (hr : (G.toSimpleGraph A).Reachable x y) :
    ∃ e ∈ A, e ∈ G.edgesCut S := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact absurd hx hy
  | @cons a b c hadj _ ih =>
    by_cases hb : b ∈ S
    · exact ih hb hy
    · rcases hadj with ⟨e, heA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨e, heA, mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hx, hb⟩⟩⟩
      · exact ⟨e, heA, mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hb, hx⟩⟩⟩

/-- Every connected component of `(V, F)` is bridgeless in `F`: every nonempty proper subset
of a component of `F` crosses at least two edges of `F`. -/
def BridgelessSubgraph (G : Coset.Multigraph V E) (F : Finset E) : Prop :=
  ∀ c : (G.toSimpleGraph F).ConnectedComponent, ∀ S : Finset V,
    S.Nonempty → S ⊂ G.compVerts F c → 2 ≤ (F ∩ G.edgesCut S).card

/-- Every even subgraph `F ∈ G.coset ∅` is automatically a `BridgelessSubgraph`. -/
lemma bridgelessSubgraph_of_mem_coset_empty (G : Coset.Multigraph V E) {F : Finset E}
    (hF : F ∈ G.coset ∅) : BridgelessSubgraph G F := by
  intro c S hSne hSsub
  obtain ⟨x, hxS⟩ := hSne
  have hdiff : (G.compVerts F c \ S).Nonempty := Finset.sdiff_nonempty.mpr (not_subset_of_ssubset hSsub)
  obtain ⟨y, hy⟩ := hdiff
  obtain ⟨hyc, hyS⟩ := mem_sdiff.mp hy
  have hxc : x ∈ G.compVerts F c := hSsub.1 hxS
  have hr : (G.toSimpleGraph F).Reachable x y :=
    SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hxc).2.trans (mem_filter.mp hyc).2.symm)
  obtain ⟨e, heF, heCut⟩ := exists_edge_cut_of_reachable G hxS hyS hr
  have hpos : 0 < (F ∩ G.edgesCut S).card := card_pos.mpr ⟨e, mem_inter.mpr ⟨heF, heCut⟩⟩
  have hev : Even (F ∩ G.edgesCut S).card := G.even_inter_edgesCut_of_coset_empty hF S
  rcases hev with ⟨k, hk⟩
  omega

/-- If `F` is bridgeless in `G` and `v` has positive `F`-degree, then `deg F v ≥ 2`. -/
lemma deg_ge_two_of_bridgeless (G : Coset.Multigraph V E) {F : Finset E}
    (hbr : BridgelessSubgraph G F) {v : V} (hpos : 0 < G.deg F v) :
    2 ≤ G.deg F v := by
  obtain ⟨e, he⟩ := card_pos.mp hpos
  obtain ⟨heF, hinc⟩ := mem_filter.mp he
  let c := (G.toSimpleGraph F).connectedComponentMk v
  have hv_in : v ∈ G.compVerts F c := mem_filter.mpr ⟨mem_univ _, rfl⟩
  let w := if G.u e = v then G.v e else G.u e
  have hw_ne : w ≠ v := by
    dsimp only [w]
    split_ifs with hu
    · exact fun hv => G.loopless e (hu.trans hv.symm)
    · exact hu
  have hadj : (G.toSimpleGraph F).Adj v w := by
    dsimp only [w]
    split_ifs with hu
    · exact ⟨e, heF, Or.inl ⟨hu, rfl⟩⟩
    · exact ⟨e, heF, Or.inr ⟨rfl, hinc.resolve_left hu⟩⟩
  have hw_in : w ∈ G.compVerts F c :=
    mem_filter.mpr ⟨mem_univ _, SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable⟩
  have hssub : ({v} : Finset V) ⊂ G.compVerts F c := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨singleton_subset_iff.mpr hv_in, fun heq => ?_⟩
    rw [← heq] at hw_in
    exact hw_ne (mem_singleton.mp hw_in)
  have h2 := hbr c {v} (singleton_nonempty v) hssub
  rw [edgesCut_singleton] at h2
  have heq : (F ∩ G.starAt v).card = G.deg F v := by
    unfold Coset.Multigraph.deg Coset.Multigraph.starAt
    congr 1; ext x; simp only [mem_inter, mem_filter, mem_univ, true_and]
  omega

/-- An edge-bijection isomorphism preserving endpoints between two `Coset.Multigraph`s on the
same vertex type preserves `C_rat` and `IsKEdgeConnected`. -/
lemma C_rat_eq_of_edgeEquiv {V E₁ E₂ : Type*} [Fintype V] [Fintype E₁] [Fintype E₂]
    [DecidableEq V] [DecidableEq E₁] [DecidableEq E₂]
    (G₁ : Coset.Multigraph V E₁) (G₂ : Coset.Multigraph V E₂)
    (eEq : E₁ ≃ E₂)
    (hu : ∀ e, G₂.u (eEq e) = G₁.u e) (hv : ∀ e, G₂.v (eEq e) = G₁.v e) :
    C_rat G₁ = C_rat G₂ := by
  have hdeg : ∀ (A : Finset E₁) (x : V), G₂.deg (A.map eEq.toEmbedding) x = G₁.deg A x := by
    intro A x
    unfold Coset.Multigraph.deg
    refine (Finset.card_bij (fun e _ => eEq e) ?_ ?_ ?_).symm
    · intro e he
      obtain ⟨heA, hinc⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_map.mpr ⟨e, heA, rfl⟩, by rw [hu, hv]; exact hinc⟩
    · intro e₁ _ e₂ _ h; exact eEq.injective h
    · intro e₂ he₂
      obtain ⟨he₂m, hinc⟩ := mem_filter.mp he₂
      rcases mem_map.mp he₂m with ⟨e₁, he₁A, rfl⟩
      exact ⟨e₁, mem_filter.mpr ⟨he₁A, by simp only [Equiv.coe_toEmbedding, hu, hv] at hinc; exact hinc⟩, rfl⟩
  have hbd : ∀ A : Finset E₁, G₂.boundary (A.map eEq.toEmbedding) = G₁.boundary A := by
    intro A; ext x; simp only [Coset.Multigraph.mem_boundary, hdeg]
  have hsg : ∀ A : Finset E₁, G₂.toSimpleGraph (A.map eEq.toEmbedding) = G₁.toSimpleGraph A := by
    intro A
    ext x y
    simp only [Coset.Multigraph.toSimpleGraph, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨e₂, ⟨e₁, he₁, rfl⟩, hxy⟩
      rw [hu, hv] at hxy; exact ⟨e₁, he₁, hxy⟩
    · rintro ⟨e₁, he₁, hxy⟩
      exact ⟨eEq e₁, ⟨e₁, he₁, rfl⟩, by rw [hu, hv]; exact hxy⟩
  have hcPlus : ∀ A : Finset E₁, G₂.cPlus (A.map eEq.toEmbedding) = G₁.cPlus A := by
    intro A
    unfold Coset.Multigraph.cPlus Coset.Multigraph.kappa Coset.Multigraph.isolatedCount
      Coset.Multigraph.isolatedVerts
    simp only [hsg, hdeg]
  have hbij_card : (G₁.coset ∅).card = (G₂.coset ∅).card := by
    refine Finset.card_bij (fun A _ => A.map eEq.toEmbedding) ?_ ?_ ?_
    · intro A hA
      simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and] at hA ⊢
      rw [hbd, hA]
    · intro A₁ _ A₂ _ h
      ext e; have := congrArg (fun S => eEq e ∈ S) h; simpa using this
    · intro B hB
      let A : Finset E₁ := Finset.univ.filter fun e => eEq e ∈ B
      have hAB : A.map eEq.toEmbedding = B := by
        ext e₂; obtain ⟨e₁, rfl⟩ := eEq.surjective e₂; simp [A]
      refine ⟨A, ?_, hAB⟩
      simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and] at hB ⊢
      rw [← hbd, hAB, hB]
  have hbij_sum : ∑ A ∈ G₁.coset ∅, (G₁.cPlus A : ℚ) = ∑ B ∈ G₂.coset ∅, (G₂.cPlus B : ℚ) := by
    refine Finset.sum_bij (fun A _ => A.map eEq.toEmbedding) ?_ ?_ ?_ ?_
    · intro A hA
      simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and] at hA ⊢
      rw [hbd, hA]
    · intro A₁ _ A₂ _ h
      ext e; have := congrArg (fun S => eEq e ∈ S) h; simpa using this
    · intro B hB
      let A : Finset E₁ := Finset.univ.filter fun e => eEq e ∈ B
      have hAB : A.map eEq.toEmbedding = B := by
        ext e₂; obtain ⟨e₁, rfl⟩ := eEq.surjective e₂; simp [A]
      refine ⟨A, ?_, hAB⟩
      simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and] at hB ⊢
      rw [← hbd, hAB, hB]
    · intro A _; exact_mod_cast (hcPlus A).symm
  unfold C_rat
  rw [hbij_card, hbij_sum]

/-- Composition of two `ConnectedPartition`s along an edge equivalence `eEq : E₁ ≃ G₂.Crossing π₁`. -/
lemma connectedPartition_comp {V₂ E₂ V₁ E₁ P : Type*}
    [Fintype V₂] [Fintype E₂] [Fintype V₁] [Fintype E₁] [Fintype P]
    [DecidableEq V₂] [DecidableEq E₂] [DecidableEq V₁] [DecidableEq E₁] [DecidableEq P]
    (G₂ : Coset.Multigraph V₂ E₂) (G₁ : Coset.Multigraph V₁ E₁)
    (π₁ : V₂ → V₁) (π₂ : V₁ → P)
    (hπ₁ : G₂.ConnectedPartition π₁) (hπ₂ : G₁.ConnectedPartition π₂)
    (eEq : E₁ ≃ G₂.Crossing π₁)
    (hu : ∀ e, π₁ (G₂.u (eEq e).1) = G₁.u e)
    (hv : ∀ e, π₁ (G₂.v (eEq e).1) = G₁.v e) :
    G₂.ConnectedPartition (π₂ ∘ π₁) := by
  refine ⟨hπ₂.surj.comp hπ₁.surj, ?_⟩
  intro q x hx y hy
  have hqx : π₂ (π₁ x) = q := (mem_filter.mp hx).2
  have hqy : π₂ (π₁ y) = q := (mem_filter.mp hy).2
  have hfib_sub : ∀ v : V₁, π₂ v = q → G₂.edgesIn (G₂.fiber π₁ v) ⊆ G₂.edgesIn (G₂.fiber (π₂ ∘ π₁) q) := by
    intro v hvq e he
    obtain ⟨hu1, hv1⟩ := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, by simp [Function.comp_apply, (mem_filter.mp hu1).2, hvq]⟩
    · exact mem_filter.mpr ⟨mem_univ _, by simp [Function.comp_apply, (mem_filter.mp hv1).2, hvq]⟩
  have hreach_fib : ∀ v : V₁, π₂ v = q → ∀ a b : V₂, π₁ a = v → π₁ b = v →
      (G₂.toSimpleGraph (G₂.edgesIn (G₂.fiber (π₂ ∘ π₁) q))).Reachable a b := by
    intro v hvq a b ha hb
    have hr := hπ₁.conn v a (mem_filter.mpr ⟨mem_univ _, ha⟩) b (mem_filter.mpr ⟨mem_univ _, hb⟩)
    clear ha hb
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u₁ u₂ u₃ hadj _ ih =>
      rcases hadj with ⟨e, he, hpair⟩
      exact SimpleGraph.Reachable.trans
        (SimpleGraph.Adj.reachable ⟨e, hfib_sub v hvq he, hpair⟩) ih
  have hr₁ : (G₁.toSimpleGraph (G₁.edgesIn (G₁.fiber π₂ q))).Reachable (π₁ x) (π₁ y) :=
    hπ₂.conn q (π₁ x) (mem_filter.mpr ⟨mem_univ _, hqx⟩) (π₁ y) (mem_filter.mpr ⟨mem_univ _, hqy⟩)
  obtain ⟨w⟩ := hr₁
  -- Lift walk `w` in `G₁` on `fiber π₂ q` to a walk in `G₂` on `fiber (π₂ ∘ π₁) q`!
  suffices ∀ {a b : V₁}, (G₁.toSimpleGraph (G₁.edgesIn (G₁.fiber π₂ q))).Walk a b →
      ∀ (x' y' : V₂), π₁ x' = a → π₁ y' = b → π₂ a = q →
      (G₂.toSimpleGraph (G₂.edgesIn (G₂.fiber (π₂ ∘ π₁) q))).Reachable x' y' from
    this w x y rfl rfl hqx
  intro a b w'
  induction w' with
  | @nil a =>
    intro x' y' hx' hy' haq
    exact hreach_fib a haq x' y' hx' hy'
  | @cons a b c hadj _ ih =>
    intro x' y' hx' hy' haq
    rcases hadj with ⟨e, heIn, hpair⟩
    have hbq : π₂ b = q := by
      have hin := (mem_filter.mp heIn).2
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (mem_filter.mp hin.2).2
      · exact (mem_filter.mp hin.1).2
    let e₂ : E₂ := (eEq e).1
    have he₂In : e₂ ∈ G₂.edgesIn (G₂.fiber (π₂ ∘ π₁) q) := by
      have hin := (mem_filter.mp heIn).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, by
          simp only [Function.comp_apply, e₂, hu e]; exact (mem_filter.mp hin.1).2⟩
      · exact mem_filter.mpr ⟨mem_univ _, by
          simp only [Function.comp_apply, e₂, hv e]; exact (mem_filter.mp hin.2).2⟩
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have r1 := hreach_fib a haq x' (G₂.u e₂) hx' ((hu e).trans h1)
      have r2 : (G₂.toSimpleGraph (G₂.edgesIn (G₂.fiber (π₂ ∘ π₁) q))).Reachable (G₂.u e₂) (G₂.v e₂) :=
        SimpleGraph.Adj.reachable ⟨e₂, he₂In, Or.inl ⟨rfl, rfl⟩⟩
      have r3 := ih (G₂.v e₂) y' ((hv e).trans h2) hy' hbq
      exact r1.trans (r2.trans r3)
    · have r1 := hreach_fib a haq x' (G₂.v e₂) hx' ((hv e).trans h2)
      have r2 : (G₂.toSimpleGraph (G₂.edgesIn (G₂.fiber (π₂ ∘ π₁) q))).Reachable (G₂.v e₂) (G₂.u e₂) :=
        SimpleGraph.Adj.reachable ⟨e₂, he₂In, Or.inr ⟨rfl, rfl⟩⟩
      have r3 := ih (G₂.u e₂) y' ((hu e).trans h1) hy' hbq
      exact r1.trans (r2.trans r3)

end Helpers

/-! ## Section 2: Zero-Factor Vertex Expansion (`replaceZeroFactorVertex`) -/

section ZeroFactorReplacement

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Successor in `Fin d` (`i ↦ (i + 1) % d`). -/
def nextMod {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩

/-- Predecessor in `Fin d` (`i ↦ (i + d - 1) % d`). -/
def prevMod {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.val + d - 1) % d, Nat.mod_lt _ hd⟩

lemma nextMod_prevMod {d : ℕ} (hd : 0 < d) (i : Fin d) :
    nextMod hd (prevMod hd i) = i := by
  ext; simp only [nextMod, prevMod]
  by_cases h0 : i.val = 0
  · have : d - 1 + 1 = d := by omega
    simp [h0, this]
  · have h1 : (i.val + d - 1) % d = i.val - 1 := by
      have : i.val + d - 1 = (i.val - 1) + d := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : i.val - 1 + 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt i.isLt]

lemma prevMod_nextMod {d : ℕ} (hd : 0 < d) (i : Fin d) :
    prevMod hd (nextMod hd i) = i := by
  ext; simp only [nextMod, prevMod]
  by_cases hlast : i.val + 1 = d
  · have hi : d - 1 = i.val := by omega
    simp [hlast, hi, Nat.mod_eq_of_lt i.isLt]
  · have h1 : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : i.val + 1 + d - 1 = i.val + d := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma nextMod_ne_self {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    nextMod (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextMod] at hv
  by_cases hlast : i.val + 1 = d
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma nextMod_inj {d : ℕ} (hd : 0 < d) : Function.Injective (nextMod hd) :=
  Function.LeftInverse.injective (prevMod_nextMod hd)

/-- Discrete intermediate value lemma on an integer interval `[a, b]` inside `Fin d`. -/
lemma exists_crossing_interval {d : ℕ} (hd : 0 < d) (P : Fin d → Prop)
    {a b : ℕ} (hab : a < b) (hb : b < d)
    (hdiff : (P ⟨a, by omega⟩ ∧ ¬ P ⟨b, hb⟩) ∨ (¬ P ⟨a, by omega⟩ ∧ P ⟨b, hb⟩)) :
    ∃ i : Fin d, a ≤ i.val ∧ i.val < b ∧
      ((P i ∧ ¬ P (nextMod hd i)) ∨ (¬ P i ∧ P (nextMod hd i))) := by
  have hind : ∀ k : ℕ, ∀ a' : ℕ, (ha'd : a' < d) → a' + k = b → a ≤ a' →
      ((P ⟨a', ha'd⟩ ∧ ¬ P ⟨b, hb⟩) ∨ (¬ P ⟨a', ha'd⟩ ∧ P ⟨b, hb⟩)) →
      ∃ i : Fin d, a' ≤ i.val ∧ i.val < b ∧
        ((P i ∧ ¬ P (nextMod hd i)) ∨ (¬ P i ∧ P (nextMod hd i))) := by
    intro k
    induction k with
    | zero =>
      intro a' ha'd hak _ hd'
      have hba : a' = b := by omega
      subst hba; tauto
    | succ k ih =>
      intro a' ha'd hak haa' hd'
      have ha1 : a' + 1 < d := by omega
      have hnx : nextMod hd ⟨a', ha'd⟩ = ⟨a' + 1, ha1⟩ := by
        ext; simp [nextMod, Nat.mod_eq_of_lt ha1]
      by_cases hstep : (P ⟨a', ha'd⟩ ∧ ¬ P ⟨a' + 1, ha1⟩) ∨ (¬ P ⟨a', ha'd⟩ ∧ P ⟨a' + 1, ha1⟩)
      · exact ⟨⟨a', ha'd⟩, le_rfl, by dsimp; omega, by rw [hnx]; exact hstep⟩
      · have hsame : P ⟨a', ha'd⟩ ↔ P ⟨a' + 1, ha1⟩ := by tauto
        have hd'' : (P ⟨a' + 1, ha1⟩ ∧ ¬ P ⟨b, hb⟩) ∨ (¬ P ⟨a' + 1, ha1⟩ ∧ P ⟨b, hb⟩) := by
          tauto
        obtain ⟨i, hi1, hi2, hcr⟩ := ih (a' + 1) ha1 (by omega) (by omega) hd''
        exact ⟨i, by omega, hi2, hcr⟩
  exact hind (b - a) a (by omega) (by omega) le_rfl hdiff

/-- Wrap-around crossing lemma: if `P ⟨b, hb⟩` and `P ⟨a, ha⟩` disagree (`a < b < d`),
there is a crossing index `i` with `b ≤ i.val ∨ i.val < a`. -/
lemma exists_crossing_wrap {d : ℕ} (hd : 0 < d) (P : Fin d → Prop)
    {a b : ℕ} (hab : a < b) (hb : b < d)
    (hdiff : (P ⟨b, hb⟩ ∧ ¬ P ⟨a, by omega⟩) ∨ (¬ P ⟨b, hb⟩ ∧ P ⟨a, by omega⟩)) :
    ∃ i : Fin d, (b ≤ i.val ∨ i.val < a) ∧
      ((P i ∧ ¬ P (nextMod hd i)) ∨ (¬ P i ∧ P (nextMod hd i))) := by
  by_cases h0 : (P ⟨b, hb⟩ ∧ ¬ P ⟨0, hd⟩) ∨ (¬ P ⟨b, hb⟩ ∧ P ⟨0, hd⟩)
  · -- Crossing in `[b, d - 1]`!
    have hind : ∀ k : ℕ, ∀ x : ℕ, (hxd : x < d) → x + k = d → b ≤ x →
        ((P ⟨x, hxd⟩ ∧ ¬ P ⟨0, hd⟩) ∨ (¬ P ⟨x, hxd⟩ ∧ P ⟨0, hd⟩)) →
        ∃ i : Fin d, x ≤ i.val ∧
          ((P i ∧ ¬ P (nextMod hd i)) ∨ (¬ P i ∧ P (nextMod hd i))) := by
      intro k
      induction k with
      | zero => intro x hxd hx _ _; omega
      | succ k ih =>
        intro x hxd hx hbx hd'
        by_cases hlast : x + 1 = d
        · have hnx : nextMod hd ⟨x, hxd⟩ = ⟨0, hd⟩ := by ext; simp [nextMod, hlast]
          exact ⟨⟨x, hxd⟩, le_rfl, by rw [hnx]; exact hd'⟩
        · have hx1 : x + 1 < d := by omega
          have hnx : nextMod hd ⟨x, hxd⟩ = ⟨x + 1, hx1⟩ := by
            ext; simp [nextMod, Nat.mod_eq_of_lt hx1]
          by_cases hstep : (P ⟨x, hxd⟩ ∧ ¬ P ⟨x + 1, hx1⟩) ∨ (¬ P ⟨x, hxd⟩ ∧ P ⟨x + 1, hx1⟩)
          · exact ⟨⟨x, hxd⟩, le_rfl, by rw [hnx]; exact hstep⟩
          · have hsame : P ⟨x, hxd⟩ ↔ P ⟨x + 1, hx1⟩ := by tauto
            obtain ⟨i, hi, hcr⟩ := ih (x + 1) hx1 (by omega) (by omega) (by tauto)
            exact ⟨i, by omega, hcr⟩
    obtain ⟨i, hi, hcr⟩ := hind (d - b) b hb (by omega) le_rfl h0
    exact ⟨i, Or.inl hi, hcr⟩
  · -- `P ⟨b⟩ ↔ P ⟨0⟩`, so `P ⟨0⟩` and `P ⟨a⟩` disagree (hence `0 < a`)!
    have ha0 : 0 < a := by
      by_contra h
      have haeq : a = 0 := by omega
      subst haeq; tauto
    have hd0a : (P ⟨0, hd⟩ ∧ ¬ P ⟨a, by omega⟩) ∨ (¬ P ⟨0, hd⟩ ∧ P ⟨a, by omega⟩) := by tauto
    obtain ⟨i, _, hia, hcr⟩ := exists_crossing_interval hd P ha0 (by omega) hd0a
    exact ⟨i, Or.inr hia, hcr⟩

/-- Any nonempty proper subset of a `d`-cycle (`d ≥ 2`) has at least `2` crossing cycle edges. -/
lemma cycle_cut_ge_two {d : ℕ} (hd : 2 ≤ d) (I : Finset (Fin d))
    (hne : I.Nonempty) (hnu : I ≠ Finset.univ) :
    2 ≤ (Finset.univ.filter fun i : Fin d =>
      (i ∈ I ∧ nextMod (by omega) i ∉ I) ∨ (i ∉ I ∧ nextMod (by omega) i ∈ I)).card := by
  obtain ⟨x, hx⟩ := hne
  have hex_out : ∃ y : Fin d, y ∉ I := by
    by_contra! hall; exact hnu (Finset.eq_univ_of_forall hall)
  obtain ⟨y, hy⟩ := hex_out
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hlt_or : x.val < y.val ∨ y.val < x.val := by
    have : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    omega
  rcases hlt_or with hlt | hlt
  · obtain ⟨i₁, hi₁a, hi₁b, hcr₁⟩ :=
      exists_crossing_interval (by omega) (fun k : Fin d => k ∈ I) hlt y.isLt (Or.inl ⟨hx, hy⟩)
    obtain ⟨i₂, hi₂w, hcr₂⟩ :=
      exists_crossing_wrap (by omega) (fun k : Fin d => k ∈ I) hlt y.isLt (Or.inr ⟨hy, hx⟩)
    have hne12 : i₁ ≠ i₂ := by intro h; subst h; omega
    have hsub : ({i₁, i₂} : Finset (Fin d)) ⊆ Finset.univ.filter fun i : Fin d =>
        (i ∈ I ∧ nextMod (by omega) i ∉ I) ∨ (i ∉ I ∧ nextMod (by omega) i ∈ I) := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨mem_univ _, hcr₁⟩
      · exact mem_singleton.mp hz ▸ mem_filter.mpr ⟨mem_univ _, hcr₂⟩
    calc 2 = ({i₁, i₂} : Finset (Fin d)).card := (card_pair hne12).symm
      _ ≤ _ := card_le_card hsub
  · obtain ⟨i₁, hi₁a, hi₁b, hcr₁⟩ :=
      exists_crossing_interval (by omega) (fun k : Fin d => k ∈ I) hlt x.isLt (Or.inr ⟨hy, hx⟩)
    obtain ⟨i₂, hi₂w, hcr₂⟩ :=
      exists_crossing_wrap (by omega) (fun k : Fin d => k ∈ I) hlt x.isLt (Or.inl ⟨hx, hy⟩)
    have hne12 : i₁ ≠ i₂ := by intro h; subst h; omega
    have hsub : ({i₁, i₂} : Finset (Fin d)) ⊆ Finset.univ.filter fun i : Fin d =>
        (i ∈ I ∧ nextMod (by omega) i ∉ I) ∨ (i ∉ I ∧ nextMod (by omega) i ∈ I) := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨mem_univ _, hcr₁⟩
      · exact mem_singleton.mp hz ▸ mem_filter.mpr ⟨mem_univ _, hcr₂⟩
    calc 2 = ({i₁, i₂} : Finset (Fin d)).card := (card_pair hne12).symm
      _ ≤ _ := card_le_card hsub

/-- **4-Arc Interlacing Lemma**: if `p₀ < p₁ < p₂ < p₃ < d` alternate in/out of `I`,
then `I` has at least `4` crossing edges in the `d`-cycle! -/
lemma cycle_cut_ge_four_of_interlaced {d : ℕ} (hd : 0 < d) (I : Finset (Fin d))
    {p₀ p₁ p₂ p₃ : ℕ} (h01 : p₀ < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3d : p₃ < d)
    (h0 : (⟨p₀, by omega⟩ : Fin d) ∈ I)
    (h1 : (⟨p₁, by omega⟩ : Fin d) ∉ I)
    (h2 : (⟨p₂, by omega⟩ : Fin d) ∈ I)
    (h3 : (⟨p₃, h3d⟩ : Fin d) ∉ I) :
    4 ≤ (Finset.univ.filter fun i : Fin d =>
      (i ∈ I ∧ nextMod hd i ∉ I) ∨ (i ∉ I ∧ nextMod hd i ∈ I)).card := by
  obtain ⟨i₀, hi₀a, hi₀b, hc₀⟩ :=
    exists_crossing_interval hd (fun k => k ∈ I) h01 (by omega) (Or.inl ⟨h0, h1⟩)
  obtain ⟨i₁, hi₁a, hi₁b, hc₁⟩ :=
    exists_crossing_interval hd (fun k => k ∈ I) h12 (by omega) (Or.inr ⟨h1, h2⟩)
  obtain ⟨i₂, hi₂a, hi₂b, hc₂⟩ :=
    exists_crossing_interval hd (fun k => k ∈ I) h23 h3d (Or.inl ⟨h2, h3⟩)
  obtain ⟨i₃, hi₃w, hc₃⟩ :=
    exists_crossing_wrap hd (fun k => k ∈ I) (by omega : p₀ < p₃) h3d (Or.inr ⟨h3, h0⟩)
  have hsub : ({i₀, i₁, i₂, i₃} : Finset (Fin d)) ⊆ Finset.univ.filter fun i : Fin d =>
      (i ∈ I ∧ nextMod hd i ∉ I) ∨ (i ∉ I ∧ nextMod hd i ∈ I) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, hc₀⟩
    · exact mem_filter.mpr ⟨mem_univ _, hc₁⟩
    · exact mem_filter.mpr ⟨mem_univ _, hc₂⟩
    · exact mem_filter.mpr ⟨mem_univ _, hc₃⟩
  have hn01 : i₀ ≠ i₁ := fun h => by subst h; omega
  have hn02 : i₀ ≠ i₂ := fun h => by subst h; omega
  have hn03 : i₀ ≠ i₃ := fun h => by subst h; omega
  have hn12 : i₁ ≠ i₂ := fun h => by subst h; omega
  have hn13 : i₁ ≠ i₃ := fun h => by subst h; omega
  have hn23 : i₂ ≠ i₃ := fun h => by subst h; omega
  have hc4 : ({i₀, i₁, i₂, i₃} : Finset (Fin d)).card = 4 := by
    rw [card_insert_of_notMem (by simp [hn01, hn02, hn03]),
      card_insert_of_notMem (by simp [hn12, hn13]),
      card_insert_of_notMem (by simp [hn23]), card_singleton]
  calc 4 = ({i₀, i₁, i₂, i₃} : Finset (Fin d)).card := hc4.symm
    _ ≤ _ := card_le_card hsub

/-- Replace vertex `v` of degree `d = (J.starAt v).card ≥ 3` by a `d`-circuit `Fin d`,
attaching each port `e ∈ J.starAt v` to `Sum.inr (portOrder ⟨e, he⟩)`. -/
def replaceByCycle (J : Coset.Multigraph V E) (v : V) {d : ℕ} (hd : 3 ≤ d)
    (portOrder : {e : E // e ∈ J.starAt v} ≃ Fin d) :
    Coset.Multigraph ({x : V // x ≠ v} ⊕ Fin d) (E ⊕ Fin d) where
  u e := match e with
    | Sum.inl e₀ =>
      if h : J.u e₀ = v then
        Sum.inr (portOrder ⟨e₀, mem_filter.mpr ⟨mem_univ _, Or.inl h⟩⟩)
      else Sum.inl ⟨J.u e₀, h⟩
    | Sum.inr i => Sum.inr i
  v e := match e with
    | Sum.inl e₀ =>
      if h : J.v e₀ = v then
        Sum.inr (portOrder ⟨e₀, mem_filter.mpr ⟨mem_univ _, Or.inr h⟩⟩)
      else Sum.inl ⟨J.v e₀, h⟩
    | Sum.inr i => Sum.inr (nextMod (by omega) i)
  loopless e := by
    cases e with
    | inl e₀ =>
      dsimp only
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) (J.loopless e₀)
      · simp
      · simp
      · intro h
        have := Sum.inl.inj h
        exact J.loopless e₀ (congrArg Subtype.val this)
    | inr i =>
      intro h
      exact nextMod_ne_self (by omega) i (Sum.inr.inj h).symm

/-- Contraction map from `replaceByCycle` back to `V`. -/
def unreplaceMap (v : V) {d : ℕ} : ({x : V // x ≠ v} ⊕ Fin d) → V
  | Sum.inl x => x.1
  | Sum.inr _ => v

lemma replaceByCycle_connectedPartition (J : Coset.Multigraph V E) (v : V) {d : ℕ} (hd : 3 ≤ d)
    (portOrder : {e : E // e ∈ J.starAt v} ≃ Fin d) :
    (replaceByCycle J v hd portOrder).ConnectedPartition (unreplaceMap v) := by
  let H := replaceByCycle J v hd portOrder
  refine ⟨fun x => if h : x = v then ⟨Sum.inr ⟨0, by omega⟩, by simp [unreplaceMap, h]⟩
    else ⟨Sum.inl ⟨x, h⟩, rfl⟩, ?_⟩
  intro q x hx y hy
  have hqx : unreplaceMap v x = q := (mem_filter.mp hx).2
  have hqy : unreplaceMap v y = q := (mem_filter.mp hy).2
  cases x with
  | inl x₀ =>
    cases y with
    | inl y₀ =>
      have : x₀ = y₀ := Subtype.ext (hqx.trans hqy.symm)
      subst this; exact SimpleGraph.Reachable.refl _
    | inr j => exact absurd (hqx.trans hqy.symm) x₀.2
  | inr i =>
    cases y with
    | inl y₀ => exact absurd (hqy.trans hqx.symm) y₀.2
    | inr j =>
      have hqv : v = q := hqx
      -- Reach `Sum.inr k` from `Sum.inr 0` along cycle edges `Sum.inr 0, ..., Sum.inr (k-1)`!
      have h0 : ∀ k : ℕ, (hk : k < d) →
          (H.toSimpleGraph (H.edgesIn (H.fiber (unreplaceMap v) q))).Reachable
            (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨k, hk⟩) := by
        intro k
        induction k with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ m ih =>
          intro hm
          have heIn : Sum.inr ⟨m, by omega⟩ ∈ H.edgesIn (H.fiber (unreplaceMap v) q) := by
            refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
            · exact mem_filter.mpr ⟨mem_univ _, hqv⟩
            · exact mem_filter.mpr ⟨mem_univ _, hqv⟩
          have hnx : nextMod (by omega) ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
            ext; simp [nextMod, Nat.mod_eq_of_lt hm]
          have hadj : (H.toSimpleGraph (H.edgesIn (H.fiber (unreplaceMap v) q))).Adj
              (Sum.inr ⟨m, by omega⟩) (Sum.inr ⟨m + 1, hm⟩) := by
            refine ⟨Sum.inr ⟨m, by omega⟩, heIn, Or.inl ⟨rfl, ?_⟩⟩
            change Sum.inr (nextMod (by omega) ⟨m, by omega⟩) = Sum.inr ⟨m + 1, hm⟩
            rw [hnx]
          exact (ih (by omega)).trans hadj.reachable
      exact (h0 i.val i.isLt).symm.trans (h0 j.val j.isLt)

/-- Crossing edges of `replaceByCycle` biject canonically with `E`. -/
def replaceByCycle_edgeEquiv (J : Coset.Multigraph V E) (v : V) {d : ℕ} (hd : 3 ≤ d)
    (portOrder : {e : E // e ∈ J.starAt v} ≃ Fin d) :
    E ≃ (replaceByCycle J v hd portOrder).Crossing (unreplaceMap v) where
  toFun e := ⟨Sum.inl e, by
    have hu : unreplaceMap v ((replaceByCycle J v hd portOrder).u (Sum.inl e)) = J.u e := by
      simp only [replaceByCycle, unreplaceMap]; split_ifs with h <;> simp [h]
    have hv : unreplaceMap v ((replaceByCycle J v hd portOrder).v (Sum.inl e)) = J.v e := by
      simp only [replaceByCycle, unreplaceMap]; split_ifs with h <;> simp [h]
    rw [hu, hv]; exact J.loopless e⟩
  invFun e := match e with
    | ⟨Sum.inl e₀, _⟩ => e₀
    | ⟨Sum.inr _, he⟩ => absurd rfl he
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨e, he⟩
    cases e with
    | inl e₀ => rfl
    | inr i => exact absurd rfl he

lemma replaceByCycle_edgeEquiv_endpoints (J : Coset.Multigraph V E) (v : V) {d : ℕ} (hd : 3 ≤ d)
    (portOrder : {e : E // e ∈ J.starAt v} ≃ Fin d) (e : E) :
    unreplaceMap v ((replaceByCycle J v hd portOrder).u (replaceByCycle_edgeEquiv J v hd portOrder e).1) = J.u e ∧
    unreplaceMap v ((replaceByCycle J v hd portOrder).v (replaceByCycle_edgeEquiv J v hd portOrder e).1) = J.v e := by
  constructor
  · change unreplaceMap v ((replaceByCycle J v hd portOrder).u (Sum.inl e)) = J.u e
    simp only [replaceByCycle, unreplaceMap]; split_ifs with h <;> simp [h]
  · change unreplaceMap v ((replaceByCycle J v hd portOrder).v (Sum.inl e)) = J.v e
    simp only [replaceByCycle, unreplaceMap]; split_ifs with h <;> simp [h]

/-- Degrees in `replaceByCycle`: every cycle vertex has degree `3`, every other vertex keeps its degree. -/
lemma replaceByCycle_degrees (J : Coset.Multigraph V E) (v : V) {d : ℕ} (hd : 3 ≤ d)
    (portOrder : {e : E // e ∈ J.starAt v} ≃ Fin d) :
    (∀ i : Fin d, (replaceByCycle J v hd portOrder).deg Finset.univ (Sum.inr i) = 3) ∧
    (∀ x : {x : V // x ≠ v}, (replaceByCycle J v hd portOrder).deg Finset.univ (Sum.inl x) =
      J.deg Finset.univ x.1) := by
  let H := replaceByCycle J v hd portOrder
  constructor
  · intro i
    let e_port := portOrder.symm i
    have hstar : Finset.univ.filter (fun e : E ⊕ Fin d => H.u e = Sum.inr i ∨ H.v e = Sum.inr i) =
        {Sum.inl e_port.1, Sum.inr i, Sum.inr (prevMod (by omega) i)} := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      cases e with
      | inl e₀ =>
        simp only [H, replaceByCycle, reduceCtorEq, Sum.inl.injEq, or_false]
        constructor
        · rintro (h | h)
          · split_ifs at h with hu
            · have h1 := congrArg (fun x => (portOrder.symm x).1) (Sum.inr.inj h)
              simpa [e_port] using h1
          · split_ifs at h with hv
            · have h1 := congrArg (fun x => (portOrder.symm x).1) (Sum.inr.inj h)
              simpa [e_port] using h1
        · rintro rfl
          rcases (mem_filter.mp e_port.2).2 with hu | hv
          · left; simp only [hu, ↓reduceDIte, Sum.inr.injEq]; exact portOrder.apply_symm_apply i
          · right; simp only [hv, ↓reduceDIte, Sum.inr.injEq]; exact portOrder.apply_symm_apply i
      | inr j =>
        simp only [H, replaceByCycle, reduceCtorEq, Sum.inr.injEq, false_or]
        constructor
        · rintro (rfl | h)
          · exact Or.inl rfl
          · right
            have := congrArg (prevMod (by omega)) h
            rwa [prevMod_nextMod] at this
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · right; exact nextMod_prevMod (by omega) i
    unfold Coset.Multigraph.deg
    rw [hstar]
    have hne1 : (Sum.inl e_port.1 : E ⊕ Fin d) ∉ ({Sum.inr i, Sum.inr (prevMod (by omega) i)} : Finset (E ⊕ Fin d)) := by
      simp
    have hne2 : (Sum.inr i : E ⊕ Fin d) ≠ Sum.inr (prevMod (by omega) i) := by
      intro h
      have h1 := congrArg (nextMod (by omega)) (Sum.inr.inj h)
      rw [nextMod_prevMod] at h1
      exact nextMod_ne_self (by omega) i h1
    rw [card_insert_of_notMem hne1, card_pair hne2]
  · intro x
    unfold Coset.Multigraph.deg
    refine (Finset.card_bij (fun e _ => Sum.inl e) ?_ (fun _ _ _ _ h => Sum.inl.inj h) ?_).symm
    · intro e₀ he₀
      have hinc := (mem_filter.mp he₀).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [replaceByCycle]
      rcases hinc with hu | hv
      · left; have hne : J.u e₀ ≠ v := hu ▸ x.2; simp only [hne, ↓reduceDIte, Sum.inl.injEq]; exact Subtype.ext hu
      · right; have hne : J.v e₀ ≠ v := hv ▸ x.2; simp only [hne, ↓reduceDIte, Sum.inl.injEq]; exact Subtype.ext hv
    · intro e he
      cases e with
      | inl e₀ =>
        have hinc := (mem_filter.mp he).2
        refine ⟨e₀, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        simp only [replaceByCycle] at hinc
        rcases hinc with h | h
        · split_ifs at h with hu
          · left; exact congrArg Subtype.val (Sum.inl.inj h)
        · split_ifs at h with hv
          · right; exact congrArg Subtype.val (Sum.inl.inj h)
      | inr j =>
        have hinc := (mem_filter.mp he).2
        simp [replaceByCycle] at hinc

/-- **Zero-Factor Vertex Replacement Preserving 3-Edge-Connectivity (`replace_zero_factor_vertex_threeEC`)**:
Given a 3-edge-connected multigraph `J` on `|V| ≥ 2` vertices, a bridgeless subgraph `F`, and a
vertex `v` with `J.deg F v = 0`, there exists an interlaced port ordering `portOrder` such that
`H := replaceByCycle J v hd portOrder` is 3-edge-connected, and `F' := F.image Sum.inl ∪ univ.image Sum.inr`
is a `BridgelessSubgraph` of `H` whose components are exact preimages of the components of `F`,
with `deg F' = 2` on all cycle vertices and unchanged `deg F'` on all other vertices! -/
theorem replace_zero_factor_vertex_threeEC (J : Coset.Multigraph V E)
    (h3 : IsKEdgeConnected J 3) (hV : 2 ≤ Fintype.card V)
    (F : Finset E) (hbr : BridgelessSubgraph J F)
    (v : V) (hf0 : J.deg F v = 0) :
    let d := J.deg Finset.univ v
    ∃ (hd : 3 ≤ d) (portOrder : {e : E // e ∈ J.starAt v} ≃ Fin d),
      let H := replaceByCycle J v hd portOrder
      let F' : Finset (E ⊕ Fin d) := F.image Sum.inl ∪ Finset.univ.image Sum.inr
      IsKEdgeConnected H 3 ∧
      BridgelessSubgraph H F' ∧
      (∀ i : Fin d, H.deg F' (Sum.inr i) = 2) ∧
      (∀ x : {x : V // x ≠ v}, H.deg F' (Sum.inl x) = J.deg F x.1) ∧
      (∀ x y : {x : V // x ≠ v} ⊕ Fin d,
        (H.toSimpleGraph F').Reachable x y ↔
        (J.toSimpleGraph F).Reachable (unreplaceMap v x) (unreplaceMap v y)) := by
  intro d
  have hd : 3 ≤ d := deg_ge_three_of_threeEC J h3 hV v
  have hstar_card : Fintype.card {e : E // e ∈ J.starAt v} = d := by
    rw [Fintype.card_coe, J.card_starAt v]
  haveI : Nonempty {e : E // e ∈ J.starAt v} := Fintype.card_pos_iff.mp (by omega)
  -- Helper: endpoint of `e ∈ J.starAt v` other than `v`.
  let other (e : E) : V := if J.u e = v then J.v e else J.u e
  have hother_ne : ∀ e ∈ J.starAt v, other e ≠ v := by
    intro e _
    dsimp only [other]
    split_ifs with hu
    · exact fun hv => J.loopless e (hu.trans hv.symm)
    · exact hu
  have hother_mem : ∀ e ∈ J.starAt v,
      (J.u e = v ∧ J.v e = other e) ∨ (J.v e = v ∧ J.u e = other e) := by
    intro e he
    dsimp only [other]
    split_ifs with hu
    · exact Or.inl ⟨hu, rfl⟩
    · exact Or.inr ⟨((mem_filter.mp he).2).resolve_left hu, rfl⟩
  -- Induced graph `J' = J - v` on `V' = {x : V // x ≠ v}` and `E' = {e : E // e ∉ J.starAt v}`.
  let V' := {x : V // x ≠ v}
  let E' := {e : E // e ∉ J.starAt v}
  let J' : Coset.Multigraph V' E' := {
    u := fun e => ⟨J.u e.1, fun h => e.2 (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)⟩
    v := fun e => ⟨J.v e.1, fun h => e.2 (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)⟩
    loopless := fun e h => J.loopless e.1 (congrArg Subtype.val h)
  }
  -- Connected components of `J'`:
  let Comp := (J'.toSimpleGraph Finset.univ).ConnectedComponent
  let r := Fintype.card Comp
  let compOfPort (p : {e : E // e ∈ J.starAt v}) : Comp :=
    (J'.toSimpleGraph Finset.univ).connectedComponentMk ⟨other p.1, hother_ne p.1 p.2⟩
  -- Each component `c : Comp` receives at least `3` ports from `v`!
  have hcomp_ports_ge3 : ∀ c : Comp,
      3 ≤ (Finset.univ.filter fun p : {e : E // e ∈ J.starAt v} => compOfPort p = c).card := by
    intro c
    let Sc : Finset V := Finset.univ.filter fun x =>
      ∃ hx : x ≠ v, (J'.toSimpleGraph Finset.univ).connectedComponentMk ⟨x, hx⟩ = c
    obtain ⟨w, rfl⟩ := c.exists_rep
    have hSc_ne : Sc.Nonempty := ⟨w.1, mem_filter.mpr ⟨mem_univ _, w.2, rfl⟩⟩
    have hv_not : v ∉ Sc := fun h => by
      obtain ⟨hx, _⟩ := (mem_filter.mp h).2; exact hx rfl
    have hSc_nu : Sc ≠ Finset.univ := fun h => hv_not (h ▸ mem_univ v)
    have hcut3 := h3 Sc hSc_ne hSc_nu
    have hle : (J.edgesCut Sc).card ≤
        (Finset.univ.filter fun p : {e : E // e ∈ J.starAt v} =>
          compOfPort p = (J'.toSimpleGraph Finset.univ).connectedComponentMk w).card := by
      refine Finset.card_le_card_of_injOn (fun e =>
          if h : e ∈ J.starAt v then ⟨e, h⟩ else Classical.arbitrary _) ?_ ?_
      · intro e he
        have hce := (mem_filter.mp he).2
        have he_star : e ∈ J.starAt v := by
          by_contra hns
          have hadj : (J'.toSimpleGraph Finset.univ).Adj
              ⟨J.u e, fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)⟩
              ⟨J.v e, fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)⟩ :=
            ⟨⟨e, hns⟩, mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
          have heqc := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
          rcases hce with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · obtain ⟨_, hcu⟩ := (mem_filter.mp hu).2
            exact hv (mem_filter.mpr ⟨mem_univ _, _, heqc.symm.trans hcu⟩)
          · obtain ⟨_, hcv⟩ := (mem_filter.mp hv).2
            exact hu (mem_filter.mpr ⟨mem_univ _, _, heqc.trans hcv⟩)
        simp only [he_star, ↓reduceDIte, Finset.mem_coe, mem_filter, mem_univ, true_and]
        rcases hother_mem e he_star with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · have hoth : other e ∈ Sc := by
            rcases hce with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd (hu ▸ h1) hv_not
            · exact hv ▸ h2
          obtain ⟨_, hc⟩ := (mem_filter.mp hoth).2
          exact hc
        · have hoth : other e ∈ Sc := by
            rcases hce with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hu ▸ h1
            · exact absurd (hv ▸ h2) hv_not
          obtain ⟨_, hc⟩ := (mem_filter.mp hoth).2
          exact hc
      · intro e₁ he₁ e₂ he₂ h
        have h1 : e₁ ∈ J.starAt v := by
          by_contra hns
          have hce := (mem_filter.mp he₁).2
          have hadj : (J'.toSimpleGraph Finset.univ).Adj
              ⟨J.u e₁, fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)⟩
              ⟨J.v e₁, fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)⟩ :=
            ⟨⟨e₁, hns⟩, mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
          have heqc := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
          rcases hce with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · obtain ⟨_, hcu⟩ := (mem_filter.mp hu).2
            exact hv (mem_filter.mpr ⟨mem_univ _, _, heqc.symm.trans hcu⟩)
          · obtain ⟨_, hcv⟩ := (mem_filter.mp hv).2
            exact hu (mem_filter.mpr ⟨mem_univ _, _, heqc.trans hcv⟩)
        have h2 : e₂ ∈ J.starAt v := by
          by_contra hns
          have hce := (mem_filter.mp he₂).2
          have hadj : (J'.toSimpleGraph Finset.univ).Adj
              ⟨J.u e₂, fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)⟩
              ⟨J.v e₂, fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)⟩ :=
            ⟨⟨e₂, hns⟩, mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
          have heqc := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
          rcases hce with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · obtain ⟨_, hcu⟩ := (mem_filter.mp hu).2
            exact hv (mem_filter.mpr ⟨mem_univ _, _, heqc.symm.trans hcu⟩)
          · obtain ⟨_, hcv⟩ := (mem_filter.mp hv).2
            exact hu (mem_filter.mpr ⟨mem_univ _, _, heqc.trans hcv⟩)
        simp only [h1, h2, ↓reduceDIte] at h
        exact congrArg Subtype.val h
    exact hcut3.trans hle
  -- Build an interlaced bijection `portOrder : {e // e ∈ J.starAt v} ≃ Fin d`!
  -- Specifically: index components `cEquiv : Fin r ≃ Comp`, pick two distinct ports `p₁ c ≠ p₂ c`
  -- for each `c`, place `p₁ (cEquiv k)` at `k` and `p₂ (cEquiv k)` at `r + k`, and place the rest arbitrarily!
  have hr_2le : 2 * r ≤ d := by
    have hsum : ∑ c : Comp, (Finset.univ.filter fun p : {e : E // e ∈ J.starAt v} => compOfPort p = c).card =
        Fintype.card {e : E // e ∈ J.starAt v} := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := compOfPort) (fun _ _ => mem_univ _)]
    have h3r : 3 * r ≤ d := by
      calc 3 * r = ∑ _c : Comp, 3 := by simp [r, mul_comm]
        _ ≤ ∑ c : Comp, (Finset.univ.filter fun p : {e : E // e ∈ J.starAt v} => compOfPort p = c).card :=
            Finset.sum_le_sum fun c _ => hcomp_ports_ge3 c
        _ = d := hsum.trans hstar_card
    omega
  -- Choose two distinct ports `p₁ c, p₂ c` in each component `c`:
  have hpair_ex : ∀ c : Comp, ∃ p₁ p₂ : {e : E // e ∈ J.starAt v},
      p₁ ≠ p₂ ∧ compOfPort p₁ = c ∧ compOfPort p₂ = c := by
    intro c
    have h3c := hcomp_ports_ge3 c
    have hpos1 : 0 < (Finset.univ.filter fun p : {e : E // e ∈ J.starAt v} => compOfPort p = c).card := by omega
    obtain ⟨p₁, hp₁⟩ := card_pos.mp hpos1
    have hpos2 : 0 < ((Finset.univ.filter fun p : {e : E // e ∈ J.starAt v} => compOfPort p = c).erase p₁).card := by
      rw [card_erase_of_mem hp₁]; omega
    obtain ⟨p₂, hp₂⟩ := card_pos.mp hpos2
    exact ⟨p₁, p₂, (mem_erase.mp hp₂).1.symm, (mem_filter.mp hp₁).2, (mem_filter.mp (mem_erase.mp hp₂).2).2⟩
  choose p₁ p₂ hp₁₂ hp₁c hp₂c using hpair_ex
  let cEq : Fin r ≃ Comp := (Fintype.equivFin Comp).symm
  -- Injection `chosen : Fin (2 * r) ↪ {e // e ∈ J.starAt v}`:
  let chosenFn (t : Fin (2 * r)) : {e : E // e ∈ J.starAt v} :=
    if h : t.val < r then p₁ (cEq ⟨t.val, h⟩) else p₂ (cEq ⟨t.val - r, by omega⟩)
  have hchosen_inj : Function.Injective chosenFn := by
    intro t₁ t₂ h
    dsimp only [chosenFn] at h
    split_ifs at h with h1 h2 h2
    · have hc : cEq ⟨t₁.val, h1⟩ = cEq ⟨t₂.val, h2⟩ := by
        rw [← hp₁c (cEq ⟨t₁.val, h1⟩), ← hp₁c (cEq ⟨t₂.val, h2⟩), h]
      have hv := congrArg Fin.val (cEq.injective hc)
      exact Fin.ext hv
    · have hc : cEq ⟨t₁.val, h1⟩ = cEq ⟨t₂.val - r, by omega⟩ := by
        rw [← hp₁c (cEq ⟨t₁.val, h1⟩), ← hp₂c (cEq ⟨t₂.val - r, by omega⟩), h]
      rw [hc] at h
      exact absurd h (hp₁₂ _)
    · have hc : cEq ⟨t₁.val - r, by omega⟩ = cEq ⟨t₂.val, h2⟩ := by
        rw [← hp₂c (cEq ⟨t₁.val - r, by omega⟩), ← hp₁c (cEq ⟨t₂.val, h2⟩), h]
      rw [hc] at h
      exact absurd h.symm (hp₁₂ _)
    · have hc : cEq ⟨t₁.val - r, by omega⟩ = cEq ⟨t₂.val - r, by omega⟩ := by
        rw [← hp₂c (cEq ⟨t₁.val - r, by omega⟩), ← hp₂c (cEq ⟨t₂.val - r, by omega⟩), h]
      have hv := congrArg Fin.val (cEq.injective hc)
      dsimp only at hv
      exact Fin.ext (by omega)
  let chosenSet : Finset {e : E // e ∈ J.starAt v} := Finset.univ.image chosenFn
  have hchosen_card : chosenSet.card = 2 * r := by
    rw [card_image_of_injective _ hchosen_inj, card_univ, Fintype.card_fin]
  let restSet : Finset {e : E // e ∈ J.starAt v} := Finset.univ \ chosenSet
  have hrest_card : Fintype.card {p // p ∈ restSet} = d - 2 * r := by
    rw [Fintype.card_coe, card_sdiff, inter_univ, card_univ, hstar_card, hchosen_card]
  let restEq : {p // p ∈ restSet} ≃ Fin (d - 2 * r) := Fintype.equivFinOfCardEq hrest_card
  -- Combine `chosenFn` (indices `< 2 * r`) and `restEq` (indices `≥ 2 * r`) into `invOrder : Fin d → Port`:
  let invOrder (i : Fin d) : {e : E // e ∈ J.starAt v} :=
    if h : i.val < 2 * r then chosenFn ⟨i.val, h⟩
    else (restEq.symm ⟨i.val - 2 * r, by omega⟩).1
  have hinv_inj : Function.Injective invOrder := by
    intro i j h
    dsimp only [invOrder] at h
    split_ifs at h with hi hj hj
    · have hv := congrArg Fin.val (hchosen_inj h)
      exact Fin.ext hv
    · exfalso
      have h1 : chosenFn ⟨i.val, hi⟩ ∈ chosenSet := mem_image_of_mem _ (mem_univ _)
      have h2 := (restEq.symm ⟨j.val - 2 * r, by omega⟩).2
      rw [← h] at h2
      exact (mem_sdiff.mp h2).2 h1
    · exfalso
      have h1 : chosenFn ⟨j.val, hj⟩ ∈ chosenSet := mem_image_of_mem _ (mem_univ _)
      have h2 := (restEq.symm ⟨i.val - 2 * r, by omega⟩).2
      rw [h] at h2
      exact (mem_sdiff.mp h2).2 h1
    · have h1 := restEq.symm.injective (Subtype.ext h)
      have hv := congrArg Fin.val h1
      dsimp only at hv
      exact Fin.ext (by omega)
  have hinv_bij : Function.Bijective invOrder :=
    (Fintype.bijective_iff_injective_and_card invOrder).mpr ⟨hinv_inj, by rw [Fintype.card_fin, hstar_card]⟩
  let portOrder : {e : E // e ∈ J.starAt v} ≃ Fin d := (Equiv.ofBijective invOrder hinv_bij).symm
  have hport_first : ∀ k : Fin r,
      compOfPort (portOrder.symm ⟨k.val, by omega⟩) = cEq k := by
    intro k
    have hsymm : portOrder.symm ⟨k.val, by omega⟩ = invOrder ⟨k.val, by omega⟩ := rfl
    rw [hsymm]
    dsimp only [invOrder, chosenFn]
    have h1 : k.val < 2 * r := by omega
    have h2 : k.val < r := k.isLt
    simp only [h1, h2, ↓reduceDIte]
    exact hp₁c (cEq k)
  have hport_second : ∀ k : Fin r,
      compOfPort (portOrder.symm ⟨r + k.val, by omega⟩) = cEq k := by
    intro k
    have hsymm : portOrder.symm ⟨r + k.val, by omega⟩ = invOrder ⟨r + k.val, by omega⟩ := rfl
    rw [hsymm]
    dsimp only [invOrder, chosenFn]
    have h1 : r + k.val < 2 * r := by omega
    have h2 : ¬ (r + k.val < r) := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hsub : (⟨r + k.val - r, by omega⟩ : Fin r) = k := by ext; dsimp; omega
    rw [hsub]
    exact hp₂c (cEq k)
  -- Now prove all 5 properties for `H := replaceByCycle J v hd portOrder`!
  let H := replaceByCycle J v hd portOrder
  let F' : Finset (E ⊕ Fin d) := F.image Sum.inl ∪ Finset.univ.image Sum.inr
  refine ⟨hd, portOrder, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `IsKEdgeConnected H 3`
    intro S hSne hSnu
    let I : Finset (Fin d) := Finset.univ.filter fun i => Sum.inr i ∈ S
    by_cases hI0 : I = ∅
    · -- `S` avoids `Fin d`, lifts to a proper cut of `J`!
      let SJ : Finset V := Finset.univ.filter fun x => ∃ hx : x ≠ v, Sum.inl ⟨x, hx⟩ ∈ S
      have hSJ_ne : SJ.Nonempty := by
        obtain ⟨z, hzS⟩ := hSne
        cases z with
        | inl x => exact ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2, hzS⟩⟩
        | inr i =>
          have : i ∈ I := mem_filter.mpr ⟨mem_univ _, hzS⟩
          rw [hI0] at this; exact absurd this (notMem_empty _)
      have hv_not : v ∉ SJ := fun h => (mem_filter.mp h).2.1 rfl
      have hSJ_nu : SJ ≠ Finset.univ := fun h => hv_not (h ▸ mem_univ v)
      have hcut3 := h3 SJ hSJ_ne hSJ_nu
      have hle : (J.edgesCut SJ).card ≤ (H.edgesCut S).card := by
        refine Finset.card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h => Sum.inl.inj h)
        intro e he
        have hce := (mem_filter.mp he).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hu_iff : H.u (Sum.inl e) ∈ S ↔ J.u e ∈ SJ := by
          simp only [H, replaceByCycle, SJ, mem_filter, mem_univ, true_and]
          split_ifs with hu
          · constructor
            · intro hs; exfalso
              have : portOrder ⟨e, _⟩ ∈ I := mem_filter.mpr ⟨mem_univ _, hs⟩
              rw [hI0] at this; exact notMem_empty _ this
            · rintro ⟨hne, _⟩; exact absurd hu hne
          · exact ⟨fun h => ⟨hu, h⟩, fun ⟨_, h⟩ => h⟩
        have hv_iff : H.v (Sum.inl e) ∈ S ↔ J.v e ∈ SJ := by
          simp only [H, replaceByCycle, SJ, mem_filter, mem_univ, true_and]
          split_ifs with hv
          · constructor
            · intro hs; exfalso
              have : portOrder ⟨e, _⟩ ∈ I := mem_filter.mpr ⟨mem_univ _, hs⟩
              rw [hI0] at this; exact notMem_empty _ this
            · rintro ⟨hne, _⟩; exact absurd hv hne
          · exact ⟨fun h => ⟨hv, h⟩, fun ⟨_, h⟩ => h⟩
        rwa [hu_iff, hv_iff]
      exact hcut3.trans hle
    · by_cases hIu : I = Finset.univ
      · -- `S` contains all of `Fin d`, so `univ \ S` avoids `Fin d`, lift `univ \ S` to `J`!
        let Sc := Finset.univ \ S
        have hSc_ne : Sc.Nonempty := by
          rw [Finset.sdiff_nonempty]; intro hsub
          exact hSnu (Finset.eq_univ_of_forall fun z => hsub (mem_univ z))
        let SJ : Finset V := Finset.univ.filter fun x => ∃ hx : x ≠ v, Sum.inl ⟨x, hx⟩ ∈ Sc
        have hSJ_ne : SJ.Nonempty := by
          obtain ⟨z, hzS⟩ := hSc_ne
          cases z with
          | inl x => exact ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2, hzS⟩⟩
          | inr i =>
            have hiI : i ∈ I := hIu.symm ▸ mem_univ i
            have hiS : Sum.inr i ∈ S := (mem_filter.mp hiI).2
            exact absurd hiS (mem_sdiff.mp hzS).2
        have hv_not : v ∉ SJ := fun h => (mem_filter.mp h).2.1 rfl
        have hSJ_nu : SJ ≠ Finset.univ := fun h => hv_not (h ▸ mem_univ v)
        have hcut3 := h3 SJ hSJ_ne hSJ_nu
        rw [← edgesCut_compl H S]
        have hle : (J.edgesCut SJ).card ≤ (H.edgesCut Sc).card := by
          refine Finset.card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h => Sum.inl.inj h)
          intro e he
          have hce := (mem_filter.mp he).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hu_iff : H.u (Sum.inl e) ∈ Sc ↔ J.u e ∈ SJ := by
            simp only [H, replaceByCycle, SJ, mem_filter, mem_univ, true_and]
            split_ifs with hu
            · constructor
              · intro hs; exfalso
                have hiI : portOrder ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inl hu⟩⟩ ∈ I := hIu.symm ▸ mem_univ _
                have hiS : Sum.inr (portOrder ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inl hu⟩⟩) ∈ S := (mem_filter.mp hiI).2
                exact (mem_sdiff.mp hs).2 hiS
              · rintro ⟨hne, _⟩; exact absurd hu hne
            · exact ⟨fun h => ⟨hu, h⟩, fun ⟨_, h⟩ => h⟩
          have hv_iff : H.v (Sum.inl e) ∈ Sc ↔ J.v e ∈ SJ := by
            simp only [H, replaceByCycle, SJ, mem_filter, mem_univ, true_and]
            split_ifs with hv
            · constructor
              · intro hs; exfalso
                have hiI : portOrder ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inr hv⟩⟩ ∈ I := hIu.symm ▸ mem_univ _
                have hiS : Sum.inr (portOrder ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inr hv⟩⟩) ∈ S := (mem_filter.mp hiI).2
                exact (mem_sdiff.mp hs).2 hiS
              · rintro ⟨hne, _⟩; exact absurd hv hne
            · exact ⟨fun h => ⟨hv, h⟩, fun ⟨_, h⟩ => h⟩
          rwa [hu_iff, hv_iff]
        exact hcut3.trans hle
      · -- `I` is nonempty and proper in `Fin d`!
        -- Cycle edges crossing `I` lie in `H.edgesCut S` and give `≥ 2`!
        let cycCut : Finset (Fin d) := Finset.univ.filter fun i : Fin d =>
          (i ∈ I ∧ nextMod (by omega) i ∉ I) ∨ (i ∉ I ∧ nextMod (by omega) i ∈ I)
        have hcyc_ge2 : 2 ≤ cycCut.card :=
          cycle_cut_ge_two (by omega) I (Finset.ne_empty_iff_nonempty.mp hI0) hIu
        let C_cyc : Finset (E ⊕ Fin d) := cycCut.image Sum.inr
        let C_orig : Finset (E ⊕ Fin d) := (H.edgesCut S).filter fun e => match e with | Sum.inl _ => true | Sum.inr _ => false
        have hsub_cyc : C_cyc ⊆ H.edgesCut S := by
          intro e he
          rcases mem_image.mp he with ⟨i, hi, rfl⟩
          have hcr := (mem_filter.mp hi).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          simpa only [H, replaceByCycle, I, mem_filter, mem_univ, true_and] using hcr
        have hdisj : Disjoint C_cyc C_orig := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          rcases mem_image.mp h1 with ⟨i, _, rfl⟩
          have := (mem_filter.mp h2).2; simp at this
        have hcard_cyc : C_cyc.card = cycCut.card := card_image_of_injective _ Sum.inr_injective
        have hcut_ge : cycCut.card + C_orig.card ≤ (H.edgesCut S).card := by
          rw [← hcard_cyc, ← card_union_of_disjoint hdisj]
          exact card_le_card (union_subset hsub_cyc (filter_subset _ _))
        change 3 ≤ (H.edgesCut S).card
        by_cases hCorig : 1 ≤ C_orig.card
        · omega
        · -- `C_orig = ∅`: NO original edge crosses `S`!
          have hno_orig : ∀ e : E, (H.u (Sum.inl e) ∈ S ↔ H.v (Sum.inl e) ∈ S) := by
            intro e
            by_contra hne
            have hmem : Sum.inl e ∈ C_orig :=
              mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by tauto⟩, rfl⟩
            have hpos := card_pos.mpr ⟨Sum.inl e, hmem⟩
            omega
          -- Therefore `X := {x : V' | Sum.inl x ∈ S}` is a union of components of `J'`,
          -- AND for every port `p`, `portOrder p ∈ I ↔ other p ∈ X`!
          have hcomp_const : ∀ x y : V', (J'.toSimpleGraph Finset.univ).Reachable x y →
              (Sum.inl x ∈ S ↔ Sum.inl y ∈ S) := by
            intro x y hr
            obtain ⟨w⟩ := hr
            induction w with
            | nil => rfl
            | @cons a b c hadj _ ih =>
              rcases hadj with ⟨e', _, hpair⟩
              have hno := hno_orig e'.1
              have hu_ne : J.u e'.1 ≠ v := fun h => e'.2 (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
              have hv_ne : J.v e'.1 ≠ v := fun h => e'.2 (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
              simp only [H, replaceByCycle, hu_ne, hv_ne, ↓reduceDIte] at hno
              rcases hpair with ⟨ha, hb⟩ | ⟨hb, ha⟩
              · change ⟨J.u e'.1, _⟩ = a at ha; change ⟨J.v e'.1, _⟩ = b at hb
                rw [ha, hb] at hno; exact hno.trans ih
              · change ⟨J.u e'.1, _⟩ = b at hb; change ⟨J.v e'.1, _⟩ = a at ha
                rw [ha, hb] at hno; exact hno.symm.trans ih
          have hport_iff : ∀ i : Fin d,
              i ∈ I ↔ Sum.inl ⟨other (portOrder.symm i).1, hother_ne _ (portOrder.symm i).2⟩ ∈ S := by
            intro i
            let p := portOrder.symm i
            have hno := hno_orig p.1
            rcases hother_mem p.1 p.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
            · have hne_o : J.v p.1 ≠ v := hv ▸ hother_ne p.1 p.2
              have hleft : H.u (Sum.inl p.1) = Sum.inr i := by
                simp only [H, replaceByCycle, hu, ↓reduceDIte, p]
                congr 1; exact portOrder.apply_symm_apply i
              have hright : H.v (Sum.inl p.1) = Sum.inl ⟨other p.1, hother_ne p.1 p.2⟩ := by
                simp only [H, replaceByCycle, hne_o, ↓reduceDIte]
                congr 1; exact Subtype.ext hv
              rw [hleft, hright] at hno
              simpa only [I, mem_filter, mem_univ, true_and] using hno
            · have hne_o : J.u p.1 ≠ v := hu ▸ hother_ne p.1 p.2
              have hright : H.v (Sum.inl p.1) = Sum.inr i := by
                simp only [H, replaceByCycle, hv, ↓reduceDIte, p]
                congr 1; exact portOrder.apply_symm_apply i
              have hleft : H.u (Sum.inl p.1) = Sum.inl ⟨other p.1, hother_ne p.1 p.2⟩ := by
                simp only [H, replaceByCycle, hne_o, ↓reduceDIte]
                congr 1; exact Subtype.ext hu
              rw [hleft, hright] at hno
              simpa only [I, mem_filter, mem_univ, true_and] using hno.symm
          -- Pick `i_in ∈ I` and `i_out ∉ I`; their components `c_in, c_out` MUST be distinct!
          obtain ⟨i_in, hi_in⟩ := Finset.ne_empty_iff_nonempty.mp hI0
          have hex_out : ∃ i_out : Fin d, i_out ∉ I := by
            by_contra! hall; exact hIu (Finset.eq_univ_of_forall hall)
          obtain ⟨i_out, hi_out⟩ := hex_out
          let a : Fin r := cEq.symm (compOfPort (portOrder.symm i_in))
          let b : Fin r := cEq.symm (compOfPort (portOrder.symm i_out))
          -- For any `k : Fin r`, `k ∈ I ↔ r + k ∈ I ↔ (Sum.inl rep ∈ S)`!
          have ha_in : (⟨a.val, by omega⟩ : Fin d) ∈ I ∧ (⟨r + a.val, by omega⟩ : Fin d) ∈ I := by
            have h1 : compOfPort (portOrder.symm ⟨a.val, by omega⟩) = compOfPort (portOrder.symm i_in) := by
              rw [hport_first a]; simp [a]
            have h2 : compOfPort (portOrder.symm ⟨r + a.val, by omega⟩) = compOfPort (portOrder.symm i_in) := by
              rw [hport_second a]; simp [a]
            have hxin := (hport_iff i_in).mp hi_in
            constructor
            · exact (hport_iff _).mpr ((hcomp_const _ _ (SimpleGraph.ConnectedComponent.exact h1)).mpr hxin)
            · exact (hport_iff _).mpr ((hcomp_const _ _ (SimpleGraph.ConnectedComponent.exact h2)).mpr hxin)
          have hb_out : (⟨b.val, by omega⟩ : Fin d) ∉ I ∧ (⟨r + b.val, by omega⟩ : Fin d) ∉ I := by
            have h1 : compOfPort (portOrder.symm ⟨b.val, by omega⟩) = compOfPort (portOrder.symm i_out) := by
              rw [hport_first b]; simp [b]
            have h2 : compOfPort (portOrder.symm ⟨r + b.val, by omega⟩) = compOfPort (portOrder.symm i_out) := by
              rw [hport_second b]; simp [b]
            have hxout : Sum.inl ⟨other (portOrder.symm i_out).1, hother_ne _ (portOrder.symm i_out).2⟩ ∉ S :=
              mt (hport_iff i_out).mpr hi_out
            constructor
            · intro hm
              exact hxout ((hcomp_const _ _ (SimpleGraph.ConnectedComponent.exact h1)).mp ((hport_iff _).mp hm))
            · intro hm
              exact hxout ((hcomp_const _ _ (SimpleGraph.ConnectedComponent.exact h2)).mp ((hport_iff _).mp hm))
          have hab_ne : a.val ≠ b.val := by
            intro h
            have heq : (⟨a.val, by omega⟩ : Fin d) = ⟨b.val, by omega⟩ := Fin.ext h
            exact hb_out.1 (heq ▸ ha_in.1)
          by_cases hlt : a.val < b.val
          · have h4 : 4 ≤ cycCut.card := cycle_cut_ge_four_of_interlaced (by omega) I
              hlt (by omega : b.val < r + a.val) (by omega : r + a.val < r + b.val) (by omega : r + b.val < d)
              ha_in.1 hb_out.1 ha_in.2 hb_out.2
            omega
          · have hlt' : b.val < a.val := by omega
            -- Apply 4-arc interlacing to `Iᶜ`!
            have h4c := cycle_cut_ge_four_of_interlaced (by omega) (Finset.univ \ I)
              hlt' (by omega : a.val < r + b.val) (by omega : r + b.val < r + a.val) (by omega : r + a.val < d)
              (mem_sdiff.mpr ⟨mem_univ _, hb_out.1⟩)
              (fun h => (mem_sdiff.mp h).2 ha_in.1)
              (mem_sdiff.mpr ⟨mem_univ _, hb_out.2⟩)
              (fun h => (mem_sdiff.mp h).2 ha_in.2)
            have hsame : (Finset.univ.filter fun i : Fin d =>
                (i ∈ Finset.univ \ I ∧ nextMod (by omega) i ∉ Finset.univ \ I) ∨
                (i ∉ Finset.univ \ I ∧ nextMod (by omega) i ∈ Finset.univ \ I)) = cycCut := by
              ext i; simp only [cycCut, mem_filter, mem_univ, true_and, mem_sdiff]; tauto
            rw [hsame] at h4c
            omega
  · -- (2) `BridgelessSubgraph H F'`
    -- First show no edge of `F` is in `J.starAt v`!
    have hF_no_v : ∀ e ∈ F, e ∉ J.starAt v := by
      intro e heF heStar
      have hpos : 0 < J.deg F v := card_pos.mpr ⟨e, mem_filter.mpr ⟨heF, (mem_filter.mp heStar).2⟩⟩
      omega
    -- Reachability characterization of `F'` (used for both (2) and (5))!
    have hreach_F' : ∀ x y : V' ⊕ Fin d,
        (H.toSimpleGraph F').Reachable x y ↔
        (J.toSimpleGraph F).Reachable (unreplaceMap v x) (unreplaceMap v y) := by
      have hadj_inl : ∀ a b : V',
          (H.toSimpleGraph F').Adj (Sum.inl a) (Sum.inl b) ↔ (J.toSimpleGraph F).Adj a.1 b.1 := by
        intro a b
        constructor
        · rintro ⟨e, heF', hpair⟩
          rcases mem_union.mp heF' with h1 | h2
          · rcases mem_image.mp h1 with ⟨e₀, he₀F, rfl⟩
            have hns := hF_no_v e₀ he₀F
            have hu_ne : J.u e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
            have hv_ne : J.v e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
            simp only [H, replaceByCycle, hu_ne, hv_ne, ↓reduceDIte] at hpair
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨e₀, he₀F, Or.inl ⟨congrArg Subtype.val (Sum.inl.inj h1), congrArg Subtype.val (Sum.inl.inj h2)⟩⟩
            · exact ⟨e₀, he₀F, Or.inr ⟨congrArg Subtype.val (Sum.inl.inj h1), congrArg Subtype.val (Sum.inl.inj h2)⟩⟩
          · rcases mem_image.mp h2 with ⟨i, _, rfl⟩
            simp [H, replaceByCycle] at hpair
        · rintro ⟨e₀, he₀F, hpair⟩
          have hns := hF_no_v e₀ he₀F
          have hu_ne : J.u e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          have hv_ne : J.v e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
          refine ⟨Sum.inl e₀, mem_union_left _ (mem_image_of_mem _ he₀F), ?_⟩
          simp only [H, replaceByCycle, hu_ne, hv_ne, ↓reduceDIte]
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨congrArg Sum.inl (Subtype.ext h1), congrArg Sum.inl (Subtype.ext h2)⟩
          · exact Or.inr ⟨congrArg Sum.inl (Subtype.ext h1), congrArg Sum.inl (Subtype.ext h2)⟩
      have hno_cross : ∀ (a : V') (i : Fin d), ¬ (H.toSimpleGraph F').Adj (Sum.inl a) (Sum.inr i) := by
        intro a i ⟨e, heF', hpair⟩
        rcases mem_union.mp heF' with h1 | h2
        · rcases mem_image.mp h1 with ⟨e₀, he₀F, rfl⟩
          have hns := hF_no_v e₀ he₀F
          have hu_ne : J.u e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          have hv_ne : J.v e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
          simp [H, replaceByCycle, hu_ne, hv_ne] at hpair
        · rcases mem_image.mp h2 with ⟨j, _, rfl⟩
          simp [H, replaceByCycle] at hpair
      have hcyc_reach : ∀ i j : Fin d, (H.toSimpleGraph F').Reachable (Sum.inr i) (Sum.inr j) := by
        have h0 : ∀ k : ℕ, (hk : k < d) →
            (H.toSimpleGraph F').Reachable (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨k, hk⟩) := by
          intro k
          induction k with
          | zero => intro _; exact SimpleGraph.Reachable.refl _
          | succ m ih =>
            intro hm
            have hnx : nextMod (by omega) ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
              ext; simp [nextMod, Nat.mod_eq_of_lt hm]
            have hadj : (H.toSimpleGraph F').Adj (Sum.inr ⟨m, by omega⟩) (Sum.inr ⟨m + 1, hm⟩) := by
              refine ⟨Sum.inr ⟨m, by omega⟩, mem_union_right _ (mem_image_of_mem _ (mem_univ _)),
                Or.inl ⟨rfl, ?_⟩⟩
              change Sum.inr (nextMod (by omega) ⟨m, by omega⟩) = Sum.inr ⟨m + 1, hm⟩
              rw [hnx]
            exact (ih (by omega)).trans hadj.reachable
        intro i j; exact (h0 i.val i.isLt).symm.trans (h0 j.val j.isLt)
      intro x y
      constructor
      · intro hr
        obtain ⟨w⟩ := hr
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hadj _ ih =>
          cases a with
          | inl a₀ =>
            cases b with
            | inl b₀ => exact ((hadj_inl a₀ b₀).mp hadj).reachable.trans ih
            | inr j => exact absurd hadj (hno_cross a₀ j)
          | inr i =>
            cases b with
            | inl b₀ => exact absurd hadj.symm (hno_cross b₀ i)
            | inr j => exact ih
      · intro hr
        cases x with
        | inr i =>
          cases y with
          | inr j => exact hcyc_reach i j
          | inl y₀ =>
            have : y₀.1 = v := J.eq_of_reachable_of_deg_zero hf0 hr
            exact absurd this y₀.2
        | inl x₀ =>
          cases y with
          | inr j =>
            have : x₀.1 = v := J.eq_of_reachable_of_deg_zero hf0 hr.symm
            exact absurd this x₀.2
          | inl y₀ =>
            obtain ⟨w⟩ := hr
            suffices ∀ {a b : V}, (J.toSimpleGraph F).Walk a b →
                ∀ (ha : a ≠ v) (hb : b ≠ v), (H.toSimpleGraph F').Reachable (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) from
              this w x₀.2 y₀.2
            intro a b w'
            induction w' with
            | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
            | @cons a b c hadj _ ih =>
              intro ha hc
              have hb : b ≠ v := by
                intro hbv; subst hbv
                rcases hadj with ⟨e, heF, ⟨_, h2⟩ | ⟨h1, _⟩⟩
                · exact hF_no_v e heF (mem_filter.mpr ⟨mem_univ _, Or.inr h2⟩)
                · exact hF_no_v e heF (mem_filter.mpr ⟨mem_univ _, Or.inl h1⟩)
              exact ((hadj_inl ⟨a, ha⟩ ⟨b, hb⟩).mpr hadj).reachable.trans (ih hb hc)
    -- Prove `BridgelessSubgraph H F'` using `hreach_F'`!
    intro c S hSne hSsub
    obtain ⟨z₀, hz₀⟩ := hSne
    have hz₀c : z₀ ∈ H.compVerts F' c := hSsub.1 hz₀
    cases z₀ with
    | inr i₀ =>
      -- `c` is the `Fin d` cycle component!
      have hcomp_eq : H.compVerts F' c = Finset.univ.image Sum.inr := by
        ext z
        simp only [Coset.Multigraph.compVerts, mem_filter, mem_univ, true_and, mem_image]
        have hc_eq : c = (H.toSimpleGraph F').connectedComponentMk (Sum.inr i₀) :=
          (mem_filter.mp hz₀c).2.symm
        rw [hc_eq, SimpleGraph.ConnectedComponent.eq, hreach_F']
        cases z with
        | inr j => exact ⟨fun _ => ⟨j, rfl⟩, fun _ => SimpleGraph.Reachable.refl _⟩
        | inl x =>
          constructor
          · intro hr
            have : x.1 = v := J.eq_of_reachable_of_deg_zero hf0 hr.symm
            exact absurd this x.2
          · rintro ⟨_, h⟩; cases h
      let I : Finset (Fin d) := Finset.univ.filter fun i => Sum.inr i ∈ S
      have hIne : I.Nonempty := ⟨i₀, mem_filter.mpr ⟨mem_univ _, hz₀⟩⟩
      have hInu : I ≠ Finset.univ := by
        intro hall
        apply hSsub.2
        intro z hz
        have hz' : z ∈ H.compVerts F' c := hz
        rw [hcomp_eq] at hz'
        rcases mem_image.mp hz' with ⟨j, _, rfl⟩
        have hjI : j ∈ I := hall.symm ▸ mem_univ j
        exact (mem_filter.mp hjI).2
      have h2 := cycle_cut_ge_two (by omega) I hIne hInu
      refine h2.trans (Finset.card_le_card_of_injOn Sum.inr ?_ (fun _ _ _ _ h => Sum.inr.inj h))
      intro i hi
      have hcr := (mem_filter.mp hi).2
      refine mem_inter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ _)),
        mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      simpa only [H, replaceByCycle, I, mem_filter, mem_univ, true_and] using hcr
    | inl x₀ =>
      -- `c` lifts to the component `cJ` of `x₀.1` in `(J, F)`!
      let cJ := (J.toSimpleGraph F).connectedComponentMk x₀.1
      let SJ : Finset V := Finset.univ.filter fun x => ∃ hx : x ≠ v, Sum.inl ⟨x, hx⟩ ∈ S
      have hSJ_ne : SJ.Nonempty := ⟨x₀.1, mem_filter.mpr ⟨mem_univ _, x₀.2, hz₀⟩⟩
      have hS_no_inr : ∀ i : Fin d, Sum.inr i ∉ S := by
        intro i hi
        have hic : Sum.inr i ∈ H.compVerts F' c := hSsub.1 hi
        have hr := (hreach_F' (Sum.inl x₀) (Sum.inr i)).mp
          (SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hz₀c).2.trans (mem_filter.mp hic).2.symm))
        exact x₀.2 (J.eq_of_reachable_of_deg_zero hf0 hr.symm)
      have hSJ_ssub : SJ ⊂ J.compVerts F cJ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · obtain ⟨hxv, hxS⟩ := (mem_filter.mp hx).2
          have hxc := hSsub.1 hxS
          have hr := (hreach_F' (Sum.inl ⟨x, hxv⟩) (Sum.inl x₀)).mp
            (SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hxc).2.trans (mem_filter.mp hz₀c).2.symm))
          exact mem_filter.mpr ⟨mem_univ _, SimpleGraph.ConnectedComponent.eq.mpr hr⟩
        · apply hSsub.2
          intro z hz
          cases z with
          | inr j =>
            have hr := (hreach_F' (Sum.inl x₀) (Sum.inr j)).mp
              (SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hz₀c).2.trans (mem_filter.mp hz).2.symm))
            exact absurd (J.eq_of_reachable_of_deg_zero hf0 hr.symm) x₀.2
          | inl x =>
            have hr := (hreach_F' (Sum.inl x) (Sum.inl x₀)).mp
              (SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hz).2.trans (mem_filter.mp hz₀c).2.symm))
            have hxcJ : x.1 ∈ J.compVerts F cJ :=
              mem_filter.mpr ⟨mem_univ _, SimpleGraph.ConnectedComponent.eq.mpr hr⟩
            rw [← heq] at hxcJ
            exact (mem_filter.mp hxcJ).2.2
      have h2 := hbr cJ SJ hSJ_ne hSJ_ssub
      refine h2.trans (Finset.card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h => Sum.inl.inj h))
      intro e he
      obtain ⟨heF, heCut⟩ := mem_inter.mp he
      have hns := hF_no_v e heF
      have hu_ne : J.u e ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
      have hv_ne : J.v e ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
      refine mem_inter.mpr ⟨mem_union_left _ (mem_image_of_mem _ heF),
        mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have hce := (mem_filter.mp heCut).2
      have hu_iff : H.u (Sum.inl e) ∈ S ↔ J.u e ∈ SJ := by
        simp only [H, replaceByCycle, hu_ne, ↓reduceDIte, SJ, mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨hu_ne, h⟩, fun ⟨_, h⟩ => h⟩
      have hv_iff : H.v (Sum.inl e) ∈ S ↔ J.v e ∈ SJ := by
        simp only [H, replaceByCycle, hv_ne, ↓reduceDIte, SJ, mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨hv_ne, h⟩, fun ⟨_, h⟩ => h⟩
      rwa [hu_iff, hv_iff]
  · -- (3) `∀ i, H.deg F' (Sum.inr i) = 2`
    have hF_no_v : ∀ e ∈ F, e ∉ J.starAt v := by
      intro e heF heStar
      have hpos : 0 < J.deg F v := card_pos.mpr ⟨e, mem_filter.mpr ⟨heF, (mem_filter.mp heStar).2⟩⟩
      omega
    intro i
    have hfilt : F'.filter (fun e => H.u e = Sum.inr i ∨ H.v e = Sum.inr i) =
        {Sum.inr i, Sum.inr (prevMod (by omega) i)} := by
      ext e
      simp only [F', mem_filter, mem_union, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      cases e with
      | inl e₀ =>
        simp only [reduceCtorEq, exists_false, or_false, Sum.inl.injEq, exists_eq_right, iff_false, not_and]
        intro he₀F hinc
        have hns := hF_no_v e₀ he₀F
        have hu_ne : J.u e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
        have hv_ne : J.v e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
        simp [H, replaceByCycle, hu_ne, hv_ne] at hinc
      | inr j =>
        simp only [H, replaceByCycle, reduceCtorEq, Sum.inr.injEq]
        constructor
        · rintro ⟨_, rfl | h⟩
          · exact Or.inl rfl
          · right
            have := congrArg (prevMod (by omega)) h
            rwa [prevMod_nextMod] at this
        · rintro (rfl | rfl)
          · exact ⟨Or.inr ⟨j, rfl⟩, Or.inl rfl⟩
          · exact ⟨Or.inr ⟨prevMod (by omega) i, rfl⟩, Or.inr (nextMod_prevMod (by omega) i)⟩
    have hne : (Sum.inr i : E ⊕ Fin d) ≠ Sum.inr (prevMod (by omega) i) := by
      intro h
      have h1 := congrArg (nextMod (by omega)) (Sum.inr.inj h)
      rw [nextMod_prevMod] at h1
      exact nextMod_ne_self (by omega) i h1
    change (F'.filter (fun e => H.u e = Sum.inr i ∨ H.v e = Sum.inr i)).card = 2
    rw [hfilt, card_pair hne]
  · -- (4) `∀ x : V', H.deg F' (Sum.inl x) = J.deg F x.1`
    have hF_no_v : ∀ e ∈ F, e ∉ J.starAt v := by
      intro e heF heStar
      have hpos : 0 < J.deg F v := card_pos.mpr ⟨e, mem_filter.mpr ⟨heF, (mem_filter.mp heStar).2⟩⟩
      omega
    intro x
    unfold Coset.Multigraph.deg
    refine (Finset.card_bij (fun e _ => Sum.inl e) ?_ (fun _ _ _ _ h => Sum.inl.inj h) ?_).symm
    · intro e he
      obtain ⟨heF, hinc⟩ := mem_filter.mp he
      have hns := hF_no_v e heF
      have hu_ne : J.u e ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
      have hv_ne : J.v e ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
      refine mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ heF), ?_⟩
      simp only [replaceByCycle, hu_ne, hv_ne, ↓reduceDIte]
      rcases hinc with hu | hv
      · left; exact congrArg Sum.inl (Subtype.ext hu)
      · right; exact congrArg Sum.inl (Subtype.ext hv)
    · intro e he
      obtain ⟨heF', hinc⟩ := mem_filter.mp he
      rcases mem_union.mp heF' with h1 | h2
      · rcases mem_image.mp h1 with ⟨e₀, he₀F, rfl⟩
        have hns := hF_no_v e₀ he₀F
        have hu_ne : J.u e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
        have hv_ne : J.v e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
        simp only [replaceByCycle, hu_ne, hv_ne, ↓reduceDIte] at hinc
        refine ⟨e₀, mem_filter.mpr ⟨he₀F, ?_⟩, rfl⟩
        rcases hinc with hu | hv
        · left; exact congrArg Subtype.val (Sum.inl.inj hu)
        · right; exact congrArg Subtype.val (Sum.inl.inj hv)
      · rcases mem_image.mp h2 with ⟨j, _, rfl⟩
        simp [replaceByCycle] at hinc
  · -- (5) Reachability equivalence (same proof as inside (2))
    have hF_no_v : ∀ e ∈ F, e ∉ J.starAt v := by
      intro e heF heStar
      have hpos : 0 < J.deg F v := card_pos.mpr ⟨e, mem_filter.mpr ⟨heF, (mem_filter.mp heStar).2⟩⟩
      omega
    have hadj_inl : ∀ a b : V',
        (H.toSimpleGraph F').Adj (Sum.inl a) (Sum.inl b) ↔ (J.toSimpleGraph F).Adj a.1 b.1 := by
      intro a b
      constructor
      · rintro ⟨e, heF', hpair⟩
        rcases mem_union.mp heF' with h1 | h2
        · rcases mem_image.mp h1 with ⟨e₀, he₀F, rfl⟩
          have hns := hF_no_v e₀ he₀F
          have hu_ne : J.u e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          have hv_ne : J.v e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
          simp only [H, replaceByCycle, hu_ne, hv_ne, ↓reduceDIte] at hpair
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨e₀, he₀F, Or.inl ⟨congrArg Subtype.val (Sum.inl.inj h1), congrArg Subtype.val (Sum.inl.inj h2)⟩⟩
          · exact ⟨e₀, he₀F, Or.inr ⟨congrArg Subtype.val (Sum.inl.inj h1), congrArg Subtype.val (Sum.inl.inj h2)⟩⟩
        · rcases mem_image.mp h2 with ⟨i, _, rfl⟩
          simp [H, replaceByCycle] at hpair
      · rintro ⟨e₀, he₀F, hpair⟩
        have hns := hF_no_v e₀ he₀F
        have hu_ne : J.u e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
        have hv_ne : J.v e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
        refine ⟨Sum.inl e₀, mem_union_left _ (mem_image_of_mem _ he₀F), ?_⟩
        simp only [H, replaceByCycle, hu_ne, hv_ne, ↓reduceDIte]
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Sum.inl (Subtype.ext h1), congrArg Sum.inl (Subtype.ext h2)⟩
        · exact Or.inr ⟨congrArg Sum.inl (Subtype.ext h1), congrArg Sum.inl (Subtype.ext h2)⟩
    have hno_cross : ∀ (a : V') (i : Fin d), ¬ (H.toSimpleGraph F').Adj (Sum.inl a) (Sum.inr i) := by
      intro a i ⟨e, heF', hpair⟩
      rcases mem_union.mp heF' with h1 | h2
      · rcases mem_image.mp h1 with ⟨e₀, he₀F, rfl⟩
        have hns := hF_no_v e₀ he₀F
        have hu_ne : J.u e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
        have hv_ne : J.v e₀ ≠ v := fun h => hns (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
        simp [H, replaceByCycle, hu_ne, hv_ne] at hpair
      · rcases mem_image.mp h2 with ⟨j, _, rfl⟩
        simp [H, replaceByCycle] at hpair
    have hcyc_reach : ∀ i j : Fin d, (H.toSimpleGraph F').Reachable (Sum.inr i) (Sum.inr j) := by
      have h0 : ∀ k : ℕ, (hk : k < d) →
          (H.toSimpleGraph F').Reachable (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨k, hk⟩) := by
        intro k
        induction k with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ m ih =>
          intro hm
          have hnx : nextMod (by omega) ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
            ext; simp [nextMod, Nat.mod_eq_of_lt hm]
          have hadj : (H.toSimpleGraph F').Adj (Sum.inr ⟨m, by omega⟩) (Sum.inr ⟨m + 1, hm⟩) := by
            refine ⟨Sum.inr ⟨m, by omega⟩, mem_union_right _ (mem_image_of_mem _ (mem_univ _)),
              Or.inl ⟨rfl, ?_⟩⟩
            change Sum.inr (nextMod (by omega) ⟨m, by omega⟩) = Sum.inr ⟨m + 1, hm⟩
            rw [hnx]
          exact (ih (by omega)).trans hadj.reachable
      intro i j; exact (h0 i.val i.isLt).symm.trans (h0 j.val j.isLt)
    intro x y
    constructor
    · intro hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj _ ih =>
        cases a with
        | inl a₀ =>
          cases b with
          | inl b₀ => exact ((hadj_inl a₀ b₀).mp hadj).reachable.trans ih
          | inr j => exact absurd hadj (hno_cross a₀ j)
        | inr i =>
          cases b with
          | inl b₀ => exact absurd hadj.symm (hno_cross b₀ i)
          | inr j => exact ih
    · intro hr
      cases x with
      | inr i =>
        cases y with
        | inr j => exact hcyc_reach i j
        | inl y₀ => exact absurd (J.eq_of_reachable_of_deg_zero hf0 hr) y₀.2
      | inl x₀ =>
        cases y with
        | inr j => exact absurd (J.eq_of_reachable_of_deg_zero hf0 hr.symm) x₀.2
        | inl y₀ =>
          obtain ⟨w⟩ := hr
          suffices ∀ {a b : V}, (J.toSimpleGraph F).Walk a b →
              ∀ (ha : a ≠ v) (hb : b ≠ v), (H.toSimpleGraph F').Reachable (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) from
            this w x₀.2 y₀.2
          intro a b w'
          induction w' with
          | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
          | @cons a b c hadj _ ih =>
            intro ha hc
            have hb : b ≠ v := by
              intro hbv; subst hbv
              rcases hadj with ⟨e, heF, ⟨_, h2⟩ | ⟨h1, _⟩⟩
              · exact hF_no_v e heF (mem_filter.mpr ⟨mem_univ _, Or.inr h2⟩)
              · exact hF_no_v e heF (mem_filter.mpr ⟨mem_univ _, Or.inl h1⟩)
            exact ((hadj_inl ⟨a, ha⟩ ⟨b, hb⟩).mpr hadj).reachable.trans (ih hb hc)

end ZeroFactorReplacement

/-! ## Section 3: Positive-Factor Vertex Splitting (`splitPosFactorVertex`) -/

section PosFactorSplit

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Split vertex `v` into `some v` and a new cubic vertex `none` joined by link `none`,
moving the two edges `e₁, e₂ ∈ J.starAt v` to attach to `none` instead of `some v`. -/
def splitPosVertex (J : Coset.Multigraph V E) (v : V) (e₁ e₂ : E) :
    Coset.Multigraph (Option V) (Option E) where
  u e := match e with
    | none => some v
    | some e₀ => if (e₀ = e₁ ∨ e₀ = e₂) ∧ J.u e₀ = v then none else some (J.u e₀)
  v e := match e with
    | none => none
    | some e₀ => if (e₀ = e₁ ∨ e₀ = e₂) ∧ J.v e₀ = v then none else some (J.v e₀)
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

/-- Contraction map from `splitPosVertex` back to `V`, sending `none ↦ v` and `some x ↦ x`. -/
def unsplitMap (v : V) : Option V → V
  | none => v
  | some x => x

lemma splitPosVertex_connectedPartition (J : Coset.Multigraph V E) (v : V) (e₁ e₂ : E) :
    (splitPosVertex J v e₁ e₂).ConnectedPartition (unsplitMap v) := by
  let H := splitPosVertex J v e₁ e₂
  refine ⟨fun x => ⟨some x, rfl⟩, ?_⟩
  intro q x hx y hy
  have hqx : unsplitMap v x = q := (mem_filter.mp hx).2
  have hqy : unsplitMap v y = q := (mem_filter.mp hy).2
  cases x with
  | none =>
    cases y with
    | none => exact SimpleGraph.Reachable.refl _
    | some y₀ =>
      have hy0 : y₀ = v := hqy.trans hqx.symm
      subst hy0
      exact SimpleGraph.Adj.reachable ⟨none, mem_filter.mpr ⟨mem_univ _, ⟨hy, hx⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
  | some x₀ =>
    cases y with
    | none =>
      have hx0 : x₀ = v := hqx.trans hqy.symm
      subst hx0
      exact SimpleGraph.Adj.reachable ⟨none, mem_filter.mpr ⟨mem_univ _, ⟨hx, hy⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
    | some y₀ =>
      have hxy : x₀ = y₀ := hqx.trans hqy.symm
      subst hxy
      exact SimpleGraph.Reachable.refl _

/-- Crossing edges of `splitPosVertex` biject canonically with `E`. -/
def splitPosVertex_edgeEquiv (J : Coset.Multigraph V E) (v : V) (e₁ e₂ : E) :
    E ≃ (splitPosVertex J v e₁ e₂).Crossing (unsplitMap v) where
  toFun e := ⟨some e, by
    have hu : unsplitMap v ((splitPosVertex J v e₁ e₂).u (some e)) = J.u e := by
      simp only [splitPosVertex, unsplitMap]; split_ifs with h <;> simp [h]
    have hv : unsplitMap v ((splitPosVertex J v e₁ e₂).v (some e)) = J.v e := by
      simp only [splitPosVertex, unsplitMap]; split_ifs with h <;> simp [h]
    rw [hu, hv]; exact J.loopless e⟩
  invFun e := match e with
    | ⟨none, he⟩ => absurd rfl he
    | ⟨some e₀, _⟩ => e₀
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨e, he⟩
    cases e with
    | none => exact absurd rfl he
    | some e₀ => rfl

lemma splitPosVertex_edgeEquiv_endpoints (J : Coset.Multigraph V E) (v : V) (e₁ e₂ : E) (e : E) :
    unsplitMap v ((splitPosVertex J v e₁ e₂).u (splitPosVertex_edgeEquiv J v e₁ e₂ e).1) = J.u e ∧
    unsplitMap v ((splitPosVertex J v e₁ e₂).v (splitPosVertex_edgeEquiv J v e₁ e₂ e).1) = J.v e := by
  constructor
  · change unsplitMap v ((splitPosVertex J v e₁ e₂).u (some e)) = J.u e
    simp only [splitPosVertex, unsplitMap]; split_ifs with h <;> simp [h]
  · change unsplitMap v ((splitPosVertex J v e₁ e₂).v (some e)) = J.v e
    simp only [splitPosVertex, unsplitMap]; split_ifs with h <;> simp [h]

lemma splitPosVertex_degrees (J : Coset.Multigraph V E) (v : V) {e₁ e₂ : E} (h12 : e₁ ≠ e₂)
    (he1 : e₁ ∈ J.starAt v) (he2 : e₂ ∈ J.starAt v) :
    (splitPosVertex J v e₁ e₂).deg Finset.univ none = 3 ∧
    (splitPosVertex J v e₁ e₂).deg Finset.univ (some v) = J.deg Finset.univ v - 1 ∧
    ∀ x : V, x ≠ v → (splitPosVertex J v e₁ e₂).deg Finset.univ (some x) = J.deg Finset.univ x := by
  let H := splitPosVertex J v e₁ e₂
  have hstar_none : H.starAt none = {none, some e₁, some e₂} := by
    ext e
    cases e with
    | none => simp [H, Coset.Multigraph.starAt, splitPosVertex]
    | some e₀ =>
      simp only [Coset.Multigraph.starAt, mem_filter, mem_univ, true_and, H, splitPosVertex,
        mem_insert, mem_singleton, reduceCtorEq, Option.some.injEq, false_or]
      constructor
      · intro h
        rcases h with h | h
        · by_cases h' : (e₀ = e₁ ∨ e₀ = e₂) ∧ J.u e₀ = v
          · exact h'.1
          · simp [h'] at h
        · by_cases h' : (e₀ = e₁ ∨ e₀ = e₂) ∧ J.v e₀ = v
          · exact h'.1
          · simp [h'] at h
      · rintro (rfl | rfl)
        · rcases (mem_filter.mp he1).2 with hu | hv
          · left; simp [hu]
          · right; simp [hv]
        · rcases (mem_filter.mp he2).2 with hu | hv
          · left; simp [hu]
          · right; simp [hv]
  have hdeg_none : H.deg Finset.univ none = 3 := by
    rw [← H.card_starAt none, hstar_none]
    have h1 : (none : Option E) ∉ ({some e₁, some e₂} : Finset (Option E)) := by simp
    have h2 : (some e₁ : Option E) ≠ some e₂ := fun h => h12 (Option.some.inj h)
    rw [card_insert_of_notMem h1, card_pair h2]
  have hstar_v : H.starAt (some v) =
      insert none ((((J.starAt v).erase e₁).erase e₂).map ⟨some, Option.some_injective E⟩) := by
    ext e
    cases e with
    | none => simp [H, Coset.Multigraph.starAt, splitPosVertex]
    | some e₀ =>
      simp only [Coset.Multigraph.starAt, mem_filter, mem_univ, true_and, H, splitPosVertex,
        mem_insert, reduceCtorEq, mem_map, mem_erase, Function.Embedding.coeFn_mk,
        Option.some.injEq, exists_eq_right, false_or]
      constructor
      · intro h
        rcases h with h | h
        · by_cases h' : (e₀ = e₁ ∨ e₀ = e₂) ∧ J.u e₀ = v
          · simp [h'] at h
          · simp only [h', ↓reduceIte, Option.some.injEq] at h
            have hne : ¬(e₀ = e₁ ∨ e₀ = e₂) := fun hor => h' ⟨hor, h⟩
            push Not at hne
            exact ⟨hne.2, hne.1, Or.inl h⟩
        · by_cases h' : (e₀ = e₁ ∨ e₀ = e₂) ∧ J.v e₀ = v
          · simp [h'] at h
          · simp only [h', ↓reduceIte, Option.some.injEq] at h
            have hne : ¬(e₀ = e₁ ∨ e₀ = e₂) := fun hor => h' ⟨hor, h⟩
            push Not at hne
            exact ⟨hne.2, hne.1, Or.inr h⟩
      · rintro ⟨hne2, hne1, hs⟩
        rcases hs with hu | hv
        · left; simp [hne1, hne2, hu]
        · right; simp [hne1, hne2, hv]
  have hdeg_v : H.deg Finset.univ (some v) = J.deg Finset.univ v - 1 := by
    rw [← H.card_starAt (some v), hstar_v, ← J.card_starAt v]
    have hnot : (none : Option E) ∉
        ((((J.starAt v).erase e₁).erase e₂).map ⟨some, Option.some_injective E⟩) := by simp
    rw [card_insert_of_notMem hnot, card_map,
      card_erase_of_mem (mem_erase.mpr ⟨h12.symm, he2⟩), card_erase_of_mem he1]
    have hge2 : 2 ≤ (J.starAt v).card := by
      have hsub : ({e₁, e₂} : Finset E) ⊆ J.starAt v := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact he1
        · exact mem_singleton.mp hx ▸ he2
      calc 2 = ({e₁, e₂} : Finset E).card := (card_pair h12).symm
        _ ≤ (J.starAt v).card := card_le_card hsub
    omega
  have hdeg_other : ∀ x : V, x ≠ v → H.deg Finset.univ (some x) = J.deg Finset.univ x := by
    intro x hxv
    have hstar_x : H.starAt (some x) = (J.starAt x).map ⟨some, Option.some_injective E⟩ := by
      ext e
      cases e with
      | none => simp [H, Coset.Multigraph.starAt, splitPosVertex, hxv.symm]
      | some e₀ =>
        simp only [Coset.Multigraph.starAt, mem_filter, mem_univ, true_and, H, splitPosVertex,
          mem_map, Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right]
        constructor
        · intro h
          rcases h with h | h
          · by_cases h' : (e₀ = e₁ ∨ e₀ = e₂) ∧ J.u e₀ = v
            · simp [h'] at h
            · simp only [h', ↓reduceIte, Option.some.injEq] at h; exact Or.inl h
          · by_cases h' : (e₀ = e₁ ∨ e₀ = e₂) ∧ J.v e₀ = v
            · simp [h'] at h
            · simp only [h', ↓reduceIte, Option.some.injEq] at h; exact Or.inr h
        · rintro (hu | hv)
          · left; simp [hu, hxv]
          · right; simp [hv, hxv]
    rw [← H.card_starAt (some x), hstar_x, card_map, J.card_starAt x]
  exact ⟨hdeg_none, hdeg_v, hdeg_other⟩

/-- In a bridgeless subgraph `F`, every vertex `v` of positive `F`-degree has two distinct
incident `F`-edges `p₁, p₂` whose other endpoints are connected in `F \ J.starAt v`. -/
lemma exists_return_pair_of_bridgeless (J : Coset.Multigraph V E) {F : Finset E}
    (hbr : BridgelessSubgraph J F) {v : V} (hpos : 0 < J.deg F v) :
    ∃ p₁ p₂ : E, p₁ ≠ p₂ ∧ p₁ ∈ F ∧ p₂ ∈ F ∧ p₁ ∈ J.starAt v ∧ p₂ ∈ J.starAt v ∧
      (J.toSimpleGraph (F \ J.starAt v)).Reachable
        (if J.u p₁ = v then J.v p₁ else J.u p₁)
        (if J.u p₂ = v then J.v p₂ else J.u p₂) := by
  let other (e : E) : V := if J.u e = v then J.v e else J.u e
  have hother_ne : ∀ e ∈ J.starAt v, other e ≠ v := by
    intro e _
    dsimp only [other]
    split_ifs with hu
    · exact fun hv => J.loopless e (hu.trans hv.symm)
    · exact hu
  have hother_adj : ∀ e ∈ F, e ∈ J.starAt v → (J.toSimpleGraph F).Adj v (other e) := by
    intro e heF heS
    dsimp only [other]
    split_ifs with hu
    · exact ⟨e, heF, Or.inl ⟨hu, rfl⟩⟩
    · exact ⟨e, heF, Or.inr ⟨rfl, (mem_filter.mp heS).2.resolve_left hu⟩⟩
  obtain ⟨p₁, hp₁⟩ := card_pos.mp hpos
  obtain ⟨hp₁F, hp₁inc⟩ := mem_filter.mp hp₁
  have hp₁S : p₁ ∈ J.starAt v := mem_filter.mpr ⟨mem_univ _, hp₁inc⟩
  -- Since `F` is bridgeless, `other p₁` is still reachable from `v` in `F.erase p₁`!
  have hreach_er : (J.toSimpleGraph (F.erase p₁)).Reachable (other p₁) v := by
    by_contra hnr
    let K : Finset V := Finset.univ.filter fun w => (J.toSimpleGraph (F.erase p₁)).Reachable v w
    let c := (J.toSimpleGraph F).connectedComponentMk v
    have hvK : v ∈ K := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩
    have hK_sub : K ⊆ J.compVerts F c := by
      intro w hw
      have hr : (J.toSimpleGraph (F.erase p₁)).Reachable v w := (mem_filter.mp hw).2
      have hrF : (J.toSimpleGraph F).Reachable v w := by
        suffices ∀ {a b : V}, (J.toSimpleGraph (F.erase p₁)).Reachable a b →
            (J.toSimpleGraph F).Reachable a b from this hr
        intro a b hab
        obtain ⟨wk⟩ := hab
        induction wk with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b d hadj _ ih =>
          rcases hadj with ⟨e, he, hpair⟩
          have hadjF : (J.toSimpleGraph F).Adj a b := ⟨e, (mem_erase.mp he).2, hpair⟩
          exact hadjF.reachable.trans ih
      exact mem_filter.mpr ⟨mem_univ _, SimpleGraph.ConnectedComponent.eq.mpr hrF.symm⟩
    have hoth_c : other p₁ ∈ J.compVerts F c :=
      mem_filter.mpr ⟨mem_univ _, SimpleGraph.ConnectedComponent.eq.mpr (hother_adj p₁ hp₁F hp₁S).symm.reachable⟩
    have hoth_notK : other p₁ ∉ K := fun hm => hnr (mem_filter.mp hm).2.symm
    have hK_ssub : K ⊂ J.compVerts F c :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hK_sub, fun heq => hoth_notK (heq ▸ hoth_c)⟩
    have h2 := hbr c K ⟨v, hvK⟩ hK_ssub
    have hsub1 : F ∩ J.edgesCut K ⊆ {p₁} := by
      intro e he
      obtain ⟨heF, heCut⟩ := mem_inter.mp he
      rw [mem_singleton]
      by_contra hne
      have heEr : e ∈ F.erase p₁ := mem_erase.mpr ⟨hne, heF⟩
      have hadj : (J.toSimpleGraph (F.erase p₁)).Adj (J.u e) (J.v e) := ⟨e, heEr, Or.inl ⟨rfl, rfl⟩⟩
      rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.trans hadj.reachable⟩)
      · exact hu (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.trans hadj.symm.reachable⟩)
    have hle1 : (F ∩ J.edgesCut K).card ≤ 1 := (card_le_card hsub1).trans (by simp)
    omega
  -- Walk induction: from a walk in `F.erase p₁` from `x ≠ v` to `y = v`, extract the first hit of `v`!
  obtain ⟨w⟩ := hreach_er
  have hwalk_hit : ∀ {x y : V}, (J.toSimpleGraph (F.erase p₁)).Walk x y → y = v → x ≠ v →
      ∃ p₂ ∈ F.erase p₁, p₂ ∈ J.starAt v ∧
        (J.toSimpleGraph (F \ J.starAt v)).Reachable x (other p₂) := by
    intro x y wk
    induction wk with
    | nil => intro hyv hne; exact absurd hyv hne
    | @cons a b d hadj wk' ih =>
      intro hdv hav
      rcases hadj with ⟨e, heEr, hpair⟩
      by_cases hbv : b = v
      · have heS : e ∈ J.starAt v := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr (h2.trans hbv)
          · exact Or.inl (h1.trans hbv)
        have hoth : other e = a := by
          dsimp only [other]
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, hav]
          · simp [h1.trans hbv, h2]
        exact ⟨e, heEr, heS, hoth ▸ SimpleGraph.Reachable.refl _⟩
      · obtain ⟨p₂, hp₂Er, hp₂S, hr⟩ := ih hdv hbv
        have heNotS : e ∉ J.starAt v := by
          intro hs
          rcases (mem_filter.mp hs).2 with hu | hv <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hav (h1.symm.trans hu)
          · exact hbv (h1.symm.trans hu)
          · exact hbv (h2.symm.trans hv)
          · exact hav (h2.symm.trans hv)
        have heDiff : e ∈ F \ J.starAt v := mem_sdiff.mpr ⟨(mem_erase.mp heEr).2, heNotS⟩
        have hadjD : (J.toSimpleGraph (F \ J.starAt v)).Adj a b := ⟨e, heDiff, hpair⟩
        exact ⟨p₂, hp₂Er, hp₂S, hadjD.reachable.trans hr⟩
  obtain ⟨p₂, hp₂Er, hp₂S, hret⟩ := hwalk_hit w rfl (hother_ne p₁ hp₁S)
  exact ⟨p₁, p₂, (mem_erase.mp hp₂Er).1.symm, hp₁F, (mem_erase.mp hp₂Er).2, hp₁S, hp₂S, hret⟩

/-- **Positive-Factor Single Vertex Split Preserving 3-Edge-Connectivity (`split_pos_factor_vertex_threeEC`)**:
Given a 3-edge-connected multigraph `J`, a bridgeless subgraph `F`, and a vertex `v` with
`deg univ v ≥ 4` and `deg F v > 0`, there exist `p₁ ≠ q` in `J.starAt v` (`p₁ ∈ F`) such that
`H := splitPosVertex J v p₁ q` is 3-edge-connected, `F' := insert none (F.image some)` is a
`BridgelessSubgraph` of `H` with exact reachability lifting, `deg F' none ≥ 2`, `deg F' (some v) ≥ 2`,
and unchanged `F'`-degrees at all `x ≠ v`. -/
theorem split_pos_factor_vertex_threeEC (J : Coset.Multigraph V E)
    (h3 : IsKEdgeConnected J 3) (F : Finset E) (hbr : BridgelessSubgraph J F)
    (v : V) (hd : 4 ≤ J.deg Finset.univ v) (hf : 0 < J.deg F v) :
    ∃ p₁ q : E, p₁ ≠ q ∧ p₁ ∈ J.starAt v ∧ q ∈ J.starAt v ∧
      let H := splitPosVertex J v p₁ q
      let F' : Finset (Option E) := insert none (F.image some)
      IsKEdgeConnected H 3 ∧
      BridgelessSubgraph H F' ∧
      2 ≤ H.deg F' none ∧
      2 ≤ H.deg F' (some v) ∧
      (∀ x : V, x ≠ v → H.deg F' (some x) = J.deg F x) ∧
      (∀ x y : Option V,
        (H.toSimpleGraph F').Reachable x y ↔
        (J.toSimpleGraph F).Reachable (unsplitMap v x) (unsplitMap v y)) := by
  let other (e : E) : V := if J.u e = v then J.v e else J.u e
  have hother_ne : ∀ e ∈ J.starAt v, other e ≠ v := by
    intro e _
    dsimp only [other]
    split_ifs with hu
    · exact fun hv => J.loopless e (hu.trans hv.symm)
    · exact hu
  have hother_mem : ∀ e ∈ J.starAt v,
      (J.u e = v ∧ J.v e = other e) ∨ (J.v e = v ∧ J.u e = other e) := by
    intro e he
    dsimp only [other]
    split_ifs with hu
    · exact Or.inl ⟨hu, rfl⟩
    · exact Or.inr ⟨(mem_filter.mp he).2.resolve_left hu, rfl⟩
  -- Induced graph `J' = J - v`.
  let V' := {x : V // x ≠ v}
  let E' := {e : E // e ∉ J.starAt v}
  let J' : Coset.Multigraph V' E' := {
    u := fun e => ⟨J.u e.1, fun h => e.2 (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)⟩
    v := fun e => ⟨J.v e.1, fun h => e.2 (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)⟩
    loopless := fun e h => J.loopless e.1 (congrArg Subtype.val h)
  }
  -- Obtain distinguished return pair `p₁, p₂ ∈ F ∩ J.starAt v`!
  obtain ⟨p₁, p₂, hp12, hp1F, hp2F, hp1S, hp2S, hret⟩ := exists_return_pair_of_bridgeless J hbr hf
  -- Criterion for `(splitPosVertex J v e₁ e₂).IsKEdgeConnected 3` (mirrors `CubicExpansion.lean`):
  have hsplit_3ec : ∀ (e₁ e₂ : E) (_h12 : e₁ ≠ e₂) (he1 : e₁ ∈ J.starAt v) (he2 : e₂ ∈ J.starAt v),
      (∀ X : Finset V', X.Nonempty → X ≠ Finset.univ →
        (J'.edgesCut X).card +
          (if (⟨other e₁, hother_ne e₁ he1⟩ : V') ∈ X then 1 else 0) +
          (if (⟨other e₂, hother_ne e₂ he2⟩ : V') ∈ X then 1 else 0) +
          ((((J.starAt v).erase e₁).erase e₂).filter fun e =>
            ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∉ X).card ≥ 2) →
      IsKEdgeConnected (splitPosVertex J v e₁ e₂) 3 := by
    intro e₁ e₂ h12 he1 he2 hcond S hSne hSnu
    let H := splitPosVertex J v e₁ e₂
    have hdegs := splitPosVertex_degrees J v h12 he1 he2
    wlog hvS : some v ∈ S generalizing S
    · rw [← edgesCut_compl H S]
      apply this (Finset.univ \ S) ?_ ?_ (mem_sdiff.mpr ⟨mem_univ _, hvS⟩)
      · rw [Finset.sdiff_nonempty]; intro hsub
        exact hSnu (Finset.eq_univ_of_forall fun z => hsub (mem_univ z))
      · intro hall
        obtain ⟨z, hzS⟩ := hSne
        exact (mem_sdiff.mp (hall ▸ mem_univ z)).2 hzS
    by_cases hnone : none ∈ S
    · -- Lift cut to `J`!
      let SJ : Finset V := Finset.univ.filter fun x => some x ∈ S
      have hSJ_ne : SJ.Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ _, hvS⟩⟩
      have hSJ_nu : SJ ≠ Finset.univ := by
        intro hall; apply hSnu; ext y
        cases y with
        | none => simp [hnone]
        | some x =>
          have : x ∈ SJ := hall ▸ mem_univ x
          simpa using (mem_filter.mp this).2
      have hle : (J.edgesCut SJ).card ≤ (H.edgesCut S).card := by
        refine Finset.card_le_card_of_injOn some ?_ (fun _ _ _ _ h => Option.some.inj h)
        intro e he
        have hce := (mem_filter.mp he).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hu_iff : H.u (some e) ∈ S ↔ J.u e ∈ SJ := by
          simp only [H, splitPosVertex, SJ, mem_filter, mem_univ, true_and]
          split_ifs with h
          · simp [hnone, h.2, hvS]
          · rfl
        have hv_iff : H.v (some e) ∈ S ↔ J.v e ∈ SJ := by
          simp only [H, splitPosVertex, SJ, mem_filter, mem_univ, true_and]
          split_ifs with h
          · simp [hnone, h.2, hvS]
          · rfl
        rwa [hu_iff, hv_iff]
      exact (h3 SJ hSJ_ne hSJ_nu).trans hle
    · let X : Finset V' := Finset.univ.filter fun x => some x.1 ∈ S
      by_cases hX0 : X = ∅
      · have hSeq : S = {some v} := by
          ext y; cases y with
          | none => simp [hnone]
          | some x =>
            by_cases hxv : x = v
            · subst hxv; simp [hvS]
            · simp only [mem_singleton, Option.some.injEq, hxv, iff_false]
              intro hxS
              have : (⟨x, hxv⟩ : V') ∈ X := mem_filter.mpr ⟨mem_univ _, hxS⟩
              rw [hX0] at this; exact notMem_empty _ this
        change 3 ≤ (H.edgesCut S).card
        rw [hSeq, edgesCut_singleton, H.card_starAt (some v), hdegs.2.1]; omega
      · by_cases hXu : X = Finset.univ
        · have hSceq : Finset.univ \ S = {none} := by
            ext y; cases y with
            | none => simp [hnone]
            | some x =>
              simp only [mem_sdiff, mem_univ, true_and, mem_singleton, reduceCtorEq, iff_false, not_not]
              by_cases hxv : x = v
              · subst hxv; exact hvS
              · have hm : (⟨x, hxv⟩ : V') ∈ X := hXu.symm ▸ mem_univ _
                exact (mem_filter.mp hm).2
          change 3 ≤ (H.edgesCut S).card
          rw [← edgesCut_compl H S, hSceq, edgesCut_singleton, H.card_starAt none, hdegs.1]
        · have hbound := hcond X (Finset.ne_empty_iff_nonempty.mp hX0) hXu
          let C0 : Finset (Option E) := {none}
          let C1 : Finset (Option E) := (J'.edgesCut X).image (fun e => some e.1)
          let C2 : Finset (Option E) :=
            (({e₁, e₂} : Finset E).filter fun e =>
              ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ X).image some
          let C3 : Finset (Option E) :=
            ((((J.starAt v).erase e₁).erase e₂).filter fun e =>
              ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∉ X).image some
          have hsub0 : C0 ⊆ H.edgesCut S := by
            intro e he; rw [mem_singleton.mp he]
            exact mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hvS, hnone⟩⟩
          have hsub1 : C1 ⊆ H.edgesCut S := by
            intro e he; rcases mem_image.mp he with ⟨e', he', rfl⟩
            have hc' := (mem_filter.mp he').2
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            have hne1 : e'.1 ≠ e₁ := fun h => e'.2 (h ▸ he1)
            have hne2 : e'.1 ≠ e₂ := fun h => e'.2 (h ▸ he2)
            simp only [H, splitPosVertex, hne1, hne2, or_self, false_and, ↓reduceIte]
            simpa [J', X] using hc'
          have hsub2 : C2 ⊆ H.edgesCut S := by
            intro e he; rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
            obtain ⟨hpair, he₀s, hoth⟩ := mem_filter.mp he₀
            have hothS : some (other e₀) ∈ S := (mem_filter.mp hoth).2
            have hor : e₀ = e₁ ∨ e₀ = e₂ := by
              rcases mem_insert.mp hpair with rfl | h2
              · exact Or.inl rfl
              · exact Or.inr (mem_singleton.mp h2)
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            rcases hother_mem e₀ he₀s with ⟨hu, hv⟩ | ⟨hv, hu⟩
            · simp only [H, splitPosVertex, hor, hu, true_and, ↓reduceIte, hv,
                hother_ne e₀ he₀s, and_false]
              exact Or.inr ⟨hnone, hothS⟩
            · simp only [H, splitPosVertex, hor, hv, true_and, ↓reduceIte, hu,
                hother_ne e₀ he₀s, and_false]
              exact Or.inl ⟨hothS, hnone⟩
          have hsub3 : C3 ⊆ H.edgesCut S := by
            intro e he; rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
            obtain ⟨her, he₀s, hoth⟩ := mem_filter.mp he₀
            have hne2 : e₀ ≠ e₂ := (mem_erase.mp her).1
            have hne1 : e₀ ≠ e₁ := (mem_erase.mp (mem_erase.mp her).2).1
            have hothNS : some (other e₀) ∉ S := fun hs => hoth (mem_filter.mpr ⟨mem_univ _, hs⟩)
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            simp only [H, splitPosVertex, hne1, hne2, or_self, false_and, ↓reduceIte]
            rcases hother_mem e₀ he₀s with ⟨hu, hv⟩ | ⟨hv, hu⟩
            · rw [hu, hv]; exact Or.inl ⟨hvS, hothNS⟩
            · rw [hu, hv]; exact Or.inr ⟨hothNS, hvS⟩
          have hd01 : Disjoint C0 C1 := Finset.disjoint_left.mpr fun e h0 h1 => by
            rw [mem_singleton.mp h0] at h1; rcases mem_image.mp h1 with ⟨_, _, h⟩; cases h
          have hd02 : Disjoint C0 C2 := Finset.disjoint_left.mpr fun e h0 h2 => by
            rw [mem_singleton.mp h0] at h2; rcases mem_image.mp h2 with ⟨_, _, h⟩; cases h
          have hd03 : Disjoint C0 C3 := Finset.disjoint_left.mpr fun e h0 h3 => by
            rw [mem_singleton.mp h0] at h3; rcases mem_image.mp h3 with ⟨_, _, h⟩; cases h
          have hd12 : Disjoint C1 C2 := Finset.disjoint_left.mpr fun e h1 h2 => by
            rcases mem_image.mp h1 with ⟨e', _, rfl⟩
            rcases mem_image.mp h2 with ⟨e₀, he₀, heq⟩
            have := Option.some.inj heq; subst this
            exact e'.2 (mem_filter.mp he₀).2.1
          have hd13 : Disjoint C1 C3 := Finset.disjoint_left.mpr fun e h1 h3 => by
            rcases mem_image.mp h1 with ⟨e', _, rfl⟩
            rcases mem_image.mp h3 with ⟨e₀, he₀, heq⟩
            have := Option.some.inj heq; subst this
            exact e'.2 (mem_filter.mp he₀).2.1
          have hd23 : Disjoint C2 C3 := Finset.disjoint_left.mpr fun e h2 h3 => by
            rcases mem_image.mp h2 with ⟨e₀, he₀, rfl⟩
            rcases mem_image.mp h3 with ⟨e₀', he₀', heq⟩
            have := Option.some.inj heq; subst this
            have hp := (mem_filter.mp he₀).1
            have her := (mem_filter.mp he₀').1
            rcases mem_insert.mp hp with rfl | h2'
            · exact (mem_erase.mp (mem_erase.mp her).2).1 rfl
            · exact (mem_erase.mp her).1 (mem_singleton.mp h2')
          have hc0 : C0.card = 1 := card_singleton none
          have hc1 : C1.card = (J'.edgesCut X).card :=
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
              ((((J.starAt v).erase e₁).erase e₂).filter fun e =>
                ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∉ X).card :=
            card_image_of_injective _ (Option.some_injective E)
          have hun : C0 ∪ (C1 ∪ (C2 ∪ C3)) ⊆ H.edgesCut S :=
            union_subset hsub0 (union_subset hsub1 (union_subset hsub2 hsub3))
          have hcard_un : (C0 ∪ (C1 ∪ (C2 ∪ C3))).card = C0.card + C1.card + C2.card + C3.card := by
            rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd01, disjoint_union_right.mpr ⟨hd02, hd03⟩⟩),
              card_union_of_disjoint (disjoint_union_right.mpr ⟨hd12, hd13⟩),
              card_union_of_disjoint hd23]; omega
          have hle := card_le_card hun
          change 3 ≤ (H.edgesCut S).card
          omega
  -- Helper: any nonempty `S' ⊆ V'` satisfies `|J'.edgesCut S'| + #{e ∈ starAt v | other e ∈ S'} ≥ 3`!
  have hcut_J_lift : ∀ S' : Finset V', S'.Nonempty →
      3 ≤ (J'.edgesCut S').card +
        ((J.starAt v).filter fun e => ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ S').card := by
    intro S' hS'ne
    let SV : Finset V := S'.image Subtype.val
    have hv_not : v ∉ SV := fun h => by
      rcases mem_image.mp h with ⟨x, _, hx⟩; exact x.2 hx
    have hcut3 := h3 SV (hS'ne.image _) (fun hall => hv_not (hall ▸ mem_univ v))
    let A1 : Finset E := (J'.edgesCut S').image Subtype.val
    let A2 : Finset E := (J.starAt v).filter fun e =>
      ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ S'
    have hsub : J.edgesCut SV ⊆ A1 ∪ A2 := by
      intro e he
      have hc := (mem_filter.mp he).2
      by_cases hstar : e ∈ J.starAt v
      · apply mem_union_right
        refine mem_filter.mpr ⟨hstar, hstar, ?_⟩
        rcases hother_mem e hstar with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · have hoth : other e ∈ SV := by
            rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd (hu ▸ h1) hv_not
            · exact hv ▸ h2
          rcases mem_image.mp hoth with ⟨x, hx, hxeq⟩
          have : (⟨other e, hother_ne e hstar⟩ : V') = x := Subtype.ext hxeq.symm
          rwa [this]
        · have hoth : other e ∈ SV := by
            rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hu ▸ h1
            · exact absurd (hv ▸ h2) hv_not
          rcases mem_image.mp hoth with ⟨x, hx, hxeq⟩
          have : (⟨other e, hother_ne e hstar⟩ : V') = x := Subtype.ext hxeq.symm
          rwa [this]
      · apply mem_union_left
        refine mem_image.mpr ⟨⟨e, hstar⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        have hu_iff : (⟨J.u e, fun h => hstar (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)⟩ : V') ∈ S' ↔ J.u e ∈ SV :=
          ⟨fun h => mem_image.mpr ⟨_, h, rfl⟩,
           fun h => by rcases mem_image.mp h with ⟨x, hxS, hxeq⟩; convert hxS; exact hxeq.symm⟩
        have hv_iff : (⟨J.v e, fun h => hstar (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)⟩ : V') ∈ S' ↔ J.v e ∈ SV :=
          ⟨fun h => mem_image.mpr ⟨_, h, rfl⟩,
           fun h => by rcases mem_image.mp h with ⟨x, hxS, hxeq⟩; convert hxS; exact hxeq.symm⟩
        simpa [J', hu_iff, hv_iff] using hc
    have hle : (J.edgesCut SV).card ≤ A1.card + A2.card := (card_le_card hsub).trans (card_union_le A1 A2)
    have hcA1 : A1.card = (J'.edgesCut S').card := card_image_of_injective _ Subtype.val_injective
    rw [hcA1] at hle
    exact hcut3.trans hle
  -- Find a partner `q ∈ ((J.starAt v).erase p₁).erase p₂` preserving `IsKEdgeConnected 3`!
  have hex_q : ∃ q ∈ ((J.starAt v).erase p₁).erase p₂, IsKEdgeConnected (splitPosVertex J v p₁ q) 3 := by
    by_cases hconn' : IsKEdgeConnected J' 1
    · -- Connected `J'`: pick two distinct candidates `q₁ ≠ q₂` in `((starAt v).erase p₁).erase p₂`!
      have hcand_card : 2 ≤ (((J.starAt v).erase p₁).erase p₂).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp2S⟩), card_erase_of_mem hp1S, J.card_starAt v]
        omega
      obtain ⟨q₁, hq₁⟩ := card_pos.mp (show 0 < (((J.starAt v).erase p₁).erase p₂).card by omega)
      obtain ⟨q₂, hq₂er⟩ := card_pos.mp (show 0 < ((((J.starAt v).erase p₁).erase p₂).erase q₁).card by
        rw [card_erase_of_mem hq₁]; omega)
      have hq12 : q₁ ≠ q₂ := (mem_erase.mp hq₂er).1.symm
      have hq₂ : q₂ ∈ ((J.starAt v).erase p₁).erase p₂ := (mem_erase.mp hq₂er).2
      have hq1_ne2 : q₁ ≠ p₂ := (mem_erase.mp hq₁).1
      have hq1_ne1 : q₁ ≠ p₁ := (mem_erase.mp (mem_erase.mp hq₁).2).1
      have hq1S : q₁ ∈ J.starAt v := (mem_erase.mp (mem_erase.mp hq₁).2).2
      have hq2_ne2 : q₂ ≠ p₂ := (mem_erase.mp hq₂).1
      have hq2_ne1 : q₂ ≠ p₁ := (mem_erase.mp (mem_erase.mp hq₂).2).1
      have hq2S : q₂ ∈ J.starAt v := (mem_erase.mp (mem_erase.mp hq₂).2).2
      -- If `q₁` works, return `q₁`; else if `q₂` works, return `q₂`; else derive a 2-cut of `J` via submodularity!
      by_cases h1 : IsKEdgeConnected (splitPosVertex J v p₁ q₁) 3
      · exact ⟨q₁, hq₁, h1⟩
      · by_cases h2 : IsKEdgeConnected (splitPosVertex J v p₁ q₂) 3
        · exact ⟨q₂, hq₂, h2⟩
        · exfalso
          -- Extract failing shore `Yᵢ = univ \ Xᵢ` for `qᵢ` (`i = 1, 2`)!
          have hfail : ∀ (q : E) (hqne : p₁ ≠ q) (hqS : q ∈ J.starAt v),
              ¬ IsKEdgeConnected (splitPosVertex J v p₁ q) 3 →
              ∃ Y : Finset V', Y.Nonempty ∧ Y ≠ Finset.univ ∧ (J'.edgesCut Y).card = 1 ∧
                (⟨other p₁, hother_ne p₁ hp1S⟩ : V') ∈ Y ∧
                (⟨other q, hother_ne q hqS⟩ : V') ∈ Y ∧
                ∀ e, ∀ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Y → e = p₁ ∨ e = q := by
            intro q hqne hqS hnot3
            have hnotcond : ¬ (∀ X : Finset V', X.Nonempty → X ≠ Finset.univ →
                (J'.edgesCut X).card +
                  (if (⟨other p₁, hother_ne p₁ hp1S⟩ : V') ∈ X then 1 else 0) +
                  (if (⟨other q, hother_ne q hqS⟩ : V') ∈ X then 1 else 0) +
                  ((((J.starAt v).erase p₁).erase q).filter fun e =>
                    ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∉ X).card ≥ 2) :=
              fun hc => hnot3 (hsplit_3ec p₁ q hqne hp1S hqS hc)
            push Not at hnotcond
            obtain ⟨X, hXne, hXnu, hlt⟩ := hnotcond
            have hX1 : 1 ≤ (J'.edgesCut X).card := hconn' X hXne hXnu
            let Y := Finset.univ \ X
            have hYne : Y.Nonempty := by
              rw [Finset.sdiff_nonempty]; intro hsub
              exact hXnu (Finset.eq_univ_of_forall fun z => hsub (mem_univ z))
            have hYnu : Y ≠ Finset.univ := by
              intro hall; obtain ⟨x, hxX⟩ := hXne
              exact (mem_sdiff.mp (hall ▸ mem_univ x)).2 hxX
            have hYcut : (J'.edgesCut Y).card = 1 := by rw [edgesCut_compl]; omega
            have hp1_notX : (⟨other p₁, hother_ne p₁ hp1S⟩ : V') ∉ X := by
              intro hm; simp only [hm, ↓reduceIte] at hlt; omega
            have hq_notX : (⟨other q, hother_ne q hqS⟩ : V') ∉ X := by
              intro hm; simp only [hm, ↓reduceIte] at hlt; omega
            refine ⟨Y, hYne, hYnu, hYcut, mem_sdiff.mpr ⟨mem_univ _, hp1_notX⟩,
              mem_sdiff.mpr ⟨mem_univ _, hq_notX⟩, fun e heS heY => ?_⟩
            by_contra hneither
            push Not at hneither
            have hmem : e ∈ (((J.starAt v).erase p₁).erase q).filter fun e =>
                ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∉ X :=
              mem_filter.mpr ⟨mem_erase.mpr ⟨hneither.2, mem_erase.mpr ⟨hneither.1, heS⟩⟩,
                heS, (mem_sdiff.mp heY).2⟩
            have hpos := card_pos.mpr ⟨e, hmem⟩
            omega
          obtain ⟨Y₁, _, _, hY1c, hp1Y1, _, hY1only⟩ := hfail q₁ hq1_ne1.symm hq1S h1
          obtain ⟨Y₂, _, _, hY2c, hp1Y2, _, hY2only⟩ := hfail q₂ hq2_ne1.symm hq2S h2
          have hinter_ne : (Y₁ ∩ Y₂).Nonempty := ⟨⟨other p₁, hother_ne p₁ hp1S⟩, mem_inter.mpr ⟨hp1Y1, hp1Y2⟩⟩
          have hp2_not1 : (⟨other p₂, hother_ne p₂ hp2S⟩ : V') ∉ Y₁ := fun h => by
            rcases hY1only p₂ hp2S h with h' | h'
            · exact hp12 h'.symm
            · exact hq1_ne2 h'.symm
          have hp2_not2 : (⟨other p₂, hother_ne p₂ hp2S⟩ : V') ∉ Y₂ := fun h => by
            rcases hY2only p₂ hp2S h with h' | h'
            · exact hp12 h'.symm
            · exact hq2_ne2 h'.symm
          have hunion_nu : Y₁ ∪ Y₂ ≠ Finset.univ := fun hall => by
            have hm := hall ▸ mem_univ (⟨other p₂, hother_ne p₂ hp2S⟩ : V')
            rcases mem_union.mp hm with h' | h'
            · exact hp2_not1 h'
            · exact hp2_not2 h'
          have hinter_nu : Y₁ ∩ Y₂ ≠ Finset.univ := fun hall =>
            hp2_not1 (mem_inter.mp (hall ▸ mem_univ _)).1
          have h1_inter := hconn' (Y₁ ∩ Y₂) hinter_ne hinter_nu
          have h1_union := hconn' (Y₁ ∪ Y₂) (hinter_ne.mono (inter_subset_left.trans subset_union_left)) hunion_nu
          have hsub := edgesCut_submodular J' Y₁ Y₂
          have hinter_cut1 : (J'.edgesCut (Y₁ ∩ Y₂)).card = 1 := by omega
          have hports_sub : ((J.starAt v).filter fun e =>
              ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Y₁ ∩ Y₂) ⊆ {p₁} := by
            intro e he
            obtain ⟨heS, _, heI⟩ := mem_filter.mp he
            obtain ⟨he1, he2⟩ := mem_inter.mp heI
            rw [mem_singleton]
            rcases hY1only e heS he1 with rfl | rfl
            · rfl
            · rcases hY2only e heS he2 with rfl | hqeq
              · rfl
              · exact absurd hqeq hq12
          have hports_le1 : ((J.starAt v).filter fun e =>
              ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Y₁ ∩ Y₂).card ≤ 1 :=
            (card_le_card hports_sub).trans (by simp)
          have hlift3 := hcut_J_lift (Y₁ ∩ Y₂) hinter_ne
          omega
    · -- Disconnected `J'`: there is a proper 0-cut `A` of `J'`!
      unfold IsKEdgeConnected at hconn'
      push Not at hconn'
      obtain ⟨A₀, hA₀ne, hA₀nu, hA₀lt⟩ := hconn'
      have hA₀0 : (J'.edgesCut A₀).card = 0 := by omega
      -- Choose shore `A ∈ {A₀, univ \ A₀}` containing `other p₁`!
      let A : Finset V' := if (⟨other p₁, hother_ne p₁ hp1S⟩ : V') ∈ A₀ then A₀ else Finset.univ \ A₀
      have hA_p1 : (⟨other p₁, hother_ne p₁ hp1S⟩ : V') ∈ A := by
        dsimp only [A]; split_ifs with h
        · exact h
        · exact mem_sdiff.mpr ⟨mem_univ _, h⟩
      have hA0 : (J'.edgesCut A).card = 0 := by
        dsimp only [A]; split_ifs with h
        · exact hA₀0
        · rw [edgesCut_compl]; exact hA₀0
      have hAc_ne : (Finset.univ \ A).Nonempty := by
        dsimp only [A]; split_ifs with h
        · rw [Finset.sdiff_nonempty]; intro hsub
          exact hA₀nu (Finset.eq_univ_of_forall fun z => hsub (mem_univ z))
        · have : Finset.univ \ (Finset.univ \ A₀) = A₀ := by ext x; simp
          rw [this]; exact hA₀ne
      -- Since `other p₁` reaches `other p₂` in `F \ starAt v` (inside `J'`), `other p₂ ∈ A` as well!
      have hA_p2 : (⟨other p₂, hother_ne p₂ hp2S⟩ : V') ∈ A := by
        have hnoA : ∀ e : E', J'.u e ∈ A ↔ J'.v e ∈ A := by
          intro e; by_contra hne
          have hm : e ∈ J'.edgesCut A := mem_filter.mpr ⟨mem_univ _, by tauto⟩
          rw [card_eq_zero.mp hA0] at hm; exact notMem_empty e hm
        suffices ∀ {x y : V}, (J.toSimpleGraph (F \ J.starAt v)).Reachable x y →
            ∀ (hx : x ≠ v) (hy : y ≠ v), (⟨x, hx⟩ : V') ∈ A → (⟨y, hy⟩ : V') ∈ A from
          this hret (hother_ne p₁ hp1S) (hother_ne p₂ hp2S) hA_p1
        intro x y hr
        obtain ⟨wk⟩ := hr
        induction wk with
        | nil => intro hx hy h; exact h
        | @cons a b d hadj _ ih =>
          intro ha hd hA_a
          rcases hadj with ⟨e, heDiff, hpair⟩
          have heNotS : e ∉ J.starAt v := (mem_sdiff.mp heDiff).2
          have hb : b ≠ v := by
            intro hbv; subst hbv
            rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact heNotS (mem_filter.mpr ⟨mem_univ _, Or.inr h2⟩)
            · exact heNotS (mem_filter.mpr ⟨mem_univ _, Or.inl h1⟩)
          have hno := hnoA ⟨e, heNotS⟩
          have hA_b : (⟨b, hb⟩ : V') ∈ A := by
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hu : J'.u ⟨e, heNotS⟩ = ⟨a, ha⟩ := Subtype.ext h1
              have hv : J'.v ⟨e, heNotS⟩ = ⟨b, hb⟩ := Subtype.ext h2
              rw [hu, hv] at hno; exact hno.mp hA_a
            · have hu : J'.u ⟨e, heNotS⟩ = ⟨b, hb⟩ := Subtype.ext h1
              have hv : J'.v ⟨e, heNotS⟩ = ⟨a, ha⟩ := Subtype.ext h2
              rw [hu, hv] at hno; exact hno.mpr hA_a
          exact ih hb hd hA_b
      -- `univ \ A` receives `≥ 3` edges from `v`; pick `q` among them!
      have hAc_stars : 3 ≤ ((J.starAt v).filter fun e =>
          ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Finset.univ \ A).card := by
        have := hcut_J_lift (Finset.univ \ A) hAc_ne
        rw [edgesCut_compl, hA0, zero_add] at this; exact this
      obtain ⟨q, hqf⟩ := card_pos.mp (show 0 < ((J.starAt v).filter fun e =>
          ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Finset.univ \ A).card by omega)
      obtain ⟨hqS, _, hqAc⟩ := mem_filter.mp hqf
      have hq_ne1 : q ≠ p₁ := by rintro rfl; exact (mem_sdiff.mp hqAc).2 hA_p1
      have hq_ne2 : q ≠ p₂ := by rintro rfl; exact (mem_sdiff.mp hqAc).2 hA_p2
      refine ⟨q, mem_erase.mpr ⟨hq_ne2, mem_erase.mpr ⟨hq_ne1, hqS⟩⟩,
        hsplit_3ec p₁ q hq_ne1.symm hp1S hqS fun X hXne hXnu => ?_⟩
      -- Same 2-shore argument as `CubicExpansion.lean` Case 1!
      have hnoA : ∀ e : E', J'.u e ∈ A ↔ J'.v e ∈ A := by
        intro e; by_contra hne
        have hm : e ∈ J'.edgesCut A := mem_filter.mpr ⟨mem_univ _, by tauto⟩
        rw [card_eq_zero.mp hA0] at hm; exact notMem_empty e hm
      have hcut_split : (J'.edgesCut X).card =
          (J'.edgesCut (X ∩ A)).card + (J'.edgesCut (X ∩ (Finset.univ \ A))).card := by
        have hdisj : Disjoint (J'.edgesCut (X ∩ A)) (J'.edgesCut (X ∩ (Finset.univ \ A))) := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          have hc1 := (mem_filter.mp h1).2
          have hc2 := (mem_filter.mp h2).2
          by_cases ha : J'.u e ∈ A
          · have hb : J'.v e ∈ A := (hnoA e).mp ha
            simp [ha, hb] at hc2
          · have hb : J'.v e ∉ A := mt (hnoA e).mpr ha
            simp [ha, hb] at hc1
        have hun : J'.edgesCut (X ∩ A) ∪ J'.edgesCut (X ∩ (Finset.univ \ A)) = J'.edgesCut X := by
          ext e
          simp only [mem_union, Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and, mem_inter, mem_sdiff]
          by_cases ha : J'.u e ∈ A
          · have hb : J'.v e ∈ A := (hnoA e).mp ha
            simp [ha, hb]
          · have hb : J'.v e ∉ A := mt (hnoA e).mpr ha
            simp [ha, hb]
        rw [← card_union_of_disjoint hdisj, hun]
      have hshore_one : ∀ (B : Finset V') (e₀ e_other : E) (he₀ : e₀ ∈ J.starAt v)
          (hB0 : (J'.edgesCut B).card = 0)
          (he₀B : (⟨other e₀, hother_ne e₀ he₀⟩ : V') ∈ B)
          (heoth_notB : ∀ he : e_other ∈ J.starAt v, (⟨other e_other, hother_ne e_other he⟩ : V') ∉ B),
          1 ≤ (J'.edgesCut (X ∩ B)).card +
            (if (⟨other e₀, hother_ne e₀ he₀⟩ : V') ∈ X then 1 else 0) +
            ((((J.starAt v).erase e₀).erase e_other).filter fun e =>
              ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ B ∧
                (⟨other e, hother_ne e he⟩ : V') ∉ X).card := by
        intro B e₀ e_other he₀ hB0 he₀B heoth_notB
        by_cases h1 : (⟨other e₀, hother_ne e₀ he₀⟩ : V') ∈ X
        · simp only [h1, ↓reduceIte]; omega
        · by_cases hc : 1 ≤ (J'.edgesCut (X ∩ B)).card
          · omega
          · have hc0 : (J'.edgesCut (X ∩ B)).card = 0 := by omega
            have hBX_cut : (J'.edgesCut (B \ X)).card = 0 := by
              rw [card_eq_zero]; ext e
              simp only [Coset.Multigraph.edgesCut, mem_filter, mem_univ, true_and, mem_sdiff,
                notMem_empty, iff_false]
              have hnoB : J'.u e ∈ B ↔ J'.v e ∈ B := by
                by_contra hne
                have hm : e ∈ J'.edgesCut B := mem_filter.mpr ⟨mem_univ _, by tauto⟩
                rw [card_eq_zero.mp hB0] at hm; exact notMem_empty e hm
              have hnoXB : (J'.u e ∈ X ∧ J'.u e ∈ B) ↔ (J'.v e ∈ X ∧ J'.v e ∈ B) := by
                by_contra hne
                have hm : e ∈ J'.edgesCut (X ∩ B) := mem_filter.mpr ⟨mem_univ _, by simp [mem_inter]; tauto⟩
                rw [card_eq_zero.mp hc0] at hm; exact notMem_empty e hm
              tauto
            have hBX_ne : (B \ X).Nonempty := ⟨⟨other e₀, hother_ne e₀ he₀⟩, mem_sdiff.mpr ⟨he₀B, h1⟩⟩
            have hBX_stars := hcut_J_lift (B \ X) hBX_ne
            rw [hBX_cut, zero_add] at hBX_stars
            let SBX := (J.starAt v).filter fun e =>
              ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ B \ X
            have hpos : 0 < (SBX.erase e₀).card := by
              have hge : 3 ≤ SBX.card := hBX_stars
              have : SBX.card - 1 ≤ (SBX.erase e₀).card := by
                by_cases hm : e₀ ∈ SBX
                · rw [card_erase_of_mem hm]
                · rw [erase_eq_of_notMem hm]; omega
              omega
            obtain ⟨e, he⟩ := card_pos.mp hpos
            obtain ⟨hne0, heS⟩ := mem_erase.mp he
            obtain ⟨hes, _, heBX⟩ := mem_filter.mp heS
            obtain ⟨heB, heNX⟩ := mem_sdiff.mp heBX
            have hne_oth : e ≠ e_other := by rintro rfl; exact heoth_notB hes heB
            have hmem : e ∈ (((J.starAt v).erase e₀).erase e_other).filter fun e =>
                ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ B ∧
                  (⟨other e, hother_ne e he⟩ : V') ∉ X :=
              mem_filter.mpr ⟨mem_erase.mpr ⟨hne_oth, mem_erase.mpr ⟨hne0, hes⟩⟩, hes, heB, heNX⟩
            have hpos' := card_pos.mpr ⟨e, hmem⟩
            omega
      have hpartA := hshore_one A p₁ q hp1S hA0 hA_p1 (fun _ hm => (mem_sdiff.mp hqAc).2 hm)
      have hpartAc := hshore_one (Finset.univ \ A) q p₁ hqS (by rw [edgesCut_compl]; exact hA0)
        hqAc (fun _ hm => (mem_sdiff.mp hm).2 hA_p1)
      let FA := (((J.starAt v).erase p₁).erase q).filter fun e =>
        ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ A ∧
          (⟨other e, hother_ne e he⟩ : V') ∉ X
      let FAc := (((J.starAt v).erase p₁).erase q).filter fun e =>
        ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Finset.univ \ A ∧
          (⟨other e, hother_ne e he⟩ : V') ∉ X
      let Fall := (((J.starAt v).erase p₁).erase q).filter fun e =>
        ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∉ X
      have hFAc_eq : ((((J.starAt v).erase q).erase p₁).filter fun e =>
          ∃ he : e ∈ J.starAt v, (⟨other e, hother_ne e he⟩ : V') ∈ Finset.univ \ A ∧
            (⟨other e, hother_ne e he⟩ : V') ∉ X) = FAc := by
        congr 1; exact erase_right_comm
      rw [hFAc_eq] at hpartAc
      have hdisjF : Disjoint FA FAc := Finset.disjoint_left.mpr fun e h1 h2 =>
        (mem_sdiff.mp (mem_filter.mp h2).2.2.1).2 (mem_filter.mp h1).2.2.1
      have hsubF : FA ∪ FAc ⊆ Fall := by
        intro e he; rcases mem_union.mp he with h1 | h2
        · obtain ⟨her, hes, _, hnx⟩ := mem_filter.mp h1
          exact mem_filter.mpr ⟨her, hes, hnx⟩
        · obtain ⟨her, hes, _, hnx⟩ := mem_filter.mp h2
          exact mem_filter.mpr ⟨her, hes, hnx⟩
      have hcardF : FA.card + FAc.card ≤ Fall.card := by
        rw [← card_union_of_disjoint hdisjF]; exact card_le_card hsubF
      change 1 ≤ (J'.edgesCut (X ∩ A)).card +
        (if (⟨other p₁, hother_ne p₁ hp1S⟩ : V') ∈ X then 1 else 0) + FA.card at hpartA
      change 1 ≤ (J'.edgesCut (X ∩ (Finset.univ \ A))).card +
        (if (⟨other q, hother_ne q hqS⟩ : V') ∈ X then 1 else 0) + FAc.card at hpartAc
      change (J'.edgesCut X).card +
        (if (⟨other p₁, hother_ne p₁ hp1S⟩ : V') ∈ X then 1 else 0) +
        (if (⟨other q, hother_ne q hqS⟩ : V') ∈ X then 1 else 0) + Fall.card ≥ 2
      omega
  -- Now package `p₁, q` and prove the `F'` invariants!
  obtain ⟨q, hqer, h3H⟩ := hex_q
  have hq_ne2 : q ≠ p₂ := (mem_erase.mp hqer).1
  have hq_ne1 : q ≠ p₁ := (mem_erase.mp (mem_erase.mp hqer).2).1
  have hqS : q ∈ J.starAt v := (mem_erase.mp (mem_erase.mp hqer).2).2
  let H := splitPosVertex J v p₁ q
  let F' : Finset (Option E) := insert none (F.image some)
  -- Key helper: `H.u (some e)` and `H.v (some e)` map back under `unsplitMap v` to `J.u e, J.v e`!
  have hunsplit_u : ∀ e : E, unsplitMap v (H.u (some e)) = J.u e := fun e => by
    simp only [H, splitPosVertex, unsplitMap]; split_ifs with h <;> simp [h]
  have hunsplit_v : ∀ e : E, unsplitMap v (H.v (some e)) = J.v e := fun e => by
    simp only [H, splitPosVertex, unsplitMap]; split_ifs with h <;> simp [h]
  -- Reachability in `F'` equals reachability in `F` under `unsplitMap v`!
  have hreach_F' : ∀ x y : Option V,
      (H.toSimpleGraph F').Reachable x y ↔
      (J.toSimpleGraph F).Reachable (unsplitMap v x) (unsplitMap v y) := by
    have hlink_adj : (H.toSimpleGraph F').Adj (some v) none :=
      ⟨none, mem_insert_self _ _, Or.inl ⟨rfl, rfl⟩⟩
    have hfib_reach : ∀ x y : Option V, unsplitMap v x = unsplitMap v y →
        (H.toSimpleGraph F').Reachable x y := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact SimpleGraph.Reachable.refl _
        | some y₀ =>
          have : y₀ = v := hxy.symm; subst this; exact hlink_adj.symm.reachable
      | some x₀ =>
        cases y with
        | none =>
          have : x₀ = v := hxy; subst this; exact hlink_adj.reachable
        | some y₀ =>
          have : x₀ = y₀ := hxy; subst this; exact SimpleGraph.Reachable.refl _
    intro x y
    constructor
    · intro hr
      obtain ⟨wk⟩ := hr
      induction wk with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b d hadj _ ih =>
        rcases hadj with ⟨e, heF', hpair⟩
        cases e with
        | none =>
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih
        | some e₀ =>
          have he₀F : e₀ ∈ F := by
            rcases mem_insert.mp heF' with h | h
            · cases h
            · rcases mem_image.mp h with ⟨e', he', heq⟩
              exact Option.some.inj heq ▸ he'
          have hadjJ : (J.toSimpleGraph F).Adj (unsplitMap v a) (unsplitMap v b) := by
            refine ⟨e₀, he₀F, ?_⟩
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨by rw [← h1, hunsplit_u], by rw [← h2, hunsplit_v]⟩
            · exact Or.inr ⟨by rw [← h1, hunsplit_u], by rw [← h2, hunsplit_v]⟩
          exact hadjJ.reachable.trans ih
    · intro hr
      obtain ⟨wk⟩ := hr
      suffices ∀ {a b : V}, (J.toSimpleGraph F).Walk a b →
          ∀ (x' y' : Option V), unsplitMap v x' = a → unsplitMap v y' = b →
          (H.toSimpleGraph F').Reachable x' y' from
        this wk x y rfl rfl
      intro a b wk'
      induction wk' with
      | @nil a =>
        intro x' y' hx' hy'
        exact hfib_reach x' y' (hx'.trans hy'.symm)
      | @cons a b d hadj _ ih =>
        intro x' y' hx' hy'
        rcases hadj with ⟨e₀, he₀F, hpair⟩
        have heF' : some e₀ ∈ F' := mem_insert_of_mem (mem_image_of_mem _ he₀F)
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have r1 := hfib_reach x' (H.u (some e₀)) (hx'.trans (hunsplit_u e₀ |>.trans h1).symm)
          have r2 : (H.toSimpleGraph F').Reachable (H.u (some e₀)) (H.v (some e₀)) :=
            SimpleGraph.Adj.reachable ⟨some e₀, heF', Or.inl ⟨rfl, rfl⟩⟩
          have r3 := ih (H.v (some e₀)) y' ((hunsplit_v e₀).trans h2) hy'
          exact r1.trans (r2.trans r3)
        · have r1 := hfib_reach x' (H.v (some e₀)) (hx'.trans (hunsplit_v e₀ |>.trans h2).symm)
          have r2 : (H.toSimpleGraph F').Reachable (H.v (some e₀)) (H.u (some e₀)) :=
            SimpleGraph.Adj.reachable ⟨some e₀, heF', Or.inr ⟨rfl, rfl⟩⟩
          have r3 := ih (H.u (some e₀)) y' ((hunsplit_u e₀).trans h1) hy'
          exact r1.trans (r2.trans r3)
  -- Helper: `none` is incident to `none` and `some p₁`, `some v` is incident to `none` and `some p₂`!
  have hp1_inc_none : H.u (some p₁) = none ∨ H.v (some p₁) = none := by
    rcases (mem_filter.mp hp1S).2 with hu | hv
    · left; simp [H, splitPosVertex, hu]
    · right; simp [H, splitPosVertex, hv]
  have hp2_inc_sv : H.u (some p₂) = some v ∨ H.v (some p₂) = some v := by
    rcases (mem_filter.mp hp2S).2 with hu | hv
    · left; simp [H, splitPosVertex, hp12.symm, hq_ne2.symm, hu]
    · right; simp [H, splitPosVertex, hp12.symm, hq_ne2.symm, hv]
  -- Also lift the return path from `none` to `some v` inside `F'.erase none`!
  have hret_H : (H.toSimpleGraph (F'.erase none)).Reachable none (some v) := by
    -- Step 1: `none` —(some p₁)—> `some (other p₁)`
    have hstep1 : (H.toSimpleGraph (F'.erase none)).Adj none (some (other p₁)) := by
      refine ⟨some p₁, mem_erase.mpr ⟨by simp, mem_insert_of_mem (mem_image_of_mem _ hp1F)⟩, ?_⟩
      rcases hother_mem p₁ hp1S with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · left; simp [H, splitPosVertex, hu, hv, hother_ne p₁ hp1S]
      · right; simp [H, splitPosVertex, hu, hv, hother_ne p₁ hp1S]
    -- Step 2: lift `hret` in `F \ starAt v` to `F'.erase none`
    have hstep2 : (H.toSimpleGraph (F'.erase none)).Reachable (some (other p₁)) (some (other p₂)) := by
      suffices ∀ {x y : V}, (J.toSimpleGraph (F \ J.starAt v)).Reachable x y →
          (H.toSimpleGraph (F'.erase none)).Reachable (some x) (some y) from this hret
      intro x y hr
      obtain ⟨wk⟩ := hr
      induction wk with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b d hadj _ ih =>
        rcases hadj with ⟨e₀, heDiff, hpair⟩
        obtain ⟨he₀F, he₀NS⟩ := mem_sdiff.mp heDiff
        have hu_ne : J.u e₀ ≠ v := fun h => he₀NS (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
        have hv_ne : J.v e₀ ≠ v := fun h => he₀NS (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
        have hadjH : (H.toSimpleGraph (F'.erase none)).Adj (some a) (some b) := by
          refine ⟨some e₀, mem_erase.mpr ⟨by simp, mem_insert_of_mem (mem_image_of_mem _ he₀F)⟩, ?_⟩
          simp only [H, splitPosVertex, hu_ne, hv_ne, and_false, ↓reduceIte]
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨congrArg some h1, congrArg some h2⟩
          · exact Or.inr ⟨congrArg some h1, congrArg some h2⟩
        exact hadjH.reachable.trans ih
    -- Step 3: `some (other p₂)` —(some p₂)—> `some v`
    have hstep3 : (H.toSimpleGraph (F'.erase none)).Adj (some (other p₂)) (some v) := by
      refine ⟨some p₂, mem_erase.mpr ⟨by simp, mem_insert_of_mem (mem_image_of_mem _ hp2F)⟩, ?_⟩
      rcases hother_mem p₂ hp2S with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · right; simp [H, splitPosVertex, hp12.symm, hq_ne2.symm, hu, hv]
      · left; simp [H, splitPosVertex, hp12.symm, hq_ne2.symm, hu, hv]
    exact hstep1.reachable.trans (hstep2.trans hstep3.reachable)
  refine ⟨p₁, q, hq_ne1.symm, hp1S, hqS, h3H, ?_, ?_, ?_, ?_, hreach_F'⟩
  · -- `BridgelessSubgraph H F'`
    intro c S hSne hSsub
    by_cases hsep : (none ∈ S ∧ some v ∉ S) ∨ (none ∉ S ∧ some v ∈ S)
    · -- `none` and `some v` are separated by `S`: `none ∈ F' ∩ H.edgesCut S`, AND `hret_H` crosses `S`!
      have hnone_in : none ∈ F' ∩ H.edgesCut S :=
        mem_inter.mpr ⟨mem_insert_self _ _, mem_filter.mpr ⟨mem_univ _, by
          simp only [H, splitPosVertex]; tauto⟩⟩
      obtain ⟨e', he'Er, he'Cut⟩ : ∃ e' ∈ F'.erase none, e' ∈ H.edgesCut S := by
        rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact exists_edge_cut_of_reachable H h1 h2 hret_H
        · exact exists_edge_cut_of_reachable H h2 h1 hret_H.symm
      have hne : none ≠ e' := (mem_erase.mp he'Er).1.symm
      have hsub : ({none, e'} : Finset (Option E)) ⊆ F' ∩ H.edgesCut S := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact hnone_in
        · exact mem_singleton.mp hz ▸ mem_inter.mpr ⟨(mem_erase.mp he'Er).2, he'Cut⟩
      calc 2 = ({none, e'} : Finset (Option E)).card := (card_pair hne).symm
        _ ≤ (F' ∩ H.edgesCut S).card := card_le_card hsub
    · -- `none ∈ S ↔ some v ∈ S`: lift `S` to `SJ ⊂ J.compVerts F cJ`!
      have hsame_v : none ∈ S ↔ some v ∈ S := by tauto
      obtain ⟨z₀, hz₀⟩ := hSne
      have hz₀c : z₀ ∈ H.compVerts F' c := hSsub.1 hz₀
      let cJ := (J.toSimpleGraph F).connectedComponentMk (unsplitMap v z₀)
      let SJ : Finset V := Finset.univ.filter fun x => some x ∈ S
      have hSJ_ne : SJ.Nonempty := by
        cases z₀ with
        | none => exact ⟨v, mem_filter.mpr ⟨mem_univ _, hsame_v.mp hz₀⟩⟩
        | some x => exact ⟨x, mem_filter.mpr ⟨mem_univ _, hz₀⟩⟩
      have hSJ_ssub : SJ ⊂ J.compVerts F cJ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · have hxS : some x ∈ S := (mem_filter.mp hx).2
          have hxc := hSsub.1 hxS
          have hr := (hreach_F' (some x) z₀).mp
            (SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hxc).2.trans (mem_filter.mp hz₀c).2.symm))
          exact mem_filter.mpr ⟨mem_univ _, SimpleGraph.ConnectedComponent.eq.mpr hr⟩
        · apply hSsub.2
          intro z hz
          have hr := (hreach_F' z z₀).mp
            (SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hz).2.trans (mem_filter.mp hz₀c).2.symm))
          have hzcJ : unsplitMap v z ∈ J.compVerts F cJ :=
            mem_filter.mpr ⟨mem_univ _, SimpleGraph.ConnectedComponent.eq.mpr hr⟩
          rw [← heq] at hzcJ
          have hsm : some (unsplitMap v z) ∈ S := (mem_filter.mp hzcJ).2
          cases z with
          | none => exact hsame_v.mpr hsm
          | some x => exact hsm
      have h2 := hbr cJ SJ hSJ_ne hSJ_ssub
      refine h2.trans (Finset.card_le_card_of_injOn some ?_ (fun _ _ _ _ h => Option.some.inj h))
      intro e he
      obtain ⟨heF, heCut⟩ := mem_inter.mp he
      refine mem_inter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ heF),
        mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have hu_iff : H.u (some e) ∈ S ↔ J.u e ∈ SJ := by
        simp only [H, splitPosVertex, SJ, mem_filter, mem_univ, true_and]
        split_ifs with h
        · rw [h.2]; exact hsame_v
        · rfl
      have hv_iff : H.v (some e) ∈ S ↔ J.v e ∈ SJ := by
        simp only [H, splitPosVertex, SJ, mem_filter, mem_univ, true_and]
        split_ifs with h
        · rw [h.2]; exact hsame_v
        · rfl
      have hce := (mem_filter.mp heCut).2
      rwa [hu_iff, hv_iff]
  · -- `2 ≤ H.deg F' none`
    have hsub : ({none, some p₁} : Finset (Option E)) ⊆
        F'.filter fun e => H.u e = none ∨ H.v e = none := by
      intro e he; rcases mem_insert.mp he with rfl | he
      · exact mem_filter.mpr ⟨mem_insert_self _ _, Or.inr rfl⟩
      · exact mem_singleton.mp he ▸
          mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ hp1F), hp1_inc_none⟩
    calc 2 = ({none, some p₁} : Finset (Option E)).card := (card_pair (by simp)).symm
      _ ≤ _ := card_le_card hsub
  · -- `2 ≤ H.deg F' (some v)`
    have hsub : ({none, some p₂} : Finset (Option E)) ⊆
        F'.filter fun e => H.u e = some v ∨ H.v e = some v := by
      intro e he; rcases mem_insert.mp he with rfl | he
      · exact mem_filter.mpr ⟨mem_insert_self _ _, Or.inl rfl⟩
      · exact mem_singleton.mp he ▸
          mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ hp2F), hp2_inc_sv⟩
    calc 2 = ({none, some p₂} : Finset (Option E)).card := (card_pair (by simp)).symm
      _ ≤ _ := card_le_card hsub
  · -- `∀ x ≠ v, H.deg F' (some x) = J.deg F x`
    intro x hxv
    unfold Coset.Multigraph.deg
    refine (Finset.card_bij (fun e _ => some e) ?_ (fun _ _ _ _ h => Option.some.inj h) ?_).symm
    · intro e he
      obtain ⟨heF, hinc⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ heF), ?_⟩
      simp only [splitPosVertex]
      rcases hinc with hu | hv
      · left; simp [hu, hxv]
      · right; simp [hv, hxv]
    · intro e he
      obtain ⟨heF', hinc⟩ := mem_filter.mp he
      cases e with
      | none =>
        simp only [splitPosVertex, Option.some.injEq, reduceCtorEq, or_false] at hinc
        exact absurd hinc.symm hxv
      | some e₀ =>
        have he₀F : e₀ ∈ F := by
          rcases mem_insert.mp heF' with h | h
          · cases h
          · rcases mem_image.mp h with ⟨e', he', heq⟩
            exact Option.some.inj heq ▸ he'
        refine ⟨e₀, mem_filter.mpr ⟨he₀F, ?_⟩, rfl⟩
        simp only [splitPosVertex] at hinc
        rcases hinc with h | h
        · split_ifs at h with h'
          · exact Or.inl (Option.some.inj h)
        · split_ifs at h with h'
          · exact Or.inr (Option.some.inj h)

end PosFactorSplit

/-! ## Section 4: Full Group-Preserving Cubic Expansion & `C(J) ≤ C(B*)` -/

section FullExpansion

/-- Direct composition of `eEq_bot : E₀ ≃ G₁.Crossing π₂` and `eEq_top : E₁ ≃ G₂.Crossing π₁`
into `E₀ ≃ G₂.Crossing (π₂ ∘ π₁)`. -/
def composeEdgeEquiv {V₂ E₂ V₁ E₁ P E₀ : Type*}
    (G₂ : Coset.Multigraph V₂ E₂) (G₁ : Coset.Multigraph V₁ E₁) (J : Coset.Multigraph P E₀)
    (π₁ : V₂ → V₁) (π₂ : V₁ → P)
    (eEq₁ : E₁ ≃ G₂.Crossing π₁)
    (hu₁ : ∀ e, π₁ (G₂.u (eEq₁ e).1) = G₁.u e)
    (hv₁ : ∀ e, π₁ (G₂.v (eEq₁ e).1) = G₁.v e)
    (eEq₂ : E₀ ≃ G₁.Crossing π₂)
    (hu₂ : ∀ e, π₂ (G₁.u (eEq₂ e).1) = J.u e)
    (hv₂ : ∀ e, π₂ (G₁.v (eEq₂ e).1) = J.v e) :
    E₀ ≃ G₂.Crossing (π₂ ∘ π₁) where
  toFun e := ⟨(eEq₁ (eEq₂ e).1).1, by
    simp only [Function.comp_apply, hu₁, hv₁, hu₂, hv₂]; exact J.loopless e⟩
  invFun e :=
    let h1 : π₁ (G₂.u e.1) ≠ π₁ (G₂.v e.1) := fun h => e.2 (congrArg π₂ h)
    let e₁ : E₁ := eEq₁.symm ⟨e.1, h1⟩
    have h2 : π₂ (G₁.u e₁) ≠ π₂ (G₁.v e₁) := by
      have hu : G₁.u e₁ = π₁ (G₂.u e.1) := by
        have := hu₁ e₁; rw [Equiv.apply_symm_apply] at this; exact this.symm
      have hv : G₁.v e₁ = π₁ (G₂.v e.1) := by
        have := hv₁ e₁; rw [Equiv.apply_symm_apply] at this; exact this.symm
      rw [hu, hv]; exact e.2
    eEq₂.symm ⟨e₁, h2⟩
  left_inv e := by
    dsimp only
    have h1' : π₁ (G₂.u (eEq₁ (eEq₂ e).1).1) ≠ π₁ (G₂.v (eEq₁ (eEq₂ e).1).1) := (eEq₁ (eEq₂ e).1).2
    have h1 : eEq₁.symm ⟨(eEq₁ (eEq₂ e).1).1, h1'⟩ = (eEq₂ e).1 := by
      have : (⟨(eEq₁ (eEq₂ e).1).1, h1'⟩ : G₂.Crossing π₁) = eEq₁ (eEq₂ e).1 := Subtype.ext rfl
      rw [this, Equiv.symm_apply_apply]
    exact (congrArg eEq₂.symm (Subtype.ext h1)).trans (eEq₂.symm_apply_apply e)
  right_inv e := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [Equiv.apply_symm_apply]

lemma composeEdgeEquiv_endpoints {V₂ E₂ V₁ E₁ P E₀ : Type*}
    (G₂ : Coset.Multigraph V₂ E₂) (G₁ : Coset.Multigraph V₁ E₁) (J : Coset.Multigraph P E₀)
    (π₁ : V₂ → V₁) (π₂ : V₁ → P)
    (eEq₁ : E₁ ≃ G₂.Crossing π₁)
    (hu₁ : ∀ e, π₁ (G₂.u (eEq₁ e).1) = G₁.u e)
    (hv₁ : ∀ e, π₁ (G₂.v (eEq₁ e).1) = G₁.v e)
    (eEq₂ : E₀ ≃ G₁.Crossing π₂)
    (hu₂ : ∀ e, π₂ (G₁.u (eEq₂ e).1) = J.u e)
    (hv₂ : ∀ e, π₂ (G₁.v (eEq₂ e).1) = J.v e)
    (e : E₀) :
    (π₂ ∘ π₁) (G₂.u (composeEdgeEquiv G₂ G₁ J π₁ π₂ eEq₁ hu₁ hv₁ eEq₂ hu₂ hv₂ e).1) = J.u e ∧
    (π₂ ∘ π₁) (G₂.v (composeEdgeEquiv G₂ G₁ J π₁ π₂ eEq₁ hu₁ hv₁ eEq₂ hu₂ hv₂ e).1) = J.v e := by
  constructor
  · change π₂ (π₁ (G₂.u (eEq₁ (eEq₂ e).1).1)) = J.u e
    rw [hu₁, hu₂]
  · change π₂ (π₁ (G₂.v (eEq₁ (eEq₂ e).1).1)) = J.v e
    rw [hv₁, hv₂]

/-- Phase 1: Expand all `k` zero-factor vertices (`deg F v = 0`) of `J` into `d_v`-circuits. -/
private theorem expand_zero_factor_phase.{u, v} :
    ∀ (k : ℕ) {P : Type u} {E : Type v} [Fintype P] [Fintype E] [DecidableEq P] [DecidableEq E]
      (J : Coset.Multigraph P E) (F : Finset E),
      2 ≤ Fintype.card P → IsKEdgeConnected J 3 → BridgelessSubgraph J F →
      (Finset.univ.filter fun x : P => J.deg F x = 0).card = k →
      ∃ (V₁ : Type u) (E₁ : Type v) (_ : Fintype V₁) (_ : Fintype E₁)
        (_ : DecidableEq V₁) (_ : DecidableEq E₁)
        (H₁ : Coset.Multigraph V₁ E₁) (F₁ : Finset E₁) (π₁ : V₁ → P)
        (eEq₁ : E ≃ H₁.Crossing π₁),
        H₁.ConnectedPartition π₁ ∧
        (∀ e, π₁ (H₁.u (eEq₁ e).1) = J.u e) ∧
        (∀ e, π₁ (H₁.v (eEq₁ e).1) = J.v e) ∧
        IsKEdgeConnected H₁ 3 ∧
        BridgelessSubgraph H₁ F₁ ∧
        (∀ w : V₁, 0 < H₁.deg F₁ w) ∧
        (∀ w : V₁, 3 ≤ H₁.deg Finset.univ w) ∧
        (∀ x y : V₁, (H₁.toSimpleGraph F₁).Reachable x y ↔
          (J.toSimpleGraph F).Reachable (π₁ x) (π₁ y)) ∧
        (∀ x : P, J.deg F x = 0 →
          (H₁.fiber π₁ x).card = J.deg Finset.univ x ∧
          ∀ w ∈ H₁.fiber π₁ x, H₁.deg Finset.univ w = 3) ∧
        (∀ x : P, 0 < J.deg F x →
          (H₁.fiber π₁ x).card = 1 ∧
          ∀ w ∈ H₁.fiber π₁ x, H₁.deg Finset.univ w = J.deg Finset.univ x) := by
  intro k
  induction k with
  | zero =>
    intro P E _ _ _ _ J F hP h3 hbr hk
    have hall_pos : ∀ x : P, 0 < J.deg F x := by
      intro x; by_contra h0
      have hx : x ∈ Finset.univ.filter fun y : P => J.deg F y = 0 :=
        mem_filter.mpr ⟨mem_univ _, by omega⟩
      have := card_pos.mpr ⟨x, hx⟩; omega
    let idEq : E ≃ J.Crossing id :=
      { toFun := fun e => ⟨e, J.loopless e⟩
        invFun := fun e => e.1
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl }
    refine ⟨P, E, inferInstance, inferInstance, inferInstance, inferInstance, J, F, id, idEq,
      ⟨Function.surjective_id, fun q x hx y hy => by
        have hqx : x = q := (mem_filter.mp hx).2
        have hqy : y = q := (mem_filter.mp hy).2
        rw [hqx, hqy]⟩,
      fun _ => rfl, fun _ => rfl, h3, hbr, hall_pos,
      fun w => deg_ge_three_of_threeEC J h3 hP w,
      fun _ _ => Iff.rfl,
      fun x hx0 => absurd hx0 (hall_pos x).ne',
      fun x _ => ⟨by
        have hf : J.fiber id x = {x} := by ext y; simp [Coset.Multigraph.fiber]
        rw [hf, card_singleton],
        fun w hw => by
          have : w = x := (mem_filter.mp hw).2; rw [this]⟩⟩
  | succ k ih =>
    intro P E _ _ _ _ J F hP h3 hbr hk
    obtain ⟨v₀, hv₀⟩ := card_pos.mp (show 0 < (Finset.univ.filter fun x : P => J.deg F x = 0).card by omega)
    have hf0 : J.deg F v₀ = 0 := (mem_filter.mp hv₀).2
    obtain ⟨hd, portOrder, h3', hbr', hdegF_inr, hdegF_inl, hreach'⟩ :=
      replace_zero_factor_vertex_threeEC J h3 hP F hbr v₀ hf0
    let H := replaceByCycle J v₀ hd portOrder
    let F' : Finset (E ⊕ Fin (J.deg Finset.univ v₀)) := F.image Sum.inl ∪ Finset.univ.image Sum.inr
    have hV' : 2 ≤ Fintype.card ({x : P // x ≠ v₀} ⊕ Fin (J.deg Finset.univ v₀)) := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    have hk' : (Finset.univ.filter fun w : {x : P // x ≠ v₀} ⊕ Fin (J.deg Finset.univ v₀) =>
        H.deg F' w = 0).card = k := by
      have hbij : (Finset.univ.filter fun w : {x : P // x ≠ v₀} ⊕ Fin (J.deg Finset.univ v₀) =>
          H.deg F' w = 0).card = ((Finset.univ.filter fun x : P => J.deg F x = 0).erase v₀).card := by
        refine Finset.card_bij (fun w _ => unreplaceMap v₀ w) ?_ ?_ ?_
        · intro w hw
          have hw0 : H.deg F' w = 0 := (mem_filter.mp hw).2
          cases w with
          | inr i => have := hdegF_inr i; change H.deg F' (Sum.inr i) = 2 at this; omega
          | inl x =>
            refine mem_erase.mpr ⟨x.2, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
            have := hdegF_inl x; change H.deg F' (Sum.inl x) = J.deg F x.1 at this
            change J.deg F x.1 = 0; omega
        · intro w₁ hw₁ w₂ hw₂ heq
          have hw₁0 : H.deg F' w₁ = 0 := (mem_filter.mp hw₁).2
          have hw₂0 : H.deg F' w₂ = 0 := (mem_filter.mp hw₂).2
          cases w₁ with
          | inr i => have := hdegF_inr i; change H.deg F' (Sum.inr i) = 2 at this; omega
          | inl x₁ =>
            cases w₂ with
            | inr j => have := hdegF_inr j; change H.deg F' (Sum.inr j) = 2 at this; omega
            | inl x₂ => exact congrArg Sum.inl (Subtype.ext heq)
        · intro x hx
          obtain ⟨hxv, hxF⟩ := mem_erase.mp hx
          have hx0 : J.deg F x = 0 := (mem_filter.mp hxF).2
          refine ⟨Sum.inl ⟨x, hxv⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
          rw [hdegF_inl ⟨x, hxv⟩]; exact hx0
      rw [hbij, card_erase_of_mem hv₀, hk]; omega
    obtain ⟨V₁, E₁, _, _, _, _, H₁, F₁, π₁, eEq₁, hcp₁, hu₁, hv₁, h3₁, hbr₁, hpos₁, hdeg3₁,
      hreach₁, hfib0₁, hfibp₁⟩ := ih H F' hV' h3' hbr' hk'
    have hcp_bot := replaceByCycle_connectedPartition J v₀ hd portOrder
    let eEq_bot := replaceByCycle_edgeEquiv J v₀ hd portOrder
    have hep_bot := replaceByCycle_edgeEquiv_endpoints J v₀ hd portOrder
    have hdegs_bot := replaceByCycle_degrees J v₀ hd portOrder
    let π := unreplaceMap v₀ ∘ π₁
    let eEq := composeEdgeEquiv H₁ H J π₁ (unreplaceMap v₀) eEq₁ hu₁ hv₁ eEq_bot
      (fun e => (hep_bot e).1) (fun e => (hep_bot e).2)
    have hep := composeEdgeEquiv_endpoints H₁ H J π₁ (unreplaceMap v₀) eEq₁ hu₁ hv₁ eEq_bot
      (fun e => (hep_bot e).1) (fun e => (hep_bot e).2)
    refine ⟨V₁, E₁, inferInstance, inferInstance, inferInstance, inferInstance, H₁, F₁, π, eEq,
      connectedPartition_comp H₁ H π₁ (unreplaceMap v₀) hcp₁ hcp_bot eEq₁ hu₁ hv₁,
      fun e => (hep e).1, fun e => (hep e).2, h3₁, hbr₁, hpos₁, hdeg3₁,
      fun x y => (hreach₁ x y).trans (hreach' (π₁ x) (π₁ y)), ?_, ?_⟩
    · -- Fiber over `x` with `J.deg F x = 0`:
      intro x hx0
      by_cases hxv : x = v₀
      · subst x
        -- Every `i : Fin d` has `H.deg F' (Sum.inr i) = 2 > 0` and `H.deg univ (Sum.inr i) = 3`!
        have hfib_eq : H₁.fiber π v₀ = Finset.univ.biUnion fun i : Fin (J.deg Finset.univ v₀) =>
            H₁.fiber π₁ (Sum.inr i) := by
          ext w; simp only [Coset.Multigraph.fiber, π, Function.comp_apply, mem_filter, mem_univ,
            true_and, mem_biUnion]
          constructor
          · intro h
            cases hπ : π₁ w with
            | inl y => rw [hπ] at h; exact absurd h y.2
            | inr i => exact ⟨i, rfl⟩
          · rintro ⟨i, hi⟩; rw [hi]; rfl
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (J.deg Finset.univ v₀))) : Set (Fin (J.deg Finset.univ v₀)))
            (fun i => H₁.fiber π₁ (Sum.inr i)) := by
          intro i _ j _ hij
          change Disjoint (H₁.fiber π₁ (Sum.inr i)) (H₁.fiber π₁ (Sum.inr j))
          rw [Finset.disjoint_left]; intro w h1 h2
          exact hij (Sum.inr.inj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
        constructor
        · rw [hfib_eq, Finset.card_biUnion hdisj]
          have h1 : ∀ i : Fin (J.deg Finset.univ v₀), (H₁.fiber π₁ (Sum.inr i)).card = 1 :=
            fun i => (hfibp₁ (Sum.inr i) (by have := hdegF_inr i; change H.deg F' (Sum.inr i) = 2 at this; omega)).1
          simp [h1]
        · intro w hw
          rw [hfib_eq] at hw
          rcases mem_biUnion.mp hw with ⟨i, _, hwi⟩
          have h3w := (hfibp₁ (Sum.inr i) (by have := hdegF_inr i; change H.deg F' (Sum.inr i) = 2 at this; omega)).2 w hwi
          rw [h3w, hdegs_bot.1 i]
      · -- `x ≠ v₀`: `H₁.fiber π x = H₁.fiber π₁ (Sum.inl ⟨x, hxv⟩)`!
        have hfib_eq : H₁.fiber π x = H₁.fiber π₁ (Sum.inl ⟨x, hxv⟩) := by
          ext w; simp only [Coset.Multigraph.fiber, π, Function.comp_apply, mem_filter, mem_univ, true_and]
          cases hπ : π₁ w with
          | inr i => simp [unreplaceMap, Ne.symm hxv]
          | inl y => simp [unreplaceMap, Subtype.ext_iff]
        have hspec := hfib0₁ (Sum.inl ⟨x, hxv⟩) (by rw [hdegF_inl ⟨x, hxv⟩]; exact hx0)
        rw [hdegs_bot.2 ⟨x, hxv⟩] at hspec
        rw [hfib_eq]; exact hspec
    · -- Fiber over `x` with `0 < J.deg F x`:
      intro x hxpos
      have hxv : x ≠ v₀ := fun h => by rw [h] at hxpos; omega
      have hfib_eq : H₁.fiber π x = H₁.fiber π₁ (Sum.inl ⟨x, hxv⟩) := by
        ext w; simp only [Coset.Multigraph.fiber, π, Function.comp_apply, mem_filter, mem_univ, true_and]
        cases hπ : π₁ w with
        | inr i => simp [unreplaceMap, Ne.symm hxv]
        | inl y => simp [unreplaceMap, Subtype.ext_iff]
      have hspec := hfibp₁ (Sum.inl ⟨x, hxv⟩) (by rw [hdegF_inl ⟨x, hxv⟩]; exact hxpos)
      rw [hdegs_bot.2 ⟨x, hxv⟩] at hspec
      rw [hfib_eq]; exact hspec

/-- Phase 2: Split all positive-factor vertices of degree `≥ 4` until the graph is cubic! -/
private theorem expand_pos_factor_phase.{u, v} :
    ∀ (k : ℕ) {V₁ : Type u} {E₁ : Type v} [Fintype V₁] [Fintype E₁] [DecidableEq V₁] [DecidableEq E₁]
      (H₁ : Coset.Multigraph V₁ E₁) (F₁ : Finset E₁),
      IsKEdgeConnected H₁ 3 → BridgelessSubgraph H₁ F₁ →
      (∀ w : V₁, 0 < H₁.deg F₁ w) → (∀ w : V₁, 3 ≤ H₁.deg Finset.univ w) →
      (∑ w : V₁, (H₁.deg Finset.univ w - 3)) = k →
      ∃ (Vstar : Type u) (Estar : Type v) (_ : Fintype Vstar) (_ : Fintype Estar)
        (_ : DecidableEq Vstar) (_ : DecidableEq Estar)
        (Bstar : Coset.Multigraph Vstar Estar) (Fstar : Finset Estar) (π₂ : Vstar → V₁)
        (eEq₂ : E₁ ≃ Bstar.Crossing π₂),
        Bstar.ConnectedPartition π₂ ∧
        (∀ e, π₂ (Bstar.u (eEq₂ e).1) = H₁.u e) ∧
        (∀ e, π₂ (Bstar.v (eEq₂ e).1) = H₁.v e) ∧
        IsRegular Bstar 3 ∧
        IsKEdgeConnected Bstar 3 ∧
        BridgelessSubgraph Bstar Fstar ∧
        (∀ x y : Vstar, (Bstar.toSimpleGraph Fstar).Reachable x y ↔
          (H₁.toSimpleGraph F₁).Reachable (π₂ x) (π₂ y)) ∧
        (∀ w : V₁, (Bstar.fiber π₂ w).card = H₁.deg Finset.univ w - 2) := by
  intro k
  induction k with
  | zero =>
    intro V₁ E₁ _ _ _ _ H₁ F₁ h3 hbr _ hdeg3 hk
    have hreg : IsRegular H₁ 3 := fun w => by
      have hge := hdeg3 w
      have hle : H₁.deg Finset.univ w - 3 = 0 := by
        have := Finset.single_le_sum (f := fun x : V₁ => H₁.deg Finset.univ x - 3)
          (fun _ _ => Nat.zero_le _) (mem_univ w)
        omega
      omega
    let idEq : E₁ ≃ H₁.Crossing id :=
      { toFun := fun e => ⟨e, H₁.loopless e⟩
        invFun := fun e => e.1
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl }
    refine ⟨V₁, E₁, inferInstance, inferInstance, inferInstance, inferInstance, H₁, F₁, id, idEq,
      ⟨Function.surjective_id, fun q x hx y hy => by
        have hqx : x = q := (mem_filter.mp hx).2
        have hqy : y = q := (mem_filter.mp hy).2
        rw [hqx, hqy]⟩,
      fun _ => rfl, fun _ => rfl, hreg, h3, hbr, fun _ _ => Iff.rfl, fun w => by
        have hf : H₁.fiber id w = {w} := by ext y; simp [Coset.Multigraph.fiber]
        rw [hf, card_singleton, hreg w]⟩
  | succ k ih =>
    intro V₁ E₁ _ _ _ _ H₁ F₁ h3 hbr hpos hdeg3 hk
    have hex_v : ∃ v₀ : V₁, 4 ≤ H₁.deg Finset.univ v₀ := by
      by_contra! hle
      have h0 : ∑ w : V₁, (H₁.deg Finset.univ w - 3) = 0 :=
        Finset.sum_eq_zero fun w _ => by have := hle w; omega
      omega
    obtain ⟨v₀, hdv₀⟩ := hex_v
    obtain ⟨p₁, q, hne, hp1S, hqS, h3', hbr', hdegF_n, hdegF_v, hdegF_o, hreach'⟩ :=
      split_pos_factor_vertex_threeEC H₁ h3 F₁ hbr v₀ hdv₀ (hpos v₀)
    let H' := splitPosVertex H₁ v₀ p₁ q
    let F' : Finset (Option E₁) := insert none (F₁.image some)
    have hdegs := splitPosVertex_degrees H₁ v₀ hne hp1S hqS
    have hpos' : ∀ w : Option V₁, 0 < H'.deg F' w := fun w => by
      cases w with
      | none => change 2 ≤ H'.deg F' none at hdegF_n; omega
      | some x =>
        by_cases hx : x = v₀
        · subst x; change 2 ≤ H'.deg F' (some v₀) at hdegF_v; omega
        · rw [hdegF_o x hx]; exact hpos x
    have hdeg3' : ∀ w : Option V₁, 3 ≤ H'.deg Finset.univ w := fun w => by
      cases w with
      | none => rw [hdegs.1]
      | some x =>
        by_cases hx : x = v₀
        · subst hx; rw [hdegs.2.1]; omega
        · rw [hdegs.2.2 x hx]; exact hdeg3 x
    have hk' : (∑ w : Option V₁, (H'.deg Finset.univ w - 3)) = k := by
      rw [Fintype.sum_option, hdegs.1]
      have hsum_s : ∑ x : V₁, (H'.deg Finset.univ (some x) - 3) =
          (H₁.deg Finset.univ v₀ - 1 - 3) + ∑ x ∈ Finset.univ.erase v₀, (H₁.deg Finset.univ x - 3) := by
        rw [← add_sum_erase _ _ (mem_univ v₀), hdegs.2.1]
        congr 1; refine sum_congr rfl fun x hx => by rw [hdegs.2.2 x (mem_erase.mp hx).1]
      have hsum_o : ∑ x : V₁, (H₁.deg Finset.univ x - 3) =
          (H₁.deg Finset.univ v₀ - 3) + ∑ x ∈ Finset.univ.erase v₀, (H₁.deg Finset.univ x - 3) :=
        (add_sum_erase _ _ (mem_univ v₀)).symm
      rw [hsum_s]; omega
    obtain ⟨Vstar, Estar, _, _, _, _, Bstar, Fstar, π₂, eEq₂, hcp₂, hu₂, hv₂, hreg, h3star, hbrstar,
      hreach₂, hfib₂⟩ := ih H' F' h3' hbr' hpos' hdeg3' hk'
    have hcp_bot := splitPosVertex_connectedPartition H₁ v₀ p₁ q
    let eEq_bot := splitPosVertex_edgeEquiv H₁ v₀ p₁ q
    have hep_bot := splitPosVertex_edgeEquiv_endpoints H₁ v₀ p₁ q
    let π := unsplitMap v₀ ∘ π₂
    let eEq := composeEdgeEquiv Bstar H' H₁ π₂ (unsplitMap v₀) eEq₂ hu₂ hv₂ eEq_bot
      (fun e => (hep_bot e).1) (fun e => (hep_bot e).2)
    have hep := composeEdgeEquiv_endpoints Bstar H' H₁ π₂ (unsplitMap v₀) eEq₂ hu₂ hv₂ eEq_bot
      (fun e => (hep_bot e).1) (fun e => (hep_bot e).2)
    refine ⟨Vstar, Estar, inferInstance, inferInstance, inferInstance, inferInstance, Bstar, Fstar, π, eEq,
      connectedPartition_comp Bstar H' π₂ (unsplitMap v₀) hcp₂ hcp_bot eEq₂ hu₂ hv₂,
      fun e => (hep e).1, fun e => (hep e).2, hreg, h3star, hbrstar,
      fun x y => (hreach₂ x y).trans (hreach' (π₂ x) (π₂ y)), ?_⟩
    intro w
    by_cases hw : w = v₀
    · subst w
      have hfib_eq : Bstar.fiber π v₀ = Bstar.fiber π₂ none ∪ Bstar.fiber π₂ (some v₀) := by
        ext z; simp only [Coset.Multigraph.fiber, π, Function.comp_apply, mem_filter, mem_univ,
          true_and, mem_union]
        cases hπ : π₂ z with
        | none => simp [unsplitMap]
        | some x => simp [unsplitMap]
      have hdisj : Disjoint (Bstar.fiber π₂ none) (Bstar.fiber π₂ (some v₀)) :=
        Finset.disjoint_left.mpr fun z h1 h2 => by
          have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; cases this
      rw [hfib_eq, card_union_of_disjoint hdisj, hfib₂ none, hfib₂ (some v₀), hdegs.1, hdegs.2.1]
      omega
    · have hfib_eq : Bstar.fiber π w = Bstar.fiber π₂ (some w) := by
        ext z; simp only [Coset.Multigraph.fiber, π, Function.comp_apply, mem_filter, mem_univ, true_and]
        cases hπ : π₂ z with
        | none => simp [unsplitMap, Ne.symm hw]
        | some x => simp [unsplitMap]
      rw [hfib_eq, hfib₂ (some w), hdegs.2.2 w hw]

/-- Group-preserving cubic expansion `B*` of a 3-edge-connected multigraph `J` with even
subgraph `F ∈ J.coset ∅`. -/
structure GroupCubicExpansion.{u, v} {P : Type u} {E : Type v}
    [Fintype P] [Fintype E] [DecidableEq P] [DecidableEq E]
    (J : Coset.Multigraph P E) (F : Finset E) where
  Vstar : Type u
  Estar : Type v
  [instV : Fintype Vstar]
  [instE : Fintype Estar]
  [decV : DecidableEq Vstar]
  [decE : DecidableEq Estar]
  Bstar : Coset.Multigraph Vstar Estar
  Fstar : Finset Estar
  proj : Vstar → P
  embedEdge : E ≃ Bstar.Crossing proj
  isConnPart : Bstar.ConnectedPartition proj
  embed_u : ∀ e : E, proj (Bstar.u (embedEdge e).1) = J.u e
  embed_v : ∀ e : E, proj (Bstar.v (embedEdge e).1) = J.v e
  cubic : IsRegular Bstar 3
  threeEC : IsKEdgeConnected Bstar 3
  bridgeless : BridgelessSubgraph Bstar Fstar
  reach_F_iff : ∀ x y : Vstar,
    (Bstar.toSimpleGraph Fstar).Reachable x y ↔
    (J.toSimpleGraph F).Reachable (proj x) (proj y)
  fiber_card : ∀ v : P,
    (Bstar.fiber proj v).card =
      if J.deg F v = 0 then J.deg Finset.univ v else J.deg Finset.univ v - 2

attribute [instance] GroupCubicExpansion.instV GroupCubicExpansion.instE
  GroupCubicExpansion.decV GroupCubicExpansion.decE

/-- **Main Theorem of Module 2A (`exists_group_cubic_expansion`)**:
Every finite loopless 3-edge-connected multigraph `J` on `|P| ≥ 2` vertices equipped with an
even subgraph `F ∈ J.coset ∅` admits a `GroupCubicExpansion J F`! -/
theorem exists_group_cubic_expansion.{u, v} {P : Type u} {E : Type v}
    [Fintype P] [Fintype E] [DecidableEq P] [DecidableEq E]
    (J : Coset.Multigraph P E) (hP : 2 ≤ Fintype.card P)
    (h3 : IsKEdgeConnected J 3) {F : Finset E} (hF : F ∈ J.coset ∅) :
    Nonempty (GroupCubicExpansion J F) := by
  have hbr := bridgelessSubgraph_of_mem_coset_empty J hF
  obtain ⟨V₁, E₁, _, _, _, _, H₁, F₁, π₁, eEq₁, hcp₁, hu₁, hv₁, h3₁, hbr₁, hpos₁, hdeg3₁,
    hreach₁, hfib0₁, hfibp₁⟩ :=
    expand_zero_factor_phase (Finset.univ.filter fun x : P => J.deg F x = 0).card J F hP h3 hbr rfl
  obtain ⟨Vstar, Estar, _, _, _, _, Bstar, Fstar, π₂, eEq₂, hcp₂, hu₂, hv₂, hreg, h3star, hbrstar,
    hreach₂, hfib₂⟩ :=
    expand_pos_factor_phase (∑ w : V₁, (H₁.deg Finset.univ w - 3)) H₁ F₁ h3₁ hbr₁ hpos₁ hdeg3₁ rfl
  let proj := π₁ ∘ π₂
  let embedEdge := composeEdgeEquiv Bstar H₁ J π₂ π₁ eEq₂ hu₂ hv₂ eEq₁ hu₁ hv₁
  have hep := composeEdgeEquiv_endpoints Bstar H₁ J π₂ π₁ eEq₂ hu₂ hv₂ eEq₁ hu₁ hv₁
  refine ⟨{
    Vstar := Vstar
    Estar := Estar
    Bstar := Bstar
    Fstar := Fstar
    proj := proj
    embedEdge := embedEdge
    isConnPart := connectedPartition_comp Bstar H₁ π₂ π₁ hcp₂ hcp₁ eEq₂ hu₂ hv₂
    embed_u := fun e => (hep e).1
    embed_v := fun e => (hep e).2
    cubic := hreg
    threeEC := h3star
    bridgeless := hbrstar
    reach_F_iff := fun x y => (hreach₂ x y).trans (hreach₁ (π₂ x) (π₂ y))
    fiber_card := fun v => by
      have hfib_eq : Bstar.fiber proj v = (H₁.fiber π₁ v).biUnion (fun w => Bstar.fiber π₂ w) := by
        ext z; simp only [Coset.Multigraph.fiber, proj, Function.comp_apply, mem_filter, mem_univ,
          true_and, mem_biUnion]
        exact ⟨fun h => ⟨π₂ z, h, rfl⟩, fun ⟨w, hw, hzw⟩ => hzw ▸ hw⟩
      have hdisj : Set.PairwiseDisjoint (H₁.fiber π₁ v : Set V₁) (fun w => Bstar.fiber π₂ w) := by
        intro w₁ _ w₂ _ hne
        change Disjoint (Bstar.fiber π₂ w₁) (Bstar.fiber π₂ w₂)
        rw [Finset.disjoint_left]; intro z h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hfib_eq, Finset.card_biUnion hdisj]
      split_ifs with hv0
      · obtain ⟨hc, hd3⟩ := hfib0₁ v hv0
        calc ∑ w ∈ H₁.fiber π₁ v, (Bstar.fiber π₂ w).card
            = ∑ w ∈ H₁.fiber π₁ v, (H₁.deg Finset.univ w - 2) :=
              sum_congr rfl fun w _ => hfib₂ w
          _ = ∑ _w ∈ H₁.fiber π₁ v, 1 := sum_congr rfl fun w hw => by rw [hd3 w hw]
          _ = (H₁.fiber π₁ v).card := by simp
          _ = J.deg Finset.univ v := hc
      · obtain ⟨hc, hdv⟩ := hfibp₁ v (Nat.pos_of_ne_zero hv0)
        obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hc
        rw [hw₀, sum_singleton, hfib₂ w₀, hdv w₀ (hw₀ ▸ mem_singleton_self w₀)]
  }⟩

namespace GroupCubicExpansion

variable {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P] [DecidableEq E]
variable {J : Coset.Multigraph P E} {F : Finset E} (E_exp : GroupCubicExpansion J F)

/-- Exact vertex count of `B*`: `|V*| = 2m - 2p + 2h` where `h = #{v : deg F v = 0}`. -/
theorem card_Vstar_eq (hP : 2 ≤ Fintype.card P) (h3 : IsKEdgeConnected J 3) :
    Fintype.card E_exp.Vstar =
      2 * Fintype.card E - 2 * Fintype.card P +
        2 * (Finset.univ.filter fun v : P => J.deg F v = 0).card := by
  have hpart : Fintype.card E_exp.Vstar = ∑ v : P, (E_exp.Bstar.fiber E_exp.proj v).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := E_exp.proj) (fun _ _ => mem_univ _)]
    rfl
  rw [hpart]
  have hdeg2 : ∀ v : P, 2 ≤ J.deg Finset.univ v := fun v =>
    le_trans (by omega) (deg_ge_three_of_threeEC J h3 hP v)
  have hsum_deg := sum_deg_univ J
  have h2m_ge : 2 * Fintype.card P ≤ 2 * Fintype.card E := by
    rw [← hsum_deg]
    calc 2 * Fintype.card P = ∑ _v : P, 2 := by simp [mul_comm]
      _ ≤ ∑ v : P, J.deg Finset.univ v := sum_le_sum fun v _ => hdeg2 v
  have hrew : ∀ v : P, (E_exp.Bstar.fiber E_exp.proj v).card + 2 =
      J.deg Finset.univ v + (if J.deg F v = 0 then 2 else 0) := fun v => by
    rw [E_exp.fiber_card v]
    have := hdeg2 v
    split_ifs <;> omega
  have hsum_eq : (∑ v : P, (E_exp.Bstar.fiber E_exp.proj v).card) + 2 * Fintype.card P =
      2 * Fintype.card E + 2 * (Finset.univ.filter fun v : P => J.deg F v = 0).card := by
    calc (∑ v : P, (E_exp.Bstar.fiber E_exp.proj v).card) + 2 * Fintype.card P
        = ∑ v : P, ((E_exp.Bstar.fiber E_exp.proj v).card + 2) := by
            rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_comm]
      _ = ∑ v : P, (J.deg Finset.univ v + if J.deg F v = 0 then 2 else 0) :=
            sum_congr rfl fun v _ => hrew v
      _ = (∑ v : P, J.deg Finset.univ v) + ∑ v : P, (if J.deg F v = 0 then 2 else 0) :=
            sum_add_distrib
      _ = 2 * Fintype.card E + 2 * (Finset.univ.filter fun v : P => J.deg F v = 0).card := by
            rw [hsum_deg, ← sum_filter, sum_const, smul_eq_mul]; ring
  omega

/-- Every expanded group `V_g = proj⁻¹(compVerts F g)` in `B*` is connected and bridgeless! -/
theorem group_connected_and_bridgeless (g : (J.toSimpleGraph F).ConnectedComponent) :
    let Vg : Finset E_exp.Vstar :=
      Finset.univ.filter fun w => (J.toSimpleGraph F).connectedComponentMk (E_exp.proj w) = g
    Vg.Nonempty ∧
    (∀ x ∈ Vg, ∀ y ∈ Vg, (E_exp.Bstar.toSimpleGraph (E_exp.Bstar.edgesIn Vg)).Reachable x y) ∧
    (∀ S : Finset E_exp.Vstar, S.Nonempty → S ⊂ Vg →
      2 ≤ (E_exp.Bstar.edgesIn Vg ∩ E_exp.Bstar.edgesCut S).card) := by
  intro Vg
  let v₀ := g.out
  have hv₀ : (J.toSimpleGraph F).connectedComponentMk v₀ = g := g.out_eq
  obtain ⟨w₀, hw₀⟩ := E_exp.isConnPart.surj v₀
  let cstar := (E_exp.Bstar.toSimpleGraph E_exp.Fstar).connectedComponentMk w₀
  have hVg_eq : Vg = E_exp.Bstar.compVerts E_exp.Fstar cstar := by
    ext w
    simp only [Vg, Coset.Multigraph.compVerts, mem_filter, mem_univ, true_and, cstar, ← hv₀]
    rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq,
      E_exp.reach_F_iff w w₀, hw₀]
  have hF_in_Vg : ∀ e ∈ E_exp.Fstar,
      (E_exp.Bstar.u e ∈ Vg ∨ E_exp.Bstar.v e ∈ Vg) → e ∈ E_exp.Bstar.edgesIn Vg := by
    intro e heF hor
    have hadj : (E_exp.Bstar.toSimpleGraph E_exp.Fstar).Adj (E_exp.Bstar.u e) (E_exp.Bstar.v e) :=
      ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩
    have hmk : (E_exp.Bstar.toSimpleGraph E_exp.Fstar).connectedComponentMk (E_exp.Bstar.u e) =
        (E_exp.Bstar.toSimpleGraph E_exp.Fstar).connectedComponentMk (E_exp.Bstar.v e) :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rw [hVg_eq] at hor ⊢
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rcases hor with hu | hv
      · exact hu
      · exact mem_filter.mpr ⟨mem_univ _, hmk.trans (mem_filter.mp hv).2⟩
    · rcases hor with hu | hv
      · exact mem_filter.mpr ⟨mem_univ _, hmk.symm.trans (mem_filter.mp hu).2⟩
      · exact hv
  refine ⟨⟨w₀, mem_filter.mpr ⟨mem_univ _, by rw [hw₀, hv₀]⟩⟩, ?_, ?_⟩
  · intro x hx y hy
    rw [hVg_eq] at hx hy
    have hr : (E_exp.Bstar.toSimpleGraph E_exp.Fstar).Reachable x y :=
      SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    obtain ⟨wk⟩ := hr
    have hwalk_in : ∀ {a b : E_exp.Vstar}, (E_exp.Bstar.toSimpleGraph E_exp.Fstar).Walk a b →
        a ∈ Vg → (E_exp.Bstar.toSimpleGraph (E_exp.Bstar.edgesIn Vg)).Reachable a b := by
      intro a b wk'
      induction wk' with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a b d hadj _ ih =>
        intro haVg
        rcases hadj with ⟨e, heF, hpair⟩
        have heIn : e ∈ E_exp.Bstar.edgesIn Vg := by
          apply hF_in_Vg e heF
          rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl (h1 ▸ haVg)
          · exact Or.inr (h2 ▸ haVg)
        have hbVg : b ∈ Vg := by
          have hin := (mem_filter.mp heIn).2
          rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2 ▸ hin.2
          · exact h1 ▸ hin.1
        have hadjV : (E_exp.Bstar.toSimpleGraph (E_exp.Bstar.edgesIn Vg)).Adj a b := ⟨e, heIn, hpair⟩
        exact hadjV.reachable.trans (ih hbVg)
    exact hwalk_in wk (hVg_eq ▸ hx)
  · intro S hSne hSsub
    rw [hVg_eq] at hSsub
    have h2 := E_exp.bridgeless cstar S hSne hSsub
    refine h2.trans (card_le_card fun e he => ?_)
    obtain ⟨heF, heCut⟩ := mem_inter.mp he
    refine mem_inter.mpr ⟨hF_in_Vg e heF ?_, heCut⟩
    rcases (mem_filter.mp heCut).2 with ⟨hu, _⟩ | ⟨_, hv⟩
    · exact Or.inl (hVg_eq ▸ hSsub.1 hu)
    · exact Or.inr (hVg_eq ▸ hSsub.1 hv)

/-- **Contraction Monotonicity (`C_J_le_C_Bstar`)**: `C(J) ≤ C(B*)`. -/
theorem C_J_le_C_Bstar : C_rat J ≤ C_rat E_exp.Bstar := by
  have h1 : C_rat J = C_rat (E_exp.Bstar.quotient E_exp.proj) :=
    C_rat_eq_of_edgeEquiv J (E_exp.Bstar.quotient E_exp.proj) E_exp.embedEdge
      E_exp.embed_u E_exp.embed_v
  rw [h1]
  exact E_exp.Bstar.C_quotient_le E_exp.isConnPart

end GroupCubicExpansion

end FullExpansion

/-! ## Section 5: Quotient Connectivity, Pure Circuits, and Petal Group Structure (§§9.1–9.2) -/

section GroupStructure

variable {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
  [DecidableEq V] [DecidableEq E] [DecidableEq P]

/-- Every connected-parts quotient of a 3-edge-connected multigraph is 3-edge-connected. -/
theorem quotient_threeEC (B : Coset.Multigraph V E) (π : V → P)
    (hcp : B.ConnectedPartition π) (h3 : IsKEdgeConnected B 3) :
    IsKEdgeConnected (B.quotient π) 3 := by
  intro S hSne hSnu
  rw [B.card_edgesCut_quotient π S]
  let L : Finset V := Finset.univ.filter fun v => π v ∈ S
  obtain ⟨q, hqS⟩ := hSne
  obtain ⟨v₀, hv₀⟩ := hcp.surj q
  have hLne : L.Nonempty := ⟨v₀, mem_filter.mpr ⟨mem_univ _, hv₀.symm ▸ hqS⟩⟩
  have hLnu : L ≠ Finset.univ := by
    intro hall
    apply hSnu
    ext q'
    simp only [mem_univ, iff_true]
    obtain ⟨w, hw⟩ := hcp.surj q'
    have : w ∈ L := hall ▸ mem_univ w
    exact hw ▸ (mem_filter.mp this).2
  exact h3 L hLne hLnu

/-- The projection of a 2-factor `BF.edges` to `B.quotient π` is an even subgraph. -/
theorem proj_factor_mem_coset_empty (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o)
    (π : V → P) :
    B.proj π BF.edges ∈ (B.quotient π).coset ∅ := by
  apply B.proj_mem_coset_empty π
  simp only [Coset.Multigraph.coset, mem_filter, mem_univ, true_and]
  ext v
  simp only [Coset.Multigraph.mem_boundary, notMem_empty, iff_false]
  rw [BF.isTwoFactor v]
  decide

/-- In `J = B / π` with `|P| ≥ 2`, every light vertex (`deg = 3`) has projected factor degree `2`. -/
theorem light_factor_deg_two (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π) (hP : 2 ≤ Fintype.card P)
    (v : P) (hd3 : (B.quotient π).deg Finset.univ v = 3) :
    (B.quotient π).deg (B.proj π BF.edges) v = 2 := by
  let J := B.quotient π
  let FJ := B.proj π BF.edges
  have hFev : Even (J.deg FJ v) :=
    J.even_deg_of_mem_coset_empty (proj_factor_mem_coset_empty B o BF π) v
  have hle : J.deg FJ v ≤ 3 := by
    rw [← hd3]; unfold Coset.Multigraph.deg
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have hfib_ne : (B.fiber π v).Nonempty := by
    obtain ⟨w, hw⟩ := hcp.surj v
    exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  have hfib_nu : B.fiber π v ≠ Finset.univ := by
    intro hall
    have hcard1 : Fintype.card P ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      obtain ⟨wa, hwa⟩ := hcp.surj a
      obtain ⟨wb, hwb⟩ := hcp.surj b
      have hwa_m : wa ∈ B.fiber π v := hall.symm ▸ mem_univ wa
      have hwb_m : wb ∈ B.fiber π v := hall.symm ▸ mem_univ wb
      have ha : π wa = v := (mem_filter.mp hwa_m).2
      have hb : π wb = v := (mem_filter.mp hwb_m).2
      exact (hwa.symm.trans ha).trans (hb.symm.trans hwb)
    omega
  have hcut3 : (B.edgesCut (B.fiber π v)).card = 3 := by
    rw [← B.deg_quotient_univ π v]; exact hd3
  have hmeet := BF.meetsCuts (B.fiber π v) hfib_ne hfib_nu (by omega)
  have hpos : 0 < J.deg FJ v := by
    change 0 < (B.quotient π).deg (B.proj π BF.edges) v
    rw [B.deg_quotient_proj]
    exact card_pos.mpr hmeet
  rcases hFev with ⟨k, hk⟩
  change J.deg FJ v = 2
  omega

/-- In a minimal cubic block `B` with `|P| ≥ 3`, every light vertex (`deg = 3`) is a singleton part. -/
theorem light_fiber_card_one (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (π : V → P) (hcp : B.ConnectedPartition π) (hP : 3 ≤ Fintype.card P)
    (v : P) (hd3 : (B.quotient π).deg Finset.univ v = 3) :
    (B.fiber π v).card = 1 := by
  have hfib_pos : 1 ≤ (B.fiber π v).card := by
    obtain ⟨w, hw⟩ := hcp.surj v
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  have hcompl_ge2 : 2 ≤ (Finset.univ \ B.fiber π v).card := by
    have hother : 2 ≤ (Finset.univ.erase v).card := by
      rw [card_erase_of_mem (mem_univ v), card_univ]; omega
    refine hother.trans (Finset.card_le_card_of_injOn (fun q => (hcp.surj q).choose) ?_ ?_)
    · intro q hq
      have hqv : q ≠ v := (mem_erase.mp hq).1
      exact mem_sdiff.mpr ⟨mem_univ _, fun hm => hqv ((hcp.surj q).choose_spec.symm.trans (mem_filter.mp hm).2)⟩
    · intro q₁ _ q₂ _ heq
      dsimp only at heq
      have h1 := (hcp.surj q₁).choose_spec
      have h2 := (hcp.surj q₂).choose_spec
      rw [heq] at h1; exact h1.symm.trans h2
  have hcut3 : (B.edgesCut (B.fiber π v)).card = 3 := by
    rw [← B.deg_quotient_univ π v]; exact hd3
  by_contra hne1
  exact hmin.2.2.2 (B.fiber π v) ⟨by omega, hcompl_ge2, hcut3⟩

/-- **5-Edge-Connectivity of the Group-Quotient `Q` (§9.1)**:
When `q ≥ 2`, every nonempty proper union of groups in `J = B / π` has at least `5` exits! -/
theorem group_union_cut_ge_five (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π)
    (SG : Finset ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    (hSGne : SG.Nonempty) (hSGnu : SG ≠ Finset.univ) :
    5 ≤ ((B.quotient π).edgesCut
      (Finset.univ.filter fun v : P =>
        ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk v ∈ SG)).card := by
  let J := B.quotient π
  let FJ := B.proj π BF.edges
  let SP : Finset P := Finset.univ.filter fun v => (J.toSimpleGraph FJ).connectedComponentMk v ∈ SG
  let SB : Finset V := Finset.univ.filter fun w => π w ∈ SP
  have hSP_ne : SP.Nonempty := by
    obtain ⟨g, hg⟩ := hSGne
    have hmk : (J.toSimpleGraph FJ).connectedComponentMk g.out = g := g.out_eq
    exact ⟨g.out, mem_filter.mpr ⟨mem_univ _, hmk.symm ▸ hg⟩⟩
  have hSP_nu : SP ≠ Finset.univ := by
    intro hall; apply hSGnu; ext g; simp only [mem_univ, iff_true]
    have hgm : g.out ∈ SP := hall.symm ▸ mem_univ g.out
    have hm := (mem_filter.mp hgm).2
    have hmk : (J.toSimpleGraph FJ).connectedComponentMk g.out = g := g.out_eq
    rwa [hmk] at hm
  have hSB_ne : SB.Nonempty := by
    obtain ⟨p, hp⟩ := hSP_ne; obtain ⟨w, hw⟩ := hcp.surj p
    exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw.symm ▸ hp⟩⟩
  have hSB_nu : SB ≠ Finset.univ := by
    intro hall; apply hSP_nu; ext p; simp only [mem_univ, iff_true]
    obtain ⟨w, hw⟩ := hcp.surj p
    have hwm : w ∈ SB := hall.symm ▸ mem_univ w
    exact hw ▸ (mem_filter.mp hwm).2
  have hdisj : BF.edges ∩ B.edgesCut SB = ∅ := by
    ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
    intro heF heCut
    have hce := (mem_filter.mp heCut).2
    have hne : π (B.u e) ≠ π (B.v e) := by
      rcases hce with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · intro h; exact hv (mem_filter.mpr ⟨mem_univ _, h ▸ (mem_filter.mp hu).2⟩)
      · intro h; exact hu (mem_filter.mpr ⟨mem_univ _, h.symm ▸ (mem_filter.mp hv).2⟩)
    have hadj : (J.toSimpleGraph FJ).Adj (π (B.u e)) (π (B.v e)) :=
      ⟨⟨e, hne⟩, mem_filter.mpr ⟨mem_univ _, heF⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hmk : (J.toSimpleGraph FJ).connectedComponentMk (π (B.u e)) =
        (J.toSimpleGraph FJ).connectedComponentMk (π (B.v e)) :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rcases hce with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu' := (mem_filter.mp (mem_filter.mp hu).2).2
      exact hv (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hmk ▸ hu'⟩⟩)
    · have hv' := (mem_filter.mp (mem_filter.mp hv).2).2
      exact hu (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hmk.symm ▸ hv'⟩⟩)
  change 5 ≤ (J.edgesCut SP).card
  rw [B.card_edgesCut_quotient π SP]
  change 5 ≤ (B.edgesCut SB).card
  by_contra hle4
  have hmeet := BF.meetsCuts SB hSB_ne hSB_nu (by omega)
  rw [hdisj] at hmeet
  exact hmeet.ne_empty rfl

/-- Corollary: `Q := J.quotient connectedComponentMk` is 5-edge-connected! -/
theorem group_quotient_fiveEC (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π) :
    IsKEdgeConnected
      ((B.quotient π).quotient ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk) 5 := by
  intro SG hSGne hSGnu
  rw [(B.quotient π).card_edgesCut_quotient _ SG]
  exact group_union_cut_ge_five B o BF π hcp SG hSGne hSGnu

/-- Every single group has at least `5` exits when `q ≥ 2`. -/
theorem single_group_cut_ge_five (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π)
    (hq : 2 ≤ Fintype.card ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent) :
    5 ≤ ((B.quotient π).edgesCut ((B.quotient π).compVerts (B.proj π BF.edges) g)).card := by
  have hnu : ({g} : Finset _ ) ≠ Finset.univ := fun hall => by
    have := congrArg Finset.card hall; rw [card_singleton, card_univ] at this; omega
  have h5 := group_union_cut_ge_five B o BF π hcp {g} (singleton_nonempty g) hnu
  convert h5 using 2
  ext v; simp [Coset.Multigraph.compVerts]

/-- A pure `k`-group: `k` vertices, all light (`deg = 3`). -/
def IsPureGroup {P₀ E₀ : Type*} [Fintype P₀] [Fintype E₀] [DecidableEq P₀] [DecidableEq E₀]
    (J : Coset.Multigraph P₀ E₀) (FJ : Finset E₀)
    (g : (J.toSimpleGraph FJ).ConnectedComponent) (k : ℕ) : Prop :=
  (J.compVerts FJ g).card = k ∧ ∀ v ∈ J.compVerts FJ g, J.deg Finset.univ v = 3

/-- A petal group: one heavy vertex `X` (`d = f = 4`) and `z ∈ {5, 6}` light vertices. -/
def IsPetalGroup {P₀ E₀ : Type*} [Fintype P₀] [Fintype E₀] [DecidableEq P₀] [DecidableEq E₀]
    (J : Coset.Multigraph P₀ E₀) (FJ : Finset E₀)
    (g : (J.toSimpleGraph FJ).ConnectedComponent) (X : P₀) (z : ℕ) : Prop :=
  X ∈ J.compVerts FJ g ∧
  J.deg Finset.univ X = 4 ∧
  J.deg FJ X = 4 ∧
  (z = 5 ∨ z = 6) ∧
  ((J.compVerts FJ g).erase X).card = z ∧
  ∀ v ∈ (J.compVerts FJ g).erase X, J.deg Finset.univ v = 3

/-- A marked group (when `q ≥ 2`): pure pentagon, pure hexagon, or petal group avoiding the group of `π o`. -/
def IsMarkedGroup (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o) (π : V → P)
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent) : Prop :=
  ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).connectedComponentMk (π o) ≠ g ∧
  (IsPureGroup (B.quotient π) (B.proj π BF.edges) g 5 ∨
   IsPureGroup (B.quotient π) (B.proj π BF.edges) g 6 ∨
   ∃ X z, IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z)

/-- Shared degree-2 return tracer: starting at hub `s` along `e₀ ∈ F ∩ starAt s`,
if every vertex of `compVerts F (mk s) \ {s}` has `deg F = 2`, follow the unique degree-2
path until returning to `s`! Returns an injective sequence of `t ≥ 1` internal vertices and
`t + 1` distinct edges of `F` starting with `e₀` and ending back at `s`. -/
lemma trace_deg2_return {P₀ E₀ : Type*} [Fintype P₀] [Fintype E₀] [DecidableEq P₀] [DecidableEq E₀]
    (J : Coset.Multigraph P₀ E₀) (F : Finset E₀) (s : P₀) (e₀ : E₀)
    (he₀F : e₀ ∈ F) (he₀S : e₀ ∈ J.starAt s)
    (hdeg2 : ∀ w ∈ (J.compVerts F ((J.toSimpleGraph F).connectedComponentMk s)).erase s, J.deg F w = 2) :
    ∃ (t : ℕ) (ht : 1 ≤ t) (a : Fin t → P₀) (ea : Fin (t + 1) → E₀),
      Function.Injective a ∧
      Function.Injective ea ∧
      (∀ i : Fin t, a i ∈ (J.compVerts F ((J.toSimpleGraph F).connectedComponentMk s)).erase s) ∧
      (∀ j : Fin (t + 1), ea j ∈ F) ∧
      ea ⟨0, by omega⟩ = e₀ ∧
      ({J.u (ea ⟨0, by omega⟩), J.v (ea ⟨0, by omega⟩)} : Finset P₀) = {s, a ⟨0, by omega⟩} ∧
      (∀ (i : Fin t) (hi : i.val + 1 < t),
        ({J.u (ea ⟨i.val + 1, by omega⟩), J.v (ea ⟨i.val + 1, by omega⟩)} : Finset P₀) =
          {a i, a ⟨i.val + 1, hi⟩}) ∧
      ({J.u (ea ⟨t, by omega⟩), J.v (ea ⟨t, by omega⟩)} : Finset P₀) = {a ⟨t - 1, by omega⟩, s} := by
  let otherEnd (w : P₀) (e : E₀) : P₀ := if J.u e = w then J.v e else J.u e
  have hother_spec : ∀ w e, e ∈ J.starAt w →
      otherEnd w e ≠ w ∧ ({J.u e, J.v e} : Finset P₀) = {w, otherEnd w e} := by
    intro w e hS; dsimp only [otherEnd]
    split_ifs with hu
    · exact ⟨fun hv => J.loopless e (hu.trans hv.symm), by rw [hu]⟩
    · have hv : J.v e = w := (mem_filter.mp hS).2.resolve_left hu
      exact ⟨hu, by rw [hv, Finset.pair_comm]⟩
  have hother_star : ∀ w e, e ∈ J.starAt w → e ∈ J.starAt (otherEnd w e) := by
    intro w e hS; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp only [otherEnd]; split_ifs with hu
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hother_invol : ∀ w e, e ∈ J.starAt w → otherEnd (otherEnd w e) e = w := by
    intro w e hS; dsimp only [otherEnd]
    by_cases hu : J.u e = w
    · simp only [hu, ↓reduceIte]
      have hne : J.v e ≠ w := fun hv => J.loopless e (hu.trans hv.symm)
      -- Wait: `if J.u e = J.v e` is false by looplessness!
      have hne2 : J.u e ≠ J.v e := J.loopless e
      rw [hu] at hne2; simp [hne2]
    · simp only [hu, ↓reduceIte]
      exact (mem_filter.mp hS).2.resolve_left hu
  let compS := J.compVerts F ((J.toSimpleGraph F).connectedComponentMk s)
  -- At any `w ∈ compS.erase s` and `e ∈ F ∩ J.starAt w`, choose the unique other edge in `F ∩ J.starAt w`!
  have hnext_ex : ∀ w : P₀, ∀ e : E₀,
      ∃ e' : E₀, (w ∈ compS.erase s ∧ e ∈ F ∧ e ∈ J.starAt w) →
        e' ∈ F ∧ e' ∈ J.starAt w ∧ e' ≠ e := by
    intro w e
    by_cases h : w ∈ compS.erase s ∧ e ∈ F ∧ e ∈ J.starAt w
    · have h2 : J.deg F w = 2 := hdeg2 w h.1
      have hmem : e ∈ F.filter (fun x => J.u x = w ∨ J.v x = w) :=
        mem_filter.mpr ⟨h.2.1, (mem_filter.mp h.2.2).2⟩
      have hpos : 0 < ((F.filter fun x => J.u x = w ∨ J.v x = w).erase e).card := by
        rw [card_erase_of_mem hmem]; change 0 < J.deg F w - 1; omega
      obtain ⟨e', he'⟩ := card_pos.mp hpos
      obtain ⟨hne, hf⟩ := mem_erase.mp he'
      obtain ⟨he'F, he'inc⟩ := mem_filter.mp hf
      exact ⟨e', fun _ => ⟨he'F, mem_filter.mpr ⟨mem_univ _, he'inc⟩, hne⟩⟩
    · exact ⟨e₀, fun h' => absurd h' h⟩
  choose nextE hnextE using hnext_ex
  -- Sequence `seq : ℕ → P₀ × E₀` where `(seq 0) = (otherEnd s e₀, e₀)`:
  -- At step `n`, if `(seq n).1 ≠ s`, `e_{n+1} = nextE (seq n).1 (seq n).2`, `v_{n+1} = otherEnd (seq n).1 e_{n+1}`.
  let step (p : P₀ × E₀) : P₀ × E₀ :=
    if p.1 = s then p else let e' := nextE p.1 p.2; (otherEnd p.1 e', e')
  let seq (n : ℕ) : P₀ × E₀ := step^[n] (otherEnd s e₀, e₀)
  let Vseq (n : ℕ) : P₀ := (seq n).1
  let Eseq (n : ℕ) : E₀ := (seq n).2
  -- Basic invariant: for every `n`, `Vseq n ∈ compS`, `Eseq n ∈ F`, `Eseq n ∈ J.starAt (Vseq n)`!
  have hinv : ∀ n : ℕ, Vseq n ∈ compS ∧ Eseq n ∈ F ∧ Eseq n ∈ J.starAt (Vseq n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, he₀F, hother_star s e₀ he₀S⟩
      have hadj : (J.toSimpleGraph F).Adj s (otherEnd s e₀) := by
        dsimp only [otherEnd]; split_ifs with hu
        · exact ⟨e₀, he₀F, Or.inl ⟨hu, rfl⟩⟩
        · exact ⟨e₀, he₀F, Or.inr ⟨rfl, (mem_filter.mp he₀S).2.resolve_left hu⟩⟩
      exact mem_filter.mpr ⟨mem_univ _, SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable⟩
    | succ n ih =>
      have hsucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n _
      dsimp only [Vseq, Eseq]
      rw [hsucc]
      dsimp only [step]
      split_ifs with hs
      · exact ih
      · have hw : (seq n).1 ∈ compS.erase s := mem_erase.mpr ⟨hs, ih.1⟩
        obtain ⟨he'F, he'S, _⟩ := hnextE (seq n).1 (seq n).2 ⟨hw, ih.2.1, ih.2.2⟩
        refine ⟨?_, he'F, hother_star _ _ he'S⟩
        have hadj : (J.toSimpleGraph F).Adj (seq n).1 (otherEnd (seq n).1 (nextE (seq n).1 (seq n).2)) := by
          dsimp only [otherEnd]; split_ifs with hu
          · exact ⟨_, he'F, Or.inl ⟨hu, rfl⟩⟩
          · exact ⟨_, he'F, Or.inr ⟨rfl, (mem_filter.mp he'S).2.resolve_left hu⟩⟩
        have hmk := (mem_filter.mp ih.1).2
        exact mem_filter.mpr ⟨mem_univ _, (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hmk⟩
  -- Step properties whenever `Vseq n ≠ s`:
  have hstep_ne : ∀ n, Vseq n ≠ s →
      Eseq (n + 1) = nextE (Vseq n) (Eseq n) ∧
      Vseq (n + 1) = otherEnd (Vseq n) (Eseq (n + 1)) ∧
      Eseq (n + 1) ≠ Eseq n ∧
      Eseq (n + 1) ∈ J.starAt (Vseq n) ∧
      ({J.u (Eseq (n + 1)), J.v (Eseq (n + 1))} : Finset P₀) = {Vseq n, Vseq (n + 1)} := by
    intro n hns
    have hsucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n _
    have he1 : Eseq (n + 1) = nextE (Vseq n) (Eseq n) := by
      dsimp only [Eseq]; rw [hsucc]; dsimp only [step]; simp [Vseq, hns]
    have hv1 : Vseq (n + 1) = otherEnd (Vseq n) (Eseq (n + 1)) := by
      dsimp only [Vseq]; rw [hsucc]; dsimp only [step]; simp [Vseq, Eseq, hns, he1]
    have hinvn := hinv n
    obtain ⟨_, he'S, hne⟩ := hnextE (Vseq n) (Eseq n) ⟨mem_erase.mpr ⟨hns, hinvn.1⟩, hinvn.2.1, hinvn.2.2⟩
    refine ⟨he1, hv1, he1 ▸ hne, he1 ▸ he'S, ?_⟩
    rw [hv1]; exact (hother_spec (Vseq n) (Eseq (n + 1)) (he1 ▸ he'S)).2
  -- Key injectivity lemma before hitting `s`: if `∀ k < m, Vseq k ≠ s`, then `Vseq` is injective on `{0, ..., m-1}`!
  have hv_inj_before : ∀ m : ℕ, (∀ k < m, Vseq k ≠ s) → ∀ i j : ℕ, i < j → j < m → Vseq i ≠ Vseq j := by
    intro m hno i j hij hjm
    induction j using Nat.strong_induction_on generalizing i with
    | _ j ih =>
      intro hveq
      have hne_i : Vseq i ≠ s := hno i (by omega)
      have hne_jm1 : Vseq (j - 1) ≠ s := hno (j - 1) (by omega)
      -- At `Vseq i`, the ONLY two edges of `F` are `Eseq i` and `Eseq (i + 1)`!
      have hstep_i := hstep_ne i hne_i
      have hpair_F : F.filter (fun e => J.u e = Vseq i ∨ J.v e = Vseq i) = {Eseq i, Eseq (i + 1)} := by
        apply (eq_of_subset_of_card_le _ _).symm
        · intro e he; rcases mem_insert.mp he with rfl | he
          · exact mem_filter.mpr ⟨(hinv i).2.1, (mem_filter.mp (hinv i).2.2).2⟩
          · exact mem_singleton.mp he ▸ mem_filter.mpr ⟨(hinv (i + 1)).2.1, (mem_filter.mp hstep_i.2.2.2.1).2⟩
        · rw [card_pair hstep_i.2.2.1.symm]
          exact le_of_eq (hdeg2 (Vseq i) (mem_erase.mpr ⟨hne_i, (hinv i).1⟩))
      have hej_mem : Eseq j ∈ ({Eseq i, Eseq (i + 1)} : Finset E₀) := by
        rw [← hpair_F, hveq]
        exact mem_filter.mpr ⟨(hinv j).2.1, (mem_filter.mp (hinv j).2.2).2⟩
      have hj_eq : j - 1 + 1 = j := by omega
      have hstep_jm1 := hstep_ne (j - 1) hne_jm1
      rw [hj_eq] at hstep_jm1
      have hoth_jm1 : otherEnd (Vseq j) (Eseq j) = Vseq (j - 1) := by
        rw [hstep_jm1.2.1]
        exact hother_invol (Vseq (j - 1)) (Eseq j) hstep_jm1.2.2.2.1
      simp only [mem_insert, mem_singleton] at hej_mem
      rcases hej_mem with heq | heq
      · -- `Eseq j = Eseq i`:
        by_cases hi0 : i = 0
        · subst hi0
          -- `Eseq j = e₀`, so `Vseq (j - 1) = otherEnd (Vseq 0) e₀ = s`, contradicting `hne_jm1`!
          have h0 : otherEnd (Vseq 0) (Eseq 0) = s := hother_invol s e₀ he₀S
          rw [← hveq, heq] at hoth_jm1
          exact hne_jm1 (hoth_jm1.symm.trans h0)
        · have hi_eq : i - 1 + 1 = i := by omega
          have hstep_im1 := hstep_ne (i - 1) (hno (i - 1) (by omega))
          rw [hi_eq] at hstep_im1
          have hoth_im1 : otherEnd (Vseq i) (Eseq i) = Vseq (i - 1) := by
            rw [hstep_im1.2.1]
            exact hother_invol (Vseq (i - 1)) (Eseq i) hstep_im1.2.2.2.1
          rw [← hveq, heq] at hoth_jm1
          exact ih (j - 1) (by omega) (i - 1) (by omega) (by omega) (hoth_im1.symm.trans hoth_jm1)
      · -- `Eseq j = Eseq (i + 1)`:
        by_cases hji1 : j = i + 1
        · subst hji1
          exact (hother_spec (Vseq i) (Eseq (i + 1)) hstep_i.2.2.2.1).1 (hstep_i.2.1.symm.trans hveq.symm)
        · by_cases hji2 : j = i + 2
          · subst hji2
            have hstep_i1 := hstep_ne (i + 1) (hno (i + 1) (by omega))
            exact hstep_i1.2.2.1 heq
          · have hoth_i1 : otherEnd (Vseq i) (Eseq (i + 1)) = Vseq (i + 1) := hstep_i.2.1.symm
            rw [← hveq, heq] at hoth_jm1
            exact ih (j - 1) (by omega) (i + 1) (by omega) (by omega) (hoth_i1.symm.trans hoth_jm1)
  -- Therefore `Vseq` MUST hit `s` at some positive index `t`!
  have hex_hit : ∃ t : ℕ, Vseq t = s := by
    by_contra! hall
    have hinj : Function.Injective (fun k : Fin (Fintype.card P₀ + 1) => Vseq k.val) := by
      intro x y hxy
      by_contra hne
      have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hv_inj_before (Fintype.card P₀ + 1) (fun k _ => hall k) x.val y.val hlt y.isLt hxy
      · exact hv_inj_before (Fintype.card P₀ + 1) (fun k _ => hall k) y.val x.val hgt x.isLt hxy.symm
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hle
    omega
  let t : ℕ := Nat.find hex_hit
  have ht_eq : Vseq t = s := Nat.find_spec hex_hit
  have ht_min : ∀ k < t, Vseq k ≠ s := fun k hk => Nat.find_min hex_hit hk
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0] at ht_eq
    exact (hother_spec s e₀ he₀S).1 ht_eq
  let a (i : Fin t) : P₀ := Vseq i.val
  let ea (j : Fin (t + 1)) : E₀ := Eseq j.val
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hv_inj_before t ht_min i.val j.val hlt j.isLt hij
    · exact hv_inj_before t ht_min j.val i.val hgt i.isLt hij.symm
  have hea_0 : ({J.u (ea ⟨0, by omega⟩), J.v (ea ⟨0, by omega⟩)} : Finset P₀) = {s, a ⟨0, by omega⟩} :=
    (hother_spec s e₀ he₀S).2
  have hea_mid : ∀ (i : Fin t) (hi : i.val + 1 < t),
      ({J.u (ea ⟨i.val + 1, by omega⟩), J.v (ea ⟨i.val + 1, by omega⟩)} : Finset P₀) =
        {a i, a ⟨i.val + 1, hi⟩} := fun i hi => (hstep_ne i.val (ht_min i.val i.isLt)).2.2.2.2
  have hea_last : ({J.u (ea ⟨t, by omega⟩), J.v (ea ⟨t, by omega⟩)} : Finset P₀) =
      {a ⟨t - 1, by omega⟩, s} := by
    have h1 := (hstep_ne (t - 1) (ht_min (t - 1) (by omega))).2.2.2.2
    have hteq : t - 1 + 1 = t := by omega
    rw [hteq, ht_eq] at h1
    exact h1
  have hea_inj : Function.Injective ea := by
    intro i j hij
    wlog hlt : i.val < j.val generalizing i j
    · by_cases heq : i = j
      · exact heq
      · have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
        exact (this hij.symm (by omega)).symm
    exfalso
    -- If `j = i + 1`, contradicts `Eseq (i + 1) ≠ Eseq i`!
    by_cases hji1 : j.val = i.val + 1
    · have hst := hstep_ne i.val (ht_min i.val (by omega))
      have : ea j = Eseq (i.val + 1) := by dsimp only [ea]; rw [hji1]
      exact hst.2.2.1 (this.symm.trans hij.symm)
    · -- Otherwise `i.val + 2 ≤ j.val ≤ t`: compare endpoint pairs of `ea i` and `ea j`!
      have hpair_eq : ({J.u (ea i), J.v (ea i)} : Finset P₀) = {J.u (ea j), J.v (ea j)} :=
        congrArg (fun e => ({J.u e, J.v e} : Finset P₀)) hij
      -- Describe endpoint pair of any `k : Fin (t + 1)`:
      have hpair_k : ∀ k : Fin (t + 1),
          ({J.u (ea k), J.v (ea k)} : Finset P₀) =
            {if h0 : k.val = 0 then s else Vseq (k.val - 1), Vseq k.val} := by
        intro k
        by_cases hk0 : k.val = 0
        · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
          rw [hk_eq]; simpa [a] using hea_0
        · simp only [hk0, ↓reduceDIte]
          have hst := (hstep_ne (k.val - 1) (ht_min (k.val - 1) (by omega))).2.2.2.2
          have hkeq : k.val - 1 + 1 = k.val := by omega
          rw [hkeq] at hst; exact hst
      rw [hpair_k i, hpair_k j] at hpair_eq
      have hvi_mem : Vseq i.val ∈ ({if h0 : j.val = 0 then s else Vseq (j.val - 1), Vseq j.val} : Finset P₀) := by
        rw [← hpair_eq]; simp
      have hj0 : j.val ≠ 0 := by omega
      simp only [hj0, ↓reduceDIte, mem_insert, mem_singleton] at hvi_mem
      rcases hvi_mem with h1 | h2
      · exact hv_inj_before t ht_min i.val (j.val - 1) (by omega) (by omega) h1
      · by_cases hjt : j.val = t
        · rw [hjt, ht_eq] at h2; exact ht_min i.val (by omega) h2
        · exact hv_inj_before t ht_min i.val j.val hlt (by omega) h2
  refine ⟨t, ht_pos, a, ea, ha_inj, hea_inj,
    fun i => mem_erase.mpr ⟨ht_min i.val i.isLt, (hinv i.val).1⟩,
    fun j => (hinv j.val).2.1, rfl, hea_0, hea_mid, hea_last⟩

/-- **Pure Pentagon / Hexagon Chordlessness & Circuit Structure (§9.2)**:
When `q ≥ 2` and `g` is a pure group of size `k ∈ {5, 6}`, `g` is chordless (`edgesIn V_g ⊆ F_J`),
has `k` exits (one per vertex), and is a simple `k`-circuit in `J` (and in `B*`, since each light
vertex has a unique preimage in `B*`)! -/
theorem pure_group_structure (B : Coset.Multigraph V E) (o : V) (BF : BlockFactor B o)
    (π : V → P) (hcp : B.ConnectedPartition π)
    (hq : 2 ≤ Fintype.card ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    {k : ℕ} (hk : k = 5 ∨ k = 6)
    (hpure : IsPureGroup (B.quotient π) (B.proj π BF.edges) g k) :
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    let Vg := J.compVerts FJ g
    J.edgesIn Vg ⊆ FJ ∧
    (J.edgesCut Vg).card = k ∧
    ∃ (v : Fin k → P) (e : Fin k → B.Crossing π),
      Function.Injective v ∧ Function.Injective e ∧
      Finset.univ.image v = Vg ∧
      Finset.univ.image e = J.edgesIn Vg ∧
      ∀ i : Fin k, ({J.u (e i), J.v (e i)} : Finset P) = {v i, v (nextMod (by omega) i)} := by
  intro J FJ Vg
  have hP : 2 ≤ Fintype.card P := by
    have hle : k ≤ Fintype.card P := by
      rw [← hpure.1]; exact card_le_univ _
    omega
  have hdegF2 : ∀ w ∈ Vg, J.deg FJ w = 2 := fun w hw =>
    light_factor_deg_two B o BF π hcp hP w (hpure.2 w hw)
  -- No edge of `FJ` crosses `Vg`:
  have hFJ_nocut : FJ ∩ J.edgesCut Vg = ∅ := by
    ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
    intro heF heCut
    have hadj : (J.toSimpleGraph FJ).Adj (J.u e) (J.v e) := ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩
    have hmk := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hv (mem_filter.mpr ⟨mem_univ _, hmk.symm.trans (mem_filter.mp hu).2⟩)
    · exact hu (mem_filter.mpr ⟨mem_univ _, hmk.trans (mem_filter.mp hv).2⟩)
  -- Handshake on `Vg` for `univ` and `FJ`:
  have hhs_all := J.handshake_subset Finset.univ Vg
  have hhs_F := J.handshake_subset FJ Vg
  rw [Finset.univ_inter, Finset.univ_inter] at hhs_all
  rw [hFJ_nocut, card_empty, add_zero] at hhs_F
  have hsum_all : ∑ w ∈ Vg, J.deg Finset.univ w = 3 * k := by
    calc ∑ w ∈ Vg, J.deg Finset.univ w = ∑ _w ∈ Vg, 3 := sum_congr rfl fun w hw => hpure.2 w hw
      _ = 3 * k := by rw [sum_const, smul_eq_mul, hpure.1, mul_comm]
  have hsum_F : ∑ w ∈ Vg, J.deg FJ w = 2 * k := by
    calc ∑ w ∈ Vg, J.deg FJ w = ∑ _w ∈ Vg, 2 := sum_congr rfl fun w hw => hdegF2 w hw
      _ = 2 * k := by rw [sum_const, smul_eq_mul, hpure.1, mul_comm]
  have hcut5 : 5 ≤ (J.edgesCut Vg).card := single_group_cut_ge_five B o BF π hcp hq g
  have hF_in_card : (FJ ∩ J.edgesIn Vg).card = k := by omega
  have hchords0 : (J.edgesIn Vg \ FJ).card = 0 := by
    have hsplit : (J.edgesIn Vg \ FJ).card + (FJ ∩ J.edgesIn Vg).card = (J.edgesIn Vg).card := by
      rw [Finset.inter_comm]; exact card_sdiff_add_card_inter (J.edgesIn Vg) FJ
    omega
  have hsubFJ : J.edgesIn Vg ⊆ FJ := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hchords0)
  have hcut_eq : (J.edgesCut Vg).card = k := by
    have h1 : (FJ ∩ J.edgesIn Vg).card = (J.edgesIn Vg).card := by
      rw [Finset.inter_eq_right.mpr hsubFJ]
    omega
  -- Extract the `k`-circuit via `trace_deg2_return`!
  obtain ⟨s, hs⟩ := card_pos.mp (show 0 < Vg.card by rw [hpure.1]; omega)
  have hgs : (J.toSimpleGraph FJ).connectedComponentMk s = g := (mem_filter.mp hs).2
  have hs_pos : 0 < J.deg FJ s := by rw [hdegF2 s hs]; omega
  obtain ⟨e₀, he₀⟩ := card_pos.mp hs_pos
  obtain ⟨he₀F, he₀inc⟩ := mem_filter.mp he₀
  have he₀S : e₀ ∈ J.starAt s := mem_filter.mpr ⟨mem_univ _, he₀inc⟩
  obtain ⟨t, ht1, a, ea, ha_inj, hea_inj, ha_mem, hea_F, _, hea_0, hea_mid, hea_last⟩ :=
    trace_deg2_return J FJ s e₀ he₀F he₀S (fun w hw => hdegF2 w (by change w ∈ J.compVerts FJ g; rw [← hgs]; exact (mem_erase.mp hw).2))
  -- Show `insert s (univ.image a) = Vg` (hence `t + 1 = k`)!
  let S_cyc : Finset P := insert s (Finset.univ.image a)
  have hs_not_a : s ∉ Finset.univ.image a := by
    intro hm; rcases mem_image.mp hm with ⟨i, _, hi⟩
    exact (mem_erase.mp (ha_mem i)).1 hi
  have hS_sub : S_cyc ⊆ Vg := by
    intro w hw; rcases mem_insert.mp hw with rfl | hw
    · exact hs
    · rcases mem_image.mp hw with ⟨i, _, rfl⟩
      change a i ∈ J.compVerts FJ g; rw [← hgs]; exact (mem_erase.mp (ha_mem i)).2
  have hS_nocut : FJ ∩ J.edgesCut S_cyc = ∅ := by
    -- Every vertex of `S_cyc` has ≥ 2 distinct edges of `univ.image ea ⊆ FJ ∩ edgesIn S_cyc`,
    -- hence ALL of its `FJ`-edges lie in `edgesIn S_cyc`!
    have hea_in : ∀ j : Fin (t + 1), ea j ∈ J.edgesIn S_cyc := by
      intro j
      have hpair_sub : ({J.u (ea j), J.v (ea j)} : Finset P) ⊆ S_cyc := by
        by_cases hj0 : j.val = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [this, hea_0]
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact mem_insert_self _ _
          · exact mem_singleton.mp hx ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
        · by_cases hjt : j.val = t
          · have : j = ⟨t, by omega⟩ := Fin.ext hjt
            rw [this, hea_last]
            intro x hx; rcases mem_insert.mp hx with rfl | hx
            · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
            · exact mem_singleton.mp hx ▸ mem_insert_self _ _
          · have h1 := hea_mid ⟨j.val - 1, by omega⟩ (by dsimp; omega)
            have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin (t + 1)) = j := Fin.ext (by dsimp; omega)
            rw [hjeq] at h1; rw [h1]
            intro x hx; rcases mem_insert.mp hx with rfl | hx
            · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
            · exact mem_singleton.mp hx ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
      exact mem_filter.mpr ⟨mem_univ _, hpair_sub (by simp), hpair_sub (by simp)⟩
    have hhs_S := J.handshake_subset FJ S_cyc
    have hsum_S : ∑ w ∈ S_cyc, J.deg FJ w = 2 * S_cyc.card := by
      calc ∑ w ∈ S_cyc, J.deg FJ w = ∑ _w ∈ S_cyc, 2 := sum_congr rfl fun w hw => hdegF2 w (hS_sub hw)
        _ = 2 * S_cyc.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hScard : S_cyc.card = t + 1 := by
      rw [card_insert_of_notMem hs_not_a, card_image_of_injective _ ha_inj, card_univ, Fintype.card_fin]
    have hge_in : t + 1 ≤ (FJ ∩ J.edgesIn S_cyc).card := by
      have hsub : Finset.univ.image ea ⊆ FJ ∩ J.edgesIn S_cyc := by
        intro e he; rcases mem_image.mp he with ⟨j, _, rfl⟩
        exact mem_inter.mpr ⟨hea_F j, hea_in j⟩
      calc t + 1 = (Finset.univ.image ea).card := by rw [card_image_of_injective _ hea_inj, card_univ, Fintype.card_fin]
        _ ≤ _ := card_le_card hsub
    exact card_eq_zero.mp (by omega)
  have hS_eq : S_cyc = Vg := by
    apply Finset.Subset.antisymm hS_sub
    intro w hw
    by_contra hnot
    have hr : (J.toSimpleGraph FJ).Reachable s w :=
      SimpleGraph.ConnectedComponent.exact (hgs.trans (mem_filter.mp hw).2.symm)
    obtain ⟨e, heF, heCut⟩ := exists_edge_cut_of_reachable J (mem_insert_self s _) hnot hr
    have hm : e ∈ FJ ∩ J.edgesCut S_cyc := mem_inter.mpr ⟨heF, heCut⟩
    rw [hS_nocut] at hm; exact notMem_empty e hm
  have htk : t + 1 = k := by
    have hScard : S_cyc.card = t + 1 := by
      rw [card_insert_of_notMem hs_not_a, card_image_of_injective _ ha_inj, card_univ, Fintype.card_fin]
    rw [hS_eq, hpure.1] at hScard; exact hScard.symm
  -- Build `v : Fin k → P` (`0 ↦ s`, `i+1 ↦ a i`) and `e : Fin k → Crossing` (`ea ∘ cast`)!
  let v : Fin k → P := fun i => if h0 : i.val = 0 then s else a ⟨i.val - 1, by omega⟩
  let e : Fin k → B.Crossing π := fun i => ea (Fin.cast htk.symm i)
  refine ⟨hsubFJ, hcut_eq, v, e, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [v] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (hi.trans hj.symm)
    · exact absurd (hij.symm ▸ mem_image_of_mem a (mem_univ _)) hs_not_a
    · exact absurd (hij ▸ mem_image_of_mem a (mem_univ _)) hs_not_a
    · have := congrArg Fin.val (ha_inj hij); dsimp only at this; exact Fin.ext (by omega)
  · intro i j hij; exact Fin.cast_injective htk.symm (hea_inj hij)
  · rw [← hS_eq]; ext w
    simp only [S_cyc, mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩; dsimp only [v]; split_ifs with hi
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨i.val - 1, by omega⟩, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [v]⟩
      · exact ⟨⟨j.val + 1, by omega⟩, by dsimp only [v]; simp⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩
      have hpair_sub : ({J.u (e i), J.v (e i)} : Finset P) ⊆ S_cyc := by
        let j : Fin (t + 1) := Fin.cast htk.symm i
        change ({J.u (ea j), J.v (ea j)} : Finset P) ⊆ S_cyc
        by_cases hj0 : j.val = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [this, hea_0]; intro y hy; rcases mem_insert.mp hy with rfl | hy
          · exact mem_insert_self _ _
          · exact mem_singleton.mp hy ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
        · by_cases hjt : j.val = t
          · have : j = ⟨t, by omega⟩ := Fin.ext hjt
            rw [this, hea_last]; intro y hy; rcases mem_insert.mp hy with rfl | hy
            · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
            · exact mem_singleton.mp hy ▸ mem_insert_self _ _
          · have h1 := hea_mid ⟨j.val - 1, by omega⟩ (by dsimp; omega)
            have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin (t + 1)) = j := Fin.ext (by dsimp; omega)
            rw [hjeq] at h1; rw [h1]; intro y hy; rcases mem_insert.mp hy with rfl | hy
            · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
            · exact mem_singleton.mp hy ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
      rw [← hS_eq]; exact mem_filter.mpr ⟨mem_univ _, hpair_sub (by simp), hpair_sub (by simp)⟩
    · have h1 : (J.edgesIn Vg).card = k := by
        have := Finset.inter_eq_right.mpr hsubFJ; omega
      rw [h1, card_image_of_injective _ (fun i j hij => Fin.cast_injective htk.symm (hea_inj hij)),
        card_univ, Fintype.card_fin]
  · intro i
    by_cases hi0 : i.val = 0
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hieq]
      have hcast : Fin.cast htk.symm (⟨0, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext rfl
      have hnx : nextMod (by omega) (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ := by
        ext; simp [nextMod, Nat.mod_eq_of_lt (by omega : 1 < k)]
      change ({J.u (ea (Fin.cast htk.symm ⟨0, by omega⟩)), J.v (ea (Fin.cast htk.symm ⟨0, by omega⟩))} : Finset P) = _
      rw [hcast, hea_0, hnx]; simp [v]
    · by_cases hilast : i.val + 1 = k
      · have hcast : Fin.cast htk.symm i = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
        have hnx : nextMod (by omega) i = ⟨0, by omega⟩ := by ext; simp [nextMod, hilast]
        change ({J.u (ea (Fin.cast htk.symm i)), J.v (ea (Fin.cast htk.symm i))} : Finset P) = _
        rw [hcast, hea_last, hnx]
        have hvi : v i = a ⟨t - 1, by omega⟩ := by
          dsimp only [v]; simp only [hi0, ↓reduceDIte]; congr 1; ext; dsimp; omega
        have hv0 : v ⟨0, by omega⟩ = s := by simp [v]
        rw [hvi, hv0]
      · have h1 := hea_mid ⟨i.val - 1, by omega⟩ (by dsimp; omega)
        have hcast : Fin.cast htk.symm i = ⟨i.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hnx : nextMod (by omega) i = ⟨i.val + 1, by omega⟩ := by
          ext; simp [nextMod, Nat.mod_eq_of_lt (by omega : i.val + 1 < k)]
        change ({J.u (ea (Fin.cast htk.symm i)), J.v (ea (Fin.cast htk.symm i))} : Finset P) = _
        rw [hcast, h1, hnx]
        have hvi : v i = a ⟨i.val - 1, by omega⟩ := by dsimp only [v]; simp [hi0]
        have hvnx : v ⟨i.val + 1, by omega⟩ = a ⟨i.val - 1 + 1, by omega⟩ := by
          dsimp only [v]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        rw [hvi, hvnx]

/-- **Petal Group Structure & Short Circuit in `B*` (`petal_group_structure`, Paper §9.2)**:
For `q ≥ 2`, a minimal cubic block `B`, and any petal group `g` (`X` with `d = f = 4`, `z ∈ {5, 6}`
light vertices):
1. No light vertex has two edges to `X` (rules out 1-light returns).
2. The petal group is chordless (`J.edgesIn Vg ⊆ F_J`) and has `z` exits (one at each light vertex).
3. The light vertices partition into two disjoint runs of sizes `(t₁, t₂) ∈ {(2, 3), (2, 4), (3, 3)}`.
4. In ANY `GroupCubicExpansion J F_J`, `fiber proj X = {x₁, x₂}` joined by a unique link `e_link`,
   each light vertex has a unique preimage, and `x₁, x₂` together with `e_link` and the shorter
   return form a `(t₁ + 2)`-circuit (length `4` if `t₁ = 2`, `5` if `t₁ = 3`) in `B*`, while the
   longer return joins `x₁` and `x₂` through `t₂` internal light vertices! -/
theorem petal_group_structure (B : Coset.Multigraph V E) (hmin : IsMinimalCubicBlock B)
    (o : V) (BF : BlockFactor B o) (π : V → P) (hcp : B.ConnectedPartition π)
    (hq : 2 ≤ Fintype.card ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    (g : ((B.quotient π).toSimpleGraph (B.proj π BF.edges)).ConnectedComponent)
    {X : P} {z : ℕ} (hpet : IsPetalGroup (B.quotient π) (B.proj π BF.edges) g X z) :
    let J := B.quotient π
    let FJ := B.proj π BF.edges
    let Vg := J.compVerts FJ g
    -- (1) No light vertex has ≥ 2 edges to `X` (no 1-light return):
    (∀ v ∈ Vg.erase X,
      (Finset.univ.filter fun e : B.Crossing π =>
        (J.u e = X ∧ J.v e = v) ∨ (J.u e = v ∧ J.v e = X)).card ≤ 1) ∧
    -- (2) Chordless with `z` exits:
    J.edgesIn Vg ⊆ FJ ∧
    (J.edgesCut Vg).card = z ∧
    -- (3) Two disjoint light runs `(t₁, t₂) ∈ {(2, 3), (2, 4), (3, 3)}`:
    (∃ (t₁ t₂ : ℕ) (ht₁₂ : (t₁ = 2 ∧ t₂ = 3) ∨ (t₁ = 2 ∧ t₂ = 4) ∨ (t₁ = 3 ∧ t₂ = 3))
        (a : Fin t₁ → P) (b : Fin t₂ → P)
        (ea : Fin (t₁ + 1) → B.Crossing π) (eb : Fin (t₂ + 1) → B.Crossing π),
      Function.Injective a ∧ Function.Injective b ∧
      Disjoint (Finset.univ.image a) (Finset.univ.image b) ∧
      Finset.univ.image a ∪ Finset.univ.image b = Vg.erase X ∧
      Function.Injective ea ∧ Function.Injective eb ∧
      Disjoint (Finset.univ.image ea) (Finset.univ.image eb) ∧
      Finset.univ.image ea ∪ Finset.univ.image eb = J.edgesIn Vg ∧
      ({J.u (ea ⟨0, by omega⟩), J.v (ea ⟨0, by omega⟩)} : Finset P) = {X, a ⟨0, by omega⟩} ∧
      (∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
        ({J.u (ea ⟨i.val + 1, by omega⟩), J.v (ea ⟨i.val + 1, by omega⟩)} : Finset P) =
          {a i, a ⟨i.val + 1, hi⟩}) ∧
      ({J.u (ea ⟨t₁, by omega⟩), J.v (ea ⟨t₁, by omega⟩)} : Finset P) = {a ⟨t₁ - 1, by omega⟩, X} ∧
      ({J.u (eb ⟨0, by omega⟩), J.v (eb ⟨0, by omega⟩)} : Finset P) = {X, b ⟨0, by omega⟩} ∧
      (∀ (i : Fin t₂) (hi : i.val + 1 < t₂),
        ({J.u (eb ⟨i.val + 1, by omega⟩), J.v (eb ⟨i.val + 1, by omega⟩)} : Finset P) =
          {b i, b ⟨i.val + 1, hi⟩}) ∧
      ({J.u (eb ⟨t₂, by omega⟩), J.v (eb ⟨t₂, by omega⟩)} : Finset P) = {b ⟨t₂ - 1, by omega⟩, X} ∧
      -- (4) In every `GroupCubicExpansion J FJ`, `X` splits into `x₁, x₂` joined by `e_link`
      -- with `x₁` attached to `ea 0, eb 0` and `x₂` attached to `ea t₁, eb t₂` (up to reversing `b`):
      ∀ (E_exp : GroupCubicExpansion J FJ),
        ∃ (x₁ x₂ : E_exp.Vstar) (e_link : E_exp.Estar),
          x₁ ≠ x₂ ∧
          E_exp.Bstar.fiber E_exp.proj X = {x₁, x₂} ∧
          E_exp.Bstar.edgesIn {x₁, x₂} = {e_link} ∧
          ({E_exp.Bstar.u e_link, E_exp.Bstar.v e_link} : Finset E_exp.Vstar) = {x₁, x₂} ∧
          (E_exp.Bstar.u (E_exp.embedEdge (ea ⟨0, by omega⟩)).1 = x₁ ∨
           E_exp.Bstar.v (E_exp.embedEdge (ea ⟨0, by omega⟩)).1 = x₁) ∧
          (E_exp.Bstar.u (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).1 = x₂ ∨
           E_exp.Bstar.v (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).1 = x₂) ∧
          (( (E_exp.Bstar.u (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 = x₁ ∨
              E_exp.Bstar.v (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 = x₁) ∧
             (E_exp.Bstar.u (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 = x₂ ∨
              E_exp.Bstar.v (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 = x₂) ) ∨
           ( (E_exp.Bstar.u (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 = x₂ ∨
              E_exp.Bstar.v (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 = x₂) ∧
             (E_exp.Bstar.u (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 = x₁ ∨
              E_exp.Bstar.v (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 = x₁) ))) := by
  intro J FJ Vg
  rcases hpet with ⟨hXVg, hdX4, hfX4, hz56, hcard_er, hlights⟩
  change X ∈ Vg at hXVg
  change (Vg.erase X).card = z at hcard_er
  have hVg_card : Vg.card = z + 1 := by
    have := card_erase_of_mem hXVg; omega
  have hP3 : 3 ≤ Fintype.card P := by
    have hle : Vg.card ≤ Fintype.card P := card_le_univ _
    omega
  have hdegF_light : ∀ v ∈ Vg.erase X, J.deg FJ v = 2 := fun v hv =>
    light_factor_deg_two B o BF π hcp (by omega) v (hlights v hv)
  -- (1) No 1-light return: `d(X ∪ {v}) = 4 + 3 - 2 * #between ≤ 3` would be a proper 3-cut of `B`!
  have hno_ret1 : ∀ v ∈ Vg.erase X,
      (Finset.univ.filter fun e : B.Crossing π =>
        (J.u e = X ∧ J.v e = v) ∨ (J.u e = v ∧ J.v e = X)).card ≤ 1 := by
    intro v hv
    have hvX : v ≠ X := (mem_erase.mp hv).1
    by_contra hge2
    let S2 : Finset P := {X, v}
    have hhs := J.handshake_subset Finset.univ S2
    rw [Finset.univ_inter, Finset.univ_inter] at hhs
    have hsum2 : ∑ w ∈ S2, J.deg Finset.univ w = 7 := by
      rw [sum_pair hvX.symm, hdX4, hlights v hv]
    have hin_eq : J.edgesIn S2 = Finset.univ.filter fun e : B.Crossing π =>
        (J.u e = X ∧ J.v e = v) ∨ (J.u e = v ∧ J.v e = X) := by
      ext e; simp only [Coset.Multigraph.edgesIn, S2, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      have hl := J.loopless e
      constructor
      · rintro ⟨hu | hu, hv' | hv'⟩
        · exact absurd (hu.trans hv'.symm) hl
        · exact Or.inl ⟨hu, hv'⟩
        · exact Or.inr ⟨hu, hv'⟩
        · exact absurd (hu.trans hv'.symm) hl
      · rintro (⟨hu, hv'⟩ | ⟨hu, hv'⟩)
        · exact ⟨Or.inl hu, Or.inr hv'⟩
        · exact ⟨Or.inr hu, Or.inl hv'⟩
    rw [hsum2, hin_eq] at hhs
    have hcut_le3 : (J.edgesCut S2).card ≤ 3 := by omega
    -- Lift `S2` to `B`: both shores have size `≥ 2`, contradicting `IsMinimalCubicBlock B`!
    let SB : Finset V := Finset.univ.filter fun w => π w ∈ S2
    have hSB_ge2 : 2 ≤ SB.card := by
      obtain ⟨w1, hw1⟩ := hcp.surj X
      obtain ⟨w2, hw2⟩ := hcp.surj v
      have hne : w1 ≠ w2 := fun h => hvX (hw2.symm.trans (h ▸ hw1))
      have hsub : ({w1, w2} : Finset V) ⊆ SB := by
        intro w hw; rcases mem_insert.mp hw with rfl | hw
        · exact mem_filter.mpr ⟨mem_univ _, hw1.symm ▸ mem_insert_self X _⟩
        · exact mem_singleton.mp hw ▸ mem_filter.mpr ⟨mem_univ _, hw2.symm ▸ mem_insert_of_mem (mem_singleton_self v)⟩
      calc 2 = ({w1, w2} : Finset V).card := (card_pair hne).symm
        _ ≤ SB.card := card_le_card hsub
    have hSBc_ge2 : 2 ≤ (Finset.univ \ SB).card := by
      have hrem : 2 ≤ ((Vg.erase X).erase v).card := by rw [card_erase_of_mem hv, hcard_er]; omega
      refine hrem.trans (Finset.card_le_card_of_injOn (fun q => (hcp.surj q).choose) ?_ ?_)
      · intro q hq
        have hqv : q ≠ v := (mem_erase.mp hq).1
        have hqX : q ≠ X := (mem_erase.mp (mem_erase.mp hq).2).1
        exact mem_sdiff.mpr ⟨mem_univ _, fun hm => by
          have hmem : q ∈ S2 := (hcp.surj q).choose_spec ▸ (mem_filter.mp hm).2
          rcases mem_insert.mp hmem with h1 | h2
          · exact hqX h1
          · exact hqv (mem_singleton.mp h2)⟩
      · intro q₁ _ q₂ _ heq
        dsimp only at heq
        have h1 := (hcp.surj q₁).choose_spec
        have h2 := (hcp.surj q₂).choose_spec
        rw [heq] at h1; exact h1.symm.trans h2
    have hcutB : (B.edgesCut SB).card = (J.edgesCut S2).card := (B.card_edgesCut_quotient π S2).symm
    have hSB_ne : SB.Nonempty := card_pos.mp (by omega)
    have hSB_nu : SB ≠ Finset.univ := fun hall => by
      rw [hall, Finset.sdiff_self, card_empty] at hSBc_ge2; omega
    have hcut_ge3 := hmin.2.2.1 SB hSB_ne hSB_nu
    exact hmin.2.2.2 SB ⟨hSB_ge2, hSBc_ge2, by omega⟩
  -- (2) Chordless with `z` exits (exact same handshake as pure groups!):
  have hFJ_nocut : FJ ∩ J.edgesCut Vg = ∅ := by
    ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
    intro heF heCut
    have hadj : (J.toSimpleGraph FJ).Adj (J.u e) (J.v e) := ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩
    have hmk := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rcases (mem_filter.mp heCut).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hv (mem_filter.mpr ⟨mem_univ _, hmk.symm.trans (mem_filter.mp hu).2⟩)
    · exact hu (mem_filter.mpr ⟨mem_univ _, hmk.trans (mem_filter.mp hv).2⟩)
  have hhs_all := J.handshake_subset Finset.univ Vg
  have hhs_F := J.handshake_subset FJ Vg
  rw [Finset.univ_inter, Finset.univ_inter] at hhs_all
  rw [hFJ_nocut, card_empty, add_zero] at hhs_F
  have hsum_all : ∑ w ∈ Vg, J.deg Finset.univ w = 3 * z + 4 := by
    rw [← add_sum_erase _ _ hXVg, hdX4]
    have hs : ∑ w ∈ Vg.erase X, J.deg Finset.univ w = 3 * z := by
      calc ∑ w ∈ Vg.erase X, J.deg Finset.univ w = ∑ _w ∈ Vg.erase X, 3 := sum_congr rfl fun w hw => hlights w hw
        _ = 3 * z := by rw [sum_const, smul_eq_mul, hcard_er, mul_comm]
    rw [hs]; omega
  have hsum_F : ∑ w ∈ Vg, J.deg FJ w = 2 * z + 4 := by
    rw [← add_sum_erase _ _ hXVg, hfX4]
    have hs : ∑ w ∈ Vg.erase X, J.deg FJ w = 2 * z := by
      calc ∑ w ∈ Vg.erase X, J.deg FJ w = ∑ _w ∈ Vg.erase X, 2 := sum_congr rfl fun w hw => hdegF_light w hw
        _ = 2 * z := by rw [sum_const, smul_eq_mul, hcard_er, mul_comm]
    rw [hs]; omega
  have hcut5 : 5 ≤ (J.edgesCut Vg).card := single_group_cut_ge_five B o BF π hcp hq g
  have hchords0 : (J.edgesIn Vg \ FJ).card = 0 := by
    have hsplit : (J.edgesIn Vg \ FJ).card + (FJ ∩ J.edgesIn Vg).card = (J.edgesIn Vg).card := by
      rw [Finset.inter_comm]; exact card_sdiff_add_card_inter (J.edgesIn Vg) FJ
    omega
  have hsubFJ : J.edgesIn Vg ⊆ FJ := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hchords0)
  have hcut_eq : (J.edgesCut Vg).card = z := by
    have h1 : (FJ ∩ J.edgesIn Vg).card = (J.edgesIn Vg).card := by rw [Finset.inter_eq_right.mpr hsubFJ]
    omega
  -- (3) Extract the two disjoint returns from `X` via `trace_deg2_return`!
  have hgX : (J.toSimpleGraph FJ).connectedComponentMk X = g := (mem_filter.mp hXVg).2
  have hX_starF : (FJ.filter fun e => J.u e = X ∨ J.v e = X).card = 4 := hfX4
  obtain ⟨e₁, he₁⟩ := card_pos.mp (show 0 < (FJ.filter fun e => J.u e = X ∨ J.v e = X).card by omega)
  obtain ⟨he₁F, he₁inc⟩ := mem_filter.mp he₁
  have he₁S : e₁ ∈ J.starAt X := mem_filter.mpr ⟨mem_univ _, he₁inc⟩
  obtain ⟨t₁₀, ht₁₀_1, a₀, ea₀, ha₀_inj, hea₀_inj, ha₀_mem, hea₀_F, hea₀_start, hea₀_0, hea₀_mid, hea₀_last⟩ :=
    trace_deg2_return J FJ X e₁ he₁F he₁S (fun w hw => hdegF_light w (by change w ∈ (J.compVerts FJ g).erase X; rw [← hgX]; exact hw))
  have ht₁₀_ge2 : 2 ≤ t₁₀ := by
    by_contra hlt2
    have ht1 : t₁₀ = 1 := by omega
    -- Then `ea₀ 0 ≠ ea₀ 1` BOTH connect `X` and `a₀ 0`, contradicting `hno_ret1`!
    have hene : ea₀ ⟨0, by omega⟩ ≠ ea₀ ⟨t₁₀, by omega⟩ := fun h => by
      have := congrArg Fin.val (hea₀_inj h); dsimp at this; omega
    have hpair0 : ({J.u (ea₀ ⟨0, by omega⟩), J.v (ea₀ ⟨0, by omega⟩)} : Finset P) = {X, a₀ ⟨0, by omega⟩} := hea₀_0
    have hpair1 : ({J.u (ea₀ ⟨t₁₀, by omega⟩), J.v (ea₀ ⟨t₁₀, by omega⟩)} : Finset P) = {X, a₀ ⟨0, by omega⟩} := by
      have hidx : (⟨t₁₀ - 1, by omega⟩ : Fin t₁₀) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hea₀_last, Finset.pair_comm, hidx]
    have hmem_bw : ∀ e, ({J.u e, J.v e} : Finset P) = {X, a₀ ⟨0, by omega⟩} →
        e ∈ Finset.univ.filter fun e' : B.Crossing π =>
          (J.u e' = X ∧ J.v e' = a₀ ⟨0, by omega⟩) ∨ (J.u e' = a₀ ⟨0, by omega⟩ ∧ J.v e' = X) := by
      intro e hp
      have hu : J.u e ∈ ({X, a₀ ⟨0, by omega⟩} : Finset P) := hp ▸ by simp
      have hv : J.v e ∈ ({X, a₀ ⟨0, by omega⟩} : Finset P) := hp ▸ by simp
      simp only [mem_insert, mem_singleton] at hu hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases hu with h1 | h1 <;> rcases hv with h2 | h2
      · exact absurd (h1.trans h2.symm) (J.loopless e)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) (J.loopless e)
    have hsub2 : ({ea₀ ⟨0, by omega⟩, ea₀ ⟨t₁₀, by omega⟩} : Finset _) ⊆
        Finset.univ.filter fun e' : B.Crossing π =>
          (J.u e' = X ∧ J.v e' = a₀ ⟨0, by omega⟩) ∨ (J.u e' = a₀ ⟨0, by omega⟩ ∧ J.v e' = X) := by
      intro e he; rcases mem_insert.mp he with rfl | he
      · exact hmem_bw _ hpair0
      · exact mem_singleton.mp he ▸ hmem_bw _ hpair1
    have h2le : 2 ≤ _ := (card_pair hene).symm.trans_le (card_le_card hsub2)
    have h1le := hno_ret1 (a₀ ⟨0, by omega⟩) (by change a₀ ⟨0, by omega⟩ ∈ (J.compVerts FJ g).erase X; rw [← hgX]; exact ha₀_mem ⟨0, by omega⟩)
    omega
  -- Pick `e₃ ∈ (FJ.filter (inc X)) \ {ea₀ 0, ea₀ t₁₀}`!
  have hpos3 : 0 < (((FJ.filter fun e => J.u e = X ∨ J.v e = X).erase (ea₀ ⟨0, by omega⟩)).erase (ea₀ ⟨t₁₀, by omega⟩)).card := by
    have h1 : ea₀ ⟨0, by omega⟩ ∈ FJ.filter fun e => J.u e = X ∨ J.v e = X := hea₀_start ▸ he₁
    have h2 : ea₀ ⟨t₁₀, by omega⟩ ∈ FJ.filter fun e => J.u e = X ∨ J.v e = X := by
      refine mem_filter.mpr ⟨hea₀_F _, ?_⟩
      have hm : X ∈ ({J.u (ea₀ ⟨t₁₀, by omega⟩), J.v (ea₀ ⟨t₁₀, by omega⟩)} : Finset P) := by rw [hea₀_last]; simp
      simp only [mem_insert, mem_singleton] at hm; exact hm.imp Eq.symm Eq.symm
    have hne0t : ea₀ ⟨t₁₀, by omega⟩ ≠ ea₀ ⟨0, by omega⟩ := fun h => by
      have := congrArg Fin.val (hea₀_inj h); dsimp at this; omega
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne0t, h2⟩), card_erase_of_mem h1, hX_starF]; omega
  obtain ⟨e₃, he₃er⟩ := card_pos.mp hpos3
  have he₃_ne_last : e₃ ≠ ea₀ ⟨t₁₀, by omega⟩ := (mem_erase.mp he₃er).1
  have he₃_ne_0 : e₃ ≠ ea₀ ⟨0, by omega⟩ := (mem_erase.mp (mem_erase.mp he₃er).2).1
  obtain ⟨he₃F, he₃inc⟩ := mem_filter.mp (mem_erase.mp (mem_erase.mp he₃er).2).2
  have he₃S : e₃ ∈ J.starAt X := mem_filter.mpr ⟨mem_univ _, he₃inc⟩
  obtain ⟨t₂₀, ht₂₀_1, b₀, eb₀, hb₀_inj, heb₀_inj, hb₀_mem, heb₀_F, heb₀_start, heb₀_0, heb₀_mid, heb₀_last⟩ :=
    trace_deg2_return J FJ X e₃ he₃F he₃S (fun w hw => hdegF_light w (by change w ∈ (J.compVerts FJ g).erase X; rw [← hgX]; exact hw))
  have ht₂₀_ge2 : 2 ≤ t₂₀ := by
    by_contra hlt2
    have ht1 : t₂₀ = 1 := by omega
    have hene : eb₀ ⟨0, by omega⟩ ≠ eb₀ ⟨t₂₀, by omega⟩ := fun h => by
      have := congrArg Fin.val (heb₀_inj h); dsimp at this; omega
    have hpair0 : ({J.u (eb₀ ⟨0, by omega⟩), J.v (eb₀ ⟨0, by omega⟩)} : Finset P) = {X, b₀ ⟨0, by omega⟩} := heb₀_0
    have hpair1 : ({J.u (eb₀ ⟨t₂₀, by omega⟩), J.v (eb₀ ⟨t₂₀, by omega⟩)} : Finset P) = {X, b₀ ⟨0, by omega⟩} := by
      have hidx : (⟨t₂₀ - 1, by omega⟩ : Fin t₂₀) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heb₀_last, Finset.pair_comm, hidx]
    have hmem_bw : ∀ e, ({J.u e, J.v e} : Finset P) = {X, b₀ ⟨0, by omega⟩} →
        e ∈ Finset.univ.filter fun e' : B.Crossing π =>
          (J.u e' = X ∧ J.v e' = b₀ ⟨0, by omega⟩) ∨ (J.u e' = b₀ ⟨0, by omega⟩ ∧ J.v e' = X) := by
      intro e hp
      have hu : J.u e ∈ ({X, b₀ ⟨0, by omega⟩} : Finset P) := hp ▸ by simp
      have hv : J.v e ∈ ({X, b₀ ⟨0, by omega⟩} : Finset P) := hp ▸ by simp
      simp only [mem_insert, mem_singleton] at hu hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases hu with h1 | h1 <;> rcases hv with h2 | h2
      · exact absurd (h1.trans h2.symm) (J.loopless e)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) (J.loopless e)
    have hsub2 : ({eb₀ ⟨0, by omega⟩, eb₀ ⟨t₂₀, by omega⟩} : Finset _) ⊆
        Finset.univ.filter fun e' : B.Crossing π =>
          (J.u e' = X ∧ J.v e' = b₀ ⟨0, by omega⟩) ∨ (J.u e' = b₀ ⟨0, by omega⟩ ∧ J.v e' = X) := by
      intro e he; rcases mem_insert.mp he with rfl | he
      · exact hmem_bw _ hpair0
      · exact mem_singleton.mp he ▸ hmem_bw _ hpair1
    have h2le : 2 ≤ _ := (card_pair hene).symm.trans_le (card_le_card hsub2)
    have h1le := hno_ret1 (b₀ ⟨0, by omega⟩) (by change b₀ ⟨0, by omega⟩ ∈ (J.compVerts FJ g).erase X; rw [← hgX]; exact hb₀_mem ⟨0, by omega⟩)
    omega
  -- Prove the two runs are vertex-disjoint and edge-disjoint!
  -- Every vertex `a₀ i` already has its 2 `FJ`-edges inside `ea₀`, so `eb₀` cannot touch `a₀`!
  have ha₀_edges_full : ∀ i : Fin t₁₀,
      FJ.filter (fun e => J.u e = a₀ i ∨ J.v e = a₀ i) =
        {ea₀ ⟨i.val, by omega⟩, ea₀ ⟨i.val + 1, by omega⟩} := by
    intro i
    have hne : ea₀ ⟨i.val, by omega⟩ ≠ ea₀ ⟨i.val + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hea₀_inj h); dsimp at this; omega
    apply (eq_of_subset_of_card_le _ _).symm
    · intro e he; rcases mem_insert.mp he with rfl | he
      · refine mem_filter.mpr ⟨hea₀_F _, ?_⟩
        have hm : a₀ i ∈ ({J.u (ea₀ ⟨i.val, by omega⟩), J.v (ea₀ ⟨i.val, by omega⟩)} : Finset P) := by
          by_cases hi0 : i.val = 0
          · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hea₀_0]; simp
          · have h1 := hea₀_mid ⟨i.val - 1, by omega⟩ (by dsimp; omega)
            have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (t₁₀ + 1)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
            have hieq : (⟨i.val - 1 + 1, by omega⟩ : Fin t₁₀) = i := Fin.ext (by dsimp; omega)
            rw [heq, hieq] at h1; rw [h1]; simp
        simp only [mem_insert, mem_singleton] at hm; exact hm.imp Eq.symm Eq.symm
      · rw [mem_singleton.mp he]
        refine mem_filter.mpr ⟨hea₀_F _, ?_⟩
        have hm : a₀ i ∈ ({J.u (ea₀ ⟨i.val + 1, by omega⟩), J.v (ea₀ ⟨i.val + 1, by omega⟩)} : Finset P) := by
          by_cases hil : i.val + 1 < t₁₀
          · rw [hea₀_mid i hil]; simp
          · have heq : (⟨i.val + 1, by omega⟩ : Fin (t₁₀ + 1)) = ⟨t₁₀, by omega⟩ := Fin.ext (by dsimp; omega)
            have hieq : i = ⟨t₁₀ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq, hea₀_last, hieq]; simp
        simp only [mem_insert, mem_singleton] at hm; exact hm.imp Eq.symm Eq.symm
    · rw [card_pair hne]
      exact le_of_eq (hdegF_light (a₀ i) (by change a₀ i ∈ (J.compVerts FJ g).erase X; rw [← hgX]; exact ha₀_mem i))
  have hdisj_ab : Disjoint (Finset.univ.image a₀) (Finset.univ.image b₀) := by
    rw [Finset.disjoint_left]
    intro w hwa hwb
    rcases mem_image.mp hwb with ⟨j₀, _, rfl⟩
    -- Take the MINIMUM index `j < t₂₀` with `b₀ j ∈ image a₀`!
    have hex : ∃ n : ℕ, ∃ hn : n < t₂₀, b₀ ⟨n, hn⟩ ∈ Finset.univ.image a₀ := ⟨j₀.val, j₀.isLt, hwa⟩
    let m := Nat.find hex
    obtain ⟨hm_lt, hm_in⟩ := Nat.find_spec hex
    rcases mem_image.mp hm_in with ⟨i, _, hi_eq⟩
    -- Look at `eb₀ ⟨m, _⟩`, which is incident to `b₀ ⟨m, hm_lt⟩ = a₀ i`!
    have heb_inc : eb₀ ⟨m, by omega⟩ ∈ FJ.filter (fun e => J.u e = a₀ i ∨ J.v e = a₀ i) := by
      refine mem_filter.mpr ⟨heb₀_F _, ?_⟩
      rw [hi_eq]
      have hm : b₀ ⟨m, hm_lt⟩ ∈ ({J.u (eb₀ ⟨m, by omega⟩), J.v (eb₀ ⟨m, by omega⟩)} : Finset P) := by
        by_cases hm0 : m = 0
        · have h1 : (⟨m, hm_lt⟩ : Fin t₂₀) = ⟨0, by omega⟩ := Fin.ext hm0
          have h2 : (⟨m, by omega⟩ : Fin (t₂₀ + 1)) = ⟨0, by omega⟩ := Fin.ext hm0
          rw [h1, h2, heb₀_0]; simp
        · have h1 := heb₀_mid ⟨m - 1, by omega⟩ (by dsimp; omega)
          have heq1 : (⟨m - 1 + 1, by omega⟩ : Fin (t₂₀ + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          have heq2 : (⟨m - 1 + 1, by omega⟩ : Fin t₂₀) = ⟨m, hm_lt⟩ := Fin.ext (by dsimp; omega)
          rw [heq1, heq2] at h1; rw [h1]; simp
      simp only [mem_insert, mem_singleton] at hm; exact hm.imp Eq.symm Eq.symm
    rw [ha₀_edges_full i] at heb_inc
    -- So `eb₀ m` is one of `ea₀ i` or `ea₀ (i+1)`. Compare its other endpoint!
    by_cases hm0 : m = 0
    · -- `eb₀ 0 = e₃` joins `X` and `b₀ 0 = a₀ i`!
      have he3_eq : eb₀ ⟨m, by omega⟩ = e₃ := by
        have : (⟨m, by omega⟩ : Fin (t₂₀ + 1)) = ⟨0, by omega⟩ := Fin.ext hm0
        rw [this, heb₀_start]
      rw [he3_eq] at heb_inc
      have hX_in : X ∈ ({J.u e₃, J.v e₃} : Finset P) := by
        rw [← heb₀_start, heb₀_0]; simp
      simp only [mem_insert, mem_singleton] at heb_inc
      rcases heb_inc with h1 | h1
      · by_cases hi0 : i.val = 0
        · exact he₃_ne_0 (h1.trans (congrArg ea₀ (Fin.ext hi0)))
        · have hmid := hea₀_mid ⟨i.val - 1, by omega⟩ (by dsimp; omega)
          have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (t₁₀ + 1)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, ← h1] at hmid; rw [hmid] at hX_in
          simp only [mem_insert, mem_singleton] at hX_in
          rcases hX_in with hx | hx
          · exact (mem_erase.mp (ha₀_mem _)).1 hx.symm
          · exact (mem_erase.mp (ha₀_mem _)).1 hx.symm
      · by_cases hil : i.val + 1 < t₁₀
        · have hmid := hea₀_mid i hil
          rw [← h1] at hmid; rw [hmid] at hX_in
          simp only [mem_insert, mem_singleton] at hX_in
          rcases hX_in with hx | hx
          · exact (mem_erase.mp (ha₀_mem _)).1 hx.symm
          · exact (mem_erase.mp (ha₀_mem _)).1 hx.symm
        · exact he₃_ne_last (h1.trans (congrArg ea₀ (Fin.ext (by dsimp; omega))))
    · -- `m ≥ 1`: `eb₀ m` joins `b₀ (m - 1)` and `b₀ m = a₀ i`.
      -- Neither endpoint of `ea₀ i` or `ea₀ (i+1)` can be `b₀ (m - 1)` (since `b₀ (m - 1) ≠ X` and `∉ image a₀` by minimality of `m`!)!
      have hbm1_not : b₀ ⟨m - 1, by omega⟩ ∉ Finset.univ.image a₀ := fun h =>
        Nat.find_min hex (show m - 1 < m by omega) ⟨by omega, h⟩
      have hbm1_neX : b₀ ⟨m - 1, by omega⟩ ≠ X := (mem_erase.mp (hb₀_mem _)).1
      have hbm1_in : b₀ ⟨m - 1, by omega⟩ ∈ ({J.u (eb₀ ⟨m, by omega⟩), J.v (eb₀ ⟨m, by omega⟩)} : Finset P) := by
        have h1 := heb₀_mid ⟨m - 1, by omega⟩ (by dsimp; omega)
        have heq1 : (⟨m - 1 + 1, by omega⟩ : Fin (t₂₀ + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq1] at h1; rw [h1]; simp
      have hea_ends : ∀ j : Fin (t₁₀ + 1), ∀ x ∈ ({J.u (ea₀ j), J.v (ea₀ j)} : Finset P),
          x = X ∨ x ∈ Finset.univ.image a₀ := by
        intro j x hx
        by_cases hj0 : j.val = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this, hea₀_0] at hx
          rcases mem_insert.mp hx with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr (mem_singleton.mp hx ▸ mem_image_of_mem a₀ (mem_univ _))
        · by_cases hjt : j.val = t₁₀
          · have : j = ⟨t₁₀, by omega⟩ := Fin.ext hjt; rw [this, hea₀_last] at hx
            rcases mem_insert.mp hx with rfl | hx
            · exact Or.inr (mem_image_of_mem a₀ (mem_univ _))
            · exact Or.inl (mem_singleton.mp hx)
          · have h1 := hea₀_mid ⟨j.val - 1, by omega⟩ (by dsimp; omega)
            have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin (t₁₀ + 1)) = j := Fin.ext (by dsimp; omega)
            rw [heq] at h1; rw [h1] at hx
            rcases mem_insert.mp hx with rfl | hx
            · exact Or.inr (mem_image_of_mem a₀ (mem_univ _))
            · exact Or.inr (mem_singleton.mp hx ▸ mem_image_of_mem a₀ (mem_univ _))
      simp only [mem_insert, mem_singleton] at heb_inc
      rcases heb_inc with h1 | h1
      · rw [h1] at hbm1_in
        rcases hea_ends _ _ hbm1_in with hx | hx
        · exact hbm1_neX hx
        · exact hbm1_not hx
      · rw [h1] at hbm1_in
        rcases hea_ends _ _ hbm1_in with hx | hx
        · exact hbm1_neX hx
        · exact hbm1_not hx
  -- Edge disjointness between `ea₀` and `eb₀`:
  have hdisj_eab : Disjoint (Finset.univ.image ea₀) (Finset.univ.image eb₀) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases mem_image.mp h2 with ⟨j, _, hj⟩
    -- Every edge of `ea₀` has at least one endpoint in `image a₀` (which is `≠ X`),
    -- and every edge of `eb₀` has all endpoints in `{X} ∪ image b₀`, contradicting `hdisj_ab`!
    have hex_a : ∃ x ∈ ({J.u (ea₀ i), J.v (ea₀ i)} : Finset P), x ∈ Finset.univ.image a₀ := by
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hea₀_0]
        exact ⟨a₀ ⟨0, by omega⟩, by simp, mem_image_of_mem _ (mem_univ _)⟩
      · by_cases hit : i.val = t₁₀
        · have : i = ⟨t₁₀, by omega⟩ := Fin.ext hit; rw [this, hea₀_last]
          exact ⟨a₀ ⟨t₁₀ - 1, by omega⟩, by simp, mem_image_of_mem _ (mem_univ _)⟩
        · have h1 := hea₀_mid ⟨i.val - 1, by omega⟩ (by dsimp; omega)
          have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (t₁₀ + 1)) = i := Fin.ext (by dsimp; omega)
          rw [heq] at h1; rw [h1]
          exact ⟨a₀ ⟨i.val - 1, by omega⟩, by simp, mem_image_of_mem _ (mem_univ _)⟩
    obtain ⟨x, hxin, hxa⟩ := hex_a
    rw [← hj] at hxin
    have hx_neX : x ≠ X := by
      rcases mem_image.mp hxa with ⟨k, _, rfl⟩; exact (mem_erase.mp (ha₀_mem k)).1
    have hxb : x ∈ Finset.univ.image b₀ := by
      by_cases hj0 : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this, heb₀_0] at hxin
        rcases mem_insert.mp hxin with rfl | hxin
        · exact absurd rfl hx_neX
        · exact mem_singleton.mp hxin ▸ mem_image_of_mem _ (mem_univ _)
      · by_cases hjt : j.val = t₂₀
        · have : j = ⟨t₂₀, by omega⟩ := Fin.ext hjt; rw [this, heb₀_last] at hxin
          rcases mem_insert.mp hxin with rfl | hxin
          · exact mem_image_of_mem _ (mem_univ _)
          · exact absurd (mem_singleton.mp hxin) hx_neX
        · have h1 := heb₀_mid ⟨j.val - 1, by omega⟩ (by dsimp; omega)
          have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin (t₂₀ + 1)) = j := Fin.ext (by dsimp; omega)
          rw [heq] at h1; rw [h1] at hxin
          rcases mem_insert.mp hxin with rfl | hxin
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_singleton.mp hxin ▸ mem_image_of_mem _ (mem_univ _)
    exact Finset.disjoint_left.mp hdisj_ab hxa hxb
  -- Show `{X} ∪ image a₀ ∪ image b₀ = Vg` (hence `t₁₀ + t₂₀ = z`)!
  let S_pet : Finset P := insert X (Finset.univ.image a₀ ∪ Finset.univ.image b₀)
  have hX_not_un : X ∉ Finset.univ.image a₀ ∪ Finset.univ.image b₀ := by
    intro hm; rcases mem_union.mp hm with h1 | h2
    · rcases mem_image.mp h1 with ⟨i, _, hi⟩; exact (mem_erase.mp (ha₀_mem i)).1 hi
    · rcases mem_image.mp h2 with ⟨j, _, hj⟩; exact (mem_erase.mp (hb₀_mem j)).1 hj
  have hS_sub : S_pet ⊆ Vg := by
    intro w hw; rcases mem_insert.mp hw with rfl | hw
    · exact hXVg
    · rcases mem_union.mp hw with h1 | h2
      · rcases mem_image.mp h1 with ⟨i, _, rfl⟩
        change a₀ i ∈ J.compVerts FJ g; rw [← hgX]; exact (mem_erase.mp (ha₀_mem i)).2
      · rcases mem_image.mp h2 with ⟨j, _, rfl⟩
        change b₀ j ∈ J.compVerts FJ g; rw [← hgX]; exact (mem_erase.mp (hb₀_mem j)).2
  have hE_in_S : Finset.univ.image ea₀ ∪ Finset.univ.image eb₀ ⊆ FJ ∩ J.edgesIn S_pet := by
    intro e he
    rcases mem_union.mp he with h1 | h2
    · rcases mem_image.mp h1 with ⟨i, _, rfl⟩
      have hpair_sub : ({J.u (ea₀ i), J.v (ea₀ i)} : Finset P) ⊆ S_pet := by
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hea₀_0]
          intro y hy; rcases mem_insert.mp hy with rfl | hy
          · exact mem_insert_self _ _
          · exact mem_singleton.mp hy ▸ mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
        · by_cases hit : i.val = t₁₀
          · have : i = ⟨t₁₀, by omega⟩ := Fin.ext hit; rw [this, hea₀_last]
            intro y hy; rcases mem_insert.mp hy with rfl | hy
            · exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
            · exact mem_singleton.mp hy ▸ mem_insert_self _ _
          · have h1 := hea₀_mid ⟨i.val - 1, by omega⟩ (by dsimp; omega)
            have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (t₁₀ + 1)) = i := Fin.ext (by dsimp; omega)
            rw [heq] at h1; rw [h1]
            intro y hy; rcases mem_insert.mp hy with rfl | hy
            · exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
            · exact mem_singleton.mp hy ▸ mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
      exact mem_inter.mpr ⟨hea₀_F i, mem_filter.mpr ⟨mem_univ _, hpair_sub (by simp), hpair_sub (by simp)⟩⟩
    · rcases mem_image.mp h2 with ⟨j, _, rfl⟩
      have hpair_sub : ({J.u (eb₀ j), J.v (eb₀ j)} : Finset P) ⊆ S_pet := by
        by_cases hj0 : j.val = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this, heb₀_0]
          intro y hy; rcases mem_insert.mp hy with rfl | hy
          · exact mem_insert_self _ _
          · exact mem_singleton.mp hy ▸ mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
        · by_cases hjt : j.val = t₂₀
          · have : j = ⟨t₂₀, by omega⟩ := Fin.ext hjt; rw [this, heb₀_last]
            intro y hy; rcases mem_insert.mp hy with rfl | hy
            · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
            · exact mem_singleton.mp hy ▸ mem_insert_self _ _
          · have h1 := heb₀_mid ⟨j.val - 1, by omega⟩ (by dsimp; omega)
            have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin (t₂₀ + 1)) = j := Fin.ext (by dsimp; omega)
            rw [heq] at h1; rw [h1]
            intro y hy; rcases mem_insert.mp hy with rfl | hy
            · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
            · exact mem_singleton.mp hy ▸ mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
      exact mem_inter.mpr ⟨heb₀_F j, mem_filter.mpr ⟨mem_univ _, hpair_sub (by simp), hpair_sub (by simp)⟩⟩
  have hS_nocut : FJ ∩ J.edgesCut S_pet = ∅ := by
    have hhs := J.handshake_subset FJ S_pet
    have hsum : ∑ w ∈ S_pet, J.deg FJ w = 4 + 2 * (t₁₀ + t₂₀) := by
      rw [sum_insert hX_not_un, hfX4, sum_union hdisj_ab]
      have h1 : ∑ w ∈ Finset.univ.image a₀, J.deg FJ w = 2 * t₁₀ := by
        calc ∑ w ∈ Finset.univ.image a₀, J.deg FJ w = ∑ _w ∈ Finset.univ.image a₀, 2 :=
              sum_congr rfl fun w hw => by
                rcases mem_image.mp hw with ⟨i, _, rfl⟩
                exact hdegF_light _ (by change a₀ i ∈ (J.compVerts FJ g).erase X; rw [← hgX]; exact ha₀_mem i)
          _ = 2 * t₁₀ := by rw [sum_const, smul_eq_mul, card_image_of_injective _ ha₀_inj, card_univ, Fintype.card_fin, mul_comm]
      have h2 : ∑ w ∈ Finset.univ.image b₀, J.deg FJ w = 2 * t₂₀ := by
        calc ∑ w ∈ Finset.univ.image b₀, J.deg FJ w = ∑ _w ∈ Finset.univ.image b₀, 2 :=
              sum_congr rfl fun w hw => by
                rcases mem_image.mp hw with ⟨j, _, rfl⟩
                exact hdegF_light _ (by change b₀ j ∈ (J.compVerts FJ g).erase X; rw [← hgX]; exact hb₀_mem j)
          _ = 2 * t₂₀ := by rw [sum_const, smul_eq_mul, card_image_of_injective _ hb₀_inj, card_univ, Fintype.card_fin, mul_comm]
      omega
    have hge_in : (t₁₀ + 1) + (t₂₀ + 1) ≤ (FJ ∩ J.edgesIn S_pet).card := by
      calc (t₁₀ + 1) + (t₂₀ + 1)
          = (Finset.univ.image ea₀ ∪ Finset.univ.image eb₀).card := by
            rw [card_union_of_disjoint hdisj_eab, card_image_of_injective _ hea₀_inj,
              card_image_of_injective _ heb₀_inj, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
        _ ≤ _ := card_le_card hE_in_S
    exact card_eq_zero.mp (by omega)
  have hS_eq : S_pet = Vg := by
    apply Finset.Subset.antisymm hS_sub
    intro w hw; by_contra hnot
    have hr : (J.toSimpleGraph FJ).Reachable X w :=
      SimpleGraph.ConnectedComponent.exact (hgX.trans (mem_filter.mp hw).2.symm)
    obtain ⟨e, heF, heCut⟩ := exists_edge_cut_of_reachable J (mem_insert_self X _) hnot hr
    have hm : e ∈ FJ ∩ J.edgesCut S_pet := mem_inter.mpr ⟨heF, heCut⟩
    rw [hS_nocut] at hm; exact notMem_empty e hm
  have hunion_eq : Finset.univ.image a₀ ∪ Finset.univ.image b₀ = Vg.erase X := by
    rw [← hS_eq]; exact (Finset.erase_insert hX_not_un).symm
  have htsum : t₁₀ + t₂₀ = z := by
    have hc := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_ab, card_image_of_injective _ ha₀_inj,
      card_image_of_injective _ hb₀_inj, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, hcard_er] at hc
    exact hc
  have hedges_eq : Finset.univ.image ea₀ ∪ Finset.univ.image eb₀ = J.edgesIn Vg := by
    apply Finset.eq_of_subset_of_card_le
    · rw [← hS_eq]; exact hE_in_S.trans inter_subset_right
    · have hc1 : (J.edgesIn Vg).card = z + 2 := by
        have := Finset.inter_eq_right.mpr hsubFJ; omega
      rw [hc1, card_union_of_disjoint hdisj_eab, card_image_of_injective _ hea₀_inj,
        card_image_of_injective _ heb₀_inj, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
  -- Helper proving property (4) for ANY ordering `(t₁, t₂, a, b, ea, eb)` of the two runs!
  have hpart4 : ∀ (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (ht₂ : 2 ≤ t₂)
      (a : Fin t₁ → P) (b : Fin t₂ → P)
      (ea : Fin (t₁ + 1) → B.Crossing π) (eb : Fin (t₂ + 1) → B.Crossing π),
      Function.Injective ea → Function.Injective eb →
      Disjoint (Finset.univ.image a) (Finset.univ.image b) →
      Finset.univ.image a ∪ Finset.univ.image b = Vg.erase X →
      Disjoint (Finset.univ.image ea) (Finset.univ.image eb) →
      Finset.univ.image ea ∪ Finset.univ.image eb = J.edgesIn Vg →
      ({J.u (ea ⟨0, by omega⟩), J.v (ea ⟨0, by omega⟩)} : Finset P) = {X, a ⟨0, by omega⟩} →
      (∀ (i : Fin t₁) (hi : i.val + 1 < t₁),
        ({J.u (ea ⟨i.val + 1, by omega⟩), J.v (ea ⟨i.val + 1, by omega⟩)} : Finset P) =
          {a i, a ⟨i.val + 1, hi⟩}) →
      ({J.u (ea ⟨t₁, by omega⟩), J.v (ea ⟨t₁, by omega⟩)} : Finset P) = {a ⟨t₁ - 1, by omega⟩, X} →
      ({J.u (eb ⟨0, by omega⟩), J.v (eb ⟨0, by omega⟩)} : Finset P) = {X, b ⟨0, by omega⟩} →
      (∀ (i : Fin t₂) (hi : i.val + 1 < t₂),
        ({J.u (eb ⟨i.val + 1, by omega⟩), J.v (eb ⟨i.val + 1, by omega⟩)} : Finset P) =
          {b i, b ⟨i.val + 1, hi⟩}) →
      ({J.u (eb ⟨t₂, by omega⟩), J.v (eb ⟨t₂, by omega⟩)} : Finset P) = {b ⟨t₂ - 1, by omega⟩, X} →
      ∀ (E_exp : GroupCubicExpansion J FJ),
        ∃ (x₁ x₂ : E_exp.Vstar) (e_link : E_exp.Estar),
          x₁ ≠ x₂ ∧
          E_exp.Bstar.fiber E_exp.proj X = {x₁, x₂} ∧
          E_exp.Bstar.edgesIn {x₁, x₂} = {e_link} ∧
          ({E_exp.Bstar.u e_link, E_exp.Bstar.v e_link} : Finset E_exp.Vstar) = {x₁, x₂} ∧
          (E_exp.Bstar.u (E_exp.embedEdge (ea ⟨0, by omega⟩)).1 = x₁ ∨
           E_exp.Bstar.v (E_exp.embedEdge (ea ⟨0, by omega⟩)).1 = x₁) ∧
          (E_exp.Bstar.u (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).1 = x₂ ∨
           E_exp.Bstar.v (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).1 = x₂) ∧
          (( (E_exp.Bstar.u (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 = x₁ ∨
              E_exp.Bstar.v (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 = x₁) ∧
             (E_exp.Bstar.u (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 = x₂ ∨
              E_exp.Bstar.v (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 = x₂) ) ∨
           ( (E_exp.Bstar.u (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 = x₂ ∨
              E_exp.Bstar.v (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 = x₂) ∧
             (E_exp.Bstar.u (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 = x₁ ∨
              E_exp.Bstar.v (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 = x₁) )) := by
    intro t₁ t₂ ht₁ ht₂ a b ea eb hea_inj heb_inj hdisj_v hun_v hdisj_e hun_e hea0 heam heat heb0 hebm hebt E_exp
    have hfibX_card : (E_exp.Bstar.fiber E_exp.proj X).card = 2 := by
      rw [E_exp.fiber_card X]
      have hne0 : J.deg FJ X ≠ 0 := by change (B.quotient π).deg (B.proj π BF.edges) X ≠ 0; omega
      simp only [hne0, ↓reduceIte]
      change (B.quotient π).deg Finset.univ X - 2 = 2
      rw [hdX4]
    obtain ⟨y₁, y₂, hy12, hfibX_eq⟩ := Finset.card_eq_two.mp hfibX_card
    -- Handshake on `{y₁, y₂}`: `2 * |edgesIn {y₁, y₂}| + |edgesCut {y₁, y₂}| = 3 + 3 = 6`,
    -- and `|edgesCut {y₁, y₂}| = J.deg univ X = 4`, so `|edgesIn {y₁, y₂}| = 1`!
    have hcutX4 : (E_exp.Bstar.edgesCut (E_exp.Bstar.fiber E_exp.proj X)).card = 4 := by
      have h1 : (E_exp.Bstar.quotient E_exp.proj).deg Finset.univ X =
          (E_exp.Bstar.edgesCut (E_exp.Bstar.fiber E_exp.proj X)).card :=
        E_exp.Bstar.deg_quotient_univ E_exp.proj X
      have h2 : (E_exp.Bstar.quotient E_exp.proj).deg Finset.univ X = J.deg Finset.univ X := by
        unfold Coset.Multigraph.deg
        refine (Finset.card_bij (fun e _ => E_exp.embedEdge e) ?_ (fun _ _ _ _ h => E_exp.embedEdge.injective h) ?_).symm
        · intro e he; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          change E_exp.proj (E_exp.Bstar.u (E_exp.embedEdge e).1) = X ∨
            E_exp.proj (E_exp.Bstar.v (E_exp.embedEdge e).1) = X
          rw [E_exp.embed_u, E_exp.embed_v]; exact (mem_filter.mp he).2
        · intro e' he'
          refine ⟨E_exp.embedEdge.symm e', mem_filter.mpr ⟨mem_univ _, ?_⟩, E_exp.embedEdge.apply_symm_apply e'⟩
          have hinc := (mem_filter.mp he').2
          have hu := E_exp.embed_u (E_exp.embedEdge.symm e')
          have hv := E_exp.embed_v (E_exp.embedEdge.symm e')
          rw [Equiv.apply_symm_apply] at hu hv
          rw [← hu, ← hv]; exact hinc
      rw [← h1, h2]; exact hdX4
    have hhsX := E_exp.Bstar.handshake_subset Finset.univ (E_exp.Bstar.fiber E_exp.proj X)
    rw [Finset.univ_inter, Finset.univ_inter, hcutX4, hfibX_eq, sum_pair hy12,
      E_exp.cubic y₁, E_exp.cubic y₂] at hhsX
    have hinX_card : (E_exp.Bstar.edgesIn {y₁, y₂}).card = 1 := by omega
    obtain ⟨e_link, he_link_eq⟩ := Finset.card_eq_one.mp hinX_card
    have he_link_ends : ({E_exp.Bstar.u e_link, E_exp.Bstar.v e_link} : Finset E_exp.Vstar) = {y₁, y₂} := by
      have hm : e_link ∈ E_exp.Bstar.edgesIn {y₁, y₂} := he_link_eq ▸ mem_singleton_self e_link
      obtain ⟨hu, hv⟩ := (mem_filter.mp hm).2
      have hne := E_exp.Bstar.loopless e_link
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact absurd (hu.trans hv.symm) hne
      · rw [hu, hv]
      · rw [hu, hv, Finset.pair_comm]
      · exact absurd (hu.trans hv.symm) hne
    -- Every `e ∈ {ea 0, ea t₁, eb 0, eb t₂}` is incident to `{y₁, y₂}`!
    have hinc_X_fib : ∀ e : B.Crossing π, (J.u e = X ∨ J.v e = X) →
        (E_exp.Bstar.u (E_exp.embedEdge e).1 = y₁ ∨ E_exp.Bstar.v (E_exp.embedEdge e).1 = y₁) ∨
        (E_exp.Bstar.u (E_exp.embedEdge e).1 = y₂ ∨ E_exp.Bstar.v (E_exp.embedEdge e).1 = y₂) := by
      intro e hinc
      rcases hinc with hu | hv
      · have hm : E_exp.Bstar.u (E_exp.embedEdge e).1 ∈ E_exp.Bstar.fiber E_exp.proj X :=
          mem_filter.mpr ⟨mem_univ _, (E_exp.embed_u e).trans hu⟩
        rw [hfibX_eq] at hm; rcases mem_insert.mp hm with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl (mem_singleton.mp h2))
      · have hm : E_exp.Bstar.v (E_exp.embedEdge e).1 ∈ E_exp.Bstar.fiber E_exp.proj X :=
          mem_filter.mpr ⟨mem_univ _, (E_exp.embed_v e).trans hv⟩
        rw [hfibX_eq] at hm; rcases mem_insert.mp hm with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr (mem_singleton.mp h2))
    -- Moreover, `e_link` uses 1 incidence at `y₁` and 1 at `y₂`, so each of `y₁, y₂` receives
    -- EXACTLY 2 of the 4 edges `{ea 0, ea t₁, eb 0, eb t₂}`!
    -- Even better: by `group_connected_and_bridgeless`, `ea 0` and `ea t₁` CANNOT attach to the same `yᵢ`!
    have hsep_ends : ∀ (y : E_exp.Vstar), y ∈ ({y₁, y₂} : Finset E_exp.Vstar) →
        ¬ ((E_exp.Bstar.u (E_exp.embedEdge (ea ⟨0, by omega⟩)).1 = y ∨
            E_exp.Bstar.v (E_exp.embedEdge (ea ⟨0, by omega⟩)).1 = y) ∧
           (E_exp.Bstar.u (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).1 = y ∨
            E_exp.Bstar.v (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).1 = y)) := by
      intro y hy ⟨h0y, hty⟩
      -- Consider `S := insert y (univ.filter fun w => E_exp.proj w ∈ univ.image a)` inside `Vg*`!
      let Vgstar : Finset E_exp.Vstar :=
        Finset.univ.filter fun w => (J.toSimpleGraph FJ).connectedComponentMk (E_exp.proj w) = g
      let S : Finset E_exp.Vstar := insert y (Finset.univ.filter fun w => E_exp.proj w ∈ Finset.univ.image a)
      have hy_fib : y ∈ E_exp.Bstar.fiber E_exp.proj X := hfibX_eq.symm ▸ hy
      have hy_proj : E_exp.proj y = X := (mem_filter.mp hy_fib).2
      have hS_sub : S ⊆ Vgstar := by
        intro w hw; rcases mem_insert.mp hw with rfl | hw
        · exact mem_filter.mpr ⟨mem_univ _, hy_proj.symm ▸ hgX⟩
        · have hm : E_exp.proj w ∈ Vg.erase X := hun_v ▸ mem_union_left _ (mem_filter.mp hw).2
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_erase.mp hm).2).2⟩
      have hS_ssub : S ⊂ Vgstar := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hS_sub, fun heq => ?_⟩
        -- The other vertex `y' ∈ {y₁, y₂} \ {y}` is in `Vgstar` but NOT in `S`!
        let y' := if y = y₁ then y₂ else y₁
        have hy'_ne : y' ≠ y := by
          dsimp only [y']; split_ifs with h
          · exact h ▸ hy12.symm
          · exact Ne.symm h
        have hy'_mem : y' ∈ ({y₁, y₂} : Finset E_exp.Vstar) := by dsimp only [y']; split_ifs <;> simp
        have hy'_fib : y' ∈ E_exp.Bstar.fiber E_exp.proj X := hfibX_eq.symm ▸ hy'_mem
        have hy'_proj : E_exp.proj y' = X := (mem_filter.mp hy'_fib).2
        have hy'_Vg : y' ∈ Vgstar := mem_filter.mpr ⟨mem_univ _, hy'_proj.symm ▸ hgX⟩
        rw [← heq] at hy'_Vg
        rcases mem_insert.mp hy'_Vg with h1 | h2
        · exact hy'_ne h1
        · have hm : E_exp.proj y' ∈ Vg.erase X := hun_v ▸ mem_union_left _ (mem_filter.mp h2).2
          rw [hy'_proj] at hm
          exact (mem_erase.mp hm).1 rfl
      -- Every edge of `Bstar.edgesIn Vgstar ∩ Bstar.edgesCut S` MUST be `e_link`!
      have hcut_sub : E_exp.Bstar.edgesIn Vgstar ∩ E_exp.Bstar.edgesCut S ⊆ {e_link} := by
        intro e he
        obtain ⟨heIn, heCut⟩ := mem_inter.mp he
        rw [mem_singleton]
        by_cases hcross : E_exp.proj (E_exp.Bstar.u e) ≠ E_exp.proj (E_exp.Bstar.v e)
        · -- `e` is a crossing edge, so `e = (embedEdge eJ).1` for some `eJ ∈ J.edgesIn Vg`!
          exfalso
          let eJ : B.Crossing π := E_exp.embedEdge.symm ⟨e, hcross⟩
          have heJ_eq : (E_exp.embedEdge eJ).1 = e := congrArg Subtype.val (E_exp.embedEdge.apply_symm_apply _)
          have huJ : J.u eJ = E_exp.proj (E_exp.Bstar.u e) := by rw [← E_exp.embed_u eJ, heJ_eq]
          have hvJ : J.v eJ = E_exp.proj (E_exp.Bstar.v e) := by rw [← E_exp.embed_v eJ, heJ_eq]
          have heJ_in : eJ ∈ J.edgesIn Vg := by
            obtain ⟨huVg, hvVg⟩ := (mem_filter.mp heIn).2
            exact mem_filter.mpr ⟨mem_univ _,
              mem_filter.mpr ⟨mem_univ _, huJ.symm ▸ (mem_filter.mp huVg).2⟩,
              mem_filter.mpr ⟨mem_univ _, hvJ.symm ▸ (mem_filter.mp hvVg).2⟩⟩
          rw [← hun_e] at heJ_in
          -- `eJ` is either in `ea` (both endpoints of `e` are in `S`!) or in `eb` (neither endpoint of `e` is in `S` —
          -- wait: `y` has degree 3, already uses `e_link`, `ea 0`, `ea t₁`, so `e` CANNOT touch `y` if `eJ ∈ eb`!)!
          have hy_star3 : E_exp.Bstar.starAt y = {e_link, (E_exp.embedEdge (ea ⟨0, by omega⟩)).1,
              (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).1} := by
            apply (eq_of_subset_of_card_le _ _).symm
            · intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with hx | rfl | rfl
              · rw [hx]
                have hm : y ∈ ({E_exp.Bstar.u e_link, E_exp.Bstar.v e_link} : Finset _) := he_link_ends.symm ▸ hy
                simp only [mem_insert, mem_singleton] at hm
                exact mem_filter.mpr ⟨mem_univ _, hm.imp Eq.symm Eq.symm⟩
              · exact mem_filter.mpr ⟨mem_univ _, h0y⟩
              · exact mem_filter.mpr ⟨mem_univ _, hty⟩
            · have hne1 : e_link ≠ (E_exp.embedEdge (ea ⟨0, by omega⟩)).1 := by
                intro h; have h1 := (E_exp.embedEdge (ea ⟨0, by omega⟩)).2
                rw [← h] at h1
                have hm : e_link ∈ E_exp.Bstar.edgesIn (E_exp.Bstar.fiber E_exp.proj X) :=
                  hfibX_eq.symm ▸ (he_link_eq ▸ mem_singleton_self e_link)
                obtain ⟨hu1, hv1⟩ := (mem_filter.mp hm).2
                exact h1 ((mem_filter.mp hu1).2.trans (mem_filter.mp hv1).2.symm)
              have hne2 : e_link ≠ (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).1 := by
                intro h; have h1 := (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).2
                rw [← h] at h1
                have hm : e_link ∈ E_exp.Bstar.edgesIn (E_exp.Bstar.fiber E_exp.proj X) :=
                  hfibX_eq.symm ▸ (he_link_eq ▸ mem_singleton_self e_link)
                obtain ⟨hu1, hv1⟩ := (mem_filter.mp hm).2
                exact h1 ((mem_filter.mp hu1).2.trans (mem_filter.mp hv1).2.symm)
              have hne3 : (E_exp.embedEdge (ea ⟨0, by omega⟩)).1 ≠ (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).1 := by
                intro h
                have h2 := congrArg Fin.val (hea_inj (E_exp.embedEdge.injective (Subtype.ext h)))
                dsimp only at h2; omega
              rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne1, hne2⟩),
                card_pair hne3, E_exp.Bstar.card_starAt y, E_exp.cubic y]
          -- Wait: let's check both branches of `heJ_in` cleanly!
          rcases mem_union.mp heJ_in with hea_m | heb_m
          · rcases mem_image.mp hea_m with ⟨idx, _, hidx_eq⟩
            -- Both endpoints of `e` lie in `S`!
            have hboth_S : E_exp.Bstar.u e ∈ S ∧ E_exp.Bstar.v e ∈ S := by
              have hcheck : ∀ w : E_exp.Vstar, (w = E_exp.Bstar.u e ∨ w = E_exp.Bstar.v e) → w ∈ S := by
                intro w hw
                have hpw : E_exp.proj w ∈ ({J.u (ea idx), J.v (ea idx)} : Finset P) := by
                  rw [hidx_eq]
                  rcases hw with rfl | rfl
                  · rw [huJ]; simp
                  · rw [hvJ]; simp
                by_cases h0 : idx.val = 0
                · have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0; rw [hidx, hea0] at hpw
                  rcases mem_insert.mp hpw with hX | ha0
                  · -- `E_exp.proj w = X`, and `e = embedEdge (ea 0)` touches `y`, so `w = y` (since `e` is crossing, its other endpoint has `proj = a 0 ≠ X`)!
                    have he_eq : e = (E_exp.embedEdge (ea ⟨0, by omega⟩)).1 := by rw [← heJ_eq, ← hidx_eq, hidx]
                    rcases hw with rfl | rfl
                    · rcases h0y with h | h
                      · exact (he_eq.symm ▸ h) ▸ mem_insert_self y _
                      · exfalso
                        have : E_exp.proj (E_exp.Bstar.v e) = X := by rw [he_eq, h]; exact hy_proj
                        exact hcross (hX.trans this.symm)
                    · rcases h0y with h | h
                      · exfalso
                        have : E_exp.proj (E_exp.Bstar.u e) = X := by rw [he_eq, h]; exact hy_proj
                        exact hcross (this.trans hX.symm)
                      · exact (he_eq.symm ▸ h) ▸ mem_insert_self y _
                  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, mem_singleton.mp ha0 ▸ mem_image_of_mem _ (mem_univ _)⟩)
                · by_cases ht : idx.val = t₁
                  · have hidx : idx = ⟨t₁, by omega⟩ := Fin.ext ht; rw [hidx, heat] at hpw
                    rcases mem_insert.mp hpw with hat | hX
                    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hat ▸ mem_image_of_mem _ (mem_univ _)⟩)
                    · have hX' := mem_singleton.mp hX
                      have he_eq : e = (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).1 := by rw [← heJ_eq, ← hidx_eq, hidx]
                      rcases hw with rfl | rfl
                      · rcases hty with h | h
                        · exact (he_eq.symm ▸ h) ▸ mem_insert_self y _
                        · exfalso
                          have : E_exp.proj (E_exp.Bstar.v e) = X := by rw [he_eq, h]; exact hy_proj
                          exact hcross (hX'.trans this.symm)
                      · rcases hty with h | h
                        · exfalso
                          have : E_exp.proj (E_exp.Bstar.u e) = X := by rw [he_eq, h]; exact hy_proj
                          exact hcross (this.trans hX'.symm)
                        · exact (he_eq.symm ▸ h) ▸ mem_insert_self y _
                  · have h1 := heam ⟨idx.val - 1, by omega⟩ (by dsimp; omega)
                    have hidx : (⟨idx.val - 1 + 1, by omega⟩ : Fin (t₁ + 1)) = idx := Fin.ext (by dsimp; omega)
                    rw [hidx] at h1; rw [h1] at hpw
                    rcases mem_insert.mp hpw with h1' | h2'
                    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h1' ▸ mem_image_of_mem _ (mem_univ _)⟩)
                    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, mem_singleton.mp h2' ▸ mem_image_of_mem _ (mem_univ _)⟩)
              exact ⟨hcheck _ (Or.inl rfl), hcheck _ (Or.inr rfl)⟩
            rcases (mem_filter.mp heCut).2 with ⟨_, hv⟩ | ⟨hu, _⟩
            · exact hv hboth_S.2
            · exact hu hboth_S.1
          · rcases mem_image.mp heb_m with ⟨idx, _, hidx_eq⟩
            -- Neither endpoint of `e` lies in `S`!
            have hne_y : E_exp.Bstar.u e ≠ y ∧ E_exp.Bstar.v e ≠ y := by
              have hnotstar : e ∉ E_exp.Bstar.starAt y := by
                rw [hy_star3]
                simp only [mem_insert, mem_singleton, not_or]
                refine ⟨?_, ?_, ?_⟩
                · intro h
                  have hm : e_link ∈ E_exp.Bstar.edgesIn (E_exp.Bstar.fiber E_exp.proj X) :=
                    hfibX_eq.symm ▸ (he_link_eq ▸ mem_singleton_self e_link)
                  obtain ⟨hu1, hv1⟩ := (mem_filter.mp hm).2
                  rw [h] at hcross
                  exact hcross ((mem_filter.mp hu1).2.trans (mem_filter.mp hv1).2.symm)
                · intro h
                  have h2 : eb idx = ea ⟨0, by omega⟩ :=
                    hidx_eq.trans (E_exp.embedEdge.injective (Subtype.ext (heJ_eq.trans h)))
                  exact Finset.disjoint_left.mp hdisj_e
                    (mem_image_of_mem ea (mem_univ ⟨0, by omega⟩))
                    (h2 ▸ mem_image_of_mem eb (mem_univ idx))
                · intro h
                  have h2 : eb idx = ea ⟨t₁, by omega⟩ :=
                    hidx_eq.trans (E_exp.embedEdge.injective (Subtype.ext (heJ_eq.trans h)))
                  exact Finset.disjoint_left.mp hdisj_e
                    (mem_image_of_mem ea (mem_univ ⟨t₁, by omega⟩))
                    (h2 ▸ mem_image_of_mem eb (mem_univ idx))
              exact ⟨fun hu => hnotstar (mem_filter.mpr ⟨mem_univ _, Or.inl hu⟩),
                fun hv => hnotstar (mem_filter.mpr ⟨mem_univ _, Or.inr hv⟩)⟩
            have hneither_S : E_exp.Bstar.u e ∉ S ∧ E_exp.Bstar.v e ∉ S := by
              have hcheck : ∀ w : E_exp.Vstar, (w = E_exp.Bstar.u e ∨ w = E_exp.Bstar.v e) → w ∉ S := by
                intro w hw hm
                rcases mem_insert.mp hm with rfl | hm'
                · rcases hw with h | h <;> [exact hne_y.1 h.symm; exact hne_y.2 h.symm]
                · have hwa : E_exp.proj w ∈ Finset.univ.image a := (mem_filter.mp hm').2
                  have hpw : E_exp.proj w ∈ ({J.u (eb idx), J.v (eb idx)} : Finset P) := by
                    rw [hidx_eq]
                    rcases hw with rfl | rfl <;> [rw [huJ]; rw [hvJ]] <;> simp
                  have hneX : E_exp.proj w ≠ X := by
                    have : E_exp.proj w ∈ Vg.erase X := hun_v ▸ mem_union_left _ hwa
                    exact (mem_erase.mp this).1
                  have hwb : E_exp.proj w ∈ Finset.univ.image b := by
                    by_cases h0 : idx.val = 0
                    · have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0; rw [hidx, heb0] at hpw
                      rcases mem_insert.mp hpw with hX | hb0
                      · exact absurd hX hneX
                      · exact mem_singleton.mp hb0 ▸ mem_image_of_mem _ (mem_univ _)
                    · by_cases ht : idx.val = t₂
                      · have hidx : idx = ⟨t₂, by omega⟩ := Fin.ext ht; rw [hidx, hebt] at hpw
                        rcases mem_insert.mp hpw with hbt | hX
                        · exact hbt ▸ mem_image_of_mem _ (mem_univ _)
                        · exact absurd (mem_singleton.mp hX) hneX
                      · have h1 := hebm ⟨idx.val - 1, by omega⟩ (by dsimp; omega)
                        have hidx : (⟨idx.val - 1 + 1, by omega⟩ : Fin (t₂ + 1)) = idx := Fin.ext (by dsimp; omega)
                        rw [hidx] at h1; rw [h1] at hpw
                        rcases mem_insert.mp hpw with h1' | h2'
                        · exact h1' ▸ mem_image_of_mem _ (mem_univ _)
                        · exact mem_singleton.mp h2' ▸ mem_image_of_mem _ (mem_univ _)
                  exact Finset.disjoint_left.mp hdisj_v hwa hwb
              exact ⟨hcheck _ (Or.inl rfl), hcheck _ (Or.inr rfl)⟩
            rcases (mem_filter.mp heCut).2 with ⟨hu, _⟩ | ⟨_, hv⟩
            · exact hneither_S.1 hu
            · exact hneither_S.2 hv
        · -- `E_exp.proj (u e) = E_exp.proj (v e)`: since every light vertex has fiber size 1,
          -- both endpoints must be in `fiber proj X = {y₁, y₂}`, hence `e ∈ edgesIn {y₁, y₂} = {e_link}`!
          push Not at hcross
          have hfib_X : E_exp.proj (E_exp.Bstar.u e) = X := by
            by_contra hneX
            have hu_in : E_exp.proj (E_exp.Bstar.u e) ∈ Vg.erase X := by
              obtain ⟨huVg, _⟩ := (mem_filter.mp heIn).2
              exact mem_erase.mpr ⟨hneX, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp huVg).2⟩⟩
            have hcard1 : (E_exp.Bstar.fiber E_exp.proj (E_exp.proj (E_exp.Bstar.u e))).card = 1 := by
              rw [E_exp.fiber_card]
              have hd := hlights _ hu_in
              have hf := hdegF_light _ hu_in
              have hne0 : J.deg FJ (E_exp.proj (E_exp.Bstar.u e)) ≠ 0 := by omega
              simp only [hne0, ↓reduceIte]
              change (B.quotient π).deg Finset.univ (E_exp.proj (E_exp.Bstar.u e)) - 2 = 1
              rw [hd]
            obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hcard1
            have hu_eq : E_exp.Bstar.u e = w₀ := mem_singleton.mp (hw₀ ▸ mem_filter.mpr ⟨mem_univ _, rfl⟩)
            have hv_eq : E_exp.Bstar.v e = w₀ := mem_singleton.mp (hw₀ ▸ mem_filter.mpr ⟨mem_univ _, hcross.symm⟩)
            exact E_exp.Bstar.loopless e (hu_eq.trans hv_eq.symm)
          have hm : e ∈ E_exp.Bstar.edgesIn {y₁, y₂} := by
            rw [← hfibX_eq]
            exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hfib_X⟩,
              mem_filter.mpr ⟨mem_univ _, hcross.symm.trans hfib_X⟩⟩
          rw [he_link_eq] at hm; exact mem_singleton.mp hm
      have hbr2 := (E_exp.group_connected_and_bridgeless g).2.2 S ⟨y, mem_insert_self y _⟩ hS_ssub
      change 2 ≤ (E_exp.Bstar.edgesIn Vgstar ∩ E_exp.Bstar.edgesCut S).card at hbr2
      have hle1 : (E_exp.Bstar.edgesIn Vgstar ∩ E_exp.Bstar.edgesCut S).card ≤ 1 :=
        (card_le_card hcut_sub).trans (by simp)
      omega
    -- Now pick `x₁, x₂ ∈ {y₁, y₂}` so `ea 0` attaches to `x₁` and `ea t₁` attaches to `x₂`!
    -- Wait: we ALSO need `eb 0` and `eb t₂` to attach to opposite ends of `{x₁, x₂}`,
    -- which follows immediately from `cubic` (each of `x₁, x₂` has degree 3, using `e_link` + 1 `ea` + 1 `eb`)!
    -- Let's check: first show `ea 0` attaches to one of `y₁, y₂`, say `x₁`, and `ea t₁` attaches to the other `x₂`!
    have hea0_incX : J.u (ea ⟨0, by omega⟩) = X ∨ J.v (ea ⟨0, by omega⟩) = X := by
      have hm : X ∈ ({J.u (ea ⟨0, by omega⟩), J.v (ea ⟨0, by omega⟩)} : Finset P) := by rw [hea0]; simp
      simp only [mem_insert, mem_singleton] at hm; exact hm.imp Eq.symm Eq.symm
    have heat_incX : J.u (ea ⟨t₁, by omega⟩) = X ∨ J.v (ea ⟨t₁, by omega⟩) = X := by
      have hm : X ∈ ({J.u (ea ⟨t₁, by omega⟩), J.v (ea ⟨t₁, by omega⟩)} : Finset P) := by rw [heat]; simp
      simp only [mem_insert, mem_singleton] at hm; exact hm.imp Eq.symm Eq.symm
    have heb0_incX : J.u (eb ⟨0, by omega⟩) = X ∨ J.v (eb ⟨0, by omega⟩) = X := by
      have hm : X ∈ ({J.u (eb ⟨0, by omega⟩), J.v (eb ⟨0, by omega⟩)} : Finset P) := by rw [heb0]; simp
      simp only [mem_insert, mem_singleton] at hm; exact hm.imp Eq.symm Eq.symm
    have hebt_incX : J.u (eb ⟨t₂, by omega⟩) = X ∨ J.v (eb ⟨t₂, by omega⟩) = X := by
      have hm : X ∈ ({J.u (eb ⟨t₂, by omega⟩), J.v (eb ⟨t₂, by omega⟩)} : Finset P) := by rw [hebt]; simp
      simp only [mem_insert, mem_singleton] at hm; exact hm.imp Eq.symm Eq.symm
    -- Pick `x₁, x₂` depending on whether `ea 0` hits `y₁` or `y₂`:
    have hcases : ∃ x₁ x₂ : E_exp.Vstar, x₁ ≠ x₂ ∧ ({x₁, x₂} : Finset _) = {y₁, y₂} ∧
        (E_exp.Bstar.u (E_exp.embedEdge (ea ⟨0, by omega⟩)).1 = x₁ ∨
         E_exp.Bstar.v (E_exp.embedEdge (ea ⟨0, by omega⟩)).1 = x₁) ∧
        (E_exp.Bstar.u (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).1 = x₂ ∨
         E_exp.Bstar.v (E_exp.embedEdge (ea ⟨t₁, by omega⟩)).1 = x₂) := by
      rcases hinc_X_fib _ hea0_incX with h01 | h02
      · rcases hinc_X_fib _ heat_incX with ht1' | ht2'
        · exact absurd ⟨h01, ht1'⟩ (hsep_ends y₁ (by simp))
        · exact ⟨y₁, y₂, hy12, rfl, h01, ht2'⟩
      · rcases hinc_X_fib _ heat_incX with ht1' | ht2'
        · exact ⟨y₂, y₁, hy12.symm, Finset.pair_comm _ _, h02, ht1'⟩
        · exact absurd ⟨h02, ht2'⟩ (hsep_ends y₂ (by simp))
    obtain ⟨x₁, x₂, hx12, hpair_x, h0x1, htx2⟩ := hcases
    -- By symmetry / degree-3 counting at `x₁` and `x₂`, `eb 0` and `eb t₂` cannot BOTH hit `x₁` or BOTH hit `x₂`!
    -- Indeed, `x₁` has degree 3 and already uses `e_link` and `ea 0`, so at most ONE of `eb 0, eb t₂` can hit `x₁`!
    -- Wait: let's prove that cleanly in 8 lines (need `eb 0 ≠ eb t₂` and `Disjoint ea eb`)!
    refine ⟨x₁, x₂, e_link, hx12, hfibX_eq.trans hpair_x.symm, hpair_x.symm ▸ he_link_eq,
      he_link_ends.trans hpair_x.symm, h0x1, htx2, ?_⟩
    -- Neither `x₁` nor `x₂` can receive BOTH `eb 0` and `eb t₂` (since each has degree 3 and already uses `e_link` and an `ea` edge)!
    have hlink_ne_emb : ∀ e : B.Crossing π, e_link ≠ (E_exp.embedEdge e).1 := by
      intro e h; have h1 := (E_exp.embedEdge e).2; rw [← h] at h1
      have hm : e_link ∈ E_exp.Bstar.edgesIn (E_exp.Bstar.fiber E_exp.proj X) :=
        hfibX_eq.symm ▸ (he_link_eq ▸ mem_singleton_self e_link)
      obtain ⟨hu1, hv1⟩ := (mem_filter.mp hm).2
      exact h1 ((mem_filter.mp hu1).2.trans (mem_filter.mp hv1).2.symm)
    have hno_both_b : ∀ (y : E_exp.Vstar) (ea_e : B.Crossing π),
        y ∈ ({x₁, x₂} : Finset E_exp.Vstar) → ea_e ∈ Finset.univ.image ea →
        (E_exp.Bstar.u (E_exp.embedEdge ea_e).1 = y ∨ E_exp.Bstar.v (E_exp.embedEdge ea_e).1 = y) →
        ¬ ((E_exp.Bstar.u (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 = y ∨
            E_exp.Bstar.v (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 = y) ∧
           (E_exp.Bstar.u (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 = y ∨
            E_exp.Bstar.v (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 = y)) := by
      intro y ea_e hy hea_m hea_y ⟨hb0y, hbty⟩
      let S4 : Finset E_exp.Estar := {e_link, (E_exp.embedEdge ea_e).1,
        (E_exp.embedEdge (eb ⟨0, by omega⟩)).1, (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1}
      have hsub : S4 ⊆ E_exp.Bstar.starAt y := by
        intro e he; simp only [S4, mem_insert, mem_singleton] at he
        rcases he with he | rfl | rfl | rfl
        · rw [he]
          have hm : y ∈ ({E_exp.Bstar.u e_link, E_exp.Bstar.v e_link} : Finset _) :=
            (he_link_ends.trans hpair_x.symm).symm ▸ hy
          simp only [mem_insert, mem_singleton] at hm
          exact mem_filter.mpr ⟨mem_univ _, hm.imp Eq.symm Eq.symm⟩
        · exact mem_filter.mpr ⟨mem_univ _, hea_y⟩
        · exact mem_filter.mpr ⟨mem_univ _, hb0y⟩
        · exact mem_filter.mpr ⟨mem_univ _, hbty⟩
      have hn12 : e_link ≠ (E_exp.embedEdge ea_e).1 := hlink_ne_emb ea_e
      have hn13 : e_link ≠ (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 := hlink_ne_emb _
      have hn14 : e_link ≠ (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 := hlink_ne_emb _
      have hn23 : (E_exp.embedEdge ea_e).1 ≠ (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 := fun h =>
        Finset.disjoint_left.mp hdisj_e hea_m
          ((E_exp.embedEdge.injective (Subtype.ext h)) ▸ mem_image_of_mem _ (mem_univ _))
      have hn24 : (E_exp.embedEdge ea_e).1 ≠ (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 := fun h =>
        Finset.disjoint_left.mp hdisj_e hea_m
          ((E_exp.embedEdge.injective (Subtype.ext h)) ▸ mem_image_of_mem _ (mem_univ _))
      have hn34 : (E_exp.embedEdge (eb ⟨0, by omega⟩)).1 ≠ (E_exp.embedEdge (eb ⟨t₂, by omega⟩)).1 := fun h => by
        have h2 := congrArg Fin.val (heb_inj (E_exp.embedEdge.injective (Subtype.ext h)))
        dsimp only at h2; omega
      have hcard4 : S4.card = 4 := by
        dsimp only [S4]
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hn12, hn13, hn14⟩),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hn23, hn24⟩),
          card_pair hn34]
      have hle3 : S4.card ≤ 3 := (card_le_card hsub).trans (by rw [E_exp.Bstar.card_starAt y, E_exp.cubic y])
      omega
    have hinc_x12 : ∀ e : B.Crossing π, (J.u e = X ∨ J.v e = X) →
        (E_exp.Bstar.u (E_exp.embedEdge e).1 = x₁ ∨ E_exp.Bstar.v (E_exp.embedEdge e).1 = x₁) ∨
        (E_exp.Bstar.u (E_exp.embedEdge e).1 = x₂ ∨ E_exp.Bstar.v (E_exp.embedEdge e).1 = x₂) := by
      intro e hinc
      have hfib : E_exp.Bstar.fiber E_exp.proj X = {x₁, x₂} := hfibX_eq.trans hpair_x.symm
      rcases hinc with hu | hv
      · have hm : E_exp.Bstar.u (E_exp.embedEdge e).1 ∈ ({x₁, x₂} : Finset _) :=
          hfib ▸ mem_filter.mpr ⟨mem_univ _, (E_exp.embed_u e).trans hu⟩
        rcases mem_insert.mp hm with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl (mem_singleton.mp h2))
      · have hm : E_exp.Bstar.v (E_exp.embedEdge e).1 ∈ ({x₁, x₂} : Finset _) :=
          hfib ▸ mem_filter.mpr ⟨mem_univ _, (E_exp.embed_v e).trans hv⟩
        rcases mem_insert.mp hm with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr (mem_singleton.mp h2))
    rcases hinc_x12 _ heb0_incX with hb01 | hb02
    · rcases hinc_x12 _ hebt_incX with hbt1 | hbt2
      · exact absurd ⟨hb01, hbt1⟩ (hno_both_b x₁ (ea ⟨0, by omega⟩) (by simp) (mem_image_of_mem _ (mem_univ _)) h0x1)
      · exact Or.inl ⟨hb01, hbt2⟩
    · rcases hinc_x12 _ hebt_incX with hbt1 | hbt2
      · exact Or.inr ⟨hb02, hbt1⟩
      · exact absurd ⟨hb02, hbt2⟩ (hno_both_b x₂ (ea ⟨t₁, by omega⟩) (by simp) (mem_image_of_mem _ (mem_univ _)) htx2)
  -- Finally, order `(t₁₀, t₂₀)` so `t₁ ≤ t₂`!
  refine ⟨hno_ret1, hsubFJ, hcut_eq, ?_⟩
  by_cases hle : t₁₀ ≤ t₂₀
  · refine ⟨t₁₀, t₂₀, by omega, a₀, b₀, ea₀, eb₀, ha₀_inj, hb₀_inj, hdisj_ab, hunion_eq,
      hea₀_inj, heb₀_inj, hdisj_eab, hedges_eq, hea₀_0, hea₀_mid, hea₀_last, heb₀_0, heb₀_mid, heb₀_last,
      hpart4 t₁₀ t₂₀ ht₁₀_ge2 ht₂₀_ge2 a₀ b₀ ea₀ eb₀ hea₀_inj heb₀_inj hdisj_ab hunion_eq hdisj_eab hedges_eq
        hea₀_0 hea₀_mid hea₀_last heb₀_0 heb₀_mid heb₀_last⟩
  · refine ⟨t₂₀, t₁₀, by omega, b₀, a₀, eb₀, ea₀, hb₀_inj, ha₀_inj, hdisj_ab.symm,
      (union_comm _ _).trans hunion_eq, heb₀_inj, hea₀_inj, hdisj_eab.symm,
      (union_comm _ _).trans hedges_eq, heb₀_0, heb₀_mid, heb₀_last, hea₀_0, hea₀_mid, hea₀_last,
      hpart4 t₂₀ t₁₀ ht₂₀_ge2 ht₁₀_ge2 b₀ a₀ eb₀ ea₀ heb₀_inj hea₀_inj hdisj_ab.symm
        ((union_comm _ _).trans hunion_eq) hdisj_eab.symm ((union_comm _ _).trans hedges_eq)
        heb₀_0 heb₀_mid heb₀_last hea₀_0 hea₀_mid hea₀_last⟩

end GroupStructure

end CubicTSP.GroupExpansion
