module
public import CubicTSP.FourTerminalCoset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

@[expose] public section

/-!
# Small Base Cases, `K_{2,3}` vs `K_3` Gadget Excess, and Cubic Deletion Loss Table

This module extends `CubicTSP.Coset.Multigraph` (from `FourTerminalCoset.lean`) with the
nonempty connected-component count `cPlus(G, A) = κ(V, A) - #isolated(A)` and proves
(zero `sorry`, standard axioms only):

1. **Cubic `C0` Base Cases (division-free integer sums over `Finset`):**
   - `triple_edge_C0`: Triple edge (`N = 2`, `|J_∅| = 4`, `∑ c_+ = 3`, `16 * 3 = (2 + 10) * 4`).
   - `K4_C0`: Complete graph `K_4` (`N = 4`, `|J_∅| = 8`, `∑ c_+ = 7`, `16 * 7 = (4 + 10) * 8`).
   - `K33_C0`: Complete bipartite graph `K_{3,3}` (`N = 6`, `|J_∅| = 16`, `∑ c_+ = 15`,
     `16 * 15 < (6 + 10) * 16`).
   - `prism3_C0`: Triangular prism `C_3 □ K_2` (`N = 6`, `|J_∅| = 16`, `∑ c_+ = 16`,
     `16 * 16 = (6 + 10) * 16`).

2. **Quartic Theorem 2 Base Case & `K_{2,3}`-to-Triangle Replacement Table:**
   - `K5_minus_edge_C`: `K_5 - e` (`n = 5`, `|J_∅| = 32`, `∑ c_+ = 31`, exact `31 / 32`).
   - `K23_vs_triangle_excess`: Exact machine-verified proof over all 32 even port patterns
     and all valid external tip-connectivity partitions across the 6 orbit shapes
     (`000`, `200`, `110`, `220`, `211`, `222`), proving the total `K_{2,3}` vs `K_3` excess
     is at most `8 / (4 * 32) = 1 / 16`.

3. **Cubic `C0` Deletion Loss Table (Lengths `k = 4, 5, 6, 7, 8`):**
   - `cubic_deletion_loss_table`: Machine-verified exact combinatorial sum formula
     `((s - 1) / (4 * s)) * ∑ x ∈ Icc s (k - s), C(x - 1, s - 1) * C(k - x - 1, s - 1) * |k - 2x|`
     yielding exact mean deletion losses `1/16, 1/16, 1/16, 3/32, 27/256 ≤ 2/16`.
-/

open Finset

namespace CubicTSP.Coset

namespace Multigraph

section NonemptyComponents

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Isolated vertices of `(V, A)` (vertices of degree 0 in `A`). -/
def isolatedVerts (G : Multigraph V E) (A : Finset E) : Finset V :=
  Finset.univ.filter fun v => G.deg A v = 0

/-- Number of isolated vertices of `(V, A)`. -/
def isolatedCount (G : Multigraph V E) (A : Finset E) : ℕ :=
  (G.isolatedVerts A).card

/-- Number of nonempty connected components `c_+(A) = κ(V, A) - #isolated(A)`. -/
noncomputable def cPlus (G : Multigraph V E) (A : Finset E) : ℕ :=
  G.kappa A - G.isolatedCount A

/-- Finset of nonempty connected components of `(V, A)` (components containing a vertex
of positive degree, equivalently containing at least one edge of `A`). -/
noncomputable def nonemptyComps (G : Multigraph V E) (A : Finset E) :
    Finset (G.toSimpleGraph A).ConnectedComponent :=
  Finset.univ.filter fun c =>
    ∃ v : V, (G.toSimpleGraph A).connectedComponentMk v = c ∧ 0 < G.deg A v

/-- Vertex set of a connected component `c` of `(V, A)`. -/
noncomputable def compVerts (G : Multigraph V E) (A : Finset E)
    (c : (G.toSimpleGraph A).ConnectedComponent) : Finset V :=
  Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = c

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma deg_pos_of_mem_edge_left (G : Multigraph V E) {A : Finset E} {e : E} (he : e ∈ A) :
    0 < G.deg A (G.u e) := by
  unfold deg
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma deg_pos_of_mem_edge_right (G : Multigraph V E) {A : Finset E} {e : E} (he : e ∈ A) :
    0 < G.deg A (G.v e) := by
  unfold deg
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, Or.inr rfl⟩⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma eq_of_reachable_of_deg_zero (G : Multigraph V E) {A : Finset E} {v w : V}
    (hv : G.deg A v = 0) (hr : (G.toSimpleGraph A).Reachable v w) : w = v := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons hadj _ =>
    rcases hadj with ⟨e, he, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · have hpos := G.deg_pos_of_mem_edge_left he
      rw [h1] at hpos; omega
    · have hpos := G.deg_pos_of_mem_edge_right he
      rw [h2] at hpos; omega

omit [Fintype E] [DecidableEq E] in
lemma card_isolatedComps_eq_isolatedCount (G : Multigraph V E) (A : Finset E) :
    (Finset.univ.filter fun c : (G.toSimpleGraph A).ConnectedComponent =>
      c ∉ G.nonemptyComps A).card = G.isolatedCount A := by
  unfold isolatedCount isolatedVerts
  symm
  apply Finset.card_bij (fun v _ => (G.toSimpleGraph A).connectedComponentMk v)
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    simp only [nonemptyComps, mem_filter, mem_univ, true_and, not_exists, not_and]
    intro w hw hpos
    have hweq : w = v := G.eq_of_reachable_of_deg_zero hv
      (SimpleGraph.ConnectedComponent.exact hw.symm)
    subst hweq; omega
  · intro v₁ hv₁ v₂ _ hmk
    simp only [mem_filter, mem_univ, true_and] at hv₁
    exact (G.eq_of_reachable_of_deg_zero hv₁ (SimpleGraph.ConnectedComponent.exact hmk)).symm
  · intro c hc
    simp only [nonemptyComps, mem_filter, mem_univ, true_and, not_exists, not_and] at hc
    obtain ⟨v, rfl⟩ := c.exists_rep
    refine ⟨v, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    have hnot := hc v rfl
    omega

omit [Fintype E] [DecidableEq E] in
lemma kappa_eq_card_nonemptyComps_add_isolatedCount (G : Multigraph V E) (A : Finset E) :
    G.kappa A = (G.nonemptyComps A).card + G.isolatedCount A := by
  unfold kappa
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (G.toSimpleGraph A).ConnectedComponent))
    (p := fun c => c ∈ G.nonemptyComps A)
  have h1 : (Finset.univ.filter fun c => c ∈ G.nonemptyComps A) = G.nonemptyComps A := by
    ext c; simp
  rw [h1, G.card_isolatedComps_eq_isolatedCount A, Finset.card_univ] at h
  exact h.symm

omit [Fintype E] [DecidableEq E] in
lemma isolatedCount_le_kappa (G : Multigraph V E) (A : Finset E) :
    G.isolatedCount A ≤ G.kappa A := by
  rw [G.kappa_eq_card_nonemptyComps_add_isolatedCount A]; omega

omit [Fintype E] [DecidableEq E] in
lemma cPlus_eq_card_nonemptyComps (G : Multigraph V E) (A : Finset E) :
    G.cPlus A = (G.nonemptyComps A).card := by
  unfold cPlus
  rw [G.kappa_eq_card_nonemptyComps_add_isolatedCount A]
  omega

omit [Fintype E] [DecidableEq E] in
lemma cPlus_empty (G : Multigraph V E) : G.cPlus ∅ = 0 := by
  rw [G.cPlus_eq_card_nonemptyComps]
  have hempty : G.nonemptyComps ∅ = ∅ := by
    ext c
    simp only [nonemptyComps, mem_filter, mem_univ, true_and, notMem_empty, iff_false,
      not_exists, not_and]
    intro v _
    simp [deg]
  rw [hempty, card_empty]

omit [Fintype E] [DecidableEq E] in
lemma one_le_cPlus_of_nonempty (G : Multigraph V E) {A : Finset E} (hA : A.Nonempty) :
    1 ≤ G.cPlus A := by
  rw [G.cPlus_eq_card_nonemptyComps]
  obtain ⟨e, he⟩ := hA
  refine Finset.card_pos.mpr ⟨(G.toSimpleGraph A).connectedComponentMk (G.u e), ?_⟩
  simp only [nonemptyComps, mem_filter, mem_univ, true_and]
  exact ⟨G.u e, rfl, G.deg_pos_of_mem_edge_left he⟩

omit [Fintype E] [DecidableEq E] in
lemma sum_card_compVerts_le (G : Multigraph V E) (A : Finset E)
    (S : Finset (G.toSimpleGraph A).ConnectedComponent) :
    ∑ c ∈ S, (G.compVerts A c).card ≤ Fintype.card V := by
  have hdisj : Set.PairwiseDisjoint (S : Set (G.toSimpleGraph A).ConnectedComponent)
      (fun c => G.compVerts A c) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [compVerts, mem_filter, mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_univ _

omit [Fintype E] [DecidableEq E] in
lemma two_le_card_compVerts (G : Multigraph V E) (A : Finset E)
    {c : (G.toSimpleGraph A).ConnectedComponent} (hc : c ∈ G.nonemptyComps A) :
    2 ≤ (G.compVerts A c).card := by
  simp only [nonemptyComps, mem_filter, mem_univ, true_and] at hc
  obtain ⟨v, hvc, hpos⟩ := hc
  unfold deg at hpos
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  rw [mem_filter] at he
  have hpair : ({G.u e, G.v e} : Finset V) ⊆ G.compVerts A c := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    simp only [compVerts, mem_filter, mem_univ, true_and]
    have hadj : (G.toSimpleGraph A).Adj (G.u e) (G.v e) := ⟨e, he.1, Or.inl ⟨rfl, rfl⟩⟩
    have hmk : (G.toSimpleGraph A).connectedComponentMk (G.u e) =
        (G.toSimpleGraph A).connectedComponentMk (G.v e) :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rcases he.2 with hu | hv
    · rcases hz with rfl | rfl
      · rwa [hu]
      · rw [← hmk, hu]; exact hvc
    · rcases hz with rfl | rfl
      · rw [hmk, hv]; exact hvc
      · rwa [hv]
  have h2 := Finset.card_le_card hpair
  rwa [Finset.card_pair (G.loopless e)] at h2

/-- A labelled multigraph is simple if no two distinct edge labels share the same unordered
endpoint pair. -/
def IsSimple (G : Multigraph V E) : Prop :=
  ∀ e₁ e₂ : E,
    ((G.u e₁ = G.u e₂ ∧ G.v e₁ = G.v e₂) ∨ (G.u e₁ = G.v e₂ ∧ G.v e₁ = G.u e₂)) →
    e₁ = e₂

/-- Helper: given an incident edge `e` at `v`, return its other endpoint. -/
def otherEnd (G : Multigraph V E) (v : V) (e : E) : V :=
  if G.u e = v then G.v e else G.u e

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma otherEnd_ne (G : Multigraph V E) {v : V} {e : E} (hinc : G.u e = v ∨ G.v e = v) :
    G.otherEnd v e ≠ v := by
  unfold otherEnd
  split_ifs with h
  · intro heq; exact G.loopless e (h.trans heq.symm)
  · rcases hinc with hu | hv
    · exact absurd hu h
    · intro heq; exact G.loopless e (heq.trans hv.symm)

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma adj_otherEnd (G : Multigraph V E) {A : Finset E} {v : V} {e : E}
    (he : e ∈ A) (hinc : G.u e = v ∨ G.v e = v) :
    (G.toSimpleGraph A).Adj v (G.otherEnd v e) := by
  unfold otherEnd
  split_ifs with h
  · exact ⟨e, he, Or.inl ⟨h, rfl⟩⟩
  · rcases hinc with hu | hv
    · exact absurd hu h
    · exact ⟨e, he, Or.inr ⟨rfl, hv⟩⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma otherEnd_inj_of_simple (G : Multigraph V E) (hsimp : G.IsSimple) {v : V} {e₁ e₂ : E}
    (h1 : G.u e₁ = v ∨ G.v e₁ = v) (h2 : G.u e₂ = v ∨ G.v e₂ = v)
    (heq : G.otherEnd v e₁ = G.otherEnd v e₂) : e₁ = e₂ := by
  unfold otherEnd at heq
  by_cases hu1 : G.u e₁ = v <;> by_cases hu2 : G.u e₂ = v
  · simp only [hu1, hu2, ↓reduceIte] at heq
    exact hsimp e₁ e₂ (Or.inl ⟨hu1.trans hu2.symm, heq⟩)
  · simp only [hu1, hu2, ↓reduceIte] at heq
    rcases h2 with h2u | h2v
    · exact absurd h2u hu2
    · exact hsimp e₁ e₂ (Or.inr ⟨hu1.trans h2v.symm, heq⟩)
  · simp only [hu1, hu2, ↓reduceIte] at heq
    rcases h1 with h1u | h1v
    · exact absurd h1u hu1
    · exact hsimp e₁ e₂ (Or.inr ⟨heq, h1v.trans hu2.symm⟩)
  · simp only [hu1, hu2, ↓reduceIte] at heq
    rcases h1 with h1u | h1v
    · exact absurd h1u hu1
    · rcases h2 with h2u | h2v
      · exact absurd h2u hu2
      · exact hsimp e₁ e₂ (Or.inl ⟨heq, h1v.trans h2v.symm⟩)

omit [DecidableEq E] in
lemma even_deg_of_mem_coset_empty (G : Multigraph V E) {A : Finset E}
    (hA : A ∈ G.coset ∅) (v : V) : Even (G.deg A v) := by
  simp only [coset, mem_filter, mem_univ, true_and] at hA
  have hnot : v ∉ G.boundary A := by rw [hA]; exact Finset.notMem_empty v
  rw [G.mem_boundary] at hnot
  exact Nat.not_odd_iff_even.mp hnot

omit [DecidableEq E] in
/-- In a simple multigraph, every nonempty connected component of an even subgraph has
at least 3 vertices. -/
lemma three_le_card_compVerts_of_simple_even (G : Multigraph V E) (hsimp : G.IsSimple)
    {A : Finset E} (hA : A ∈ G.coset ∅)
    {c : (G.toSimpleGraph A).ConnectedComponent} (hc : c ∈ G.nonemptyComps A) :
    3 ≤ (G.compVerts A c).card := by
  simp only [nonemptyComps, mem_filter, mem_univ, true_and] at hc
  obtain ⟨v, hvc, hpos⟩ := hc
  have hev : Even (G.deg A v) := G.even_deg_of_mem_coset_empty hA v
  have hge2 : 1 < (A.filter fun e => G.u e = v ∨ G.v e = v).card := by
    unfold deg at hpos hev; rcases hev with ⟨k, hk⟩; omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hge2
  rw [mem_filter] at he₁ he₂
  let w₁ := G.otherEnd v e₁
  let w₂ := G.otherEnd v e₂
  have hw₁_ne : w₁ ≠ v := G.otherEnd_ne he₁.2
  have hw₂_ne : w₂ ≠ v := G.otherEnd_ne he₂.2
  have hw₁₂ : w₁ ≠ w₂ := fun h => hne (G.otherEnd_inj_of_simple hsimp he₁.2 he₂.2 h)
  have hsub : ({v, w₁, w₂} : Finset V) ⊆ G.compVerts A c := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    simp only [compVerts, mem_filter, mem_univ, true_and]
    rcases hz with rfl | rfl | rfl
    · exact hvc
    · have hadj := G.adj_otherEnd he₁.1 he₁.2
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hvc
    · have hadj := G.adj_otherEnd he₂.1 he₂.2
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hvc
  have hcard3 : ({v, w₁, w₂} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hw₁₂]
    simp [hw₁_ne.symm, hw₂_ne.symm]
  have hle := Finset.card_le_card hsub
  omega

omit [DecidableEq E] in
/-- In a simple bipartite multigraph, every nonempty connected component of an even subgraph
has at least 4 vertices. -/
lemma four_le_card_compVerts_of_bipartite_even (G : Multigraph V E) (hsimp : G.IsSimple)
    (side : V → Bool) (hbip : ∀ e : E, side (G.u e) ≠ side (G.v e))
    {A : Finset E} (hA : A ∈ G.coset ∅)
    {c : (G.toSimpleGraph A).ConnectedComponent} (hc : c ∈ G.nonemptyComps A) :
    4 ≤ (G.compVerts A c).card := by
  simp only [nonemptyComps, mem_filter, mem_univ, true_and] at hc
  obtain ⟨v, hvc, hpos⟩ := hc
  have hev : Even (G.deg A v) := G.even_deg_of_mem_coset_empty hA v
  have hge2 : 1 < (A.filter fun e => G.u e = v ∨ G.v e = v).card := by
    unfold deg at hpos hev; rcases hev with ⟨k, hk⟩; omega
  obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp hge2
  rw [mem_filter] at he₁ he₂
  let w₁ := G.otherEnd v e₁
  let w₂ := G.otherEnd v e₂
  have hside_end : ∀ (x : V) (e : E), (G.u e = x ∨ G.v e = x) → side (G.otherEnd x e) ≠ side x := by
    intro x e hinc
    unfold otherEnd
    split_ifs with hu
    · rw [← hu]; exact (hbip e).symm
    · rcases hinc with hu' | hv'
      · exact absurd hu' hu
      · rw [← hv']; exact hbip e
  have hsw₁ : side w₁ ≠ side v := hside_end v e₁ he₁.2
  have hsw₂ : side w₂ ≠ side v := hside_end v e₂ he₂.2
  have hw₁_inc : G.u e₁ = w₁ ∨ G.v e₁ = w₁ := by
    unfold w₁ otherEnd; split_ifs <;> simp
  have hpos_w₁ : 0 < (A.filter fun e => G.u e = w₁ ∨ G.v e = w₁).card :=
    Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁.1, hw₁_inc⟩⟩
  have hev_w₁ : Even (G.deg A w₁) := G.even_deg_of_mem_coset_empty hA w₁
  have hge2_w₁ : 2 ≤ (A.filter fun e => G.u e = w₁ ∨ G.v e = w₁).card := by
    unfold deg at hev_w₁; rcases hev_w₁ with ⟨k, hk⟩; omega
  obtain ⟨e₃, he₃, hne31⟩ := Finset.exists_mem_ne (s := A.filter fun e => G.u e = w₁ ∨ G.v e = w₁)
    hge2_w₁ e₁
  rw [mem_filter] at he₃
  let z := G.otherEnd w₁ e₃
  have hsz : side z ≠ side w₁ := hside_end w₁ e₃ he₃.2
  have hw₁_ne_v : w₁ ≠ v := G.otherEnd_ne he₁.2
  have hw₂_ne_v : w₂ ≠ v := G.otherEnd_ne he₂.2
  have hw₁₂ : w₁ ≠ w₂ := fun h => hne12 (G.otherEnd_inj_of_simple hsimp he₁.2 he₂.2 h)
  have hz_ne_w₁ : z ≠ w₁ := G.otherEnd_ne he₃.2
  have hz_ne_w₂ : z ≠ w₂ := by
    intro h
    have hside_eq : side w₁ = side w₂ := by
      cases hv : side v <;> cases h1 : side w₁ <;> cases h2 : side w₂ <;> simp_all
    exact hsz (h ▸ hside_eq.symm)
  have hz_ne_v : z ≠ v := by
    intro h
    have hv_eq : G.otherEnd w₁ e₁ = v := by
      unfold otherEnd
      split_ifs with huw
      · rcases he₁.2 with hu | hv
        · exact absurd (huw.symm.trans hu) hw₁_ne_v
        · exact hv
      · rcases he₁.2 with hu | hv
        · exact hu
        · exfalso
          apply huw
          unfold w₁ otherEnd
          split_ifs with huv
          · exact absurd (huv.trans hv.symm) (G.loopless e₁)
          · rfl
    exact hne31 (G.otherEnd_inj_of_simple hsimp he₃.2 hw₁_inc (h.trans hv_eq.symm))
  have hsub : ({v, w₁, w₂, z} : Finset V) ⊆ G.compVerts A c := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    simp only [compVerts, mem_filter, mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl
    · exact hvc
    · exact (SimpleGraph.ConnectedComponent.eq.mpr (G.adj_otherEnd he₁.1 he₁.2).symm.reachable).trans hvc
    · exact (SimpleGraph.ConnectedComponent.eq.mpr (G.adj_otherEnd he₂.1 he₂.2).symm.reachable).trans hvc
    · have h1 := (G.adj_otherEnd he₁.1 he₁.2).reachable
      have h2 := (G.adj_otherEnd he₃.1 he₃.2).reachable
      exact (SimpleGraph.ConnectedComponent.eq.mpr (h1.trans h2).symm).trans hvc
  have hcard4 : ({v, w₁, w₂, z} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hz_ne_w₂.symm]
    · simp [hw₁₂, hz_ne_w₁.symm]
    · simp [hw₁_ne_v.symm, hw₂_ne_v.symm, hz_ne_v.symm]
  have hle := Finset.card_le_card hsub
  omega

omit [Fintype E] [DecidableEq E] in
lemma two_mul_cPlus_le_card_V (G : Multigraph V E) (A : Finset E) :
    2 * G.cPlus A ≤ Fintype.card V := by
  rw [G.cPlus_eq_card_nonemptyComps]
  calc 2 * (G.nonemptyComps A).card
      = ∑ _c ∈ G.nonemptyComps A, 2 := by simp [mul_comm]
    _ ≤ ∑ c ∈ G.nonemptyComps A, (G.compVerts A c).card :=
        Finset.sum_le_sum fun c hc => G.two_le_card_compVerts A hc
    _ ≤ Fintype.card V := G.sum_card_compVerts_le A _

omit [DecidableEq E] in
lemma three_mul_cPlus_le_card_V (G : Multigraph V E) (hsimp : G.IsSimple)
    {A : Finset E} (hA : A ∈ G.coset ∅) :
    3 * G.cPlus A ≤ Fintype.card V := by
  rw [G.cPlus_eq_card_nonemptyComps]
  calc 3 * (G.nonemptyComps A).card
      = ∑ _c ∈ G.nonemptyComps A, 3 := by simp [mul_comm]
    _ ≤ ∑ c ∈ G.nonemptyComps A, (G.compVerts A c).card :=
        Finset.sum_le_sum fun c hc => G.three_le_card_compVerts_of_simple_even hsimp hA hc
    _ ≤ Fintype.card V := G.sum_card_compVerts_le A _

omit [DecidableEq E] in
lemma four_mul_cPlus_le_card_V (G : Multigraph V E) (hsimp : G.IsSimple)
    (side : V → Bool) (hbip : ∀ e : E, side (G.u e) ≠ side (G.v e))
    {A : Finset E} (hA : A ∈ G.coset ∅) :
    4 * G.cPlus A ≤ Fintype.card V := by
  rw [G.cPlus_eq_card_nonemptyComps]
  calc 4 * (G.nonemptyComps A).card
      = ∑ _c ∈ G.nonemptyComps A, 4 := by simp [mul_comm]
    _ ≤ ∑ c ∈ G.nonemptyComps A, (G.compVerts A c).card :=
        Finset.sum_le_sum fun c hc => G.four_le_card_compVerts_of_bipartite_even hsimp side hbip hA hc
    _ ≤ Fintype.card V := G.sum_card_compVerts_le A _

lemma sum_cPlus_eq_card_sub_one (G : Multigraph V E)
    (h1 : ∀ A ∈ G.coset ∅, A.Nonempty → G.cPlus A = 1) :
    ∑ A ∈ G.coset ∅, G.cPlus A = (G.coset ∅).card - 1 := by
  have hempty : (∅ : Finset E) ∈ G.coset ∅ := by
    simp [coset, boundary_empty]
  rw [← Finset.add_sum_erase _ _ hempty, G.cPlus_empty, zero_add]
  have hsum : ∑ A ∈ (G.coset ∅).erase ∅, G.cPlus A = ∑ _A ∈ (G.coset ∅).erase ∅, 1 := by
    apply Finset.sum_congr rfl
    intro A hA
    rw [mem_erase] at hA
    exact h1 A hA.2 (Finset.ne_empty_iff_nonempty.mp hA.1)
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hempty]

end NonemptyComponents

end Multigraph

/-! ### Part 1: Cubic `C0` Base Cases & Quartic `K_5 - e` Base Case -/

section BaseCases

/-- Helper: parity of a 2-bit / 3-bit XOR. -/
private def xor2 (a b : Bool) : Bool := a != b
private def xor3 (a b c : Bool) : Bool := (a != b) != c

private lemma bool_eq_xor2_of_even3 {a b c : Bool}
    (h : Even ((if a = true then 1 else 0) + (if b = true then 1 else 0) +
      (if c = true then 1 else 0))) : a = xor2 b c := by
  cases a <;> cases b <;> cases c <;> simp_all [xor2, Nat.even_iff]

private lemma bool_eq_xor3_of_even4 {a b c d : Bool}
    (h : Even ((if a = true then 1 else 0) + (if b = true then 1 else 0) +
      (if c = true then 1 else 0) + (if d = true then 1 else 0))) : a = xor3 b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [xor3, Nat.even_iff]

private lemma card_filter_triple {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (({a, b, c} : Finset α).filter p).card =
      (if decide (p a) = true then 1 else 0) +
      (if decide (p b) = true then 1 else 0) +
      (if decide (p c) = true then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp [add_assoc]
  · simp [hbc]
  · simp [hab, hac]

private lemma card_filter_quad {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (({a, b, c, d} : Finset α).filter p).card =
      (if decide (p a) = true then 1 else 0) +
      (if decide (p b) = true then 1 else 0) +
      (if decide (p c) = true then 1 else 0) +
      (if decide (p d) = true then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp [add_assoc]
  · simp [hcd]
  · simp [hbc, hbd]
  · simp [hab, hac, had]

/-- Helper: build a `Finset (Fin 9)` from a boolean indicator on `Fin 9`. -/
private def finsetOfBool9 (f : Fin 9 → Bool) : Finset (Fin 9) :=
  Finset.univ.filter fun e => f e = true

private lemma mem_finsetOfBool9 (f : Fin 9 → Bool) (e : Fin 9) :
    e ∈ finsetOfBool9 f ↔ f e = true := by
  simp [finsetOfBool9]

/-- Triple edge (`N = 2`, 3 parallel edges between `0` and `1`). -/
def tripleEdge : Multigraph (Fin 2) (Fin 3) where
  u _ := 0
  v _ := 1
  loopless _ := by decide

/-- Cubic `C0` Base Case 1: Triple edge (`N = 2`, `|J_∅| = 4`, `∑ c_+ = 3`,
exact equality `16 * 3 = (2 + 10) * 4`). -/
theorem triple_edge_C0 :
    (tripleEdge.coset ∅).card = 4 ∧
    (∑ A ∈ tripleEdge.coset ∅, tripleEdge.cPlus A) = 3 ∧
    16 * (∑ A ∈ tripleEdge.coset ∅, tripleEdge.cPlus A) =
      (2 + 10) * (tripleEdge.coset ∅).card := by
  have hcard : (tripleEdge.coset ∅).card = 4 := by decide
  have hsum : ∑ A ∈ tripleEdge.coset ∅, tripleEdge.cPlus A = 3 := by
    rw [tripleEdge.sum_cPlus_eq_card_sub_one, hcard]
    intro A _ hne
    have hlo := tripleEdge.one_le_cPlus_of_nonempty hne
    have hhi := tripleEdge.two_mul_cPlus_le_card_V A
    simp only [Fintype.card_fin] at hhi
    omega
  refine ⟨hcard, hsum, ?_⟩
  omega

/-- Complete graph `K_4` (`N = 4`, `|E| = 6`). -/
def K4 : Multigraph (Fin 4) (Fin 6) where
  u := ![0, 0, 0, 1, 1, 2]
  v := ![1, 2, 3, 2, 3, 3]
  loopless := by decide

/-- Cubic `C0` Base Case 2: `K_4` (`N = 4`, `|J_∅| = 8`, `∑ c_+ = 7`,
exact equality `16 * 7 = (4 + 10) * 8`). -/
theorem K4_C0 :
    (K4.coset ∅).card = 8 ∧
    (∑ A ∈ K4.coset ∅, K4.cPlus A) = 7 ∧
    16 * (∑ A ∈ K4.coset ∅, K4.cPlus A) = (4 + 10) * (K4.coset ∅).card := by
  have hsimp : K4.IsSimple := by unfold Multigraph.IsSimple; decide
  have hcard : (K4.coset ∅).card = 8 := by decide
  have hsum : ∑ A ∈ K4.coset ∅, K4.cPlus A = 7 := by
    rw [K4.sum_cPlus_eq_card_sub_one, hcard]
    intro A hA hne
    have hlo := K4.one_le_cPlus_of_nonempty hne
    have hhi := K4.three_mul_cPlus_le_card_V hsimp hA
    simp only [Fintype.card_fin] at hhi
    omega
  refine ⟨hcard, hsum, ?_⟩
  omega

/-- Complete bipartite graph `K_{3,3}` (`N = 6`, left `{0,1,2}`, right `{3,4,5}`, `|E| = 9`). -/
def K33 : Multigraph (Fin 6) (Fin 9) where
  u := ![0, 0, 0, 1, 1, 1, 2, 2, 2]
  v := ![3, 4, 5, 3, 4, 5, 3, 4, 5]
  loopless := by decide

/-- Parametrization of `K_{3,3}`'s cycle space by its 4 independent chords `4, 5, 7, 8`. -/
private def K33CycleOf (b : Bool × Bool × Bool × Bool) : Finset (Fin 9) :=
  let (b4, b5, b7, b8) := b
  let b3 := xor2 b4 b5
  let b6 := xor2 b7 b8
  let b1 := xor2 b4 b7
  let b2 := xor2 b5 b8
  let b0 := xor2 b1 b2
  finsetOfBool9 ![b0, b1, b2, b3, b4, b5, b6, b7, b8]

private lemma K33_coset_card : (K33.coset ∅).card = 16 := by
  have h16 : (Finset.univ : Finset (Bool × Bool × Bool × Bool)).card = 16 := by decide
  rw [← h16]
  symm
  apply Finset.card_bij (fun b _ => K33CycleOf b)
  · intro b _
    rcases b with ⟨b4, b5, b7, b8⟩
    cases b4 <;> cases b5 <;> cases b7 <;> cases b8 <;> decide
  · intro b₁ _ b₂ _ heq
    have h4 : (4 : Fin 9) ∈ K33CycleOf b₁ ↔ (4 : Fin 9) ∈ K33CycleOf b₂ := by rw [heq]
    have h5 : (5 : Fin 9) ∈ K33CycleOf b₁ ↔ (5 : Fin 9) ∈ K33CycleOf b₂ := by rw [heq]
    have h7 : (7 : Fin 9) ∈ K33CycleOf b₁ ↔ (7 : Fin 9) ∈ K33CycleOf b₂ := by rw [heq]
    have h8 : (8 : Fin 9) ∈ K33CycleOf b₁ ↔ (8 : Fin 9) ∈ K33CycleOf b₂ := by rw [heq]
    rcases b₁ with ⟨a4, a5, a7, a8⟩; rcases b₂ with ⟨c4, c5, c7, c8⟩
    simp only [K33CycleOf, mem_finsetOfBool9, Matrix.cons_val] at h4 h5 h7 h8
    cases a4 <;> cases a5 <;> cases a7 <;> cases a8 <;>
      cases c4 <;> cases c5 <;> cases c7 <;> cases c8 <;> simp_all
  · intro A hA
    refine ⟨(decide ((4 : Fin 9) ∈ A), decide ((5 : Fin 9) ∈ A),
             decide ((7 : Fin 9) ∈ A), decide ((8 : Fin 9) ∈ A)), Finset.mem_univ _, ?_⟩
    have hv0 : Even (K33.deg A 0) := K33.even_deg_of_mem_coset_empty hA 0
    have hv1 : Even (K33.deg A 1) := K33.even_deg_of_mem_coset_empty hA 1
    have hv2 : Even (K33.deg A 2) := K33.even_deg_of_mem_coset_empty hA 2
    have hv4 : Even (K33.deg A 4) := K33.even_deg_of_mem_coset_empty hA 4
    have hv5 : Even (K33.deg A 5) := K33.even_deg_of_mem_coset_empty hA 5
    have hdeg0 : K33.deg A 0 = (if decide ((0 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((1 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((2 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (K33.u e = 0 ∨ K33.v e = 0) ↔ e ∈ ({0, 1, 2} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => K33.u e = 0 ∨ K33.v e = 0) =
          ({0, 1, 2} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]; exact card_filter_triple (fun e => e ∈ A) (by decide) (by decide) (by decide)
    have hdeg1 : K33.deg A 1 = (if decide ((3 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((4 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((5 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (K33.u e = 1 ∨ K33.v e = 1) ↔ e ∈ ({3, 4, 5} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => K33.u e = 1 ∨ K33.v e = 1) =
          ({3, 4, 5} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]; exact card_filter_triple (fun e => e ∈ A) (by decide) (by decide) (by decide)
    have hdeg2 : K33.deg A 2 = (if decide ((6 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((7 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((8 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (K33.u e = 2 ∨ K33.v e = 2) ↔ e ∈ ({6, 7, 8} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => K33.u e = 2 ∨ K33.v e = 2) =
          ({6, 7, 8} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]; exact card_filter_triple (fun e => e ∈ A) (by decide) (by decide) (by decide)
    have hdeg4 : K33.deg A 4 = (if decide ((1 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((4 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((7 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (K33.u e = 4 ∨ K33.v e = 4) ↔ e ∈ ({1, 4, 7} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => K33.u e = 4 ∨ K33.v e = 4) =
          ({1, 4, 7} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]; exact card_filter_triple (fun e => e ∈ A) (by decide) (by decide) (by decide)
    have hdeg5 : K33.deg A 5 = (if decide ((2 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((5 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((8 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (K33.u e = 5 ∨ K33.v e = 5) ↔ e ∈ ({2, 5, 8} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => K33.u e = 5 ∨ K33.v e = 5) =
          ({2, 5, 8} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]; exact card_filter_triple (fun e => e ∈ A) (by decide) (by decide) (by decide)
    have hb3 := bool_eq_xor2_of_even3 (hdeg1 ▸ hv1)
    have hb6 := bool_eq_xor2_of_even3 (hdeg2 ▸ hv2)
    have hb1 := bool_eq_xor2_of_even3 (hdeg4 ▸ hv4)
    have hb2 := bool_eq_xor2_of_even3 (hdeg5 ▸ hv5)
    have hb0 := bool_eq_xor2_of_even3 (hdeg0 ▸ hv0)
    ext e
    rw [K33CycleOf, mem_finsetOfBool9]
    fin_cases e
    · rw [← hb1, ← hb2, ← hb0]; simp
    · rw [← hb1]; simp
    · rw [← hb2]; simp
    · rw [← hb3]; simp
    · simp
    · simp
    · rw [← hb6]; simp
    · simp
    · simp

/-- Cubic `C0` Base Case 3: `K_{3,3}` (`N = 6`, `|J_∅| = 16`, `∑ c_+ = 15`,
strict inequality `16 * 15 < (6 + 10) * 16`). -/
theorem K33_C0 :
    (K33.coset ∅).card = 16 ∧
    (∑ A ∈ K33.coset ∅, K33.cPlus A) = 15 ∧
    16 * (∑ A ∈ K33.coset ∅, K33.cPlus A) < (6 + 10) * (K33.coset ∅).card := by
  have hsimp : K33.IsSimple := by unfold Multigraph.IsSimple; decide
  have hbip : ∀ e : Fin 9, (decide ((K33.u e).val < 3)) ≠ (decide ((K33.v e).val < 3)) := by decide
  have hcard : (K33.coset ∅).card = 16 := K33_coset_card
  have hsum : ∑ A ∈ K33.coset ∅, K33.cPlus A = 15 := by
    rw [K33.sum_cPlus_eq_card_sub_one, hcard]
    intro A hA hne
    have hlo := K33.one_le_cPlus_of_nonempty hne
    have hhi := K33.four_mul_cPlus_le_card_V hsimp (fun v => decide (v.val < 3)) hbip hA
    simp only [Fintype.card_fin] at hhi
    omega
  refine ⟨hcard, hsum, ?_⟩
  omega

/-- Triangular prism `C_3 □ K_2` (`N = 6`, top triangle `{0,1,2}`, bottom triangle `{3,4,5}`,
rungs `0-3, 1-4, 2-5`). -/
def prism3 : Multigraph (Fin 6) (Fin 9) where
  u := ![0, 1, 2, 3, 4, 5, 0, 1, 2]
  v := ![1, 2, 0, 4, 5, 3, 3, 4, 5]
  loopless := by decide

/-- Parametrization of `prism3`'s cycle space by its 4 independent chords `2, 5, 7, 8`. -/
private def prism3CycleOf (b : Bool × Bool × Bool × Bool) : Finset (Fin 9) :=
  let (b2, b5, b7, b8) := b
  let b1 := xor2 b2 b8
  let b0 := xor2 b1 b7
  let b4 := xor2 b5 b8
  let b3 := xor2 b4 b7
  let b6 := xor2 b0 b2
  finsetOfBool9 ![b0, b1, b2, b3, b4, b5, b6, b7, b8]

private lemma prism3_coset_card : (prism3.coset ∅).card = 16 := by
  have h16 : (Finset.univ : Finset (Bool × Bool × Bool × Bool)).card = 16 := by decide
  rw [← h16]
  symm
  apply Finset.card_bij (fun b _ => prism3CycleOf b)
  · intro b _
    rcases b with ⟨b2, b5, b7, b8⟩
    cases b2 <;> cases b5 <;> cases b7 <;> cases b8 <;> decide
  · intro b₁ _ b₂ _ heq
    have h2 : (2 : Fin 9) ∈ prism3CycleOf b₁ ↔ (2 : Fin 9) ∈ prism3CycleOf b₂ := by rw [heq]
    have h5 : (5 : Fin 9) ∈ prism3CycleOf b₁ ↔ (5 : Fin 9) ∈ prism3CycleOf b₂ := by rw [heq]
    have h7 : (7 : Fin 9) ∈ prism3CycleOf b₁ ↔ (7 : Fin 9) ∈ prism3CycleOf b₂ := by rw [heq]
    have h8 : (8 : Fin 9) ∈ prism3CycleOf b₁ ↔ (8 : Fin 9) ∈ prism3CycleOf b₂ := by rw [heq]
    rcases b₁ with ⟨a2, a5, a7, a8⟩; rcases b₂ with ⟨c2, c5, c7, c8⟩
    simp only [prism3CycleOf, mem_finsetOfBool9, Matrix.cons_val] at h2 h5 h7 h8
    cases a2 <;> cases a5 <;> cases a7 <;> cases a8 <;>
      cases c2 <;> cases c5 <;> cases c7 <;> cases c8 <;> simp_all
  · intro A hA
    refine ⟨(decide ((2 : Fin 9) ∈ A), decide ((5 : Fin 9) ∈ A),
             decide ((7 : Fin 9) ∈ A), decide ((8 : Fin 9) ∈ A)), Finset.mem_univ _, ?_⟩
    have hv0 : Even (prism3.deg A 0) := prism3.even_deg_of_mem_coset_empty hA 0
    have hv1 : Even (prism3.deg A 1) := prism3.even_deg_of_mem_coset_empty hA 1
    have hv2 : Even (prism3.deg A 2) := prism3.even_deg_of_mem_coset_empty hA 2
    have hv4 : Even (prism3.deg A 4) := prism3.even_deg_of_mem_coset_empty hA 4
    have hv5 : Even (prism3.deg A 5) := prism3.even_deg_of_mem_coset_empty hA 5
    have hdeg0 : prism3.deg A 0 = (if decide ((6 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((0 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((2 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (prism3.u e = 0 ∨ prism3.v e = 0) ↔ e ∈ ({6, 0, 2} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => prism3.u e = 0 ∨ prism3.v e = 0) =
          ({6, 0, 2} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]; exact card_filter_triple (fun e => e ∈ A) (by decide) (by decide) (by decide)
    have hdeg1 : prism3.deg A 1 = (if decide ((0 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((1 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((7 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (prism3.u e = 1 ∨ prism3.v e = 1) ↔ e ∈ ({0, 1, 7} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => prism3.u e = 1 ∨ prism3.v e = 1) =
          ({0, 1, 7} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]; exact card_filter_triple (fun e => e ∈ A) (by decide) (by decide) (by decide)
    have hdeg2 : prism3.deg A 2 = (if decide ((1 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((2 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((8 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (prism3.u e = 2 ∨ prism3.v e = 2) ↔ e ∈ ({1, 2, 8} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => prism3.u e = 2 ∨ prism3.v e = 2) =
          ({1, 2, 8} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]; exact card_filter_triple (fun e => e ∈ A) (by decide) (by decide) (by decide)
    have hdeg4 : prism3.deg A 4 = (if decide ((3 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((4 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((7 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (prism3.u e = 4 ∨ prism3.v e = 4) ↔ e ∈ ({3, 4, 7} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => prism3.u e = 4 ∨ prism3.v e = 4) =
          ({3, 4, 7} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]; exact card_filter_triple (fun e => e ∈ A) (by decide) (by decide) (by decide)
    have hdeg5 : prism3.deg A 5 = (if decide ((4 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((5 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((8 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (prism3.u e = 5 ∨ prism3.v e = 5) ↔ e ∈ ({4, 5, 8} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => prism3.u e = 5 ∨ prism3.v e = 5) =
          ({4, 5, 8} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]; exact card_filter_triple (fun e => e ∈ A) (by decide) (by decide) (by decide)
    have hb1 := bool_eq_xor2_of_even3 (hdeg2 ▸ hv2)
    have hb0 := bool_eq_xor2_of_even3 (hdeg1 ▸ hv1)
    have hb4 := bool_eq_xor2_of_even3 (hdeg5 ▸ hv5)
    have hb3 := bool_eq_xor2_of_even3 (hdeg4 ▸ hv4)
    have hb6 := bool_eq_xor2_of_even3 (hdeg0 ▸ hv0)
    ext e
    rw [prism3CycleOf, mem_finsetOfBool9]
    fin_cases e
    · rw [← hb1, ← hb0]; simp
    · rw [← hb1]; simp
    · simp
    · rw [← hb4, ← hb3]; simp
    · rw [← hb4]; simp
    · simp
    · rw [← hb1, ← hb0, ← hb6]; simp
    · simp
    · simp

/-- The unique 2-component even subgraph of `prism3`: the union of the top and bottom triangles. -/
def prism3TwoTri : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}

private lemma prism3_cPlus_twoTri : prism3.cPlus prism3TwoTri = 2 := by
  classical
  rw [prism3.cPlus_eq_card_nonemptyComps]
  let c0 := (prism3.toSimpleGraph prism3TwoTri).connectedComponentMk 0
  let c3 := (prism3.toSimpleGraph prism3TwoTri).connectedComponentMk 3
  have h01 : (prism3.toSimpleGraph prism3TwoTri).Adj 0 1 := ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩
  have h12 : (prism3.toSimpleGraph prism3TwoTri).Adj 1 2 := ⟨1, by decide, Or.inl ⟨rfl, rfl⟩⟩
  have h34 : (prism3.toSimpleGraph prism3TwoTri).Adj 3 4 := ⟨3, by decide, Or.inl ⟨rfl, rfl⟩⟩
  have h45 : (prism3.toSimpleGraph prism3TwoTri).Adj 4 5 := ⟨4, by decide, Or.inl ⟨rfl, rfl⟩⟩
  have hsep : ¬ (prism3.toSimpleGraph prism3TwoTri).Reachable 0 3 := by
    intro ⟨w⟩
    have hstay : ∀ (x y : Fin 6), (prism3.toSimpleGraph prism3TwoTri).Walk x y →
        x.val < 3 → y.val < 3 := by
      intro x y p
      induction p with
      | nil => exact id
      | cons hadj _ ih =>
        intro hx
        apply ih
        rcases hadj with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        all_goals
          fin_cases e
          all_goals
            simp [prism3TwoTri, prism3] at he h1 h2
            first | done | omega
    have := hstay 0 3 w (by decide)
    omega
  have hc03 : c0 ≠ c3 := fun h => hsep (SimpleGraph.ConnectedComponent.exact h)
  have hset : prism3.nonemptyComps prism3TwoTri = {c0, c3} := by
    ext c
    simp only [Multigraph.nonemptyComps, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨v, rfl, _⟩
      fin_cases v
      · left; rfl
      · left; exact SimpleGraph.ConnectedComponent.eq.mpr h01.symm.reachable
      · left; exact SimpleGraph.ConnectedComponent.eq.mpr (h01.reachable.trans h12.reachable).symm
      · right; rfl
      · right; exact SimpleGraph.ConnectedComponent.eq.mpr h34.symm.reachable
      · right; exact SimpleGraph.ConnectedComponent.eq.mpr (h34.reachable.trans h45.reachable).symm
    · rintro (rfl | rfl)
      · exact ⟨0, rfl, by decide⟩
      · exact ⟨3, rfl, by decide⟩
  rw [hset, Finset.card_pair hc03]

private def prism3AdjBool (x y : Fin 6) : Bool :=
  (List.finRange 9).any fun e =>
    (prism3.u e == x && prism3.v e == y) || (prism3.u e == y && prism3.v e == x)

private lemma prism3_triangle_classify :
    ∀ K : Finset (Fin 6), K.card = 3 →
      (∀ x ∈ K, ∃ y ∈ K, ∃ z ∈ K, y ≠ z ∧ prism3AdjBool x y = true ∧ prism3AdjBool x z = true) →
      K = {0, 1, 2} ∨ K = {3, 4, 5} := by
  decide

private lemma prism3_eq_twoTri_of_cPlus_eq_two {A : Finset (Fin 9)}
    (hA : A ∈ prism3.coset ∅) (hc2 : prism3.cPlus A = 2) : A = prism3TwoTri := by
  have hsimp : prism3.IsSimple := by unfold Multigraph.IsSimple; decide
  have hdisj03 : Disjoint ({0, 1, 2} : Finset (Fin 6)) {3, 4, 5} := by decide
  classical
  rw [prism3.cPlus_eq_card_nonemptyComps] at hc2
  obtain ⟨c₁, c₂, hne12, hcomps⟩ := Finset.card_eq_two.mp hc2
  have hc1_mem : c₁ ∈ prism3.nonemptyComps A := by rw [hcomps]; simp
  have hc2_mem : c₂ ∈ prism3.nonemptyComps A := by rw [hcomps]; simp
  have h3_1 : 3 ≤ (prism3.compVerts A c₁).card :=
    prism3.three_le_card_compVerts_of_simple_even hsimp hA hc1_mem
  have h3_2 : 3 ≤ (prism3.compVerts A c₂).card :=
    prism3.three_le_card_compVerts_of_simple_even hsimp hA hc2_mem
  have hsum_le := prism3.sum_card_compVerts_le A (prism3.nonemptyComps A)
  rw [hcomps, Finset.sum_pair hne12] at hsum_le
  simp only [Fintype.card_fin] at hsum_le
  have hcard1 : (prism3.compVerts A c₁).card = 3 := by omega
  have hcard2 : (prism3.compVerts A c₂).card = 3 := by omega
  have hdisj : Disjoint (prism3.compVerts A c₁) (prism3.compVerts A c₂) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Multigraph.compVerts, mem_filter, mem_univ, true_and] at hv1 hv2
    exact hne12 (hv1.symm.trans hv2)
  have htri1 : prism3.compVerts A c₁ = {0, 1, 2} ∨ prism3.compVerts A c₁ = {3, 4, 5} := by
    apply prism3_triangle_classify (prism3.compVerts A c₁) hcard1
    intro x hx
    have hdeg_pos : 0 < prism3.deg A x := by
      by_contra h0
      have hdeg0 : prism3.deg A x = 0 := by omega
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < (prism3.compVerts A c₁).card) x
      simp only [Multigraph.compVerts, mem_filter, mem_univ, true_and] at hx hy
      have hr : (prism3.toSimpleGraph A).Reachable x y :=
        SimpleGraph.ConnectedComponent.exact (hx.trans hy.symm)
      exact hyx (prism3.eq_of_reachable_of_deg_zero hdeg0 hr)
    have hev := prism3.even_deg_of_mem_coset_empty hA x
    have hge2 : 1 < (A.filter fun e => prism3.u e = x ∨ prism3.v e = x).card := by
      unfold Multigraph.deg at hdeg_pos hev; rcases hev with ⟨k, hk⟩; omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hge2
    rw [mem_filter] at he₁ he₂
    let y := prism3.otherEnd x e₁
    let z := prism3.otherEnd x e₂
    have hadj1 : (prism3.toSimpleGraph A).Adj x y := prism3.adj_otherEnd he₁.1 he₁.2
    have hadj2 : (prism3.toSimpleGraph A).Adj x z := prism3.adj_otherEnd he₂.1 he₂.2
    simp only [Multigraph.compVerts, mem_filter, mem_univ, true_and] at hx
    have htoBool : ∀ {a b : Fin 6}, (prism3.toSimpleGraph A).Adj a b → prism3AdjBool a b = true := by
      intro a b ⟨e, _, huv⟩
      unfold prism3AdjBool
      rw [List.any_eq_true]
      refine ⟨e, List.mem_finRange e, ?_⟩
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    refine ⟨y, ?_, z, ?_, ?_, htoBool hadj1, htoBool hadj2⟩
    · simp only [Multigraph.compVerts, mem_filter, mem_univ, true_and]
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj1.symm.reachable).trans hx
    · simp only [Multigraph.compVerts, mem_filter, mem_univ, true_and]
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj2.symm.reachable).trans hx
    · exact fun h => hne (prism3.otherEnd_inj_of_simple hsimp he₁.2 he₂.2 h)
  have hunion : prism3.compVerts A c₁ ∪ prism3.compVerts A c₂ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; decide
  have hno_rungs : (6 : Fin 9) ∉ A ∧ (7 : Fin 9) ∉ A ∧ (8 : Fin 9) ∉ A := by
    have hnot_cross : ∀ (e : Fin 9), prism3.u e ∈ ({0, 1, 2} : Finset (Fin 6)) →
        prism3.v e ∈ ({3, 4, 5} : Finset (Fin 6)) → e ∉ A := by
      intro e hu hv heA
      have hadj : (prism3.toSimpleGraph A).Adj (prism3.u e) (prism3.v e) :=
        ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩
      have hmk : (prism3.toSimpleGraph A).connectedComponentMk (prism3.u e) =
          (prism3.toSimpleGraph A).connectedComponentMk (prism3.v e) :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      rcases htri1 with h1 | h1
      · have hu1 : prism3.u e ∈ prism3.compVerts A c₁ := by rw [h1]; exact hu
        simp only [Multigraph.compVerts, mem_filter, mem_univ, true_and] at hu1
        have hv1 : prism3.v e ∈ prism3.compVerts A c₁ := by
          simp only [Multigraph.compVerts, mem_filter, mem_univ, true_and]; exact hmk.symm.trans hu1
        rw [h1] at hv1
        exact Finset.disjoint_left.mp hdisj03 hv1 hv
      · have hv1 : prism3.v e ∈ prism3.compVerts A c₁ := by rw [h1]; exact hv
        simp only [Multigraph.compVerts, mem_filter, mem_univ, true_and] at hv1
        have hu1 : prism3.u e ∈ prism3.compVerts A c₁ := by
          simp only [Multigraph.compVerts, mem_filter, mem_univ, true_and]; exact hmk.trans hv1
        rw [h1] at hu1
        exact Finset.disjoint_left.mp hdisj03 hu hu1
    exact ⟨hnot_cross 6 (by decide) (by decide),
           hnot_cross 7 (by decide) (by decide),
           hnot_cross 8 (by decide) (by decide)⟩
  have hdeg_pos_all : ∀ v : Fin 6, 0 < prism3.deg A v := by
    intro v
    have hv_mem : v ∈ prism3.compVerts A c₁ ∪ prism3.compVerts A c₂ := by rw [hunion]; simp
    by_contra h0
    have hdeg0 : prism3.deg A v = 0 := by omega
    rw [mem_union] at hv_mem
    rcases hv_mem with hv1 | hv2
    · obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < (prism3.compVerts A c₁).card) v
      simp only [Multigraph.compVerts, mem_filter, mem_univ, true_and] at hv1 hw
      exact hwv (prism3.eq_of_reachable_of_deg_zero hdeg0
        (SimpleGraph.ConnectedComponent.exact (hv1.trans hw.symm)))
    · obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < (prism3.compVerts A c₂).card) v
      simp only [Multigraph.compVerts, mem_filter, mem_univ, true_and] at hv2 hw
      exact hwv (prism3.eq_of_reachable_of_deg_zero hdeg0
        (SimpleGraph.ConnectedComponent.exact (hv2.trans hw.symm)))
  have hge2_all : ∀ v : Fin 6, 2 ≤ prism3.deg A v := by
    intro v
    have hpos := hdeg_pos_all v
    have hev := prism3.even_deg_of_mem_coset_empty hA v
    rcases hev with ⟨k, hk⟩; omega
  have hd0 := hge2_all 0; have hd1 := hge2_all 1; have hd3 := hge2_all 3; have hd4 := hge2_all 4
  have hdeg0 : prism3.deg A 0 = (if (0 : Fin 9) ∈ A then 1 else 0) +
      (if (2 : Fin 9) ∈ A then 1 else 0) + (if (6 : Fin 9) ∈ A then 1 else 0) := by
    unfold Multigraph.deg
    have hinc : ∀ e : Fin 9, (prism3.u e = 0 ∨ prism3.v e = 0) ↔ e ∈ ({0, 2, 6} : Finset (Fin 9)) := by decide
    have hsub : (A.filter fun e => prism3.u e = 0 ∨ prism3.v e = 0) =
        ({0, 2, 6} : Finset (Fin 9)).filter fun e => e ∈ A := by
      ext e; simp [hinc, and_comm]
    rw [hsub, Finset.card_filter, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; omega
  have hdeg1 : prism3.deg A 1 = (if (0 : Fin 9) ∈ A then 1 else 0) +
      (if (1 : Fin 9) ∈ A then 1 else 0) + (if (7 : Fin 9) ∈ A then 1 else 0) := by
    unfold Multigraph.deg
    have hinc : ∀ e : Fin 9, (prism3.u e = 1 ∨ prism3.v e = 1) ↔ e ∈ ({0, 1, 7} : Finset (Fin 9)) := by decide
    have hsub : (A.filter fun e => prism3.u e = 1 ∨ prism3.v e = 1) =
        ({0, 1, 7} : Finset (Fin 9)).filter fun e => e ∈ A := by
      ext e; simp [hinc, and_comm]
    rw [hsub, Finset.card_filter, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; omega
  have hdeg3 : prism3.deg A 3 = (if (3 : Fin 9) ∈ A then 1 else 0) +
      (if (5 : Fin 9) ∈ A then 1 else 0) + (if (6 : Fin 9) ∈ A then 1 else 0) := by
    unfold Multigraph.deg
    have hinc : ∀ e : Fin 9, (prism3.u e = 3 ∨ prism3.v e = 3) ↔ e ∈ ({3, 5, 6} : Finset (Fin 9)) := by decide
    have hsub : (A.filter fun e => prism3.u e = 3 ∨ prism3.v e = 3) =
        ({3, 5, 6} : Finset (Fin 9)).filter fun e => e ∈ A := by
      ext e; simp [hinc, and_comm]
    rw [hsub, Finset.card_filter, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; omega
  have hdeg4 : prism3.deg A 4 = (if (3 : Fin 9) ∈ A then 1 else 0) +
      (if (4 : Fin 9) ∈ A then 1 else 0) + (if (7 : Fin 9) ∈ A then 1 else 0) := by
    unfold Multigraph.deg
    have hinc : ∀ e : Fin 9, (prism3.u e = 4 ∨ prism3.v e = 4) ↔ e ∈ ({3, 4, 7} : Finset (Fin 9)) := by decide
    have hsub : (A.filter fun e => prism3.u e = 4 ∨ prism3.v e = 4) =
        ({3, 4, 7} : Finset (Fin 9)).filter fun e => e ∈ A := by
      ext e; simp [hinc, and_comm]
    rw [hsub, Finset.card_filter, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; omega
  rw [hdeg0] at hd0; rw [hdeg1] at hd1; rw [hdeg3] at hd3; rw [hdeg4] at hd4
  simp only [hno_rungs.1, hno_rungs.2.1, ↓reduceIte, add_zero] at hd0 hd1 hd3 hd4
  have h0 : (0 : Fin 9) ∈ A := by by_contra h; by_cases h' : (2 : Fin 9) ∈ A <;> simp [h, h'] at hd0
  have h2 : (2 : Fin 9) ∈ A := by by_contra h; by_cases h' : (0 : Fin 9) ∈ A <;> simp [h, h'] at hd0
  have h1 : (1 : Fin 9) ∈ A := by by_contra h; by_cases h' : (0 : Fin 9) ∈ A <;> simp [h, h'] at hd1
  have h3 : (3 : Fin 9) ∈ A := by by_contra h; by_cases h' : (5 : Fin 9) ∈ A <;> simp [h, h'] at hd3
  have h5 : (5 : Fin 9) ∈ A := by by_contra h; by_cases h' : (3 : Fin 9) ∈ A <;> simp [h, h'] at hd3
  have h4 : (4 : Fin 9) ∈ A := by by_contra h; by_cases h' : (3 : Fin 9) ∈ A <;> simp [h, h'] at hd4
  ext e
  fin_cases e <;> simp [prism3TwoTri, h0, h1, h2, h3, h4, h5, hno_rungs.1, hno_rungs.2.1, hno_rungs.2.2]

/-- Cubic `C0` Base Case 4: Triangular prism `C_3 □ K_2` (`N = 6`, `|J_∅| = 16`, `∑ c_+ = 16`,
exact equality `16 * 16 = (6 + 10) * 16`). -/
theorem prism3_C0 :
    (prism3.coset ∅).card = 16 ∧
    (∑ A ∈ prism3.coset ∅, prism3.cPlus A) = 16 ∧
    16 * (∑ A ∈ prism3.coset ∅, prism3.cPlus A) = (6 + 10) * (prism3.coset ∅).card := by
  have hsimp : prism3.IsSimple := by unfold Multigraph.IsSimple; decide
  have hcard : (prism3.coset ∅).card = 16 := prism3_coset_card
  have hempty : (∅ : Finset (Fin 9)) ∈ prism3.coset ∅ := by
    simp [Multigraph.coset, Multigraph.boundary_empty]
  have htwoTri : prism3TwoTri ∈ prism3.coset ∅ := by decide
  have hne_te : prism3TwoTri ≠ ∅ := by decide
  have hsum : ∑ A ∈ prism3.coset ∅, prism3.cPlus A = 16 := by
    rw [← Finset.add_sum_erase _ _ hempty, prism3.cPlus_empty, zero_add]
    have htwo_in : prism3TwoTri ∈ (prism3.coset ∅).erase ∅ := Finset.mem_erase.mpr ⟨hne_te, htwoTri⟩
    rw [← Finset.add_sum_erase _ _ htwo_in, prism3_cPlus_twoTri]
    have hrest : ∑ A ∈ ((prism3.coset ∅).erase ∅).erase prism3TwoTri, prism3.cPlus A =
        ∑ _A ∈ ((prism3.coset ∅).erase ∅).erase prism3TwoTri, 1 := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [mem_erase, mem_erase] at hA
      have hlo := prism3.one_le_cPlus_of_nonempty (Finset.ne_empty_iff_nonempty.mp hA.2.1)
      have hhi := prism3.three_mul_cPlus_le_card_V hsimp hA.2.2
      simp only [Fintype.card_fin] at hhi
      have hne2 : prism3.cPlus A ≠ 2 := fun h2 => hA.1 (prism3_eq_twoTri_of_cPlus_eq_two hA.2.2 h2)
      omega
    rw [hrest, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem htwo_in, Finset.card_erase_of_mem hempty, hcard]
  refine ⟨hcard, hsum, ?_⟩
  omega

/-- Quartic base graph `K_5 - e` (`n = 5`, all 10 edges of `K_5` except `(3, 4)`). -/
def K5_minus_edge : Multigraph (Fin 5) (Fin 9) where
  u := ![0, 0, 0, 0, 1, 1, 1, 2, 2]
  v := ![1, 2, 3, 4, 2, 3, 4, 3, 4]
  loopless := by decide

/-- Parametrization of `(K_5 - e)`'s cycle space by its 5 independent chords `4, 5, 6, 7, 8`. -/
private def K5meCycleOf (b : Bool × Bool × Bool × Bool × Bool) : Finset (Fin 9) :=
  let (b4, b5, b6, b7, b8) := b
  let b0 := xor3 b4 b5 b6
  let b1 := xor3 b4 b7 b8
  let b2 := xor2 b5 b7
  let b3 := xor2 b6 b8
  finsetOfBool9 ![b0, b1, b2, b3, b4, b5, b6, b7, b8]

private lemma K5_minus_edge_coset_card : (K5_minus_edge.coset ∅).card = 32 := by
  have h32 : (Finset.univ : Finset (Bool × Bool × Bool × Bool × Bool)).card = 32 := by decide
  rw [← h32]
  symm
  apply Finset.card_bij (fun b _ => K5meCycleOf b)
  · intro b _
    rcases b with ⟨b4, b5, b6, b7, b8⟩
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> decide
  · intro b₁ _ b₂ _ heq
    have h4 : (4 : Fin 9) ∈ K5meCycleOf b₁ ↔ (4 : Fin 9) ∈ K5meCycleOf b₂ := by rw [heq]
    have h5 : (5 : Fin 9) ∈ K5meCycleOf b₁ ↔ (5 : Fin 9) ∈ K5meCycleOf b₂ := by rw [heq]
    have h6 : (6 : Fin 9) ∈ K5meCycleOf b₁ ↔ (6 : Fin 9) ∈ K5meCycleOf b₂ := by rw [heq]
    have h7 : (7 : Fin 9) ∈ K5meCycleOf b₁ ↔ (7 : Fin 9) ∈ K5meCycleOf b₂ := by rw [heq]
    have h8 : (8 : Fin 9) ∈ K5meCycleOf b₁ ↔ (8 : Fin 9) ∈ K5meCycleOf b₂ := by rw [heq]
    rcases b₁ with ⟨a4, a5, a6, a7, a8⟩; rcases b₂ with ⟨c4, c5, c6, c7, c8⟩
    simp only [K5meCycleOf, mem_finsetOfBool9, Matrix.cons_val] at h4 h5 h6 h7 h8
    cases a4 <;> cases a5 <;> cases a6 <;> cases a7 <;> cases a8 <;>
      cases c4 <;> cases c5 <;> cases c6 <;> cases c7 <;> cases c8 <;> simp_all
  · intro A hA
    refine ⟨(decide ((4 : Fin 9) ∈ A), decide ((5 : Fin 9) ∈ A),
             decide ((6 : Fin 9) ∈ A), decide ((7 : Fin 9) ∈ A),
             decide ((8 : Fin 9) ∈ A)), Finset.mem_univ _, ?_⟩
    have hv1 : Even (K5_minus_edge.deg A 1) := K5_minus_edge.even_deg_of_mem_coset_empty hA 1
    have hv2 : Even (K5_minus_edge.deg A 2) := K5_minus_edge.even_deg_of_mem_coset_empty hA 2
    have hv3 : Even (K5_minus_edge.deg A 3) := K5_minus_edge.even_deg_of_mem_coset_empty hA 3
    have hv4 : Even (K5_minus_edge.deg A 4) := K5_minus_edge.even_deg_of_mem_coset_empty hA 4
    have hdeg1 : K5_minus_edge.deg A 1 = (if decide ((0 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((4 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((5 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((6 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (K5_minus_edge.u e = 1 ∨ K5_minus_edge.v e = 1) ↔
          e ∈ ({0, 4, 5, 6} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => K5_minus_edge.u e = 1 ∨ K5_minus_edge.v e = 1) =
          ({0, 4, 5, 6} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]
      exact card_filter_quad (fun e => e ∈ A) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    have hdeg2 : K5_minus_edge.deg A 2 = (if decide ((1 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((4 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((7 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((8 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (K5_minus_edge.u e = 2 ∨ K5_minus_edge.v e = 2) ↔
          e ∈ ({1, 4, 7, 8} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => K5_minus_edge.u e = 2 ∨ K5_minus_edge.v e = 2) =
          ({1, 4, 7, 8} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]
      exact card_filter_quad (fun e => e ∈ A) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    have hdeg3 : K5_minus_edge.deg A 3 = (if decide ((2 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((5 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((7 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (K5_minus_edge.u e = 3 ∨ K5_minus_edge.v e = 3) ↔
          e ∈ ({2, 5, 7} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => K5_minus_edge.u e = 3 ∨ K5_minus_edge.v e = 3) =
          ({2, 5, 7} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]; exact card_filter_triple (fun e => e ∈ A) (by decide) (by decide) (by decide)
    have hdeg4 : K5_minus_edge.deg A 4 = (if decide ((3 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((6 : Fin 9) ∈ A) = true then 1 else 0) +
        (if decide ((8 : Fin 9) ∈ A) = true then 1 else 0) := by
      unfold Multigraph.deg
      have hinc : ∀ e : Fin 9, (K5_minus_edge.u e = 4 ∨ K5_minus_edge.v e = 4) ↔
          e ∈ ({3, 6, 8} : Finset (Fin 9)) := by decide
      have hsub : (A.filter fun e => K5_minus_edge.u e = 4 ∨ K5_minus_edge.v e = 4) =
          ({3, 6, 8} : Finset (Fin 9)).filter fun e => e ∈ A := by
        ext e; simp [hinc, and_comm]
      rw [hsub]; exact card_filter_triple (fun e => e ∈ A) (by decide) (by decide) (by decide)
    have hb0 := bool_eq_xor3_of_even4 (hdeg1 ▸ hv1)
    have hb1 := bool_eq_xor3_of_even4 (hdeg2 ▸ hv2)
    have hb2 := bool_eq_xor2_of_even3 (hdeg3 ▸ hv3)
    have hb3 := bool_eq_xor2_of_even3 (hdeg4 ▸ hv4)
    ext e
    rw [K5meCycleOf, mem_finsetOfBool9]
    fin_cases e
    · rw [← hb0]; simp
    · rw [← hb1]; simp
    · rw [← hb2]; simp
    · rw [← hb3]; simp
    · simp
    · simp
    · simp
    · simp
    · simp

/-- Quartic Theorem 2 Base Case: `K_5 - e` (`n = 5`, `|J_∅| = 32`, `∑ c_+ = 31`,
exact `C(K_5 - e) = 31 / 32 = 5 / 16 + 21 / 32`). -/
theorem K5_minus_edge_C :
    (K5_minus_edge.coset ∅).card = 32 ∧
    (∑ A ∈ K5_minus_edge.coset ∅, K5_minus_edge.cPlus A) = 31 ∧
    ((∑ A ∈ K5_minus_edge.coset ∅, K5_minus_edge.cPlus A : ℚ) /
      (K5_minus_edge.coset ∅).card) = 31 / 32 := by
  have hsimp : K5_minus_edge.IsSimple := by unfold Multigraph.IsSimple; decide
  have hcard : (K5_minus_edge.coset ∅).card = 32 := K5_minus_edge_coset_card
  have hsum : ∑ A ∈ K5_minus_edge.coset ∅, K5_minus_edge.cPlus A = 31 := by
    rw [K5_minus_edge.sum_cPlus_eq_card_sub_one, hcard]
    intro A hA hne
    have hlo := K5_minus_edge.one_le_cPlus_of_nonempty hne
    have hhi := K5_minus_edge.three_mul_cPlus_le_card_V hsimp hA
    simp only [Fintype.card_fin] at hhi
    omega
  refine ⟨hcard, hsum, ?_⟩
  have hsumq : (∑ A ∈ K5_minus_edge.coset ∅, (K5_minus_edge.cPlus A : ℚ)) = (31 : ℚ) := by
    exact_mod_cast hsum
  rw [hcard, hsumq]
  norm_num

end BaseCases

/-! ### Part 2: `K_{2,3}`-to-Triangle Replacement Table (`K23_vs_triangle_excess`) -/

section K23VsTriangle

/-- Generic bounded-step boolean reachability on `SimpleGraph (Fin n)`. -/
def reachStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n → Fin n → Bool) (x y : Fin n) : Bool :=
  r x y || (List.finRange n).any fun z => decide (G.Adj x z) && r z y

def reachIter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → Fin n → Fin n → Bool
  | 0, x, y => decide (x = y)
  | k + 1, x, y => reachStep G (reachIter G k) x y

lemma reachIter_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ k x y, reachIter G k x y = true → G.Reachable x y
  | 0, x, y, h => by
    simp only [reachIter, decide_eq_true_eq] at h
    subst h; exact SimpleGraph.Reachable.refl _
  | k + 1, x, y, h => by
    simp only [reachIter, reachStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h1 | ⟨z, _, hxz, hzy⟩
    · exact reachIter_sound G k x y h1
    · exact hxz.reachable.trans (reachIter_sound G k z y hzy)

lemma reachIter_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k : ℕ} {x y : Fin n} (h : reachIter G k x y = true) :
    reachIter G (k + 1) x y = true := by
  simp only [reachIter, reachStep, Bool.or_eq_true]
  exact Or.inl h

lemma reachIter_mono_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k m : ℕ} (hkm : k ≤ m) {x y : Fin n} (h : reachIter G k x y = true) :
    reachIter G m x y = true := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact reachIter_mono G ih

lemma reachIter_of_walk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x y : Fin n} (w : G.Walk x y) :
    reachIter G w.length x y = true := by
  induction w with
  | nil => simp [reachIter]
  | @cons u v z hadj p ih =>
    rw [SimpleGraph.Walk.length_cons]
    simp only [reachIter, reachStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    right
    exact ⟨v, List.mem_finRange v, hadj, ih⟩

lemma reachIter_iff_reachable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Fin n) : reachIter G n x y = true ↔ G.Reachable x y := by
  constructor
  · exact reachIter_sound G n x y
  · intro hr
    obtain ⟨w⟩ := hr
    let p := w.toPath
    have hlen : p.val.length < n := by
      have := p.property.length_lt
      simpa using this
    exact reachIter_mono_le G (Nat.le_of_lt hlen) (reachIter_of_walk G p.val)

/-- Number of connected components of `G : SimpleGraph (Fin n)` containing at least one vertex
satisfying `meeting`, computed via canonical minimum-index representatives. -/
def countMeetingCompsComp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (meeting : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun x : Fin n =>
    meeting x = true ∧ ∀ y : Fin n, y < x → reachIter G n x y = true → meeting y = false).card

open scoped Classical in
lemma card_meeting_components_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (meeting : Fin n → Bool) :
    (Finset.univ.filter fun c : G.ConnectedComponent =>
      ∃ x : Fin n, G.connectedComponentMk x = c ∧ meeting x = true).card =
    countMeetingCompsComp G meeting := by
  classical
  unfold countMeetingCompsComp
  symm
  apply Finset.card_bij (fun x _ => G.connectedComponentMk x)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨x, rfl, hx.1⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [mem_filter, mem_univ, true_and] at hx₁ hx₂
    have hr : G.Reachable x₁ x₂ := SimpleGraph.ConnectedComponent.exact heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfalse := hx₂.2 x₁ hlt ((reachIter_iff_reachable G x₂ x₁).mpr hr.symm)
      rw [hx₁.1] at hfalse; exact Bool.noConfusion hfalse
    · have hfalse := hx₁.2 x₂ hgt ((reachIter_iff_reachable G x₁ x₂).mpr hr)
      rw [hx₂.1] at hfalse; exact Bool.noConfusion hfalse
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    let S : Finset (Fin n) := Finset.univ.filter fun x =>
      G.connectedComponentMk x = c ∧ meeting x = true
    have hSne : S.Nonempty := by
      obtain ⟨x, hx1, hx2⟩ := hc
      exact ⟨x, by simp [S, hx1, hx2]⟩
    let x₀ := S.min' hSne
    have hx₀_mem : x₀ ∈ S := Finset.min'_mem S hSne
    simp only [S, mem_filter, mem_univ, true_and] at hx₀_mem
    refine ⟨x₀, ?_, hx₀_mem.1⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨hx₀_mem.2, fun y hy hreach => ?_⟩
    by_contra hne
    have hmy : meeting y = true := by cases h : meeting y <;> simp_all
    have hyc : G.connectedComponentMk y = c :=
      (SimpleGraph.ConnectedComponent.eq.mpr ((reachIter_iff_reachable G x₀ y).mp hreach).symm).trans
        hx₀_mem.1
    have hyS : y ∈ S := by simp [S, hyc, hmy]
    have hle : x₀ ≤ y := Finset.min'_le S y hyS
    exact not_lt.mpr hle hy

/-- Triangle gadget `K_3` on tips `0, 1, 2`. -/
def gadgetK3 : Multigraph (Fin 3) (Fin 3) where
  u := ![0, 1, 2]
  v := ![1, 2, 0]
  loopless := by decide

/-- Bipartite gadget `K_{2,3}` on tips `0, 1, 2` and internal vertices `3, 4` (`u, v`). -/
def gadgetK23 : Multigraph (Fin 5) (Fin 6) where
  u := ![3, 3, 3, 4, 4, 4]
  v := ![0, 1, 2, 0, 1, 2]
  loopless := by decide

/-- All 32 even subsets of the 6 ports (`0,1` at tip `0`; `2,3` at tip `1`; `4,5` at tip `2`). -/
def evenPortPatterns : Finset (Finset (Fin 6)) :=
  Finset.univ.filter fun P => Even P.card

/-- Number of chosen ports at tip `i ∈ Fin 3`. -/
def portCount (P : Finset (Fin 6)) (i : Fin 3) : ℕ :=
  (P.filter fun p => p.val / 2 = i.val).card

/-- Tips receiving at least one chosen port. -/
def activeTips (P : Finset (Fin 6)) : Finset (Fin 3) :=
  Finset.univ.filter fun i => 0 < portCount P i

/-- Tips receiving an odd number of chosen ports (the required gadget parity boundary). -/
def oddTips (P : Finset (Fin 6)) : Finset (Fin 3) :=
  Finset.univ.filter fun i => Odd (portCount P i)

/-- Embedding of `oddTips P` into the 5-vertex `K_{2,3}` gadget (`Fin 5`). -/
def oddTips5 (P : Finset (Fin 6)) : Finset (Fin 5) :=
  Finset.univ.filter fun x => ∃ h : x.val < 3, (⟨x.val, h⟩ : Fin 3) ∈ oddTips P

/-- Valid external component labeling on the 3 tips: any two odd tips must lie in the same
external component (forced by component handshaking in `M`). -/
def ValidExtLab (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) : Prop :=
  ∀ i ∈ oddTips P, ∀ j ∈ oddTips P, lab i = lab j

instance instDecValidExtLab (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) :
    Decidable (ValidExtLab P lab) := by
  unfold ValidExtLab; infer_instance

/-- Glued graph on `K_3` combining gadget join `J` with external component equivalences
between active tips. -/
def gluedGraphK3 (J : Finset (Fin 3)) (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) :
    SimpleGraph (Fin 3) where
  Adj x y := (gadgetK3.toSimpleGraph J).Adj x y ∨
    (x ≠ y ∧ x ∈ activeTips P ∧ y ∈ activeTips P ∧ lab x = lab y)
  symm := ⟨fun x y h => by
    rcases h with h1 | ⟨hne, hx, hy, hl⟩
    · exact Or.inl h1.symm
    · exact Or.inr ⟨hne.symm, hy, hx, hl.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h1 | ⟨hne, _⟩
    · exact SimpleGraph.irrefl _ h1
    · exact hne rfl⟩

/-- Glued graph on `K_{2,3}` combining gadget join `J` with external component equivalences
between active tips. -/
def gluedGraphK23 (J : Finset (Fin 6)) (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) :
    SimpleGraph (Fin 5) where
  Adj x y := (gadgetK23.toSimpleGraph J).Adj x y ∨
    (x ≠ y ∧ ∃ (hx : x.val < 3) (hy : y.val < 3),
      (⟨x.val, hx⟩ : Fin 3) ∈ activeTips P ∧
      (⟨y.val, hy⟩ : Fin 3) ∈ activeTips P ∧
      lab ⟨x.val, hx⟩ = lab ⟨y.val, hy⟩)
  symm := ⟨fun x y h => by
    rcases h with h1 | ⟨hne, hx, hy, hax, hay, hl⟩
    · exact Or.inl h1.symm
    · exact Or.inr ⟨hne.symm, hy, hx, hay, hax, hl.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h1 | ⟨hne, _⟩
    · exact SimpleGraph.irrefl _ h1
    · exact hne rfl⟩

instance instDecRelGluedK3 (J : Finset (Fin 3)) (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) :
    DecidableRel (gluedGraphK3 J P lab).Adj := by
  intro x y; unfold gluedGraphK3 Multigraph.toSimpleGraph; infer_instance

instance instDecRelGluedK23 (J : Finset (Fin 6)) (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) :
    DecidableRel (gluedGraphK23 J P lab).Adj := by
  intro x y; unfold gluedGraphK23 Multigraph.toSimpleGraph; infer_instance

section CMeetDefs
open scoped Classical

/-- Number of nonempty components meeting the `K_3` gadget under join `J`, port set `P`,
and external tip labeling `lab`. -/
noncomputable def cMeetK3 (J : Finset (Fin 3)) (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) : ℕ :=
  (Finset.univ.filter fun c : (gluedGraphK3 J P lab).ConnectedComponent =>
    ∃ x : Fin 3, (gluedGraphK3 J P lab).connectedComponentMk x = c ∧
      (0 < gadgetK3.deg J x ∨ x ∈ activeTips P)).card

/-- Number of nonempty components meeting the `K_{2,3}` gadget under join `J`, port set `P`,
and external tip labeling `lab`. -/
noncomputable def cMeetK23 (J : Finset (Fin 6)) (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) : ℕ :=
  (Finset.univ.filter fun c : (gluedGraphK23 J P lab).ConnectedComponent =>
    ∃ x : Fin 5, (gluedGraphK23 J P lab).connectedComponentMk x = c ∧
      (0 < gadgetK23.deg J x ∨ ∃ h : x.val < 3, (⟨x.val, h⟩ : Fin 3) ∈ activeTips P)).card

end CMeetDefs

/-- Canonical representative of a `Fin 3 → Fin 3` labeling (one of the 5 equivalence patterns
on `Fin 3`). -/
def canonicalLab (lab : Fin 3 → Fin 3) : Fin 3 → Fin 3 :=
  fun i =>
    if i = 0 then 0
    else if i = 1 then (if lab 1 = lab 0 then 0 else 1)
    else if lab 2 = lab 0 then 0 else if lab 2 = lab 1 then 1 else 2

lemma canonicalLab_eq_iff (lab : Fin 3 → Fin 3) (i j : Fin 3) :
    canonicalLab lab i = canonicalLab lab j ↔ lab i = lab j := by
  fin_cases i <;> fin_cases j <;> simp only [canonicalLab] <;>
    split_ifs <;> grind

/-- The 5 canonical external equivalence labelings on the 3 tips, indexed by `Fin 5`. -/
def canonLabFn : Fin 5 → (Fin 3 → Fin 3)
  | 0 => fun _ => 0
  | 1 => ![0, 0, 2]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 1, 1]
  | 4 => ![0, 1, 2]

lemma exists_canonLabFn (lab : Fin 3 → Fin 3) :
    ∃ idx : Fin 5, canonicalLab lab = canonLabFn idx := by
  by_cases h10 : lab 1 = lab 0
  · by_cases h20 : lab 2 = lab 0
    · exact ⟨0, by funext i; fin_cases i <;> simp [canonicalLab, canonLabFn, h10, h20]⟩
    · refine ⟨1, ?_⟩
      funext i; fin_cases i <;> simp [canonicalLab, canonLabFn, h10, h20]
  · by_cases h20 : lab 2 = lab 0
    · exact ⟨2, by funext i; fin_cases i <;> simp [canonicalLab, canonLabFn, h10, h20]⟩
    · by_cases h21 : lab 2 = lab 1
      · exact ⟨3, by funext i; fin_cases i <;> simp [canonicalLab, canonLabFn, h10, h21]⟩
      · exact ⟨4, by funext i; fin_cases i <;> simp [canonicalLab, canonLabFn, h10, h20, h21]⟩

lemma gluedGraphK3_canonical (J : Finset (Fin 3)) (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) :
    gluedGraphK3 J P lab = gluedGraphK3 J P (canonicalLab lab) := by
  ext x y
  simp only [gluedGraphK3, canonicalLab_eq_iff]

lemma gluedGraphK23_canonical (J : Finset (Fin 6)) (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) :
    gluedGraphK23 J P lab = gluedGraphK23 J P (canonicalLab lab) := by
  ext x y
  simp only [gluedGraphK23, canonicalLab_eq_iff]

lemma cMeetK3_eq_comp (J : Finset (Fin 3)) (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) :
    cMeetK3 J P lab = countMeetingCompsComp (gluedGraphK3 J P lab)
      (fun x => decide (0 < gadgetK3.deg J x ∨ x ∈ activeTips P)) := by
  unfold cMeetK3
  rw [← card_meeting_components_eq]
  apply congrArg Finset.card
  ext c; simp

lemma cMeetK23_eq_comp (J : Finset (Fin 6)) (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) :
    cMeetK23 J P lab = countMeetingCompsComp (gluedGraphK23 J P lab)
      (fun x => decide (0 < gadgetK23.deg J x ∨ ∃ h : x.val < 3, (⟨x.val, h⟩ : Fin 3) ∈ activeTips P)) := by
  unfold cMeetK23
  rw [← card_meeting_components_eq]
  apply congrArg Finset.card
  ext c; simp

/-- The 6 orbit shapes of even port patterns, classified by sorted multiset of `(portCount P 0,
portCount P 1, portCount P 2)`. -/
inductive PortOrbit
  | o000 | o200 | o110 | o220 | o211 | o222
  deriving DecidableEq, Repr

def portOrbit (P : Finset (Fin 6)) : PortOrbit :=
  let c0 := portCount P 0
  let c1 := portCount P 1
  let c2 := portCount P 2
  let s := c0 + c1 + c2
  if s = 0 then .o000
  else if s = 6 then .o222
  else if s = 2 then
    if c0 = 2 ∨ c1 = 2 ∨ c2 = 2 then .o200 else .o110
  else
    if c0 = 0 ∨ c1 = 0 ∨ c2 = 0 then .o220 else .o211

/-- Orbit counts over all 32 even port patterns: `1, 3, 12, 3, 12, 1` (sum = `32`). -/
theorem evenPortPatterns_orbit_counts :
    evenPortPatterns.card = 32 ∧
    (evenPortPatterns.filter fun P => portOrbit P = .o000).card = 1 ∧
    (evenPortPatterns.filter fun P => portOrbit P = .o200).card = 3 ∧
    (evenPortPatterns.filter fun P => portOrbit P = .o110).card = 12 ∧
    (evenPortPatterns.filter fun P => portOrbit P = .o220).card = 3 ∧
    (evenPortPatterns.filter fun P => portOrbit P = .o211).card = 12 ∧
    (evenPortPatterns.filter fun P => portOrbit P = .o222).card = 1 := by
  decide

/-- Exact coset cardinalities of `K_3` (`2`) and `K_{2,3}` (`4`) for every even port pattern. -/
theorem gadget_coset_cards :
    ∀ P ∈ evenPortPatterns,
      (gadgetK3.coset (oddTips P)).card = 2 ∧
      (gadgetK23.coset (oddTips5 P)).card = 4 := by
  decide

/-- Computable sum of `cMeetK3` over the `2` joins in `gadgetK3.coset (oddTips P)`. -/
def sumCMeetK3Comp (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) : ℕ :=
  ∑ J ∈ gadgetK3.coset (oddTips P),
    countMeetingCompsComp (gluedGraphK3 J P lab)
      (fun x => decide (0 < gadgetK3.deg J x ∨ x ∈ activeTips P))

/-- Computable sum of `cMeetK23` over the `4` joins in `gadgetK23.coset (oddTips5 P)`. -/
def sumCMeetK23Comp (P : Finset (Fin 6)) (lab : Fin 3 → Fin 3) : ℕ :=
  ∑ J ∈ gadgetK23.coset (oddTips5 P),
    countMeetingCompsComp (gluedGraphK23 J P lab)
      (fun x => decide (0 < gadgetK23.deg J x ∨ ∃ h : x.val < 3, (⟨x.val, h⟩ : Fin 3) ∈ activeTips P))

/-- Per-orbit exact excess bound on the 5 canonical external labelings:
- `o110` and `o211` have ZERO excess (`S_{23} = 2 * S_3`);
- `o000, o200, o220, o222` have excess at most `1` in `4×` units (`S_{23} ≤ 2 * S_3 + 1`). -/
private lemma canon_orbit_excess_check :
    ∀ P ∈ evenPortPatterns, ∀ idx : Fin 5,
      ValidExtLab P (canonLabFn idx) →
      ((portOrbit P = .o110 ∨ portOrbit P = .o211) →
        sumCMeetK23Comp P (canonLabFn idx) = 2 * sumCMeetK3Comp P (canonLabFn idx)) ∧
      ((portOrbit P = .o000 ∨ portOrbit P = .o200 ∨ portOrbit P = .o220 ∨ portOrbit P = .o222) →
        sumCMeetK23Comp P (canonLabFn idx) ≤ 2 * sumCMeetK3Comp P (canonLabFn idx) + 1) := by
  decide

/-- Pointwise excess bound for EVERY even port pattern `P` and EVERY valid external
component labeling `lab : Fin 3 → Fin 3`. -/
theorem K23_vs_triangle_pointwise (P : Finset (Fin 6)) (hP : P ∈ evenPortPatterns)
    (lab : Fin 3 → Fin 3) (hval : ValidExtLab P lab) :
    ((portOrbit P = .o110 ∨ portOrbit P = .o211) →
      (∑ J ∈ gadgetK23.coset (oddTips5 P), cMeetK23 J P lab) =
        2 * (∑ J ∈ gadgetK3.coset (oddTips P), cMeetK3 J P lab)) ∧
    ((portOrbit P = .o000 ∨ portOrbit P = .o200 ∨ portOrbit P = .o220 ∨ portOrbit P = .o222) →
      (∑ J ∈ gadgetK23.coset (oddTips5 P), cMeetK23 J P lab) ≤
        2 * (∑ J ∈ gadgetK3.coset (oddTips P), cMeetK3 J P lab) + 1) := by
  obtain ⟨idx, hidx⟩ := exists_canonLabFn lab
  have hval' : ValidExtLab P (canonLabFn idx) := by
    intro i hi j hj
    rw [← hidx]
    exact (canonicalLab_eq_iff lab i j).mpr (hval i hi j hj)
  have h3 : (∑ J ∈ gadgetK3.coset (oddTips P), cMeetK3 J P lab) =
      sumCMeetK3Comp P (canonLabFn idx) := by
    unfold sumCMeetK3Comp
    apply Finset.sum_congr rfl
    intro J _
    rw [cMeetK3_eq_comp]
    congr 1
    rw [← hidx]
    exact gluedGraphK3_canonical J P lab
  have h23 : (∑ J ∈ gadgetK23.coset (oddTips5 P), cMeetK23 J P lab) =
      sumCMeetK23Comp P (canonLabFn idx) := by
    unfold sumCMeetK23Comp
    apply Finset.sum_congr rfl
    intro J _
    rw [cMeetK23_eq_comp]
    congr 1
    rw [← hidx]
    exact gluedGraphK23_canonical J P lab
  rw [h3, h23]
  exact canon_orbit_excess_check P hP idx hval'

/-- **Exact `K_{2,3}` vs `K_3` Replacement Excess Theorem (Lemma 4.4 / `K_{2,3}`-to-triangle replacement):**
For ANY assignment `extLab` of valid external component labelings to the 32 even port patterns
of the 3-tip gadget:
1. Division-free integer form (scaled by `4 * 32 = 128`):
   `∑_{P} ∑_{J ∈ coset_{K23}} cMeetK23 ≤ 2 * ∑_{P} ∑_{J ∈ coset_{K3}} cMeetK3 + 8`.
2. Exact rational expectation form:
   the mean component excess from `K_3` to `K_{2,3}` is at most `8 / (4 * 32) = 1 / 16`. -/
theorem K23_vs_triangle_excess
    (extLab : Finset (Fin 6) → (Fin 3 → Fin 3))
    (hval : ∀ P ∈ evenPortPatterns, ValidExtLab P (extLab P)) :
    (∑ P ∈ evenPortPatterns, ∑ J ∈ gadgetK23.coset (oddTips5 P), cMeetK23 J P (extLab P)) ≤
      2 * (∑ P ∈ evenPortPatterns, ∑ J ∈ gadgetK3.coset (oddTips P), cMeetK3 J P (extLab P)) + 8 ∧
    ((∑ P ∈ evenPortPatterns, ∑ J ∈ gadgetK23.coset (oddTips5 P), cMeetK23 J P (extLab P) : ℚ) /
        (4 * 32)) ≤
      ((∑ P ∈ evenPortPatterns, ∑ J ∈ gadgetK3.coset (oddTips P), cMeetK3 J P (extLab P) : ℚ) /
        (2 * 32)) + 1 / 16 := by
  have hbound : ∀ P ∈ evenPortPatterns,
      (∑ J ∈ gadgetK23.coset (oddTips5 P), cMeetK23 J P (extLab P)) ≤
        2 * (∑ J ∈ gadgetK3.coset (oddTips P), cMeetK3 J P (extLab P)) +
          (if portOrbit P = .o110 ∨ portOrbit P = .o211 then 0 else 1) := by
    intro P hP
    have hpt := K23_vs_triangle_pointwise P hP (extLab P) (hval P hP)
    cases ho : portOrbit P with
    | o110 =>
      have := hpt.1 (Or.inl ho); simp [this]
    | o211 =>
      have := hpt.1 (Or.inr ho); simp [this]
    | o000 =>
      have := hpt.2 (Or.inl ho); simp [this]
    | o200 =>
      have := hpt.2 (Or.inr (Or.inl ho)); simp [this]
    | o220 =>
      have := hpt.2 (Or.inr (Or.inr (Or.inl ho))); simp [this]
    | o222 =>
      have := hpt.2 (Or.inr (Or.inr (Or.inr ho))); simp [this]
  have hsum8 : (∑ P ∈ evenPortPatterns,
      if portOrbit P = .o110 ∨ portOrbit P = .o211 then (0 : ℕ) else 1) = 8 := by
    decide
  have hnat :
      (∑ P ∈ evenPortPatterns, ∑ J ∈ gadgetK23.coset (oddTips5 P), cMeetK23 J P (extLab P)) ≤
        2 * (∑ P ∈ evenPortPatterns, ∑ J ∈ gadgetK3.coset (oddTips P), cMeetK3 J P (extLab P)) + 8 := by
    calc (∑ P ∈ evenPortPatterns, ∑ J ∈ gadgetK23.coset (oddTips5 P), cMeetK23 J P (extLab P))
        ≤ ∑ P ∈ evenPortPatterns,
            (2 * (∑ J ∈ gadgetK3.coset (oddTips P), cMeetK3 J P (extLab P)) +
              (if portOrbit P = .o110 ∨ portOrbit P = .o211 then 0 else 1)) :=
          Finset.sum_le_sum hbound
      _ = (∑ P ∈ evenPortPatterns,
            2 * (∑ J ∈ gadgetK3.coset (oddTips P), cMeetK3 J P (extLab P))) +
          (∑ P ∈ evenPortPatterns,
            if portOrbit P = .o110 ∨ portOrbit P = .o211 then 0 else 1) :=
          Finset.sum_add_distrib
      _ = 2 * (∑ P ∈ evenPortPatterns, ∑ J ∈ gadgetK3.coset (oddTips P), cMeetK3 J P (extLab P)) + 8 := by
          rw [← Finset.mul_sum, hsum8]
  refine ⟨hnat, ?_⟩
  have hq : ((∑ P ∈ evenPortPatterns, ∑ J ∈ gadgetK23.coset (oddTips5 P), cMeetK23 J P (extLab P) : ℕ) : ℚ) ≤
      (2 * (∑ P ∈ evenPortPatterns, ∑ J ∈ gadgetK3.coset (oddTips P), cMeetK3 J P (extLab P)) + 8 : ℕ) := by
    exact_mod_cast hnat
  push_cast at hq ⊢
  linarith

end K23VsTriangle

/-! ### Part 3: Cubic `C0` Deletion Loss Table (Lengths `k = 4, 5, 6, 7, 8`) -/

section DeletionLossTable

/-- Integer combinatorial sum for `2s` chosen exits on a shortest circuit of length `k`:
`∑_{x=s}^{k-s} C(x - 1, s - 1) * C(k - x - 1, s - 1) * |k - 2x|`. -/
def deletionLossCoreSum (k s : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc s (k - s),
    Nat.choose (x - 1) (s - 1) * Nat.choose (k - x - 1) (s - 1) * Int.natAbs ((k : ℤ) - 2 * x)

/-- Rational contribution of `2s` chosen exits (`s ≥ 1`) to the summed deletion loss:
`((s - 1) / (4 * s)) * deletionLossCoreSum k s`. -/
def deletionLossTerm (k s : ℕ) : ℚ :=
  if s = 0 then (1 : ℚ) / 2
  else (((s - 1 : ℕ) : ℚ) / (4 * (s : ℚ))) * (deletionLossCoreSum k s : ℚ)

/-- Total deletion loss summed over all `2^(k - 1)` even exit subsets of a circuit of length `k`. -/
def totalDeletionLoss (k : ℕ) : ℚ :=
  ∑ s ∈ Finset.range (k / 2 + 1), deletionLossTerm k s

/-- Mean deletion loss averaged over all `2^(k - 1)` even exit subsets. -/
def meanDeletionLoss (k : ℕ) : ℚ :=
  totalDeletionLoss k / ((2 : ℚ) ^ (k - 1))

private lemma deletionLossCoreSum_values :
    deletionLossCoreSum 4 2 = 0 ∧
    deletionLossCoreSum 5 2 = 4 ∧
    deletionLossCoreSum 6 2 = 12 ∧
    deletionLossCoreSum 6 3 = 0 ∧
    deletionLossCoreSum 7 2 = 36 ∧
    deletionLossCoreSum 7 3 = 6 ∧
    deletionLossCoreSum 8 2 = 72 ∧
    deletionLossCoreSum 8 3 = 24 ∧
    deletionLossCoreSum 8 4 = 0 := by
  decide

/-- **Cubic `C0` Deletion Loss Table (Section 3.3):**
Exact machine verification of every per-`s` entry, total sum, and mean deletion loss for
circuit lengths `k = 4, 5, 6, 7, 8`:
- `k = 4`: total `1/2`, mean `1/16 ≤ 2/16`
- `k = 5`: total `1`, mean `1/16 ≤ 2/16`
- `k = 6`: total `2`, mean `1/16 ≤ 2/16`
- `k = 7`: total `6`, mean `3/32 ≤ 2/16`
- `k = 8`: total `27/2`, mean `27/256 ≤ 2/16`. -/
theorem cubic_deletion_loss_table :
    -- Individual `(k, s)` entries matching Section 3.3
    (deletionLossTerm 4 0 = 1 / 2 ∧ deletionLossTerm 4 1 = 0 ∧ deletionLossTerm 4 2 = 0) ∧
    (deletionLossTerm 5 0 = 1 / 2 ∧ deletionLossTerm 5 1 = 0 ∧ deletionLossTerm 5 2 = 1 / 2) ∧
    (deletionLossTerm 6 0 = 1 / 2 ∧ deletionLossTerm 6 1 = 0 ∧ deletionLossTerm 6 2 = 3 / 2 ∧
      deletionLossTerm 6 3 = 0) ∧
    (deletionLossTerm 7 0 = 1 / 2 ∧ deletionLossTerm 7 1 = 0 ∧ deletionLossTerm 7 2 = 9 / 2 ∧
      deletionLossTerm 7 3 = 1) ∧
    (deletionLossTerm 8 0 = 1 / 2 ∧ deletionLossTerm 8 1 = 0 ∧ deletionLossTerm 8 2 = 9 ∧
      deletionLossTerm 8 3 = 4 ∧ deletionLossTerm 8 4 = 0) ∧
    -- Totals
    (totalDeletionLoss 4 = 1 / 2 ∧
     totalDeletionLoss 5 = 1 ∧
     totalDeletionLoss 6 = 2 ∧
     totalDeletionLoss 7 = 6 ∧
     totalDeletionLoss 8 = 27 / 2) ∧
    -- Exact mean deletion losses
    (meanDeletionLoss 4 = 1 / 16 ∧
     meanDeletionLoss 5 = 1 / 16 ∧
     meanDeletionLoss 6 = 1 / 16 ∧
     meanDeletionLoss 7 = 3 / 32 ∧
     meanDeletionLoss 8 = 27 / 256) ∧
    -- All mean deletion losses are ≤ 2 / 16 (= 1 / 8)
    (∀ k ∈ ({4, 5, 6, 7, 8} : Finset ℕ), meanDeletionLoss k ≤ 2 / 16) := by
  rcases deletionLossCoreSum_values with ⟨hc42, hc52, hc62, hc63, hc72, hc73, hc82, hc83, hc84⟩
  have ht40 : deletionLossTerm 4 0 = 1 / 2 := by simp only [deletionLossTerm]; norm_num
  have ht41 : deletionLossTerm 4 1 = 0 := by simp only [deletionLossTerm]; norm_num
  have ht42 : deletionLossTerm 4 2 = 0 := by simp only [deletionLossTerm, hc42]; norm_num
  have ht50 : deletionLossTerm 5 0 = 1 / 2 := by simp only [deletionLossTerm]; norm_num
  have ht51 : deletionLossTerm 5 1 = 0 := by simp only [deletionLossTerm]; norm_num
  have ht52 : deletionLossTerm 5 2 = 1 / 2 := by simp only [deletionLossTerm, hc52]; norm_num
  have ht60 : deletionLossTerm 6 0 = 1 / 2 := by simp only [deletionLossTerm]; norm_num
  have ht61 : deletionLossTerm 6 1 = 0 := by simp only [deletionLossTerm]; norm_num
  have ht62 : deletionLossTerm 6 2 = 3 / 2 := by simp only [deletionLossTerm, hc62]; norm_num
  have ht63 : deletionLossTerm 6 3 = 0 := by simp only [deletionLossTerm, hc63]; norm_num
  have ht70 : deletionLossTerm 7 0 = 1 / 2 := by simp only [deletionLossTerm]; norm_num
  have ht71 : deletionLossTerm 7 1 = 0 := by simp only [deletionLossTerm]; norm_num
  have ht72 : deletionLossTerm 7 2 = 9 / 2 := by simp only [deletionLossTerm, hc72]; norm_num
  have ht73 : deletionLossTerm 7 3 = 1 := by simp only [deletionLossTerm, hc73]; norm_num
  have ht80 : deletionLossTerm 8 0 = 1 / 2 := by simp only [deletionLossTerm]; norm_num
  have ht81 : deletionLossTerm 8 1 = 0 := by simp only [deletionLossTerm]; norm_num
  have ht82 : deletionLossTerm 8 2 = 9 := by simp only [deletionLossTerm, hc82]; norm_num
  have ht83 : deletionLossTerm 8 3 = 4 := by simp only [deletionLossTerm, hc83]; norm_num
  have ht84 : deletionLossTerm 8 4 = 0 := by simp only [deletionLossTerm, hc84]; norm_num
  have htot4 : totalDeletionLoss 4 = 1 / 2 := by
    simp only [totalDeletionLoss, Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, ht40, ht41, ht42]; norm_num
  have htot5 : totalDeletionLoss 5 = 1 := by
    simp only [totalDeletionLoss, Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, ht50, ht51, ht52]; norm_num
  have htot6 : totalDeletionLoss 6 = 2 := by
    simp only [totalDeletionLoss, Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, ht60, ht61, ht62, ht63]; norm_num
  have htot7 : totalDeletionLoss 7 = 6 := by
    simp only [totalDeletionLoss, Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, ht70, ht71, ht72, ht73]; norm_num
  have htot8 : totalDeletionLoss 8 = 27 / 2 := by
    simp only [totalDeletionLoss, Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, ht80, ht81, ht82, ht83, ht84]; norm_num
  have hm4 : meanDeletionLoss 4 = 1 / 16 := by simp only [meanDeletionLoss, htot4]; norm_num
  have hm5 : meanDeletionLoss 5 = 1 / 16 := by simp only [meanDeletionLoss, htot5]; norm_num
  have hm6 : meanDeletionLoss 6 = 1 / 16 := by simp only [meanDeletionLoss, htot6]; norm_num
  have hm7 : meanDeletionLoss 7 = 3 / 32 := by simp only [meanDeletionLoss, htot7]; norm_num
  have hm8 : meanDeletionLoss 8 = 27 / 256 := by simp only [meanDeletionLoss, htot8]; norm_num
  refine ⟨⟨ht40, ht41, ht42⟩, ⟨ht50, ht51, ht52⟩, ⟨ht60, ht61, ht62, ht63⟩,
    ⟨ht70, ht71, ht72, ht73⟩, ⟨ht80, ht81, ht82, ht83, ht84⟩,
    ⟨htot4, htot5, htot6, htot7, htot8⟩, ⟨hm4, hm5, hm6, hm7, hm8⟩, ?_⟩
  intro k hk
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [hm4]; norm_num
  · rw [hm5]; norm_num
  · rw [hm6]; norm_num
  · rw [hm7]; norm_num
  · rw [hm8]; norm_num

end DeletionLossTable

end CubicTSP.Coset
