module
public import CubicTSP.BlockGluing
public import CubicTSP.QuarticExpansionAndTheorem2
public import CubicTSP.CosetBridge

@[expose] public section

/-!
# Shared Definitions for the End-to-End `8/9` Cubic Uniform Tour Cover Proof

This module provides the lightweight shared structures and predicates used across the
parallel Lean 4 formalization of Sections 7–10 of *Random Even Subgraphs and the Four-Thirds
Conjecture for `2/3`-Uniform Points*:
- `IsTwoFactor`, `MeetsThreeFourCuts`, `HasForbiddenSquare`, and `BlockFactor` (Section 8);
- `RootedBlockTree` tracking the global root `ρ` and each child block's cap vertex (Section 7);
- `MarkedKind` and `TargetParam` (`base89` at `w = 8/9` and `strictSlack` at `w_* = 8/9 - 1/23040`)
  (Sections 9–10).
-/

open Finset BigOperators
open CubicTSP.Coset
open CubicTSP.Reduction
open CubicTSP.BlockGluing

namespace CubicTSP.EightNinths

section GraphPredicates

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A 2-factor of `H`: every vertex has exact degree `2` in `F`. -/
def IsTwoFactor (H : Coset.Multigraph V E) (F : Finset E) : Prop :=
  ∀ v : V, H.deg F v = 2

/-- `F` meets every nonempty proper cut of `H` of size at most `4`. -/
def MeetsThreeFourCuts (H : Coset.Multigraph V E) (F : Finset E) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    (H.edgesCut S).card ≤ 4 → (F ∩ H.edgesCut S).Nonempty

/-- A forbidden alternating square avoiding the designated vertex `o`:
four distinct vertices `v₀, v₁, v₂, v₃ ≠ o` and four edges `e₀, e₁, e₂, e₃` forming an
alternating 4-cycle where `e₀, e₂ ∈ F` lie in distinct connected components of `(V, F)`
and `e₁, e₃ ∉ F`. -/
def HasForbiddenSquare (H : Coset.Multigraph V E) (F : Finset E) (o : V) : Prop :=
  ∃ (v : Fin 4 → V) (e : Fin 4 → E),
    Function.Injective v ∧ (∀ i : Fin 4, v i ≠ o) ∧
    (∀ i : Fin 4,
      (H.u (e i) = v i ∧ H.v (e i) = v (i + 1)) ∨
      (H.u (e i) = v (i + 1) ∧ H.v (e i) = v i)) ∧
    e 0 ∈ F ∧ e 2 ∈ F ∧ e 1 ∉ F ∧ e 3 ∉ F ∧
    ¬ (H.toSimpleGraph F).Reachable (v 0) (v 2)

/-- A valid minimal-block 2-factor at designated vertex `o`: a 2-factor meeting all 3- and
4-edge cuts with no forbidden alternating square avoiding `o`. -/
structure BlockFactor (B : Coset.Multigraph V E) (o : V) where
  edges : Finset E
  isTwoFactor : IsTwoFactor B edges
  meetsCuts : MeetsThreeFourCuts B edges
  noSquare : ¬ HasForbiddenSquare B edges o

/-- Number of connected components of `(V, A)` in a `Coset.Multigraph`. -/
noncomputable def numComponents (H : Coset.Multigraph V E) (A : Finset E) : ℕ :=
  Nat.card (H.toSimpleGraph A).ConnectedComponent

/-- Rational edge marginal `Pr_μ(e ∈ A)` of a distribution `μ` on `G.coset ∅`. -/
noncomputable def edgeMarginal (G : Coset.Multigraph V E) (μ : Finset E → ℚ) (e : E) : ℚ :=
  ∑ A ∈ (G.coset ∅).filter (fun A => e ∈ A), μ A

omit [Fintype V] in
/-- Complement of a 2-factor is a perfect matching in a cubic multigraph. -/
lemma isTwoFactor_iff_compl_isPerfectMatching
    (H : Coset.Multigraph V E) (hreg : Reduction.IsRegular H 3) (F : Finset E) :
    IsTwoFactor H F ↔ IsPerfectMatching H (Finset.univ \ F) := by
  constructor
  · intro hF v
    have hsum : H.deg F v + H.deg (Finset.univ \ F) v = H.deg Finset.univ v := by
      unfold Coset.Multigraph.deg
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext e
        simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [mem_filter, mem_sdiff, mem_univ, true_and] at he1 he2
        exact he2.1 he1.1
    have htot : H.deg Finset.univ v = 3 := hreg v
    have hFv : H.deg F v = 2 := hF v
    omega
  · intro hM v
    have hsum : H.deg F v + H.deg (Finset.univ \ F) v = H.deg Finset.univ v := by
      unfold Coset.Multigraph.deg
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext e
        simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [mem_filter, mem_sdiff, mem_univ, true_and] at he1 he2
        exact he2.1 he1.1
    have htot : H.deg Finset.univ v = 3 := hreg v
    have hMv : H.deg (Finset.univ \ F) v = 1 := hM v
    omega

end GraphPredicates

/-- Rooted hierarchical 3-edge-cut decomposition tree keeping the designated vertex `o`
inside the left shore at every split and assigning the cap vertex `none` to the right child. -/
inductive RootedBlockTree.{u} :
    ∀ {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E],
      (G : Coset.Multigraph V E) → V → Type (u + 1)
  | leaf {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (B : Coset.Multigraph V E) (o : V)
      (hmin : IsMinimalCubicBlock B) : RootedBlockTree B o
  | split {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Coset.Multigraph V E) (o : V) (S : Finset V)
      (ho : o ∈ S) (hS : IsProperThreeEdgeCut G S)
      (left : RootedBlockTree (leftBlock G S) (some ⟨o, ho⟩))
      (right : RootedBlockTree (rightBlock G S) none) :
      RootedBlockTree G o

/-- Classification of marked factor groups in the Section 9 deletion analysis. -/
inductive MarkedKind
  | purePentagon
  | pureHexagon
  | petal5
  | petal6
  deriving DecidableEq, Repr

/-- Target load parameter for Section 10: base `8/9` or strict slack `8/9 - 1/23040`. -/
inductive TargetParam
  | base89
  | strictSlack
  deriving DecidableEq, Repr

/-- Rational target edge load `w` associated to `TargetParam`. -/
def TargetParam.val : TargetParam → ℚ
  | .base89 => 8 / 9
  | .strictSlack => 8 / 9 - 1 / 23040

lemma TargetParam.val_ge_two_thirds (tp : TargetParam) : (2 : ℚ) / 3 ≤ tp.val := by
  cases tp <;> norm_num [TargetParam.val]

lemma TargetParam.val_le_eight_ninths (tp : TargetParam) : tp.val ≤ 8 / 9 := by
  cases tp <;> norm_num [TargetParam.val]

end CubicTSP.EightNinths
