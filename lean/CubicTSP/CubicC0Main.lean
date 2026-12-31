module
public import CubicTSP.C0LongGirth

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Finset
open scoped BigOperators Classical

namespace CubicTSP.Multigraph

/-! # Unconditional Lemma `C0` and Unconditional Cubic `11/8 - 3/(4n)` Uniform Tour Cover

Combines all six cases by strong induction on vertex order `N`:
1. Base case `N = 2` (`satisfiesC0_of_card_eq_two`),
2. Base case `N = 4` (`satisfiesC0_of_card_eq_four`),
3. Proper 3-edge-cut (`satisfiesC0_of_proper_three_cut`),
4. Proper 4-edge-cut (`satisfiesC0_of_proper_four_cut`),
5. Shortest circuit `4 ≤ k ≤ 8` (`satisfiesC0_of_short_cycle`),
6. Girth at least 9 (`satisfiesC0_of_long_girth`).

Produces completely unconditional, `sorry`-free proofs (standard axioms only):
- `cubic_C0_universal : CubicC0Universal`
- `satisfiesC0_of_cubic_3ec` (for arbitrary finite `V, E`)
- `cubic_eleven_eighths_unconditional` (`E[W_e] ≤ 11/12 - 1/(2n)`, ratio `11/8 - 3/(4n)`).
-/

section Reindex

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Reindex any finite loopless multigraph onto canonical `Fin |V|` and `Fin |E|`. -/
def reindexFin (G : Multigraph V E) :
    Multigraph (Fin (Fintype.card V)) (Fin (Fintype.card E)) where
  a e := Fintype.equivFin V (G.a ((Fintype.equivFin E).symm e))
  b e := Fintype.equivFin V (G.b ((Fintype.equivFin E).symm e))
  loopless _ h := G.loopless _ ((Fintype.equivFin V).injective h)

/-- Canonical isomorphism `G ≃ reindexFin G`. -/
def isoReindexFin (G : Multigraph V E) : Iso G (reindexFin G) where
  vEquiv := Fintype.equivFin V
  eEquiv := Fintype.equivFin E
  endpoints e := Or.inl ⟨by simp [reindexFin], by simp [reindexFin]⟩

lemma satisfiesC0_of_iso {V₁ E₁ V₂ E₂ : Type*}
    [Fintype V₁] [Fintype E₁] [DecidableEq V₁] [DecidableEq E₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]
    {G₁ : Multigraph V₁ E₁} {G₂ : Multigraph V₂ E₂} (φ : Iso G₁ G₂) :
    G₁.SatisfiesC0 ↔ G₂.SatisfiesC0 := by
  rw [satisfiesC0_iff_avg, satisfiesC0_iff_avg, φ.avg_cPlus_eq, Fintype.card_congr φ.vEquiv]

lemma cubic_of_iso {V₁ E₁ V₂ E₂ : Type*}
    [Fintype V₁] [Fintype E₁] [DecidableEq V₁] [DecidableEq E₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]
    {G₁ : Multigraph V₁ E₁} {G₂ : Multigraph V₂ E₂} (φ : Iso G₁ G₂) :
    G₁.Cubic ↔ G₂.Cubic := by
  constructor
  · intro hC v₂
    obtain ⟨v₁, rfl⟩ := φ.vEquiv.surjective v₂
    rw [φ.deg_eq v₁]; exact hC v₁
  · intro hC v₁
    rw [← φ.deg_eq v₁]; exact hC (φ.vEquiv v₁)

end Reindex

/-- **Unconditional Lemma `C0` (`CubicC0Universal`, Palomar Target L2)**:
For EVERY finite loopless 3-edge-connected cubic multigraph `H` on `N ≥ 2` vertices,
  `16 * ∑_{A ∈ C(H)} c_+(A) ≤ (N + 10) * |C(H)|`. -/
theorem cubic_C0_universal : CubicC0Universal := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro M H hN2 hC h3
    -- Helper lifting the strong IH to arbitrary finite types `V', E'` with `|V'| < N`:
    have ih_any : ∀ {V' E' : Type _} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
        (H' : Multigraph V' E'), Fintype.card V' < Fintype.card (Fin N) → 2 ≤ Fintype.card V' →
        H'.Cubic → H'.KEdgeConnected 3 → H'.SatisfiesC0 := by
      intro V' E' _ _ _ _ H' hlt hge2 hC' h3'
      rw [Fintype.card_fin] at hlt
      let φ := isoReindexFin H'
      have hC_r : (reindexFin H').Cubic := (cubic_of_iso φ).mp hC'
      have h3_r : (reindexFin H').KEdgeConnected 3 := (φ.kEdgeConnected_iff 3).mp h3'
      exact (satisfiesC0_of_iso φ).mpr (ih (Fintype.card V') hlt (Fintype.card E') (reindexFin H') hge2 hC_r h3_r)
    -- `N` is even (`N = 2`, `N = 4`, or `N ≥ 6`):
    have hEven : Even N := by simpa using H.even_card_of_cubic hC
    by_cases hN_eq2 : N = 2
    · exact satisfiesC0_of_card_eq_two H (by simpa using hN_eq2) hC h3
    · by_cases hN_eq4 : N = 4
      · exact satisfiesC0_of_card_eq_four H (by simpa using hN_eq4) hC h3
      · have hN6 : 6 ≤ N := by rcases hEven with ⟨k, hk⟩; omega
        have hS : H.Simple := H.simple_of_cubic_3ec hC h3 (by simp; omega)
        -- Case 1: Proper 3-edge-cut!
        by_cases h3cut : ∃ S : Finset (Fin N), 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ (H.cut S).card = 3
        · obtain ⟨S, hS2, hSc2, hcut3⟩ := h3cut
          have hSprop : Proper S := ⟨card_pos.mp (by omega), fun hall => by
            rw [hall] at hSc2; simp at hSc2⟩
          have hScprop : Proper Sᶜ := ⟨card_pos.mp (by omega), fun hall => by
            have := congrArg Finset.card hall; rw [card_univ, Fintype.card_fin] at this
            have hsum := card_add_card_compl S; rw [Fintype.card_fin] at hsum; omega⟩
          have hsumV : S.card + Sᶜ.card = N := by simp [card_add_card_compl]
          have hc1 : Fintype.card (Option {x : Fin N // x ∈ S}) = S.card + 1 := by
            rw [Fintype.card_option, Fintype.card_coe]
          have hc2 : Fintype.card (Option {x : Fin N // x ∈ Sᶜ}) = Sᶜ.card + 1 := by
            rw [Fintype.card_option, Fintype.card_coe]
          have hC0_1 : (H.capShore S).SatisfiesC0 :=
            ih_any (H.capShore S) (by rw [hc1, Fintype.card_fin]; omega) (by rw [hc1]; omega)
              (H.capShore_cubic hC hcut3) (H.capShore_threeEdgeConnected h3 hSprop hcut3)
          have hC0_2 : (H.capShore Sᶜ).SatisfiesC0 :=
            ih_any (H.capShore Sᶜ) (by rw [hc2, Fintype.card_fin]; omega) (by rw [hc2]; omega)
              (H.capShore_cubic hC (by rwa [H.cut_compl]))
              (H.capShore_threeEdgeConnected h3 hScprop (by rwa [H.cut_compl]))
          exact H.satisfiesC0_of_proper_three_cut hC h3 hSprop hcut3 hC0_1 hC0_2
        · -- No proper 3-edge-cut!
          have hno3 : H.NoProperThreeCut := by
            intro S hS2 hSc2
            have hSprop : Proper S := ⟨card_pos.mp (by omega), fun hall => by
              rw [hall] at hSc2; simp at hSc2⟩
            have hge3 := h3 S hSprop
            have hne3 : (H.cut S).card ≠ 3 := fun h => h3cut ⟨S, hS2, hSc2, h⟩
            omega
          -- Case 2: Proper 4-edge-cut!
          by_cases h4cut : ∃ S : Finset (Fin N), 3 ≤ S.card ∧ 3 ≤ Sᶜ.card ∧ (H.cut S).card = 4
          · obtain ⟨S, hS3, hSc3, hcut4⟩ := h4cut
            exact satisfiesC0_of_proper_four_cut H hC h3 hno3 hS3 hSc3 hcut4 ih_any
          · -- No proper 4-edge-cut!
            have hno4 : H.NoProperFourCut := by
              intro S hS3 hSc3
              have hge4 := hno3 S (by omega) (by omega)
              have hne4 : (H.cut S).card ≠ 4 := fun h => h4cut ⟨S, hS3, hSc3, h⟩
              omega
            -- Case 3: Girth ≥ 9 vs shortest circuit `4 ≤ k ≤ 8`!
            by_cases hg9 : H.HasNoCycleBelow 9
            · exact satisfiesC0_of_long_girth H hC hS h3 hno3 hno4 hg9
            · -- Extract minimum circuit length `k < 9`!
              have hex_k : ∃ k : ℕ, 3 ≤ k ∧ k < 9 ∧ Nonempty (Circuit H k) := by
                unfold HasNoCycleBelow at hg9
                push Not at hg9
                obtain ⟨k, hk3, hk9, hne⟩ := hg9
                exact ⟨k, hk3, hk9, hne⟩
              let k := Nat.find hex_k
              obtain ⟨hk3, hk9, ⟨B⟩⟩ := Nat.find_spec hex_k
              have hmin : H.HasNoCycleBelow k := by
                intro m hm3 hmk
                rw [← not_nonempty_iff]
                intro hne
                exact Nat.find_min hex_k hmk ⟨hm3, by omega, hne⟩
              -- Rule out triangles (`k = 3`) via `hno3`!
              have hk4 : 4 ≤ k := by
                by_contra hlt4
                have hk3_eq : k = 3 := by omega
                have hScard : B.verts.card = 3 := by rw [B.card_verts]; exact hk3_eq
                have hSccard : B.vertsᶜ.card = N - 3 := by
                  have := card_add_card_compl B.verts; rw [hScard, Fintype.card_fin] at this; omega
                have h4 := hno3 B.verts (by omega) (by omega)
                have hcnt := H.cubic_cut_count hC B.verts
                have hins3 : 3 ≤ (H.inside B.verts).card := by
                  calc 3 = k := hk3_eq.symm
                    _ = B.edges.card := (B.card_edges hS).symm
                    _ ≤ (H.inside B.verts).card := card_le_card B.edges_subset_inside
                omega
              exact satisfiesC0_of_short_cycle H hC hS h3 hno3 hno4 hk4 (by omega) B hmin ih_any

/-- **Unconditional Lemma `C0` for arbitrary finite vertex/edge types `V, E`**. -/
theorem satisfiesC0_of_cubic_3ec {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (H : Multigraph V E)
    (hV : 2 ≤ Fintype.card V) (hC : H.Cubic) (h3 : H.KEdgeConnected 3) :
    H.SatisfiesC0 := by
  let φ := isoReindexFin H
  exact (satisfiesC0_of_iso φ).mpr
    (cubic_C0_universal (Fintype.card V) (Fintype.card E) (reindexFin H) hV
      ((cubic_of_iso φ).mp hC) ((φ.kEdgeConnected_iff 3).mp h3))

/-- **UNCONDITIONAL Cubic `11/8 - 3/(4n)` Uniform Tour Cover Theorem**:
For EVERY finite loopless 3-edge-connected cubic multigraph `G` on `n` vertices (`Nonempty V`),
there exists a single finitely supported law on bounded tours (`W_e ∈ {0, 1, 2}`) satisfying
  `E[W_e] ≤ 11 / 12 - 1 / (2 * n)`
simultaneously for every edge `e : E` (ratio `11 / 8 - 3 / (4 * n)` against `x = (2/3) 1`)! -/
theorem cubic_eleven_eighths_unconditional {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Multigraph V E) [Nonempty V]
    (hC : G.Cubic) (h3 : G.KEdgeConnected 3) :
    ∃ ν : Law {W : E → ℕ // G.TourBounded W},
      ∀ e : E, ν.avg (fun W => (W.1 e : ℝ)) ≤
        11 / 12 - 1 / (2 * (Fintype.card V : ℝ)) :=
  cubic_eleven_eighths_of_C0 cubic_C0_universal G hC h3

/-- **UNCONDITIONAL Cost-Ratio Form**: For any nonnegative edge weights `c : E → ℝ`,
expected tour cost is at most `(11 / 8 - 3 / (4 * n)) * ∑ e, (2 / 3) * c e`. -/
theorem cubic_eleven_eighths_cost_unconditional {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Multigraph V E) [Nonempty V]
    (hC : G.Cubic) (h3 : G.KEdgeConnected 3) :
    ∃ ν : Law {W : E → ℕ // G.TourBounded W},
      ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
        ν.avg (fun W => ∑ e : E, c e * (W.1 e : ℝ)) ≤
          (11 / 8 - 3 / (4 * (Fintype.card V : ℝ))) * ∑ e : E, (2 / 3 : ℝ) * c e :=
  cubic_eleven_eighths_cost_of_C0 cubic_C0_universal G hC h3

end CubicTSP.Multigraph
