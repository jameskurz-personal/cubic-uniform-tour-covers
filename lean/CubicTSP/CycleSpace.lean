module
public import CubicTSP.Multigraph

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators Classical

namespace CubicTSP.Multigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E)

/-! # Binary Cycle Space, Parity Routing, Exact Cardinality, and Quotient Uniformity -/

/-- Even subgraphs contained in a specified edge subset `F`. -/
def cycleSpaceIn (F : Finset E) : Finset (Finset E) :=
  G.cycleSpace.filter fun A => A ⊆ F

theorem cycleSpaceIn_univ : G.cycleSpaceIn Finset.univ = G.cycleSpace := by
  ext A; simp [cycleSpaceIn]

theorem cycleSpaceIn_empty : G.cycleSpaceIn ∅ = {∅} := by
  ext A
  simp only [cycleSpaceIn, mem_filter, mem_singleton, subset_empty]
  constructor
  · exact fun h => h.2
  · rintro rfl; exact ⟨G.empty_mem_cycleSpace, rfl⟩

/-- Toggling by a fixed `T`-join gives a bijection between `cycleSpace` and `joinSet T`. -/
theorem card_joinSet_eq_card_cycleSpace_of_mem {T : Finset V} {A₀ : Finset E}
    (hA₀ : A₀ ∈ G.joinSet T) :
    (G.joinSet T).card = G.cycleSpace.card := by
  have hT : G.TJoin T A₀ := (mem_filter.mp hA₀).2
  refine (Finset.card_bij (fun A _ => symmDiff A₀ A) ?_ ?_ ?_).symm
  · intro A hA
    exact mem_filter.mpr ⟨mem_univ _, G.symmDiff_TJoin_even hT (mem_filter.mp hA).2⟩
  · intro A₁ _ A₂ _ h
    have h' := congrArg (symmDiff A₀) h
    simpa [symmDiff_assoc] using h'
  · intro B hB
    have hBT : G.TJoin T B := (mem_filter.mp hB).2
    refine ⟨symmDiff A₀ B, ?_, by simp⟩
    have hev : G.TJoin (symmDiff T T) (symmDiff A₀ B) := G.symmDiff_TJoin hT hBT
    rw [symmDiff_self, bot_eq_empty, G.TJoin_empty_iff] at hev
    exact mem_filter.mpr ⟨mem_univ _, hev⟩

/-- A single edge `{e}` is a `{a e, b e}`-join. -/
theorem TJoin_singleton (e : E) :
    G.TJoin (symmDiff ({G.a e} : Finset V) {G.b e}) {e} := by
  intro v
  have hne : G.a e ≠ G.b e := G.loopless e
  have hmem : v ∈ symmDiff ({G.a e} : Finset V) {G.b e} ↔ v = G.a e ∨ v = G.b e := by
    simp only [mem_symmDiff, mem_singleton]
    grind
  by_cases hv : v = G.a e ∨ v = G.b e
  · have hstar : e ∈ G.starAt v := (G.mem_starAt v e).mpr (by rcases hv with rfl | rfl <;> simp)
    have hinter : G.starAt v ∩ {e} = {e} := by
      ext x; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hstar, h⟩⟩
    rw [hinter, card_singleton]
    simp [hmem.mpr hv]
  · have hstar : e ∉ G.starAt v := by
      rw [G.mem_starAt]
      rintro (ha | hb)
      · exact hv (Or.inl ha.symm)
      · exact hv (Or.inr hb.symm)
    have hinter : G.starAt v ∩ {e} = ∅ := by
      ext x; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
      intro hx heq; exact hstar (heq ▸ hx)
    rw [hinter, card_empty]
    simp [mt hmem.mp hv]

/-- Parity routing along a walk in `F`: any two vertices reachable in `F` are joined
by a `symmDiff {u} {v}`-join contained in `F`. -/
theorem exists_TJoin_pair_subset {F : Finset E} {u v : V} (hr : G.reach F u v) :
    ∃ P : Finset E, P ⊆ F ∧ G.TJoin (symmDiff ({u} : Finset V) {v}) P := by
  induction hr with
  | refl =>
    exact ⟨∅, empty_subset F, by rw [symmDiff_self, bot_eq_empty, G.TJoin_empty_iff]; exact G.empty_evenSubgraph⟩
  | @tail y z _ hyz ih =>
    obtain ⟨P, hPF, hPT⟩ := ih
    rcases hyz with ⟨e, heF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨symmDiff P {e}, ?_, ?_⟩
      · intro x hx
        rcases mem_symmDiff.mp hx with ⟨hxP, _⟩ | ⟨hxe, _⟩
        · exact hPF hxP
        · exact mem_singleton.mp hxe ▸ heF
      · have h := G.symmDiff_TJoin hPT (G.TJoin_singleton e)
        have hsd : symmDiff (symmDiff ({u} : Finset V) {G.a e})
            (symmDiff ({G.a e} : Finset V) {G.b e}) = symmDiff {u} {G.b e} := by
          ext x; simp only [mem_symmDiff, mem_singleton]; tauto
        rwa [hsd] at h
    · refine ⟨symmDiff P {e}, ?_, ?_⟩
      · intro x hx
        rcases mem_symmDiff.mp hx with ⟨hxP, _⟩ | ⟨hxe, _⟩
        · exact hPF hxP
        · exact mem_singleton.mp hxe ▸ heF
      · have h := G.symmDiff_TJoin hPT (G.TJoin_singleton e)
        have hsd : symmDiff (symmDiff ({u} : Finset V) {G.b e})
            (symmDiff ({G.a e} : Finset V) {G.b e}) = symmDiff {u} {G.a e} := by
          ext x; simp only [mem_symmDiff, mem_singleton]; tauto
        rwa [hsd] at h

/-- Any even subset `T` whose vertices are mutually reachable in `F` admits a `T`-join inside `F`. -/
theorem exists_TJoin_subset_of_even {F : Finset E} (T : Finset V)
    (heven : Even T.card) (hconn : ∀ u ∈ T, ∀ v ∈ T, G.reach F u v) :
    ∃ P : Finset E, P ⊆ F ∧ G.TJoin T P := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hT : T = ∅
    · subst hT
      exact ⟨∅, empty_subset F, (G.TJoin_empty_iff ∅).mpr G.empty_evenSubgraph⟩
    · obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.mp hT
      have hcard_ge2 : 2 ≤ T.card := by
        have hpos : 0 < T.card := card_pos.mpr ⟨u, hu⟩
        rcases heven with ⟨k, hk⟩
        omega
      have hne_u : (T.erase u).Nonempty := card_pos.mp (by rw [card_erase_of_mem hu]; omega)
      obtain ⟨v, hv_er⟩ := hne_u
      have huv : v ≠ u := (mem_erase.mp hv_er).1
      have hv : v ∈ T := (mem_erase.mp hv_er).2
      let T' := (T.erase u).erase v
      have hT'_sub : T' ⊆ T := (erase_subset v _).trans (erase_subset u T)
      have hT'_card : T'.card = n - 2 := by
        rw [card_erase_of_mem hv_er, card_erase_of_mem hu, hn]; omega
      have hT'_even : Even T'.card := by
        rcases heven with ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩; omega
      obtain ⟨P', hP'F, hP'T⟩ := ih T'.card (by omega) T' hT'_even
        (fun x hx y hy => hconn x (hT'_sub hx) y (hT'_sub hy)) rfl
      obtain ⟨P₀, hP₀F, hP₀T⟩ := G.exists_TJoin_pair_subset (hconn u hu v hv)
      refine ⟨symmDiff P' P₀, ?_, ?_⟩
      · intro x hx
        rcases mem_symmDiff.mp hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
        · exact hP'F hx1
        · exact hP₀F hx2
      · have h := G.symmDiff_TJoin hP'T hP₀T
        have hTeq : symmDiff T' (symmDiff ({u} : Finset V) {v}) = T := by
          ext x
          simp only [T', mem_symmDiff, mem_erase, mem_singleton]
          by_cases hxu : x = u
          · subst hxu; simp [huv.symm, hu]
          · by_cases hxv : x = v
            · subst hxv; simp [huv, hv]
            · simp [hxu, hxv]
        rwa [hTeq] at h

/-- In a connected multigraph, every even vertex subset `T` admits a `T`-join,
and `|J_T(G)| = |C(G)|`. -/
theorem exists_TJoin_of_even (hconn : G.Connected) {T : Finset V} (heven : Even T.card) :
    (G.joinSet T).Nonempty := by
  obtain ⟨P, _, hP⟩ := G.exists_TJoin_subset_of_even (F := Finset.univ) T heven
    (fun u _ v _ => hconn u v)
  exact ⟨P, mem_filter.mpr ⟨mem_univ _, hP⟩⟩

theorem card_joinSet_eq_card_cycleSpace (hconn : G.Connected) {T : Finset V}
    (heven : Even T.card) :
    (G.joinSet T).card = G.cycleSpace.card := by
  obtain ⟨A₀, hA₀⟩ := G.exists_TJoin_of_even hconn heven
  exact G.card_joinSet_eq_card_cycleSpace_of_mem hA₀

/-! ## Exact Cycle-Space Cardinality Formula & Isolation Probability -/

/-- Removing an edge `e` that connects two vertices already reachable in `F` does not change `κ`. -/
lemma κ_insert_eq_of_reach {F : Finset E} {e : E} (hr : G.reach F (G.a e) (G.b e)) :
    G.κ (insert e F) = G.κ F := by
  have hrel : ∀ u v : V, G.reach (insert e F) u v ↔ G.reach F u v := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact G.reach_refl F u
      | @tail y z _ hyz ih =>
        refine G.reach_trans ih ?_
        rcases hyz with ⟨f, hf, hpair⟩
        rcases mem_insert.mp hf with rfl | hfF
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hr
          · exact G.reach_symm hr
        · exact Relation.ReflTransGen.single ⟨f, hfF, hpair⟩
    · exact G.reach_mono (subset_insert e F)
  have heq : G.compSetoid (insert e F) = G.compSetoid F := by
    ext u v; exact hrel u v
  unfold κ Comp
  rw [heq]

/-- Adding an edge `e` between two distinct components of `F` decreases `κ` by exactly `1`. -/
lemma κ_insert_add_one_of_not_reach {F : Finset E} {e : E} (hnr : ¬ G.reach F (G.a e) (G.b e)) :
    G.κ (insert e F) + 1 = G.κ F := by
  let cA : G.Comp F := Quotient.mk (G.compSetoid F) (G.a e)
  let cB : G.Comp F := Quotient.mk (G.compSetoid F) (G.b e)
  have hne : cA ≠ cB := fun h => hnr (Quotient.exact h)
  -- Two vertices are reachable in `insert e F` iff they are reachable in `F`
  -- or one reaches `a e` and the other reaches `b e` (in either order).
  have hreach_iff : ∀ u v : V, G.reach (insert e F) u v ↔
      G.reach F u v ∨
      (G.reach F u (G.a e) ∧ G.reach F (G.b e) v) ∨
      (G.reach F u (G.b e) ∧ G.reach F (G.a e) v) := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact Or.inl (G.reach_refl F u)
      | @tail y z _ hyz ih =>
        rcases hyz with ⟨f, hf, hpair⟩
        rcases mem_insert.mp hf with rfl | hfF
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inl ⟨h1, G.reach_refl F _⟩)
            · exact absurd (G.reach_symm h2) hnr
            · exact Or.inl (G.reach_trans h1 (G.reach_refl F _))
          · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr ⟨h1, G.reach_refl F _⟩)
            · exact Or.inl (G.reach_trans h1 (G.reach_refl F _))
            · exact absurd h2 hnr
        · have hyzF : G.reach F y z := Relation.ReflTransGen.single ⟨f, hfF, hpair⟩
          rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (G.reach_trans h1 hyzF)
          · exact Or.inr (Or.inl ⟨h1, G.reach_trans h2 hyzF⟩)
          · exact Or.inr (Or.inr ⟨h1, G.reach_trans h2 hyzF⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact G.reach_mono (subset_insert e F) h
      · exact G.reach_trans (G.reach_mono (subset_insert e F) h1)
          (G.reach_trans (Relation.ReflTransGen.single ⟨e, mem_insert_self e F, Or.inl ⟨rfl, rfl⟩⟩)
            (G.reach_mono (subset_insert e F) h2))
      · exact G.reach_trans (G.reach_mono (subset_insert e F) h1)
          (G.reach_trans (Relation.ReflTransGen.single ⟨e, mem_insert_self e F, Or.inr ⟨rfl, rfl⟩⟩)
            (G.reach_mono (subset_insert e F) h2))
  -- Map `Comp F → Comp (insert e F)` sends `cA` and `cB` to the same element and is injective elsewhere.
  let φ : G.Comp F → G.Comp (insert e F) :=
    Quotient.lift (fun v => Quotient.mk (G.compSetoid (insert e F)) v)
      (fun _ _ h => Quotient.sound (G.reach_mono (subset_insert e F) h))
  have hbij : (Finset.univ.erase cB).card = Fintype.card (G.Comp (insert e F)) := by
    refine Finset.card_bij (fun c _ => φ c) ?_ ?_ ?_
    · intro c _; exact mem_univ _
    · intro c₁ hc₁ c₂ hc₂ hfeq
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨v, rfl⟩ := Quotient.exists_rep c₂
      have huB : ¬ G.reach F u (G.b e) := fun h =>
        (mem_erase.mp hc₁).1 (Quotient.sound h)
      have hvB : ¬ G.reach F v (G.b e) := fun h =>
        (mem_erase.mp hc₂).1 (Quotient.sound h)
      have hrel := (hreach_iff u v).mp (Quotient.exact hfeq)
      rcases hrel with h | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Quotient.sound h
      · exact absurd (G.reach_symm h2) hvB
      · exact absurd h1 huB
    · intro d _
      obtain ⟨v, rfl⟩ := Quotient.exists_rep d
      by_cases hvB : Quotient.mk (G.compSetoid F) v = cB
      · refine ⟨cA, mem_erase.mpr ⟨hne, mem_univ _⟩, ?_⟩
        have hvb : G.reach F v (G.b e) := Quotient.exact hvB
        apply Quotient.sound
        exact (hreach_iff (G.a e) v).mpr (Or.inr (Or.inl ⟨G.reach_refl F _, G.reach_symm hvb⟩))
      · exact ⟨Quotient.mk (G.compSetoid F) v, mem_erase.mpr ⟨hvB, mem_univ _⟩, rfl⟩
  have hcard : (Finset.univ.erase cB).card + 1 = Fintype.card (G.Comp F) := by
    rw [card_erase_of_mem (mem_univ cB), card_univ]
    have hpos : 0 < Fintype.card (G.Comp F) := Fintype.card_pos_iff.mpr ⟨cB⟩
    omega
  unfold κ
  omega

/-- Exact cycle-space cardinality formula for every edge subset `F` of any multigraph:
`|C(G, F)| * 2^(|V| - κ(G, F)) = 2^|F|`. -/
theorem card_cycleSpaceIn_mul_pow (F : Finset E) :
    (G.cycleSpaceIn F).card * 2 ^ (Fintype.card V - G.κ F) = 2 ^ F.card := by
  induction F using Finset.induction_on with
  | empty =>
    rw [G.cycleSpaceIn_empty, card_singleton, G.κ_empty, Nat.sub_self, card_empty]
    simp
  | @insert e F heF ih =>
    rw [card_insert_of_notMem heF, pow_succ]
    by_cases hr : G.reach F (G.a e) (G.b e)
    · -- Case 1: `e` closes a cycle in `F`, so `κ` is unchanged and `|C|` doubles.
      rw [G.κ_insert_eq_of_reach hr]
      obtain ⟨P, hPF, hPT⟩ := G.exists_TJoin_pair_subset hr
      let C : Finset E := symmDiff P {e}
      have hCe : e ∈ C := by
        rw [mem_symmDiff]
        exact Or.inr ⟨mem_singleton_self e, fun h => heF (hPF h)⟩
      have hCsub : C ⊆ insert e F := by
        intro x hx
        rcases mem_symmDiff.mp hx with ⟨hxP, _⟩ | ⟨hxe, _⟩
        · exact mem_insert_of_mem (hPF hxP)
        · exact mem_singleton.mp hxe ▸ mem_insert_self e F
      have hCev : G.EvenSubgraph C := by
        have h := G.symmDiff_TJoin hPT (G.TJoin_singleton e)
        rwa [symmDiff_self, bot_eq_empty, G.TJoin_empty_iff] at h
      -- Split `cycleSpaceIn (insert e F)` into those avoiding `e` (= `cycleSpaceIn F`)
      -- and those containing `e` (in bijection with `cycleSpaceIn F` via `symmDiff C`).
      let S0 := (G.cycleSpaceIn (insert e F)).filter fun A => e ∉ A
      let S1 := (G.cycleSpaceIn (insert e F)).filter fun A => e ∈ A
      have hS0 : S0 = G.cycleSpaceIn F := by
        ext A
        simp only [S0, cycleSpaceIn, mem_filter]
        constructor
        · rintro ⟨⟨hA, hAsub⟩, heA⟩
          exact ⟨hA, fun x hx => by
            rcases mem_insert.mp (hAsub hx) with rfl | hxF
            · exact absurd hx heA
            · exact hxF⟩
        · rintro ⟨hA, hAsub⟩
          exact ⟨⟨hA, hAsub.trans (subset_insert e F)⟩, fun heA => heF (hAsub heA)⟩
      have hS1 : S1.card = (G.cycleSpaceIn F).card := by
        refine (Finset.card_bij (fun A _ => symmDiff C A) ?_ ?_ ?_).symm
        · intro A hA
          obtain ⟨hAev, hAsub⟩ := mem_filter.mp hA
          have heA : e ∉ A := fun h => heF (hAsub h)
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_univ _, G.symmDiff_evenSubgraph hCev (mem_filter.mp hAev).2⟩, ?_⟩, ?_⟩
          · intro x hx
            rcases mem_symmDiff.mp hx with ⟨hxC, _⟩ | ⟨hxA, _⟩
            · exact hCsub hxC
            · exact mem_insert_of_mem (hAsub hxA)
          · exact mem_symmDiff.mpr (Or.inl ⟨hCe, heA⟩)
        · intro A₁ _ A₂ _ h
          have h' := congrArg (symmDiff C) h
          simpa [symmDiff_assoc] using h'
        · intro B hB
          obtain ⟨hBin, heB⟩ := mem_filter.mp hB
          obtain ⟨hBev, hBsub⟩ := mem_filter.mp hBin
          refine ⟨symmDiff C B, ?_, by simp⟩
          refine mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_univ _, G.symmDiff_evenSubgraph hCev (mem_filter.mp hBev).2⟩, ?_⟩
          intro x hx
          have hxe : x ≠ e := by
            rintro rfl
            rw [mem_symmDiff] at hx
            exact hx.elim (fun h => h.2 heB) (fun h => h.2 hCe)
          rcases mem_symmDiff.mp hx with ⟨hxC, _⟩ | ⟨hxB, _⟩
          · exact (mem_insert.mp (hCsub hxC)).resolve_left hxe
          · exact (mem_insert.mp (hBsub hxB)).resolve_left hxe
      have hcard_split : (G.cycleSpaceIn (insert e F)).card = S0.card + S1.card := by
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro A h0 h1; exact (mem_filter.mp h0).2 (mem_filter.mp h1).2
        have hun : S0 ∪ S1 = G.cycleSpaceIn (insert e F) := by
          ext A; simp only [S0, S1, mem_union, mem_filter]; tauto
        rw [← card_union_of_disjoint hdisj, hun]
      rw [hcard_split, hS0, hS1]
      calc ((G.cycleSpaceIn F).card + (G.cycleSpaceIn F).card) * 2 ^ (Fintype.card V - G.κ F)
          = ((G.cycleSpaceIn F).card * 2 ^ (Fintype.card V - G.κ F)) * 2 := by ring
        _ = 2 ^ F.card * 2 := by rw [ih]
    · -- Case 2: `e` is a bridge in `insert e F`, so `κ` drops by 1 and `|C|` is unchanged.
      have hκ := G.κ_insert_add_one_of_not_reach hr
      have hκ_le : G.κ F ≤ Fintype.card V := by
        calc G.κ F = Fintype.card (G.Comp F) := rfl
          _ ≤ Fintype.card V := Fintype.card_le_of_surjective _ Quotient.exists_rep
      have hsub_eq : Fintype.card V - G.κ (insert e F) = (Fintype.card V - G.κ F) + 1 := by
        omega
      have hCeq : G.cycleSpaceIn (insert e F) = G.cycleSpaceIn F := by
        ext A
        simp only [cycleSpaceIn, mem_filter]
        constructor
        · rintro ⟨hA, hAsub⟩
          refine ⟨hA, fun x hx => ?_⟩
          rcases mem_insert.mp (hAsub hx) with hxe | hxF
          · subst hxe
            -- Contradiction: `x` crosses `reachSet F (G.a x)` alone in `insert x F`.
            let S := G.reachSet F (G.a x)
            have hcut_eq : G.cut S ∩ A = {x} := by
              ext f
              simp only [mem_inter, mem_singleton]
              constructor
              · rintro ⟨hfcut, hfA⟩
                rcases mem_insert.mp (hAsub hfA) with rfl | hfF
                · rfl
                · have hempty := G.cut_reachSet_inter_empty F (G.a x)
                  have hfmem : f ∈ G.cut S ∩ F := mem_inter.mpr ⟨hfcut, hfF⟩
                  rw [hempty] at hfmem
                  exact absurd hfmem (notMem_empty f)
              · intro hfx
                rw [hfx]
                refine ⟨?_, hx⟩
                simp only [cut, S, reachSet, mem_filter, mem_univ, true_and]
                intro hiff
                exact hr (hiff.mp (G.reach_refl F (G.a x)))
            have hev := G.even_cut_of_evenSubgraph (mem_filter.mp hA).2 S
            rw [hcut_eq, card_singleton] at hev
            exact absurd hev (by decide)
          · exact hxF
        · rintro ⟨hA, hAsub⟩
          exact ⟨hA, hAsub.trans (subset_insert e F)⟩
      rw [hCeq, hsub_eq, pow_succ]
      calc (G.cycleSpaceIn F).card * (2 ^ (Fintype.card V - G.κ F) * 2)
          = ((G.cycleSpaceIn F).card * 2 ^ (Fintype.card V - G.κ F)) * 2 := by ring
        _ = 2 ^ F.card * 2 := by rw [ih]

/-- Connected multigraph specialization: `|C(G)| * 2^(|V| - 1) = 2^|E|`. -/
theorem card_cycleSpace_mul_pow [Nonempty V] (hconn : G.Connected) :
    G.cycleSpace.card * 2 ^ (Fintype.card V - 1) = 2 ^ Fintype.card E := by
  have h := G.card_cycleSpaceIn_mul_pow Finset.univ
  rw [G.cycleSpaceIn_univ, (G.κ_eq_one_iff Finset.univ).mpr hconn, card_univ] at h
  exact h

/-- Number of even subgraphs isolating vertex `v` satisfies `|C_iso(v)| * 2^(d - j) = |C(G)|`,
where `d = deg(v)` and `j = κ(G, E \ starAt v) - 1` is the number of components of `G - v`. -/
theorem card_iso_mul_pow [Nonempty V] (hconn : G.Connected) (v : V) :
    (G.cycleSpace.filter fun A => G.starAt v ∩ A = ∅).card *
      2 ^ (G.deg v - (G.κ (Finset.univ \ G.starAt v) - 1)) = G.cycleSpace.card := by
  let F := Finset.univ \ G.starAt v
  have hfilt : G.cycleSpace.filter (fun A => G.starAt v ∩ A = ∅) = G.cycleSpaceIn F := by
    ext A
    simp only [cycleSpaceIn, F, mem_filter]
    constructor
    · rintro ⟨hA, hdisj⟩
      refine ⟨hA, fun e he => mem_sdiff.mpr ⟨mem_univ e, fun hstar => ?_⟩⟩
      have : e ∈ G.starAt v ∩ A := mem_inter.mpr ⟨hstar, he⟩
      rw [hdisj] at this; exact notMem_empty e this
    · rintro ⟨hA, hsub⟩
      refine ⟨hA, ?_⟩
      ext e
      simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hstar he
      exact (mem_sdiff.mp (hsub he)).2 hstar
  rw [hfilt]
  have hF := G.card_cycleSpaceIn_mul_pow F
  have hall := G.card_cycleSpace_mul_pow hconn
  have hFcard : F.card = Fintype.card E - G.deg v := by
    rw [card_sdiff, inter_univ, card_univ]; rfl
  have hdeg_le : G.deg v ≤ Fintype.card E := card_le_univ _
  have hκ_pos : 1 ≤ G.κ F := G.one_le_κ F
  have hκ_le : G.κ F ≤ Fintype.card V :=
    Fintype.card_le_of_surjective _ Quotient.exists_rep
  -- Also `j ≤ deg(v)` since deleting `deg(v)` edges increases `κ` by at most `deg(v)`.
  have hκ_diff_le : ∀ S : Finset E, G.κ (Finset.univ \ S) ≤ 1 + S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [sdiff_empty, card_empty, add_zero, (G.κ_eq_one_iff Finset.univ).mpr hconn]
    | @insert e S heS ih =>
      have heq : Finset.univ \ S = insert e (Finset.univ \ insert e S) := by
        ext x
        simp only [mem_sdiff, mem_univ, true_and, mem_insert]
        by_cases hxe : x = e
        · subst hxe; simp [heS]
        · simp [hxe]
      rw [card_insert_of_notMem heS]
      by_cases hr : G.reach (Finset.univ \ insert e S) (G.a e) (G.b e)
      · have h1 := G.κ_insert_eq_of_reach hr
        rw [← heq] at h1; omega
      · have h1 := G.κ_insert_add_one_of_not_reach hr
        rw [← heq] at h1; omega
  have hj_le_d : G.κ F - 1 ≤ G.deg v := by
    have hle : G.κ F ≤ 1 + (G.starAt v).card := hκ_diff_le (G.starAt v)
    change G.κ F ≤ 1 + G.deg v at hle
    omega
  have hpow : (G.cycleSpaceIn F).card * 2 ^ (G.deg v - (G.κ F - 1)) * 2 ^ (Fintype.card V - 1) =
      G.cycleSpace.card * 2 ^ (Fintype.card V - 1) := by
    rw [hall, mul_assoc, ← pow_add]
    have hexp : G.deg v - (G.κ F - 1) + (Fintype.card V - 1) =
        (Fintype.card V - G.κ F) + G.deg v := by omega
    rw [hexp, pow_add, ← mul_assoc, hF, hFcard, ← pow_add, Nat.sub_add_cancel hdeg_le]
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hpow

/-- In a `k`-edge-connected multigraph (`k ≥ 1`), deleting `v` leaves at most `deg(v) / k`
components of `V \ {v}`, so `κ(G, E \ starAt v) - 1 ≤ deg(v) / k`. -/
theorem deleted_comps_le_div {k : ℕ} (_hk : 1 ≤ k) (hconn : G.KEdgeConnected k) (v : V) :
    k * (G.κ (Finset.univ \ G.starAt v) - 1) ≤ G.deg v := by
  let F := Finset.univ \ G.starAt v
  let cv : G.Comp F := Quotient.mk (G.compSetoid F) v
  let others : Finset (G.Comp F) := Finset.univ.erase cv
  have hcard : others.card = G.κ F - 1 := by
    rw [card_erase_of_mem (mem_univ cv), card_univ]; rfl
  rw [← hcard]
  -- Each component `c ≠ cv` has a nonempty proper vertex set `S_c` with `cut S_c ⊆ starAt v`,
  -- and distinct `S_c` have disjoint cuts inside `starAt v`.
  let S (c : G.Comp F) : Finset V :=
    Finset.univ.filter fun w => Quotient.mk (G.compSetoid F) w = c
  have hv_notin : ∀ c ∈ others, v ∉ S c := by
    intro c hc hvS
    exact (mem_erase.mp hc).1 ((mem_filter.mp hvS).2.symm)
  have hcut_sub : ∀ c ∈ others, G.cut (S c) ⊆ G.starAt v := by
    intro c _ e he
    by_contra hnotstar
    have heF : e ∈ F := mem_sdiff.mpr ⟨mem_univ e, hnotstar⟩
    have hr : G.reach F (G.a e) (G.b e) :=
      Relation.ReflTransGen.single ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩
    have hq : Quotient.mk (G.compSetoid F) (G.a e) = Quotient.mk (G.compSetoid F) (G.b e) :=
      Quotient.sound hr
    have hcut := (mem_filter.mp he).2
    apply hcut
    simp only [S, mem_filter, mem_univ, true_and, hq]
  have hcut_ge : ∀ c ∈ others, k ≤ (G.cut (S c)).card := by
    intro c hc
    obtain ⟨w, rfl⟩ := Quotient.exists_rep c
    apply hconn (S (Quotient.mk (G.compSetoid F) w))
    refine ⟨⟨w, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, fun hall => ?_⟩
    exact hv_notin _ hc (hall ▸ mem_univ v)
  have hdisj : Set.PairwiseDisjoint (others : Set (G.Comp F)) (fun c => G.cut (S c)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (G.cut (S c₁)) (G.cut (S c₂))
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have hstar := hcut_sub c₁ hc₁ he₁
    have hve : G.a e = v ∨ G.b e = v := (G.mem_starAt v e).mp hstar
    have h1 := (mem_filter.mp he₁).2
    have h2 := (mem_filter.mp he₂).2
    rcases hve with ha | hb
    · have ha1 : G.a e ∉ S c₁ := ha ▸ hv_notin c₁ hc₁
      have ha2 : G.a e ∉ S c₂ := ha ▸ hv_notin c₂ hc₂
      have hb1 : G.b e ∈ S c₁ := by tauto
      have hb2 : G.b e ∈ S c₂ := by tauto
      exact hne ((mem_filter.mp hb1).2.symm.trans (mem_filter.mp hb2).2)
    · have hb1 : G.b e ∉ S c₁ := hb ▸ hv_notin c₁ hc₁
      have hb2 : G.b e ∉ S c₂ := hb ▸ hv_notin c₂ hc₂
      have ha1 : G.a e ∈ S c₁ := by tauto
      have ha2 : G.a e ∈ S c₂ := by tauto
      exact hne ((mem_filter.mp ha1).2.symm.trans (mem_filter.mp ha2).2)
  calc k * others.card = ∑ _c ∈ others, k := by simp [mul_comm]
    _ ≤ ∑ c ∈ others, (G.cut (S c)).card := sum_le_sum hcut_ge
    _ = (others.biUnion (fun c => G.cut (S c))).card := (card_biUnion hdisj).symm
    _ ≤ (G.starAt v).card := card_le_card (biUnion_subset.mpr hcut_sub)

/-- Isolation probability bound in a `k`-edge-connected multigraph:
`2^(deg(v) - deg(v)/k) * |C_iso(v)| ≤ |C(G)|`. -/
theorem card_iso_bound [Nonempty V] {k : ℕ} (hk : 1 ≤ k) (hconn : G.KEdgeConnected k) (v : V) :
    (G.cycleSpace.filter fun A => G.starAt v ∩ A = ∅).card *
      2 ^ (G.deg v - G.deg v / k) ≤ G.cycleSpace.card := by
  have hj : G.κ (Finset.univ \ G.starAt v) - 1 ≤ G.deg v / k :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact G.deleted_comps_le_div hk hconn v)
  have h1 := G.card_iso_mul_pow (G.connected_of_kEdgeConnected hk hconn) v
  rw [← h1]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hj _))

/-! ## Nonbridge Fairness -/

/-- Edge `e` is not a bridge: its endpoints remain reachable after deleting `e`. -/
def NonBridge (e : E) : Prop := G.reach (Finset.univ.erase e) (G.a e) (G.b e)

theorem nonBridge_of_twoEdgeConnected (h2 : G.KEdgeConnected 2) (e : E) : G.NonBridge e := by
  have hconn : G.ConnectedSubgraph (Finset.univ.erase e) := by
    rw [G.connectedSubgraph_iff_cut_nonempty]
    intro S hS
    have hcut := h2 S hS
    have hsub : (G.cut S).erase e ⊆ G.cut S ∩ Finset.univ.erase e := by
      intro x hx
      obtain ⟨hne, hxc⟩ := mem_erase.mp hx
      exact mem_inter.mpr ⟨hxc, mem_erase.mpr ⟨hne, mem_univ x⟩⟩
    have hpos : 0 < ((G.cut S).erase e).card := by
      by_cases he : e ∈ G.cut S
      · rw [card_erase_of_mem he]; omega
      · rw [erase_eq_of_notMem he]; omega
    exact card_pos.mp (lt_of_lt_of_le hpos (card_le_card hsub))
  exact hconn (G.a e) (G.b e)

/-- Nonbridge fairness: every nonbridge edge appears in exactly half of all even subgraphs. -/
theorem nonBridge_fairness {e : E} (hnb : G.NonBridge e) :
    2 * (G.cycleSpace.filter fun A => e ∈ A).card = G.cycleSpace.card := by
  obtain ⟨P, hPF, hPT⟩ := G.exists_TJoin_pair_subset hnb
  let C : Finset E := symmDiff P {e}
  have heP : e ∉ P := fun h => (mem_erase.mp (hPF h)).1 rfl
  have hCe : e ∈ C := mem_symmDiff.mpr (Or.inr ⟨mem_singleton_self e, heP⟩)
  have hCev : G.EvenSubgraph C := by
    have h := G.symmDiff_TJoin hPT (G.TJoin_singleton e)
    rwa [symmDiff_self, bot_eq_empty, G.TJoin_empty_iff] at h
  have hbij : (G.cycleSpace.filter fun A => e ∈ A).card =
      (G.cycleSpace.filter fun A => e ∉ A).card := by
    refine Finset.card_bij (fun A _ => symmDiff C A) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAev, heA⟩ := mem_filter.mp hA
      refine mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _, G.symmDiff_evenSubgraph hCev (mem_filter.mp hAev).2⟩, ?_⟩
      rw [mem_symmDiff]
      rintro (⟨_, hna⟩ | ⟨_, hnc⟩)
      · exact hna heA
      · exact hnc hCe
    · intro A₁ _ A₂ _ h
      have h' := congrArg (symmDiff C) h
      simpa [symmDiff_assoc] using h'
    · intro B hB
      obtain ⟨hBev, hneB⟩ := mem_filter.mp hB
      refine ⟨symmDiff C B, ?_, by simp⟩
      refine mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _, G.symmDiff_evenSubgraph hCev (mem_filter.mp hBev).2⟩, ?_⟩
      exact mem_symmDiff.mpr (Or.inl ⟨hCe, hneB⟩)
  have htot : (G.cycleSpace.filter fun A => e ∈ A).card +
      (G.cycleSpace.filter fun A => e ∉ A).card = G.cycleSpace.card := by
    have hdisj : Disjoint (G.cycleSpace.filter fun A => e ∈ A)
        (G.cycleSpace.filter fun A => e ∉ A) := by
      rw [Finset.disjoint_left]
      intro A h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hun : (G.cycleSpace.filter fun A => e ∈ A) ∪ (G.cycleSpace.filter fun A => e ∉ A) =
        G.cycleSpace := by
      ext A; simp only [mem_union, mem_filter]; tauto
    rw [← card_union_of_disjoint hdisj, hun]
  omega

theorem uniform_edge_marginal_eq_half {e : E} (hnb : G.NonBridge e) :
    (Law.uniform G.cycleSpace G.cycleSpace_nonempty).avg (fun A => if e ∈ A then (1 : ℝ) else 0) =
      1 / 2 := by
  rw [Law.uniform_avg]
  have hsum : (∑ A ∈ G.cycleSpace, if e ∈ A then (1 : ℝ) else 0) =
      ((G.cycleSpace.filter fun A => e ∈ A).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hfair : (2 : ℝ) * ((G.cycleSpace.filter fun A => e ∈ A).card : ℝ) =
      (G.cycleSpace.card : ℝ) := by exact_mod_cast G.nonBridge_fairness hnb
  have hpos : (G.cycleSpace.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr G.cycleSpace_nonempty.card_pos.ne'
  field_simp [hpos]
  linarith

/-! ## Equal Fibre Sizes & Uniform Pushforward under Connected-Parts Contraction -/

section Contraction

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem proj_symmDiff (π : V → Q) (A B : Finset E) :
    G.proj π (symmDiff A B) = symmDiff (G.proj π A) (G.proj π B) := by
  ext e
  simp only [proj, mem_filter, mem_univ, true_and, mem_symmDiff]

/-- Every even subgraph of the quotient `G.quotient π` lifts to an even subgraph of `G`
when every fiber of `π` is connected in `G`. -/
theorem exists_lift_of_connectedParts {π : V → Q} (hπ : G.ConnectedParts π)
    {B : Finset (G.Crossing π)} (hB : (G.quotient π).EvenSubgraph B) :
    ∃ A ∈ G.cycleSpace, G.proj π A = B := by
  let Bup : Finset E := B.image Subtype.val
  have hBup_proj : G.proj π Bup = B := by
    ext e
    simp only [proj, Bup, mem_filter, mem_univ, true_and, mem_image, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨e.2, he⟩⟩
  -- For each fiber `q`, let `T q` be the odd-degree vertices of `Bup` inside `fiber π q`.
  let T (q : Q) : Finset V :=
    (G.fiber π q).filter fun v => (G.starAt v ∩ Bup).card % 2 = 1
  have hT_even : ∀ q : Q, Even (T q).card := by
    intro q
    have hh := G.handshake_subset (G.fiber π q) Bup
    have hins : G.inside (G.fiber π q) ∩ Bup = ∅ := by
      ext e
      simp only [mem_inter, inside, Bup, fiber, mem_filter, mem_univ, true_and, mem_image,
        notMem_empty, iff_false, not_and]
      rintro ⟨ha, hb⟩ ⟨e', _, rfl⟩
      exact e'.2 (ha.trans hb.symm)
    rw [hins, card_empty, mul_zero, zero_add] at hh
    have hcut_eq : (G.cut (G.fiber π q) ∩ Bup).card = ((G.quotient π).starAt q ∩ B).card := by
      rw [← G.proj_starAt_card π q Bup, hBup_proj]
    have hcut_ev : Even (G.cut (G.fiber π q) ∩ Bup).card := by
      rw [hcut_eq]; exact hB q
    have hsum_mod : (∑ v ∈ G.fiber π q, (G.starAt v ∩ Bup).card) % 2 = 0 := by
      rw [hh]; exact Nat.even_iff.mp hcut_ev
    have hT_mod : (T q).card % 2 = (∑ v ∈ G.fiber π q, (G.starAt v ∩ Bup).card) % 2 := by
      rw [Finset.sum_nat_mod]
      have hcard : (T q).card = ∑ v ∈ G.fiber π q, (G.starAt v ∩ Bup).card % 2 := by
        calc (T q).card = ∑ v ∈ G.fiber π q, if (G.starAt v ∩ Bup).card % 2 = 1 then 1 else 0 := by
              rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          _ = ∑ v ∈ G.fiber π q, (G.starAt v ∩ Bup).card % 2 := by
              refine sum_congr rfl fun v _ => ?_
              have := Nat.mod_two_eq_zero_or_one (G.starAt v ∩ Bup).card
              rcases this with h0 | h0 <;> simp [h0]
      rw [hcard]
    exact Nat.even_iff.mpr (hT_mod.trans hsum_mod)
  -- Route parity inside each fiber using `exists_TJoin_subset_of_even`.
  have hP : ∀ q : Q, ∃ P : Finset E, P ⊆ G.inside (G.fiber π q) ∧ G.TJoin (T q) P := by
    intro q
    exact G.exists_TJoin_subset_of_even (T q) (hT_even q)
      (fun u hu v hv => hπ.conn q u (mem_filter.mp hu).1 v (mem_filter.mp hv).1)
  choose P hPsub hPT using hP
  let A : Finset E := Bup ∪ Finset.univ.biUnion P
  -- `Bup` and all `P q` are mutually disjoint.
  have hdisj_Bup : ∀ q : Q, Disjoint Bup (P q) := by
    intro q
    rw [Finset.disjoint_left]
    intro e heB heP
    rcases mem_image.mp heB with ⟨e', _, rfl⟩
    have hins := (mem_filter.mp (hPsub q heP)).2
    have ha := (mem_filter.mp hins.1).2
    have hb := (mem_filter.mp hins.2).2
    exact e'.2 (ha.trans hb.symm)
  have hdisj_P : ∀ q₁ q₂ : Q, q₁ ≠ q₂ → Disjoint (P q₁) (P q₂) := by
    intro q₁ q₂ hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := (mem_filter.mp ((mem_filter.mp (hPsub q₁ he1)).2.1)).2
    have h2 := (mem_filter.mp ((mem_filter.mp (hPsub q₂ he2)).2.1)).2
    exact hne (h1.symm.trans h2)
  refine ⟨A, ?_, ?_⟩
  · -- Prove `A ∈ G.cycleSpace`
    refine mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩
    let q := π v
    have hstarA : G.starAt v ∩ A = (G.starAt v ∩ Bup) ∪ (G.starAt v ∩ P q) := by
      ext e
      simp only [A, mem_inter, mem_union, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨hstar, heB | ⟨q', heP⟩⟩
        · exact Or.inl ⟨hstar, heB⟩
        · have hqq' : q' = q := by
            have hins := (mem_filter.mp (hPsub q' heP)).2
            rcases (G.mem_starAt v e).mp hstar with ha | hb
            · exact ((mem_filter.mp hins.1).2).symm.trans (congrArg π ha)
            · exact ((mem_filter.mp hins.2).2).symm.trans (congrArg π hb)
          exact Or.inr ⟨hstar, hqq' ▸ heP⟩
      · rintro (⟨hstar, heB⟩ | ⟨hstar, heP⟩)
        · exact ⟨hstar, Or.inl heB⟩
        · exact ⟨hstar, Or.inr ⟨q, heP⟩⟩
    have hdisj_v : Disjoint (G.starAt v ∩ Bup) (G.starAt v ∩ P q) :=
      (hdisj_Bup q).mono inter_subset_right inter_subset_right
    rw [hstarA, card_union_of_disjoint hdisj_v, Nat.even_iff]
    have hPv := hPT q v
    have hv_fib : v ∈ G.fiber π q := mem_filter.mpr ⟨mem_univ v, rfl⟩
    have hv_memT : v ∈ T q ↔ (G.starAt v ∩ Bup).card % 2 = 1 := by
      simp [T, hv_fib]
    have hmod := Nat.mod_two_eq_zero_or_one (G.starAt v ∩ Bup).card
    rcases hmod with h0 | h1
    · have hnot : v ∉ T q := by rw [hv_memT]; omega
      simp only [hnot, ↓reduceIte] at hPv
      omega
    · have hmem : v ∈ T q := hv_memT.mpr h1
      simp only [hmem, ↓reduceIte] at hPv
      omega
  · -- Prove `G.proj π A = B`
    ext e
    simp only [proj, A, mem_filter, mem_univ, true_and, mem_union, mem_biUnion]
    constructor
    · rintro (heB | ⟨q, heP⟩)
      · rcases mem_image.mp heB with ⟨e', he'B, heq⟩
        exact Subtype.ext heq ▸ he'B
      · have hins := (mem_filter.mp (hPsub q heP)).2
        have ha := (mem_filter.mp hins.1).2
        have hb := (mem_filter.mp hins.2).2
        exact absurd (ha.trans hb.symm) e.2
    · intro heB
      exact Or.inl (mem_image.mpr ⟨e, heB, rfl⟩)

/-- All projection fibres in `G.cycleSpace` have the same cardinality under connected-parts contraction. -/
theorem card_proj_fiber_eq {π : V → Q} (hπ : G.ConnectedParts π)
    {B : Finset (G.Crossing π)} (hB : B ∈ (G.quotient π).cycleSpace) :
    (G.cycleSpace.filter fun A => G.proj π A = B).card =
      (G.cycleSpace.filter fun A => G.proj π A = ∅).card := by
  obtain ⟨A₀, hA₀, hA₀proj⟩ := G.exists_lift_of_connectedParts hπ (mem_filter.mp hB).2
  refine (Finset.card_bij (fun A _ => symmDiff A₀ A) ?_ ?_ ?_).symm
  · intro A hA
    obtain ⟨hAev, hAproj⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      G.symmDiff_evenSubgraph (mem_filter.mp hA₀).2 (mem_filter.mp hAev).2⟩, ?_⟩
    rw [G.proj_symmDiff, hA₀proj, hAproj]
    ext x; simp [mem_symmDiff]
  · intro A₁ _ A₂ _ h
    have h' := congrArg (symmDiff A₀) h
    simpa [symmDiff_assoc] using h'
  · intro A hA
    obtain ⟨hAev, hAproj⟩ := mem_filter.mp hA
    refine ⟨symmDiff A₀ A, ?_, by simp⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      G.symmDiff_evenSubgraph (mem_filter.mp hA₀).2 (mem_filter.mp hAev).2⟩, ?_⟩
    rw [G.proj_symmDiff, hA₀proj, hAproj, symmDiff_self, bot_eq_empty]

/-- Contracting connected parts pushes the uniform cycle-space law forward to the
uniform cycle-space law of the quotient (Lemma 2.2). -/
theorem uniform_proj_avg {π : V → Q} (hπ : G.ConnectedParts π)
    (f : Finset (G.Crossing π) → ℝ) :
    (Law.uniform G.cycleSpace G.cycleSpace_nonempty).avg (fun A => f (G.proj π A)) =
      (Law.uniform (G.quotient π).cycleSpace (G.quotient π).cycleSpace_nonempty).avg f := by
  rw [Law.uniform_avg, Law.uniform_avg]
  let K : ℕ := (G.cycleSpace.filter fun A => G.proj π A = ∅).card
  have hKpos : (K : ℝ) ≠ 0 := by
    have hmem : (∅ : Finset E) ∈ G.cycleSpace.filter fun A => G.proj π A = ∅ := by
      refine mem_filter.mpr ⟨G.empty_mem_cycleSpace, ?_⟩
      ext e; simp [proj]
    exact Nat.cast_ne_zero.mpr (card_pos.mpr ⟨∅, hmem⟩).ne'
  have hmaps : ∀ A ∈ G.cycleSpace, G.proj π A ∈ (G.quotient π).cycleSpace := fun A hA =>
    mem_filter.mpr ⟨mem_univ _, G.proj_evenSubgraph π (mem_filter.mp hA).2⟩
  have hnum : ∀ g : Finset (G.Crossing π) → ℝ,
      ∑ A ∈ G.cycleSpace, g (G.proj π A) =
      (K : ℝ) * ∑ B ∈ (G.quotient π).cycleSpace, g B := by
    intro g
    rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_congr rfl fun B hB => ?_
    calc ∑ A ∈ G.cycleSpace.filter (fun A => G.proj π A = B), g (G.proj π A)
        = ∑ _A ∈ G.cycleSpace.filter (fun A => G.proj π A = B), g B :=
          sum_congr rfl fun A hA => by rw [(mem_filter.mp hA).2]
      _ = ((G.cycleSpace.filter (fun A => G.proj π A = B)).card : ℝ) * g B := by
          rw [sum_const, nsmul_eq_mul]
      _ = (K : ℝ) * g B := by rw [G.card_proj_fiber_eq hπ hB]
  have hden : (G.cycleSpace.card : ℝ) =
      (K : ℝ) * ((G.quotient π).cycleSpace.card : ℝ) := by
    have h1 := hnum (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1
  rw [hnum f, hden]
  rw [mul_div_mul_left _ _ hKpos]

end Contraction

end CubicTSP.Multigraph
