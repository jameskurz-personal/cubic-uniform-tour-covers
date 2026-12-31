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

/-! # The Blackboard Cap Identity for Rooted 3-Cut Blocks (Lemma 7.1)

Given a finite loopless multigraph `G` with a degree-3 cap vertex `u`, let `G_in` be the
induced subgraph on `V \ {u}`. For any partition `π_in : {v // v ≠ u} → Q` of `V \ {u}`,
extend it by putting `{u}` as a singleton part `π_plus : V → Option Q`.

For EVERY even subgraph `A` of `G`:
- If `A` misses `u`: `|A ∩ δP^+| = |A_in ∩ δP_in|` and `κ(P^+, A) = κ(P_in, A_in) + 1`.
- If `A` uses `u`: `deg_A(u) = 2`, so `|A ∩ δP^+| = |A_in ∩ δP_in| + 2` and
  `κ(P^+, A) = κ(P_in, A_in)` (removing a degree-2 vertex from a connected even component
  cannot disconnect it, by handshaking parity!).

In both cases,
  `ℓ_in(A) + 2 = ℓ_{P^+}(A)`.
-/

section Cap

variable (u : V)

/-- Vertices of the uncapped block `G - u`. -/
abbrev InnerV (u : V) : Type _ := {v : V // v ≠ u}

/-- Edges of the uncapped block `G - u` (not incident to `u`). -/
abbrev InnerE (u : V) : Type _ := {e : E // e ∉ G.starAt u}

/-- The uncapped multigraph `G - u`. -/
def deleteCap : Multigraph (InnerV u) (G.InnerE u) where
  a e := ⟨G.a e.1, fun h => e.2 ((G.mem_starAt u e.1).mpr (Or.inl h))⟩
  b e := ⟨G.b e.1, fun h => e.2 ((G.mem_starAt u e.1).mpr (Or.inr h))⟩
  loopless e := fun h => G.loopless e.1 (congrArg Subtype.val h)

/-- Restriction of an edge set `A` to `G - u`. -/
def innerEdges (A : Finset E) : Finset (G.InnerE u) :=
  Finset.univ.filter fun e => e.1 ∈ A

/-- Extend an inner partition `π_in : {v // v ≠ u} → Q` by adding `{u}` as a singleton part `none`. -/
def extendCap {Q : Type*} (π_in : InnerV u → Q) (v : V) : Option Q :=
  if h : v = u then none else some (π_in ⟨v, h⟩)

/-- **Key Parity Lemma**: If `A` is an even subgraph of `G` with `(G.starAt u ∩ A).card = 2`,
then removing `u` does NOT disconnect any pair of vertices in `V \ {u}`:
`G.reach A v w ↔ (G.deleteCap u).reach (G.innerEdges u A) v w`. -/
theorem reach_deleteCap_iff_of_deg_two {A : Finset E} (hA : G.EvenSubgraph A)
    (hdeg2 : (G.starAt u ∩ A).card = 2) (v w : InnerV u) :
    (G.deleteCap u).reach (G.innerEdges u A) v w ↔ G.reach A v.1 w.1 := by
  constructor
  · intro h
    induction h with
    | refl => exact G.reach_refl A v.1
    | @tail y z _ hyz ih =>
      refine G.reach_trans ih ?_
      rcases hyz with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Relation.ReflTransGen.single
          ⟨e.1, (mem_filter.mp he).2, Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
      · exact Relation.ReflTransGen.single
          ⟨e.1, (mem_filter.mp he).2, Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
  · -- First show the two edges incident to `u` in `A` have their other endpoints connected in `G - u`.
    obtain ⟨e₁, e₂, he12, hpair⟩ := Finset.card_eq_two.mp hdeg2
    have he1_mem : e₁ ∈ G.starAt u ∩ A := hpair ▸ mem_insert_self e₁ {e₂}
    have he2_mem : e₂ ∈ G.starAt u ∩ A := hpair ▸ mem_insert_of_mem (mem_singleton_self e₂)
    -- Helper: other endpoint of an edge incident to `u`.
    let other (e : E) (he : e ∈ G.starAt u) : InnerV u :=
      if h : G.a e = u then ⟨G.b e, fun hb => G.loopless e (h.trans hb.symm)⟩
      else ⟨G.a e, h⟩
    have hother_eq : ∀ (e : E) (he : e ∈ G.starAt u),
        (G.a e = u ∧ G.b e = (other e he).1) ∨ (G.b e = u ∧ G.a e = (other e he).1) := by
      intro e he
      dsimp only [other]
      split_ifs with h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨((G.mem_starAt u e).mp he).resolve_left h, rfl⟩
    let x₁ := other e₁ (mem_inter.mp he1_mem).1
    let x₂ := other e₂ (mem_inter.mp he2_mem).1
    have hx12 : (G.deleteCap u).reach (G.innerEdges u A) x₁ x₂ := by
      by_contra hnr
      -- Let `S ⊆ V` be the inner component of `x₁` (which avoids `u` and `x₂`).
      let S : Finset V := Finset.univ.filter fun z =>
        ∃ hz : z ≠ u, (G.deleteCap u).reach (G.innerEdges u A) x₁ ⟨z, hz⟩
      have huS : u ∉ S := by simp [S]
      have hx1S : x₁.1 ∈ S := mem_filter.mpr ⟨mem_univ _, x₁.2, (G.deleteCap u).reach_refl _ _⟩
      have hx2S : x₂.1 ∉ S := by
        intro h; rcases (mem_filter.mp h).2 with ⟨_, hr⟩; exact hnr hr
      -- The ONLY edge of `A` crossing `S` is `e₁`!
      have hcut_eq : G.cut S ∩ A = {e₁} := by
        ext e
        simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hcut, heA⟩
          by_cases hstar : e ∈ G.starAt u
          · have he_in : e ∈ ({e₁, e₂} : Finset E) := hpair ▸ mem_inter.mpr ⟨hstar, heA⟩
            rcases mem_insert.mp he_in with he1' | he2'
            · exact he1'
            · have he_eq : e = e₂ := mem_singleton.mp he2'
              -- `e₂` connects `u ∉ S` to `x₂ ∉ S`, so it cannot cross `S`!
              exfalso
              have hct := (mem_filter.mp hcut).2
              rw [he_eq] at hct
              apply hct
              rcases hother_eq e₂ (mem_inter.mp he2_mem).1 with ⟨ha, hb⟩ | ⟨hb, ha⟩
              · rw [ha, hb]; exact iff_of_false huS hx2S
              · rw [ha, hb]; exact iff_of_false hx2S huS
          · -- `e` is an inner edge in `A`, so its endpoints are in the same inner component,
            -- contradicting `e ∈ G.cut S`!
            exfalso
            have he_in : ⟨e, hstar⟩ ∈ G.innerEdges u A := mem_filter.mpr ⟨mem_univ _, heA⟩
            have ha_ne : G.a e ≠ u := fun h => hstar ((G.mem_starAt u e).mpr (Or.inl h))
            have hb_ne : G.b e ≠ u := fun h => hstar ((G.mem_starAt u e).mpr (Or.inr h))
            have hstep : (G.deleteCap u).reach (G.innerEdges u A) ⟨G.a e, ha_ne⟩ ⟨G.b e, hb_ne⟩ :=
              Relation.ReflTransGen.single ⟨⟨e, hstar⟩, he_in, Or.inl ⟨rfl, rfl⟩⟩
            apply (mem_filter.mp hcut).2
            constructor
            · intro haS
              rcases (mem_filter.mp haS).2 with ⟨_, hra⟩
              exact mem_filter.mpr ⟨mem_univ _, hb_ne, (G.deleteCap u).reach_trans hra hstep⟩
            · intro hbS
              rcases (mem_filter.mp hbS).2 with ⟨_, hrb⟩
              exact mem_filter.mpr ⟨mem_univ _, ha_ne,
                (G.deleteCap u).reach_trans hrb ((G.deleteCap u).reach_symm hstep)⟩
        · intro he_eq
          rw [he_eq]
          refine ⟨?_, (mem_inter.mp he1_mem).2⟩
          simp only [cut, mem_filter, mem_univ, true_and]
          rcases hother_eq e₁ (mem_inter.mp he1_mem).1 with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · rw [ha, hb]; intro h; exact huS (h.mpr hx1S)
          · rw [ha, hb]; intro h; exact huS (h.mp hx1S)
      have hev := G.even_cut_of_evenSubgraph hA S
      rw [hcut_eq, card_singleton] at hev
      exact absurd hev (by decide)
    -- Now lift any walk in `G` from `v.1` to `w.1` to a walk in `G - u`:
    -- Whenever a walk visits `u`, it enters via `e₁` or `e₂` and leaves via `e₁` or `e₂`,
    -- which are connected in `G - u` by `hx12`!
    intro hreach
    -- Prove stronger statement: for any `z : V`, if `G.reach A v.1 z`, then
    -- either `z = u` (and `v` reaches `x₁` in `G - u`) or `z ≠ u` (and `v` reaches `z` in `G - u`).
    suffices h : ∀ z : V, G.reach A v.1 z →
        (z = u → (G.deleteCap u).reach (G.innerEdges u A) v x₁) ∧
        (∀ hz : z ≠ u, (G.deleteCap u).reach (G.innerEdges u A) v ⟨z, hz⟩) by
      exact (h w.1 hreach).2 w.2
    intro z hrz
    induction hrz with
    | refl =>
      exact ⟨fun h => absurd h v.2, fun _ => (G.deleteCap u).reach_refl _ _⟩
    | @tail y z _ hyz ih =>
      rcases hyz with ⟨e, heA, hpair_e⟩
      by_cases hstar : e ∈ G.starAt u
      · have he_in : e ∈ ({e₁, e₂} : Finset E) := hpair ▸ mem_inter.mpr ⟨hstar, heA⟩
        have hstep_u : ∀ x : InnerV u,
            ((G.a e = u ∧ G.b e = x.1) ∨ (G.b e = u ∧ G.a e = x.1)) →
            (G.deleteCap u).reach (G.innerEdges u A) x₁ x := by
          intro x hx
          rcases mem_insert.mp he_in with he1' | he2'
          · rw [he1'] at hx
            rcases hother_eq e₁ (mem_inter.mp he1_mem).1 with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;>
              rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have : x = x₁ := Subtype.ext (h2.symm.trans hb); rw [this]; exact Relation.ReflTransGen.refl
            · exact absurd (ha.trans h1.symm) (G.loopless e₁)
            · exact absurd (h1.trans hb.symm) (G.loopless e₁)
            · have : x = x₁ := Subtype.ext (h2.symm.trans ha); rw [this]; exact Relation.ReflTransGen.refl
          · have heq : e = e₂ := mem_singleton.mp he2'
            rw [heq] at hx
            rcases hother_eq e₂ (mem_inter.mp he2_mem).1 with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;>
              rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have : x = x₂ := Subtype.ext (h2.symm.trans hb); rwa [this]
            · exact absurd (ha.trans h1.symm) (G.loopless e₂)
            · exact absurd (h1.trans hb.symm) (G.loopless e₂)
            · have : x = x₂ := Subtype.ext (h2.symm.trans ha); rwa [this]
        by_cases hyu : y = u
        · have hzu : z ≠ u := by
            rcases hpair_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact fun h => G.loopless e ((h1.trans hyu).trans (h2.trans h).symm)
            · exact fun h => G.loopless e ((h2.trans hyu).trans (h1.trans h).symm).symm
          refine ⟨fun h => absurd h hzu, fun hz => ?_⟩
          have hpair_u : (G.a e = u ∧ G.b e = z) ∨ (G.b e = u ∧ G.a e = z) := by
            rcases hpair_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1.trans hyu, h2⟩
            · exact Or.inr ⟨h2.trans hyu, h1⟩
          exact (G.deleteCap u).reach_trans (ih.1 hyu) (hstep_u ⟨z, hz⟩ hpair_u)
        · have hzu : z = u := by
            rcases (G.mem_starAt u e).mp hstar with ha | hb
            · rcases hpair_e with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd (h1.symm.trans ha) hyu
              · exact h1.symm.trans ha
            · rcases hpair_e with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact h2.symm.trans hb
              · exact absurd (h2.symm.trans hb) hyu
          refine ⟨fun _ => ?_, fun hz => absurd hzu hz⟩
          have hy_reach : (G.deleteCap u).reach (G.innerEdges u A) v ⟨y, hyu⟩ := ih.2 hyu
          have hpair_sw : (G.a e = u ∧ G.b e = y) ∨ (G.b e = u ∧ G.a e = y) := by
            rcases hpair_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨h2.trans hzu, h1⟩
            · exact Or.inl ⟨h1.trans hzu, h2⟩
          exact (G.deleteCap u).reach_trans hy_reach
            ((G.deleteCap u).reach_symm (hstep_u ⟨y, hyu⟩ hpair_sw))
      · have hyu : y ≠ u := by
          rcases hpair_e with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact fun h => hstar ((G.mem_starAt u e).mpr (Or.inl h))
          · exact fun h => hstar ((G.mem_starAt u e).mpr (Or.inr h))
        have hzu : z ≠ u := by
          rcases hpair_e with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact fun h => hstar ((G.mem_starAt u e).mpr (Or.inr h))
          · exact fun h => hstar ((G.mem_starAt u e).mpr (Or.inl h))
        refine ⟨fun h => absurd h hzu, fun hz => ?_⟩
        have hstep : (G.deleteCap u).adjIn (G.innerEdges u A) ⟨y, hyu⟩ ⟨z, hz⟩ := by
          refine ⟨⟨e, hstar⟩, mem_filter.mpr ⟨mem_univ _, heA⟩, ?_⟩
          rcases hpair_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        exact (G.deleteCap u).reach_trans (ih.2 hyu) (Relation.ReflTransGen.single hstep)

/-- **THE BLACKBOARD CAP IDENTITY (Lemma 7.1)**:
For any finite loopless multigraph `G` with a degree-3 cap vertex `u`, any partition
`π_in : {v // v ≠ u} → Q` of `V \ {u}` (with `Nonempty Q`), and EVERY even subgraph `A` of `G`:
  `ℓ_in(A) + 2 = ℓ_{P^+}(A)`.

Equivalently, deleting the cap `u` lowers the partition cost `ℓ` by **EXACTLY 2**,
whether `A` misses `u` or passes through `u`! -/
theorem cap_gluing_identity {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (hdeg : G.deg u = 3) (π_in : InnerV u → Q) {A : Finset E} (hA : G.EvenSubgraph A) :
    (G.deleteCap u).partCost π_in (G.innerEdges u A) + 2 =
      G.partCost (extendCap u π_in) A := by
  let G_in := G.deleteCap u
  let A_in := G.innerEdges u A
  let π_plus := extendCap u π_in
  let J_plus := G.quotient π_plus
  let J_in := G_in.quotient π_in
  let B_plus := G.proj π_plus A
  let B_in := G_in.proj π_in A_in
  -- Note: `J_plus` has degree-3 vertex `none`, `J_plus.deleteCap none` is isomorphic to `J_in`!
  -- Actually, even simpler: prove directly on `J_plus` with vertex `none`!
  have hB_plus_ev : J_plus.EvenSubgraph B_plus := G.proj_evenSubgraph π_plus hA
  have hstar_none_card : (J_plus.starAt none ∩ B_plus).card = (G.starAt u ∩ A).card := by
    have hfib : G.fiber π_plus none = {u} := by
      ext v
      simp only [fiber, π_plus, extendCap, mem_filter, mem_univ, true_and, mem_singleton]
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [G.proj_starAt_card π_plus none A, hfib]
    rfl
  -- Partition `B_plus` into edges incident to `none` and edges avoiding `none` (in bijection with `B_in`).
  have hB_split : B_plus.card = B_in.card + (J_plus.starAt none ∩ B_plus).card := by
    have hdisj_card : (B_plus.filter fun e => e ∈ J_plus.starAt none).card +
        (B_plus.filter fun e => e ∉ J_plus.starAt none).card = B_plus.card := by
      have hd : Disjoint (B_plus.filter fun e => e ∈ J_plus.starAt none)
          (B_plus.filter fun e => e ∉ J_plus.starAt none) := by
        rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hu : (B_plus.filter fun e => e ∈ J_plus.starAt none) ∪
          (B_plus.filter fun e => e ∉ J_plus.starAt none) = B_plus := by
        ext e; simp only [mem_union, mem_filter]; tauto
      rw [← card_union_of_disjoint hd, hu]
    have h1 : (B_plus.filter fun e => e ∈ J_plus.starAt none).card =
        (J_plus.starAt none ∩ B_plus).card := by
      congr 1; ext e; simp [mem_inter, and_comm]
    have h2 : (B_plus.filter fun e => e ∉ J_plus.starAt none).card = B_in.card := by
      refine Finset.card_bij (fun e he => ?_) ?_ ?_ ?_
      · have hnotstar : e.1 ∉ G.starAt u := by
          intro hs
          have hmem : e ∈ J_plus.starAt none := by
            rw [J_plus.mem_starAt]
            rcases (G.mem_starAt u e.1).mp hs with ha | hb
            · left; simp [J_plus, quotient, π_plus, extendCap, ha]
            · right; simp [J_plus, quotient, π_plus, extendCap, hb]
          exact (mem_filter.mp he).2 hmem
        have ha_ne : G.a e.1 ≠ u := fun h => hnotstar ((G.mem_starAt u e.1).mpr (Or.inl h))
        have hb_ne : G.b e.1 ≠ u := fun h => hnotstar ((G.mem_starAt u e.1).mpr (Or.inr h))
        have hcross : π_in ⟨G.a e.1, ha_ne⟩ ≠ π_in ⟨G.b e.1, hb_ne⟩ := by
          intro heq
          apply e.2
          simp [π_plus, extendCap, ha_ne, hb_ne, heq]
        exact ⟨⟨e.1, hnotstar⟩, hcross⟩
      · intro e he
        simp only [B_in, proj, A_in, innerEdges, mem_filter, mem_univ, true_and]
        exact (mem_filter.mp (mem_filter.mp he).1).2
      · intro e₁ _ e₂ _ h
        exact Subtype.ext (congrArg (fun x => x.1.1) h)
      · intro e' he'
        have heA : e'.1.1 ∈ A := (mem_filter.mp (mem_filter.mp he').2).2
        have ha_ne : G.a e'.1.1 ≠ u := fun h => e'.1.2 ((G.mem_starAt u e'.1.1).mpr (Or.inl h))
        have hb_ne : G.b e'.1.1 ≠ u := fun h => e'.1.2 ((G.mem_starAt u e'.1.1).mpr (Or.inr h))
        have hcross : π_plus (G.a e'.1.1) ≠ π_plus (G.b e'.1.1) := by
          simp [π_plus, extendCap, ha_ne, hb_ne]
          exact e'.2
        refine ⟨⟨e'.1.1, hcross⟩, ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, heA⟩, ?_⟩
          rw [J_plus.mem_starAt]
          simp [J_plus, quotient, π_plus, extendCap, ha_ne, hb_ne]
        · exact Subtype.ext (Subtype.ext rfl)
    omega
  -- Also identify `J_plus.deleteCap none` with `J_in` via `some : Q → InnerV none`!
  let emb : Q → InnerV (none : Option Q) := fun q => ⟨some q, by simp⟩
  have hemb_bij : Function.Bijective emb := by
    refine ⟨fun q₁ q₂ h => Option.some.inj (congrArg Subtype.val h), fun y => ?_⟩
    rcases y with ⟨o, ho⟩
    cases o with
    | none => exact absurd rfl ho
    | some q => exact ⟨q, rfl⟩
  have hreach_iso : ∀ q₁ q₂ : Q,
      J_in.reach B_in q₁ q₂ ↔
        (J_plus.deleteCap none).reach (J_plus.innerEdges none B_plus) (emb q₁) (emb q₂) := by
    intro q₁ q₂
    -- Direct equivalence of `adjIn`!
    have hadj : ∀ x y : Q,
        J_in.adjIn B_in x y ↔
          (J_plus.deleteCap none).adjIn (J_plus.innerEdges none B_plus) (emb x) (emb y) := by
      intro x y
      constructor
      · rintro ⟨e', he', hxy⟩
        have heA : e'.1.1 ∈ A := (mem_filter.mp (mem_filter.mp he').2).2
        have ha_ne : G.a e'.1.1 ≠ u := fun h => e'.1.2 ((G.mem_starAt u e'.1.1).mpr (Or.inl h))
        have hb_ne : G.b e'.1.1 ≠ u := fun h => e'.1.2 ((G.mem_starAt u e'.1.1).mpr (Or.inr h))
        have hcross : π_plus (G.a e'.1.1) ≠ π_plus (G.b e'.1.1) := by
          simp [π_plus, extendCap, ha_ne, hb_ne]; exact e'.2
        have hnotstar : (⟨e'.1.1, hcross⟩ : G.Crossing π_plus) ∉ J_plus.starAt none := by
          rw [J_plus.mem_starAt]; simp [J_plus, quotient, π_plus, extendCap, ha_ne, hb_ne]
        refine ⟨⟨⟨e'.1.1, hcross⟩, hnotstar⟩,
          mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, heA⟩⟩, ?_⟩
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
          · simp [J_plus, deleteCap, quotient, π_plus, extendCap, ha_ne, emb]
            exact h1
          · simp [J_plus, deleteCap, quotient, π_plus, extendCap, hb_ne, emb]
            exact h2
        · right
          refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
          · simp [J_plus, deleteCap, quotient, π_plus, extendCap, ha_ne, emb]
            exact h1
          · simp [J_plus, deleteCap, quotient, π_plus, extendCap, hb_ne, emb]
            exact h2
      · rintro ⟨e, he, hxy⟩
        have heA : e.1.1 ∈ A := (mem_filter.mp (mem_filter.mp he).2).2
        have hnotstar : e.1.1 ∉ G.starAt u := by
          intro hs
          apply e.2
          rw [J_plus.mem_starAt]
          rcases (G.mem_starAt u e.1.1).mp hs with ha | hb
          · left; simp [J_plus, quotient, π_plus, extendCap, ha]
          · right; simp [J_plus, quotient, π_plus, extendCap, hb]
        have ha_ne : G.a e.1.1 ≠ u := fun h => hnotstar ((G.mem_starAt u e.1.1).mpr (Or.inl h))
        have hb_ne : G.b e.1.1 ≠ u := fun h => hnotstar ((G.mem_starAt u e.1.1).mpr (Or.inr h))
        have hcross : π_in ⟨G.a e.1.1, ha_ne⟩ ≠ π_in ⟨G.b e.1.1, hb_ne⟩ := by
          intro heq; apply e.1.2; simp [π_plus, extendCap, ha_ne, hb_ne, heq]
        refine ⟨⟨⟨e.1.1, hnotstar⟩, hcross⟩,
          mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, heA⟩⟩, ?_⟩
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have h1' := congrArg Subtype.val h1
          have h2' := congrArg Subtype.val h2
          simp [J_plus, deleteCap, quotient, π_plus, extendCap, ha_ne, hb_ne, emb] at h1' h2'
          exact ⟨h1', h2'⟩
        · right
          have h1' := congrArg Subtype.val h1
          have h2' := congrArg Subtype.val h2
          simp [J_plus, deleteCap, quotient, π_plus, extendCap, ha_ne, hb_ne, emb] at h1' h2'
          exact ⟨h1', h2'⟩
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        exact Relation.ReflTransGen.trans ih (Relation.ReflTransGen.single ((hadj y z).mp hyz))
    · intro h
      suffices ∀ {a b : InnerV (none : Option Q)},
          (J_plus.deleteCap none).reach (J_plus.innerEdges none B_plus) a b →
          ∀ x y : Q, emb x = a → emb y = b → J_in.reach B_in x y from
        this h q₁ q₂ rfl rfl
      intro a b hab
      induction hab with
      | refl =>
        intro x y hx hy
        rw [hemb_bij.1 (hx.trans hy.symm)]
        exact Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        intro x y hx hy
        obtain ⟨z, hz⟩ := hemb_bij.2 c
        exact Relation.ReflTransGen.trans (ih x z hx hz)
          (Relation.ReflTransGen.single ((hadj z y).mpr (hz ▸ hy ▸ hcd)))
  -- Since `G.deg u = 3` and `A` is even, `(G.starAt u ∩ A).card` is either `0` or `2`!
  have hle3 : (G.starAt u ∩ A).card ≤ 3 := by
    calc (G.starAt u ∩ A).card ≤ (G.starAt u).card := card_le_card inter_subset_left
      _ = 3 := hdeg
  have hev_u : Even (G.starAt u ∩ A).card := hA u
  have hcases : (G.starAt u ∩ A).card = 0 ∨ (G.starAt u ∩ A).card = 2 := by
    rcases hev_u with ⟨k, hk⟩; omega
  have hκ_in_pos : 1 ≤ J_in.κ B_in := J_in.one_le_κ B_in
  unfold partCost
  change B_in.card + 2 * (J_in.κ B_in - 1) + 2 = B_plus.card + 2 * (J_plus.κ B_plus - 1)
  rcases hcases with h0 | h2
  · -- Case 1: `A` misses `u`. Then `B_plus.card = B_in.card` and `J_plus.κ B_plus = J_in.κ B_in + 1`.
    have hnone_iso : J_plus.starAt none ∩ B_plus = ∅ :=
      card_eq_zero.mp (hstar_none_card.trans h0)
    have hB_eq : B_plus.card = B_in.card := by rw [hB_split, hstar_none_card, h0, add_zero]
    -- Show `J_plus.κ B_plus = J_in.κ B_in + 1` via bijection `Option (J_in.Comp B_in) ≃ J_plus.Comp B_plus`.
    have hreach_some : ∀ q₁ q₂ : Q,
        J_plus.reach B_plus (some q₁) (some q₂) ↔ J_in.reach B_in q₁ q₂ := by
      intro q₁ q₂
      rw [hreach_iso]
      constructor
      · intro h
        suffices ∀ z : Option Q, J_plus.reach B_plus (some q₁) z →
            ∀ hz : z ≠ none, (J_plus.deleteCap none).reach (J_plus.innerEdges none B_plus)
              (emb q₁) ⟨z, hz⟩ from this (some q₂) h (by simp)
        intro z hrz
        induction hrz with
        | refl => intro _; exact Relation.ReflTransGen.refl
        | @tail y z hy hzy ih =>
          intro hz
          have hy_ne : y ≠ none := by
            intro hy0; subst hy0
            rcases hzy with ⟨e, heB, ⟨h1, _⟩ | ⟨_, h2⟩⟩
            · have : e ∈ J_plus.starAt none ∩ B_plus :=
                mem_inter.mpr ⟨(J_plus.mem_starAt none e).mpr (Or.inl h1), heB⟩
              rw [hnone_iso] at this; exact notMem_empty e this
            · have : e ∈ J_plus.starAt none ∩ B_plus :=
                mem_inter.mpr ⟨(J_plus.mem_starAt none e).mpr (Or.inr h2), heB⟩
              rw [hnone_iso] at this; exact notMem_empty e this
          rcases hzy with ⟨e, heB, hpair⟩
          have he_ns : e ∉ J_plus.starAt none := fun hs =>
            notMem_empty e (hnone_iso ▸ mem_inter.mpr ⟨hs, heB⟩)
          refine Relation.ReflTransGen.trans (ih hy_ne) (Relation.ReflTransGen.single ?_)
          refine ⟨⟨e, he_ns⟩, mem_filter.mpr ⟨mem_univ _, heB⟩, ?_⟩
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
      · intro h
        suffices ∀ {a b : InnerV (none : Option Q)},
            (J_plus.deleteCap none).reach (J_plus.innerEdges none B_plus) a b →
            J_plus.reach B_plus a.1 b.1 from this h
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | @tail y z _ hzy ih =>
          refine Relation.ReflTransGen.trans ih ?_
          rcases hzy with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact Relation.ReflTransGen.single
              ⟨e.1, (mem_filter.mp he).2, Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
          · exact Relation.ReflTransGen.single
              ⟨e.1, (mem_filter.mp he).2, Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
    have hnone_mem_iso : (none : Option Q) ∈ J_plus.isoSet B_plus :=
      mem_filter.mpr ⟨mem_univ _, hnone_iso⟩
    let φ : Option (J_in.Comp B_in) → J_plus.Comp B_plus := fun o =>
      match o with
      | none => Quotient.mk (J_plus.compSetoid B_plus) none
      | some c => Quotient.lift (fun q => Quotient.mk (J_plus.compSetoid B_plus) (some q))
          (fun _ _ h => Quotient.sound ((hreach_some _ _).mpr h)) c
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro o₁ o₂ h
        cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some c₂ =>
            obtain ⟨q₂, rfl⟩ := Quotient.exists_rep c₂
            have heq := J_plus.reach_eq_of_mem_isoSet hnone_mem_iso (Quotient.exact h)
            exact absurd heq (by simp)
        | some c₁ =>
          cases o₂ with
          | none =>
            obtain ⟨q₁, rfl⟩ := Quotient.exists_rep c₁
            have heq := J_plus.reach_eq_of_mem_isoSet hnone_mem_iso
              (J_plus.reach_symm (Quotient.exact h))
            exact absurd heq (by simp)
          | some c₂ =>
            obtain ⟨q₁, rfl⟩ := Quotient.exists_rep c₁
            obtain ⟨q₂, rfl⟩ := Quotient.exists_rep c₂
            exact congrArg some (Quotient.sound ((hreach_some q₁ q₂).mp (Quotient.exact h)))
      · intro d
        obtain ⟨o, rfl⟩ := Quotient.exists_rep d
        cases o with
        | none => exact ⟨none, rfl⟩
        | some q => exact ⟨some (Quotient.mk (J_in.compSetoid B_in) q), rfl⟩
    have hκ_eq : J_plus.κ B_plus = J_in.κ B_in + 1 := by
      unfold κ
      rw [← Fintype.card_of_bijective hφ_bij, Fintype.card_option]
    rw [hB_eq, hκ_eq]
    omega
  · -- Case 2: `A` uses 2 edges at `u`. Then `B_plus.card = B_in.card + 2` and `J_plus.κ B_plus = J_in.κ B_in`.
    have hB_eq : B_plus.card = B_in.card + 2 := by rw [hB_split, hstar_none_card, h2]
    have hdeg2_none : (J_plus.starAt none ∩ B_plus).card = 2 := hstar_none_card.trans h2
    have hreach_some : ∀ q₁ q₂ : Q,
        J_plus.reach B_plus (some q₁) (some q₂) ↔ J_in.reach B_in q₁ q₂ := by
      intro q₁ q₂
      rw [hreach_iso]
      exact (J_plus.reach_deleteCap_iff_of_deg_two none hB_plus_ev hdeg2_none (emb q₁) (emb q₂)).symm
    -- `none` has degree 2 in `B_plus`, so it is adjacent to some `some q₀`!
    have hnone_adj : ∃ q₀ : Q, J_plus.reach B_plus none (some q₀) := by
      obtain ⟨e, he⟩ := card_pos.mp (show 0 < (J_plus.starAt none ∩ B_plus).card by omega)
      obtain ⟨hstar, heB⟩ := mem_inter.mp he
      rcases (J_plus.mem_starAt none e).mp hstar with ha | hb
      · cases hbq : J_plus.b e with
        | none => exact absurd (ha.trans hbq.symm) (J_plus.loopless e)
        | some q₀ =>
          exact ⟨q₀, Relation.ReflTransGen.single ⟨e, heB, Or.inl ⟨ha, hbq⟩⟩⟩
      · cases haq : J_plus.a e with
        | none => exact absurd (haq.trans hb.symm) (J_plus.loopless e)
        | some q₀ =>
          exact ⟨q₀, Relation.ReflTransGen.single ⟨e, heB, Or.inr ⟨haq, hb⟩⟩⟩
    let φ : J_in.Comp B_in → J_plus.Comp B_plus :=
      Quotient.lift (fun q => Quotient.mk (J_plus.compSetoid B_plus) (some q))
        (fun _ _ h => Quotient.sound ((hreach_some _ _).mpr h))
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro c₁ c₂ h
        obtain ⟨q₁, rfl⟩ := Quotient.exists_rep c₁
        obtain ⟨q₂, rfl⟩ := Quotient.exists_rep c₂
        exact Quotient.sound ((hreach_some q₁ q₂).mp (Quotient.exact h))
      · intro d
        obtain ⟨o, rfl⟩ := Quotient.exists_rep d
        cases o with
        | none =>
          obtain ⟨q₀, hq₀⟩ := hnone_adj
          exact ⟨Quotient.mk (J_in.compSetoid B_in) q₀, Quotient.sound (J_plus.reach_symm hq₀)⟩
        | some q => exact ⟨Quotient.mk (J_in.compSetoid B_in) q, rfl⟩
    have hκ_eq : J_plus.κ B_plus = J_in.κ B_in := by
      unfold κ
      exact (Fintype.card_of_bijective hφ_bij).symm
    rw [hB_eq, hκ_eq]
    omega

/-- Expected-value form of the Blackboard Cap Identity (Lemma 7.1, rooted budget equivalence):
For any probability law `μ` supported on `G.cycleSpace` and any `w : ℝ`:
  `E[ℓ_in] ≤ w * (m - 3) ↔ w * m - E[ℓ_{P^+}] ≥ 3 * w - 2`.
At `w = 8/9`, `3 * w - 2 = 2/3`. -/
theorem cap_gluing_expectation_iff {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (hdeg : G.deg u = 3) (π_in : InnerV u → Q) (μ : Law (Finset E))
    (hsupp : ∀ A ∈ μ.support, G.EvenSubgraph A) (w : ℝ) (m : ℝ) :
    μ.avg (fun A => ((G.deleteCap u).partCost π_in (G.innerEdges u A) : ℝ)) ≤ w * (m - 3) ↔
      w * m - μ.avg (fun A => (G.partCost (extendCap u π_in) A : ℝ)) ≥ 3 * w - 2 := by
  have havg :
      μ.avg (fun A => ((G.deleteCap u).partCost π_in (G.innerEdges u A) : ℝ)) + 2 =
        μ.avg (fun A => (G.partCost (extendCap u π_in) A : ℝ)) := by
    rw [← μ.avg_const 2, ← μ.avg_add]
    refine Finset.sum_congr rfl fun A hA => ?_
    congr 1
    have hnat := G.cap_gluing_identity u hdeg π_in (hsupp A hA)
    have hreal : (((G.deleteCap u).partCost π_in (G.innerEdges u A) + 2 : ℕ) : ℝ) =
        ((G.partCost (extendCap u π_in) A : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_add] using hreal
  constructor <;> intro h <;> linarith

end Cap

end CubicTSP.Multigraph
