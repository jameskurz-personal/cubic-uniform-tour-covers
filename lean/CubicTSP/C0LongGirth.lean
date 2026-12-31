module
public import CubicTSP.C0ShortCycle

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace CubicTSP.Multigraph

/-! # Lemma C0 — High-Girth Case (`girth ≥ 9`, `C0LongGirth`)

For a simple 3-edge-connected cubic graph `H` with no proper 3- or 4-cut and girth at least 9
(`H.HasNoCycleBelow 9`), we prove `E_H[c_+] ≤ N / 16 ≤ (N + 10) / 16` directly:
1. Reciprocal-length charging: `c_+(A) = ∑_{v ∉ isoSet A} 1 / |reachSet A v|`.
2. Every circuit `D` of length `9 ≤ l ≤ 14` is chordless and every component of `H - V(D)` has
   at least 5 exits to `D`, so `H - V(D)` has `j ≤ ⌊l / 5⌋` components and `D` appears as a
   component of `A` with probability `≤ 2^(⌊l / 5⌋ - l - 1)`.
3. Nonbacktracking walks of length `l - 4` from `v` (`3 * 2^(l - 5)` in total) uniquely determine
   any circuit of length `l` through `v` (since two distinct closures of length 4 have nonempty
   symmetric difference of size `≤ 8`, contradicting girth `≥ 9`), so at most `3 * 2^(l - 6)`
   circuits of length `l` pass through `v`.
4. Hence `p_9 ≤ 3 / 64`, `p_l ≤ 3 / 32` (`10 ≤ l ≤ 14`), `∑_{l ≥ 9} p_l = 3 / 4`, and
   `∑_{l ≥ 9} p_l / l ≤ 1/20 + (3/64)(1/9 - 1/15) + (3/32) ∑_{l=10}^{14} (1/l - 1/15)
                      = 116183 / 1921920 < 1 / 16`.
-/

section LongGirth

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ## Step 1: Reciprocal-Length Charging Identity -/

lemma cPlus_eq_sum_inv_reachSet (H : Multigraph V E) (A : Finset E) :
    (H.cPlus A : ℝ) = ∑ v : V, if v ∈ H.isoSet A then (0 : ℝ) else 1 / ((H.reachSet A v).card : ℝ) := by
  let nonIso : Finset V := Finset.univ.filter fun v => v ∉ H.isoSet A
  have h1 : ∑ v : V, (if v ∈ H.isoSet A then (0 : ℝ) else 1 / ((H.reachSet A v).card : ℝ)) =
      ∑ v ∈ nonIso, 1 / ((H.reachSet A v).card : ℝ) := by
    rw [← sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ H.isoSet A)]
    have h0 : ∑ v ∈ Finset.univ.filter (fun v => v ∈ H.isoSet A),
        (if v ∈ H.isoSet A then (0 : ℝ) else 1 / ((H.reachSet A v).card : ℝ)) = 0 :=
      sum_eq_zero fun v hv => if_pos (mem_filter.mp hv).2
    rw [h0, zero_add]
    refine sum_congr rfl fun v hv => if_neg (mem_filter.mp hv).2
  rw [h1]
  -- Group `nonIso` by `Quotient.mk (H.compSetoid A)` into `H.nonemptyComps A`!
  have hmaps : ∀ v ∈ nonIso, Quotient.mk (H.compSetoid A) v ∈ H.nonemptyComps A := by
    intro v hv
    have hni : v ∉ H.isoSet A := (mem_filter.mp hv).2
    have hne : (H.starAt v ∩ A).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h =>
      hni (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨e, he⟩ := hne
    obtain ⟨hst, heA⟩ := mem_inter.mp he
    refine mem_filter.mpr ⟨mem_univ _, e, heA, Quotient.sound ?_⟩
    rcases (H.mem_starAt v e).mp hst with ha | hb
    · rw [ha]
    · exact Relation.ReflTransGen.single ⟨e, heA, Or.inl ⟨rfl, hb⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib_sum : ∀ c ∈ H.nonemptyComps A,
      ∑ v ∈ nonIso.filter (fun v => Quotient.mk (H.compSetoid A) v = c),
        (1 : ℝ) / ((H.reachSet A v).card : ℝ) = 1 := by
    intro c hc
    set F := nonIso.filter (fun v => Quotient.mk (H.compSetoid A) v = c)
    -- Every `v ∈ F` has `H.reachSet A v = F`!
    have hF_eq : ∀ v ∈ F, H.reachSet A v = F := by
      intro v hv
      have hvc : Quotient.mk (H.compSetoid A) v = c := (mem_filter.mp hv).2
      ext w
      simp only [reachSet, F, nonIso, mem_filter, mem_univ, true_and]
      constructor
      · intro hr
        have hwc : Quotient.mk (H.compSetoid A) w = c := (Quotient.sound (H.reach_symm hr)).trans hvc
        have hwni : w ∉ H.isoSet A := fun hiso => by
          have hwv := H.reach_eq_of_mem_isoSet hiso (H.reach_symm hr)
          exact (mem_filter.mp (mem_filter.mp hv).1).2 (hwv ▸ hiso)
        exact ⟨hwni, hwc⟩
      · rintro ⟨_, hwc⟩
        exact Quotient.exact (hvc.trans hwc.symm)
    -- `F` is nonempty because `c ∈ H.nonemptyComps A`!
    have hF_ne : F.Nonempty := by
      rcases (mem_filter.mp hc).2 with ⟨e, heA, rfl⟩
      have hni : H.a e ∉ H.isoSet A := fun hiso => by
        have : e ∈ H.starAt (H.a e) ∩ A := mem_inter.mpr ⟨(H.mem_starAt _ _).mpr (Or.inl rfl), heA⟩
        rw [(mem_filter.mp hiso).2] at this; exact notMem_empty e this
      exact ⟨H.a e, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hni⟩, rfl⟩⟩
    have hF_pos : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF_ne.card_pos.ne'
    calc ∑ v ∈ F, (1 : ℝ) / ((H.reachSet A v).card : ℝ)
        = ∑ _v ∈ F, (1 : ℝ) / (F.card : ℝ) := sum_congr rfl fun v hv => by rw [hF_eq v hv]
      _ = (F.card : ℝ) * ((1 : ℝ) / (F.card : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ = 1 := by field_simp [hF_pos]
  calc (H.cPlus A : ℝ) = ∑ _c ∈ H.nonemptyComps A, (1 : ℝ) := by simp [cPlus]
    _ = ∑ c ∈ H.nonemptyComps A,
          ∑ v ∈ nonIso.filter (fun v => Quotient.mk (H.compSetoid A) v = c),
            (1 : ℝ) / ((H.reachSet A v).card : ℝ) :=
        sum_congr rfl fun c hc => (hfib_sum c hc).symm

/-! ## Step 2: Vertex Isolation Probability `= 1/4` -/

lemma card_iso_eq_quarter (H : Multigraph V E) (hC : H.Cubic) (h3 : H.KEdgeConnected 3) (v : V) :
    (H.cycleSpace.filter fun A => v ∈ H.isoSet A).card * 4 = H.cycleSpace.card := by
  haveI : Nonempty V := ⟨v⟩
  have hconn : H.Connected := H.connected_of_kEdgeConnected (by omega) h3
  have hmul := H.card_iso_mul_pow hconn v
  have hdel_le := H.deleted_comps_le_div (by omega : 1 ≤ 3) h3 v
  have hdeg3 : H.deg v = 3 := hC v
  -- Show `2 ≤ H.κ (Finset.univ \ H.starAt v)`: `v` is isolated and there exists another vertex `w ≠ v`!
  have hne_v : ∃ w : V, w ≠ v := by
    have hpos : 0 < (H.starAt v).card := by unfold deg at hdeg3; omega
    obtain ⟨e, he⟩ := card_pos.mp hpos
    rcases (H.mem_starAt v e).mp he with ha | hb
    · exact ⟨H.b e, fun h => H.loopless e (ha.trans h.symm)⟩
    · exact ⟨H.a e, fun h => H.loopless e (h.trans hb.symm)⟩
  obtain ⟨w, hwv⟩ := hne_v
  have hκ_ge2 : 2 ≤ H.κ (Finset.univ \ H.starAt v) := by
    let F := Finset.univ \ H.starAt v
    have hv_iso : v ∈ H.isoSet F := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩; ext e; simp [F]
    have hne_c : Quotient.mk (H.compSetoid F) v ≠ Quotient.mk (H.compSetoid F) w := fun h =>
      hwv (H.reach_eq_of_mem_isoSet hv_iso (Quotient.exact h)).symm
    calc 2 = ({Quotient.mk (H.compSetoid F) v, Quotient.mk (H.compSetoid F) w} : Finset (H.Comp F)).card :=
          (card_pair hne_c).symm
      _ ≤ Fintype.card (H.Comp F) := card_le_univ _
  have hκ2 : H.κ (Finset.univ \ H.starAt v) = 2 := by omega
  rw [hdeg3, hκ2] at hmul
  have hfilt : (H.cycleSpace.filter fun A => v ∈ H.isoSet A) =
      (H.cycleSpace.filter fun A => H.starAt v ∩ A = ∅) := by
    ext A; simp [isoSet]
  rw [hfilt]
  simpa using hmul

/-! ## Step 3: Exact Circuit Occurrence Probability (`9 ≤ l ≤ 14`) -/

/-- For a circuit `D` of length `9 ≤ l ≤ 14` in a simple 3-edge-connected cubic graph with
no proper 3- or 4-cut and girth `≥ 9`, `D` appears as a component of `A` with probability
at most `2 ^ (l / 5 - l - 1)` (written division-free as `|event| * 2 ^ (l + 1 - l / 5) ≤ |C(H)|`). -/
lemma card_circuit_component_le (H : Multigraph V E) (hC : H.Cubic) (hS : H.Simple)
    (h3 : H.KEdgeConnected 3) (hno3 : H.NoProperThreeCut) (hno4 : H.NoProperFourCut)
    (hg9 : H.HasNoCycleBelow 9) {l : ℕ} (hl9 : 9 ≤ l) (hl14 : l ≤ 14) (D : Circuit H l) :
    (H.cycleSpace.filter fun A => H.inside (H.reachSet A (D.v ⟨0, by omega⟩)) ∩ A = D.edges ∧
      D.v ⟨0, by omega⟩ ∉ H.isoSet A).card * 2 ^ (l + 1 - l / 5) ≤ H.cycleSpace.card := by
  haveI : Nonempty V := ⟨D.v ⟨0, by omega⟩⟩
  have hconn : H.Connected := H.connected_of_kEdgeConnected (by omega) h3
  have hch : H.inside D.verts = D.edges :=
    chordless_of_hasNoCycleBelow hS D (fun m hm3 hm => hg9 m hm3 (by omega))
  have hcut_l : (H.cut D.verts).card = l := card_cut_circuit_of_chordless hC hS D hch
  -- Part A: Bijection between the component event and `H.cycleSpaceIn (H.inside D.vertsᶜ)`!
  let evSet := H.cycleSpace.filter fun A =>
    H.inside (H.reachSet A (D.v ⟨0, by omega⟩)) ∩ A = D.edges ∧ D.v ⟨0, by omega⟩ ∉ H.isoSet A
  have hev_card : evSet.card = (H.cycleSpaceIn (H.inside D.vertsᶜ)).card := by
    refine (Finset.card_bij (fun AR _ => AR ∪ D.edges) ?_ ?_ ?_).symm
    · intro AR hAR
      obtain ⟨hARev, hARsub⟩ := mem_filter.mp hAR
      have hdisj : Disjoint AR D.edges := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_compl.mp (mem_filter.mp (hARsub h1)).2.1) (mem_filter.mp (D.edges_subset_inside h2)).2.1
      have hun_ev : H.EvenSubgraph (AR ∪ D.edges) := by
        have hsd : symmDiff AR D.edges = AR ∪ D.edges := by
          ext e; simp only [mem_symmDiff, mem_union]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact Or.inl h; exact Or.inr h]
          · rintro (h | h)
            · exact Or.inl ⟨h, Finset.disjoint_left.mp hdisj h⟩
            · exact Or.inr ⟨h, Finset.disjoint_right.mp hdisj h⟩
        rw [← hsd]
        exact H.symmDiff_evenSubgraph (mem_filter.mp hARev).2 (D.edges_evenSubgraph hS)
      -- Reachable set from `D.v 0` in `AR ∪ D.edges` is EXACTLY `D.verts`!
      have hreach_eq : H.reachSet (AR ∪ D.edges) (D.v ⟨0, by omega⟩) = D.verts := by
        ext w; simp only [reachSet, mem_filter, mem_univ, true_and]
        constructor
        · intro hr
          have hv0 : D.v ⟨0, by omega⟩ ∈ D.verts := mem_image_of_mem D.v (mem_univ _)
          suffices ∀ z, H.reach (AR ∪ D.edges) (D.v ⟨0, by omega⟩) z → z ∈ D.verts from this w hr
          intro z hrz
          induction hrz with
          | refl => exact hv0
          | @tail p q _ hpq ih =>
            rcases hpq with ⟨e, heU, hpair⟩
            rcases mem_union.mp heU with heAR | heD
            · exfalso; have hb := (mem_filter.mp (hARsub heAR)).2
              rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact (mem_compl.mp hb.1) ih; exact (mem_compl.mp hb.2) ih]
            · have hb := (mem_filter.mp (D.edges_subset_inside heD)).2
              rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hb.2; exact hb.1]
        · intro hw
          rcases mem_image.mp hw with ⟨i, _, rfl⟩
          exact H.reach_mono subset_union_right (D.reach_edges ⟨0, by omega⟩ i)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hun_ev⟩, ?_, ?_⟩
      · rw [hreach_eq, hch]
        ext e; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨heD, _⟩ => heD, fun heD => ⟨heD, Or.inr heD⟩⟩
      · intro hiso
        have hmem : D.e ⟨0, by omega⟩ ∈ H.starAt (D.v ⟨0, by omega⟩) ∩ (AR ∪ D.edges) :=
          mem_inter.mpr ⟨D.e_mem_starAt_left ⟨0, by omega⟩,
            mem_union_right _ (mem_image_of_mem D.e (mem_univ _))⟩
        rw [(mem_filter.mp hiso).2] at hmem; exact notMem_empty _ hmem
    · intro AR₁ h1 AR₂ h2 heq
      have h1sub := (mem_filter.mp h1).2
      have h2sub := (mem_filter.mp h2).2
      ext e
      have hmem := congrArg (fun X => e ∈ X) heq
      by_cases heD : e ∈ D.edges
      · have hno : ∀ AR, AR ⊆ H.inside D.vertsᶜ → e ∉ AR := fun AR hAR h =>
          (mem_compl.mp (mem_filter.mp (hAR h)).2.1) (mem_filter.mp (D.edges_subset_inside heD)).2.1
        exact iff_of_false (hno AR₁ h1sub) (hno AR₂ h2sub)
      · simp only [mem_union, heD, or_false] at hmem
        exact iff_of_eq hmem
    · intro A hA
      obtain ⟨hAev, hcomp, hni⟩ := mem_filter.mp hA
      -- Every edge of `D.edges` lies in `A`, and `H.reachSet A (D.v 0) = D.verts` (since `D` is 2-regular and `H` is cubic)!
      have hDsubA : D.edges ⊆ A := by rw [← hcomp]; exact inter_subset_right
      have hreach_eq : H.reachSet A (D.v ⟨0, by omega⟩) = D.verts := by
        obtain ⟨l', D', hl', hv0, hverts, hedges⟩ := circuit_of_reachSet H hC hS (mem_filter.mp hAev).2 hni
        rw [← hverts]
        rw [← hedges] at hcomp
        -- `D'.edges = D.edges`, so `D'.verts = D.verts` (every vertex of a circuit is incident to an edge of it)!
        ext w
        have hvert_iff : ∀ (m : ℕ) (C : Circuit H m) (u : V), u ∈ C.verts ↔ ∃ e ∈ C.edges, e ∈ H.starAt u := fun m C u => by
          constructor
          · intro hu; rcases mem_image.mp hu with ⟨i, _, rfl⟩
            exact ⟨C.e i, mem_image_of_mem C.e (mem_univ i), C.e_mem_starAt_left i⟩
          · rintro ⟨e, he, hst⟩
            have hb := (mem_filter.mp (C.edges_subset_inside he)).2
            rcases (H.mem_starAt _ _).mp hst with rfl | rfl <;> [exact hb.1; exact hb.2]
        rw [hvert_iff l' D' w, hvert_iff l D w, hcomp]
      have hcut0 : H.cut D.verts ∩ A = ∅ := by
        rw [← hreach_eq]; exact H.cut_reachSet_inter_empty A _
      let AR := A \ D.edges
      have hAR_sub : AR ⊆ H.inside D.vertsᶜ := by
        intro e he
        obtain ⟨heA, heNotD⟩ := mem_sdiff.mp he
        have hnc : e ∉ H.cut D.verts := fun hc => notMem_empty e (hcut0 ▸ mem_inter.mpr ⟨hc, heA⟩)
        have hsame : H.a e ∈ D.verts ↔ H.b e ∈ D.verts := by
          by_contra h; exact hnc (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hna : H.a e ∉ D.verts := fun ha => by
          have hins : e ∈ H.inside D.verts := mem_filter.mpr ⟨mem_univ _, ha, hsame.mp ha⟩
          rw [hch] at hins; exact heNotD hins
        exact mem_filter.mpr ⟨mem_univ _, mem_compl.mpr hna, mem_compl.mpr (mt hsame.mpr hna)⟩
      have hAR_ev : H.EvenSubgraph AR := by
        have hsd : symmDiff A D.edges = AR := by
          ext e; simp only [AR, mem_symmDiff, mem_sdiff]
          exact ⟨fun h => h.elim id (fun ⟨hD, hnA⟩ => absurd (hDsubA hD) hnA), fun h => Or.inl h⟩
        rw [← hsd]
        exact H.symmDiff_evenSubgraph (mem_filter.mp hAev).2 (D.edges_evenSubgraph hS)
      refine ⟨AR, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hAR_ev⟩, hAR_sub⟩, ?_⟩
      ext e; simp only [AR, mem_union, mem_sdiff]
      exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => hDsubA h2), fun heA => by by_cases hD : e ∈ D.edges <;> tauto⟩
  -- Part B: Count components `j` of `H - D.verts` in `F = H.inside D.vertsᶜ`: prove `5 * j ≤ l`!
  let F := H.inside D.vertsᶜ
  let extComps : Finset (H.Comp F) :=
    Finset.univ.filter fun c => ∀ v ∈ D.verts, Quotient.mk (H.compSetoid F) v ≠ c
  let dComps : Finset (H.Comp F) := D.verts.image (Quotient.mk (H.compSetoid F))
  have hD_iso : ∀ v ∈ D.verts, v ∈ H.isoSet F := fun v hv => by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    ext e; simp only [mem_inter, F, notMem_empty, iff_false, not_and]
    intro hst hins; have hb := (mem_filter.mp hins).2
    rcases (H.mem_starAt _ _).mp hst with rfl | rfl <;> [exact (mem_compl.mp hb.1) hv; exact (mem_compl.mp hb.2) hv]
  have hdComps_card : dComps.card = l := by
    rw [← D.card_verts]
    apply card_image_of_injOn
    intro u hu v hv heq
    exact H.reach_eq_of_mem_isoSet (hD_iso u hu) (Quotient.exact heq)
  have hκF_eq : H.κ F = l + extComps.card := by
    have hd : Disjoint dComps extComps := by
      rw [Finset.disjoint_left]; intro c h1 h2
      rcases mem_image.mp h1 with ⟨v, hv, rfl⟩
      exact (mem_filter.mp h2).2 v hv rfl
    have hu : dComps ∪ extComps = Finset.univ := by
      ext c; simp only [dComps, extComps, mem_union, mem_image, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : ∃ v ∈ D.verts, Quotient.mk (H.compSetoid F) v = c
      · exact Or.inl h
      · push Not at h; exact Or.inr h
    unfold κ
    change (Finset.univ : Finset (H.Comp F)).card = l + extComps.card
    rw [← hu, card_union_of_disjoint hd, hdComps_card]
  -- Every `c ∈ extComps` has vertex set `K c ⊆ D.vertsᶜ` with `H.cut (K c) ⊆ H.cut D.verts` and `5 ≤ (H.cut (K c)).card`!
  let K (c : H.Comp F) : Finset V := Finset.univ.filter fun w => Quotient.mk (H.compSetoid F) w = c
  have hK_sub : ∀ c ∈ extComps, K c ⊆ D.vertsᶜ := by
    intro c hc w hw
    simp only [mem_compl]; intro hwD
    exact (mem_filter.mp hc).2 w hwD (mem_filter.mp hw).2
  have hK_cut_sub : ∀ c ∈ extComps, H.cut (K c) ⊆ H.cut D.verts := by
    intro c hc e he
    have hc' := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hsame
    have hboth : H.a e ∈ D.vertsᶜ ∧ H.b e ∈ D.vertsᶜ := by
      have h1 : H.a e ∈ K c ∨ H.b e ∈ K c := by tauto
      rcases h1 with ha | hb
      · have ha' := hK_sub c hc ha
        exact ⟨ha', mem_compl.mpr fun hb' => (mem_compl.mp ha') (hsame.mpr hb')⟩
      · have hb' := hK_sub c hc hb
        exact ⟨mem_compl.mpr fun ha' => (mem_compl.mp hb') (hsame.mp ha'), hb'⟩
    have heF : e ∈ F := mem_filter.mpr ⟨mem_univ _, hboth⟩
    have hq : Quotient.mk (H.compSetoid F) (H.a e) = Quotient.mk (H.compSetoid F) (H.b e) :=
      Quotient.sound (Relation.ReflTransGen.single ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩)
    apply hc'
    simp only [K, mem_filter, mem_univ, true_and, hq]
  have hK_cut_ge5 : ∀ c ∈ extComps, 5 ≤ (H.cut (K c)).card := by
    intro c hc
    obtain ⟨w₀, rfl⟩ := Quotient.exists_rep c
    set c₀ := Quotient.mk (H.compSetoid F) w₀
    have hKne : (K c₀).Nonempty := ⟨w₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hKc_ge9 : 9 ≤ (K c₀)ᶜ.card := by
      have hsub : D.verts ⊆ (K c₀)ᶜ := fun v hv => by
        simp only [mem_compl]; intro hvK; exact (mem_compl.mp (hK_sub c₀ hc hvK)) hv
      calc 9 ≤ l := hl9
        _ = D.verts.card := D.card_verts.symm
        _ ≤ (K c₀)ᶜ.card := card_le_card hsub
    by_contra hlt5
    have hK_le2 : (K c₀).card ≤ 2 := by
      by_contra hgt2
      have h5 := hno4 (K c₀) (by omega) (by omega)
      omega
    have hK12 : (K c₀).card = 1 ∨ (K c₀).card = 2 := by have := hKne.card_pos; omega
    rcases hK12 with hK1 | hK2
    · -- `K c₀ = {w}`: 3 distinct neighbors on `D`, cyclic dist `≤ l / 3 ≤ 4`, circuit length `≤ 6 < 9`!
      obtain ⟨w, hKw⟩ := card_eq_one.mp hK1
      have hw_notD : w ∉ D.verts := mem_compl.mp (hK_sub c₀ hc (hKw ▸ mem_singleton_self w))
      have hstar_sub : H.starAt w ⊆ H.cut D.verts := by
        have := hK_cut_sub c₀ hc; rwa [hKw] at this
      let otherW (e : E) : V := if H.a e = w then H.b e else H.a e
      have hpair : ∀ e ∈ H.starAt w, ({H.a e, H.b e} : Finset V) = {w, otherW e} := fun e he => by
        dsimp only [otherW]; split_ifs with ha
        · rw [ha]
        · rw [((H.mem_starAt w e).mp he).resolve_left ha, Finset.pair_comm]
      have hother_inD : ∀ e ∈ H.starAt w, otherW e ∈ D.verts := fun e he => by
        have hcD := (mem_filter.mp (hstar_sub he)).2
        dsimp only [otherW]
        rcases (H.mem_starAt w e).mp he with ha | hb
        · rw [if_pos ha]; by_contra hnb; exact hcD (iff_of_false (ha ▸ hw_notD) hnb)
        · by_cases ha : H.a e = w
          · exact absurd (ha.trans hb.symm) (H.loopless e)
          · rw [if_neg ha]; by_contra hna; exact hcD (iff_of_false hna (hb ▸ hw_notD))
      have hother_inj : Set.InjOn otherW (H.starAt w : Set E) := fun e₁ h1 e₂ h2 heq =>
        hS e₁ e₂ ((hpair e₁ h1).trans (by rw [heq, ← hpair e₂ h2]))
      let S_idx : Finset (Fin l) := Finset.univ.filter fun i => D.v i ∈ (H.starAt w).image otherW
      have hS_card : S_idx.card = 3 := by
        have h3' : ((H.starAt w).image otherW).card = 3 := by rw [card_image_of_injOn hother_inj]; exact hC w
        rw [← h3']
        refine Finset.card_bij (fun i _ => D.v i) ?_ (fun _ _ _ _ h => D.v_inj h) ?_
        · intro i hi; exact (mem_filter.mp hi).2
        · intro z hz; rcases mem_image.mp hz with ⟨e, he, rfl⟩
          rcases mem_image.mp (hother_inD e he) with ⟨i, _, hi⟩
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi ▸ hz⟩, hi⟩
      obtain ⟨i, hi, j, hj, hij, hdist⟩ := exists_pair_cyclicDist_le (r := 3) (by omega) hS_card
      rcases mem_image.mp (mem_filter.mp hi).2 with ⟨f₁, hf₁st, hf₁eq⟩
      rcases mem_image.mp (mem_filter.mp hj).2 with ⟨f₂, hf₂st, hf₂eq⟩
      obtain ⟨D', _⟩ := circuit_of_path_two D hw_notD hij
        (hpair f₁ hf₁st |>.trans (by rw [hf₁eq])) (hpair f₂ hf₂st |>.trans (by rw [hf₂eq]))
      exact (hg9 (cyclicDist l i j + 2) (by have := cyclicDist_pos hij; omega) (by omega)).false D'
    · -- `K c₀ = {w₁, w₂}`: connected in `F`, so joined by edge `g`, and 4 distinct neighbors on `D`!
      obtain ⟨w₁, w₂, hw12, hKw⟩ := card_eq_two.mp hK2
      have hw1_notD : w₁ ∉ D.verts := mem_compl.mp (hK_sub c₀ hc (hKw ▸ mem_insert_self w₁ {w₂}))
      have hw2_notD : w₂ ∉ D.verts := mem_compl.mp (hK_sub c₀ hc (hKw ▸ mem_insert_of_mem (mem_singleton_self w₂)))
      -- Since `w₁, w₂ ∈ K c₀`, `H.reach F w₁ w₂`, and `K c₀ = {w₁, w₂}`, there is an edge `g ∈ H.inside {w₁, w₂}`!
      have hg_ex : ∃ g : E, ({H.a g, H.b g} : Finset V) = {w₁, w₂} := by
        have h1_c0 : Quotient.mk (H.compSetoid F) w₁ = c₀ := by
          have hm : w₁ ∈ K c₀ := hKw ▸ mem_insert_self w₁ {w₂}
          exact (mem_filter.mp hm).2
        have h2_c0 : Quotient.mk (H.compSetoid F) w₂ = c₀ := by
          have hm : w₂ ∈ K c₀ := hKw ▸ mem_insert_of_mem (mem_singleton_self w₂)
          exact (mem_filter.mp hm).2
        have hreach12 : H.reach F w₁ w₂ := Quotient.exact (h1_c0.trans h2_c0.symm)
        -- Step backwards from `w₂` along `hreach12`: the first step leaving `{w₁}` MUST go directly from `w₁` to `w₂`!
        have hstep : ∃ e ∈ F, (H.a e = w₁ ∧ H.b e = w₂) ∨ (H.a e = w₂ ∧ H.b e = w₁) := by
          by_contra hno
          have hstay : ∀ z, H.reach F w₁ z → z = w₁ := by
            intro z hrz
            induction hrz with
            | refl => rfl
            | @tail p q hrp hpq ih =>
              rw [ih] at hpq
              have hqK : q ∈ ({w₁, w₂} : Finset V) := by
                rw [← hKw]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                exact (Quotient.sound (H.reach_symm (H.reach_trans hrp (ih ▸ Relation.ReflTransGen.single hpq)))).trans h1_c0
              rcases mem_insert.mp hqK with rfl | hq2
              · rfl
              · rw [mem_singleton.mp hq2] at hpq
                exact absurd hpq hno
          exact hw12.symm (hstay w₂ hreach12)
        obtain ⟨g, _, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hstep
        · exact ⟨g, by rw [ha, hb]⟩
        · exact ⟨g, by rw [ha, hb, Finset.pair_comm]⟩
      obtain ⟨g, hg_pair⟩ := hg_ex
      have hins_eq : H.inside ({w₁, w₂} : Finset V) = {g} := by
        ext e; simp only [inside, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨ha, hb⟩
          have hlo := H.loopless e
          apply hS e g
          rw [hg_pair]
          rcases ha with h1 | h1 <;> rcases hb with h2 | h2
          · exact absurd (h1.trans h2.symm) hlo
          · rw [h1, h2]
          · rw [h1, h2, Finset.pair_comm]
          · exact absurd (h1.trans h2.symm) hlo
        · intro he; rw [he]
          have ha : H.a g ∈ ({w₁, w₂} : Finset V) := by rw [← hg_pair]; simp
          have hb : H.b g ∈ ({w₁, w₂} : Finset V) := by rw [← hg_pair]; simp
          simp only [mem_insert, mem_singleton] at ha hb
          exact ⟨ha, hb⟩
      have hcut4 : (H.cut ({w₁, w₂} : Finset V)).card = 4 := by
        have hcnt := H.cubic_cut_count hC {w₁, w₂}
        rw [card_pair hw12, hins_eq, card_singleton] at hcnt; omega
      have hcut_subD : H.cut ({w₁, w₂} : Finset V) ⊆ H.cut D.verts := by
        have := hK_cut_sub c₀ hc; rwa [hKw] at this
      -- Each of the 4 edges `e ∈ H.cut {w₁, w₂}` connects `inEnd e ∈ {w₁, w₂}` to `outEnd e ∈ D.verts`!
      let inEnd (e : E) : V := if H.a e ∈ ({w₁, w₂} : Finset V) then H.a e else H.b e
      let outEnd (e : E) : V := if H.a e ∈ ({w₁, w₂} : Finset V) then H.b e else H.a e
      have hio_spec : ∀ e ∈ H.cut ({w₁, w₂} : Finset V),
          inEnd e ∈ ({w₁, w₂} : Finset V) ∧ outEnd e ∈ D.verts ∧
          ({H.a e, H.b e} : Finset V) = {inEnd e, outEnd e} := by
        intro e he
        have hcK := (mem_filter.mp he).2
        have hcD := (mem_filter.mp (hcut_subD he)).2
        dsimp only [inEnd, outEnd]
        by_cases ha : H.a e ∈ ({w₁, w₂} : Finset V)
        · have hb : H.b e ∉ ({w₁, w₂} : Finset V) := fun hb => hcK (iff_of_true ha hb)
          have ha_notD : H.a e ∉ D.verts := by rcases mem_insert.mp ha with rfl | ha' <;> [exact hw1_notD; exact mem_singleton.mp ha' ▸ hw2_notD]
          have hbD : H.b e ∈ D.verts := by by_contra hnb; exact hcD (iff_of_false ha_notD hnb)
          simp [ha, hbD]
        · have hb : H.b e ∈ ({w₁, w₂} : Finset V) := by tauto
          have hb_notD : H.b e ∉ D.verts := by rcases mem_insert.mp hb with rfl | hb' <;> [exact hw1_notD; exact mem_singleton.mp hb' ▸ hw2_notD]
          have haD : H.a e ∈ D.verts := by by_contra hna; exact hcD (iff_of_false hna hb_notD)
          simp only [ha, ↓reduceIte]; exact ⟨hb, haD, Finset.pair_comm _ _⟩
      -- The 4 `outEnd`s are DISTINCT (if two coincided at `u ∈ D.verts`, either same `inEnd` contradicts `H.Simple`,
      -- or opposite `inEnd`s give a triangle `{w₁, w₂, u}` contradicting `hg9`)!
      have hout_inj : Set.InjOn outEnd (H.cut ({w₁, w₂} : Finset V) : Set E) := by
        intro e₁ h1 e₂ h2 heq
        by_contra hne
        obtain ⟨hi1, ho1, hp1⟩ := hio_spec e₁ h1
        obtain ⟨hi2, ho2, hp2⟩ := hio_spec e₂ h2
        by_cases hsame : inEnd e₁ = inEnd e₂
        · exact hne (hS e₁ e₂ (hp1.trans (by rw [hsame, heq, ← hp2])))
        · -- Build triangle `{w₁, w₂, outEnd e₁}` (`Circuit H 3`), contradicting `hg9 3`!
          have hu_not1 : outEnd e₁ ≠ w₁ := fun h => hw1_notD (h ▸ ho1)
          have hu_not2 : outEnd e₁ ≠ w₂ := fun h => hw2_notD (h ▸ ho1)
          have hex_tri : ∃ f₁ f₂ : E,
              ({H.a f₁, H.b f₁} : Finset V) = {w₁, outEnd e₁} ∧
              ({H.a f₂, H.b f₂} : Finset V) = {w₂, outEnd e₁} := by
            rcases mem_insert.mp hi1 with h11 | h12 <;> rcases mem_insert.mp hi2 with h21 | h22
            · exact absurd (h11.trans h21.symm) hsame
            · rw [mem_singleton.mp h22] at hp2; rw [h11] at hp1; rw [← heq] at hp2
              exact ⟨e₁, e₂, hp1, hp2⟩
            · rw [mem_singleton.mp h12] at hp1; rw [h21] at hp2; rw [← heq] at hp2
              exact ⟨e₂, e₁, hp2, hp1⟩
            · exact absurd ((mem_singleton.mp h12).trans (mem_singleton.mp h22).symm) hsame
          obtain ⟨f₁, f₂, hf₁, hf₂⟩ := hex_tri
          let T3 : Circuit H 3 := {
            hk := le_rfl
            v := fun t => match t with | ⟨0, _⟩ => w₁ | ⟨1, _⟩ => w₂ | ⟨2, _⟩ => outEnd e₁
            e := fun t => match t with | ⟨0, _⟩ => g | ⟨1, _⟩ => f₂ | ⟨2, _⟩ => f₁
            v_inj := fun t₁ t₂ h => by
              fin_cases t₁ <;> fin_cases t₂ <;> simp_all [hw12, hw12.symm, hu_not1, hu_not2, hu_not1.symm, hu_not2.symm]
            adj := fun t => by
              fin_cases t
              · simpa [nextFin] using hg_pair
              · simpa [nextFin] using hf₂
              · simpa [nextFin, Finset.pair_comm] using hf₁
          }
          exact (hg9 3 le_rfl (by omega)).false T3
      let S_idx : Finset (Fin l) := Finset.univ.filter fun i => D.v i ∈ (H.cut ({w₁, w₂} : Finset V)).image outEnd
      have hS_card : S_idx.card = 4 := by
        have h4' : ((H.cut ({w₁, w₂} : Finset V)).image outEnd).card = 4 := by
          rw [card_image_of_injOn hout_inj, hcut4]
        rw [← h4']
        refine Finset.card_bij (fun i _ => D.v i) ?_ (fun _ _ _ _ h => D.v_inj h) ?_
        · intro i hi; exact (mem_filter.mp hi).2
        · intro z hz; rcases mem_image.mp hz with ⟨e, he, rfl⟩
          rcases mem_image.mp (hio_spec e he).2.1 with ⟨i, _, hi⟩
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi ▸ hz⟩, hi⟩
      obtain ⟨i, hi, j, hj, hij, hdist⟩ := exists_pair_cyclicDist_le (r := 4) (by omega) hS_card
      rcases mem_image.mp (mem_filter.mp hi).2 with ⟨f₁, hf₁c, hf₁eq⟩
      rcases mem_image.mp (mem_filter.mp hj).2 with ⟨f₂, hf₂c, hf₂eq⟩
      obtain ⟨hi1, _, hp1⟩ := hio_spec f₁ hf₁c
      obtain ⟨hi2, _, hp2⟩ := hio_spec f₂ hf₂c
      by_cases hsame : inEnd f₁ = inEnd f₂
      · have hw_notD : inEnd f₁ ∉ D.verts := by
          rcases mem_insert.mp hi1 with h | h
          · exact h ▸ hw1_notD
          · exact (mem_singleton.mp h) ▸ hw2_notD
        obtain ⟨D', _⟩ := circuit_of_path_two D hw_notD hij
          (hp1.trans (by rw [hf₁eq])) (hp2.trans (by rw [← hsame, hf₂eq]))
        exact (hg9 (cyclicDist l i j + 2) (by have := cyclicDist_pos hij; omega) (by omega)).false D'
      · -- Opposite endpoints in `{w₁, w₂}`: use `circuit_of_path_three` (length `≤ 3 + 3 = 6 < 9`)!
        have hw1' : inEnd f₁ ∉ D.verts := by
          rcases mem_insert.mp hi1 with h | h <;> [exact h ▸ hw1_notD; exact (mem_singleton.mp h) ▸ hw2_notD]
        have hw2' : inEnd f₂ ∉ D.verts := by
          rcases mem_insert.mp hi2 with h | h <;> [exact h ▸ hw1_notD; exact (mem_singleton.mp h) ▸ hw2_notD]
        have hg_pair' : ({H.a g, H.b g} : Finset V) = {inEnd f₁, inEnd f₂} := by
          rw [hg_pair]
          rcases mem_insert.mp hi1 with h1 | h1 <;> rcases mem_insert.mp hi2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hsame
          · rw [h1, mem_singleton.mp h2]
          · rw [mem_singleton.mp h1, h2, Finset.pair_comm]
          · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hsame
        obtain ⟨D', _⟩ := circuit_of_path_three D hsame hw1' hw2' hij hg_pair'
          (hp1.trans (by rw [hf₁eq])) (hp2.trans (by rw [hf₂eq]))
        exact (hg9 (cyclicDist l i j + 3) (by have := cyclicDist_pos hij; omega) (by omega)).false D'
  -- Pairwise disjointness of `H.cut (K c)` for distinct `c ∈ extComps`!
  have hK_disj : Set.PairwiseDisjoint (extComps : Set (H.Comp F)) (fun c => H.cut (K c)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (H.cut (K c₁)) (H.cut (K c₂))
    rw [Finset.disjoint_left]; intro e h1 h2
    have hD := (mem_filter.mp (hK_cut_sub c₁ hc₁ h1)).2
    have hc1 := (mem_filter.mp h1).2
    have hc2 := (mem_filter.mp h2).2
    by_cases haD : H.a e ∈ D.verts
    · have ha1 : H.a e ∉ K c₁ := fun h => (mem_compl.mp (hK_sub c₁ hc₁ h)) haD
      have ha2 : H.a e ∉ K c₂ := fun h => (mem_compl.mp (hK_sub c₂ hc₂ h)) haD
      have hb1 : H.b e ∈ K c₁ := by tauto
      have hb2 : H.b e ∈ K c₂ := by tauto
      exact hne ((mem_filter.mp hb1).2.symm.trans (mem_filter.mp hb2).2)
    · have hbD : H.b e ∈ D.verts := by tauto
      have hb1 : H.b e ∉ K c₁ := fun h => (mem_compl.mp (hK_sub c₁ hc₁ h)) hbD
      have hb2 : H.b e ∉ K c₂ := fun h => (mem_compl.mp (hK_sub c₂ hc₂ h)) hbD
      have ha1 : H.a e ∈ K c₁ := by tauto
      have ha2 : H.a e ∈ K c₂ := by tauto
      exact hne ((mem_filter.mp ha1).2.symm.trans (mem_filter.mp ha2).2)
  have h5j_le : 5 * extComps.card ≤ l := by
    calc 5 * extComps.card = ∑ _c ∈ extComps, 5 := by simp [mul_comm]
      _ ≤ ∑ c ∈ extComps, (H.cut (K c)).card := sum_le_sum hK_cut_ge5
      _ = (extComps.biUnion (fun c => H.cut (K c))).card := (card_biUnion hK_disj).symm
      _ ≤ (H.cut D.verts).card := card_le_card (biUnion_subset.mpr hK_cut_sub)
      _ = l := hcut_l
  have hj_le : extComps.card ≤ l / 5 := by omega
  -- Part C: Compute `|cycleSpaceIn F|` via `card_cycleSpaceIn_mul_pow` and `card_cycleSpace_mul_pow`!
  have hF_card : F.card + 2 * l = Fintype.card E := by
    have hd1 : Disjoint F (H.cut D.verts) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hb := (mem_filter.mp h1).2
      exact (mem_filter.mp h2).2 (iff_of_false (mem_compl.mp hb.1) (mem_compl.mp hb.2))
    have hd2 : Disjoint (F ∪ H.cut D.verts) (H.inside D.verts) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hb := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with hF | hcut
      · exact (mem_compl.mp (mem_filter.mp hF).2.1) hb.1
      · exact (mem_filter.mp hcut).2 (iff_of_true hb.1 hb.2)
    have hun : F ∪ H.cut D.verts ∪ H.inside D.verts = Finset.univ := by
      ext e; simp only [F, cut, inside, mem_union, mem_filter, mem_univ, true_and, mem_compl, iff_true]
      by_cases ha : H.a e ∈ D.verts <;> by_cases hb : H.b e ∈ D.verts <;> tauto
    have hcard := card_union_of_disjoint hd2
    rw [card_union_of_disjoint hd1, hun, card_univ, hcut_l, hch, D.card_edges hS] at hcard
    omega
  have h1 := H.card_cycleSpaceIn_mul_pow F
  have h2 := H.card_cycleSpace_mul_pow hconn
  have hV_ge_κF : H.κ F ≤ Fintype.card V := Fintype.card_le_of_surjective _ Quotient.exists_rep
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpow_eq : (H.cycleSpaceIn F).card * 2 ^ (l + 1 - extComps.card) = H.cycleSpace.card := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (Fintype.card V - 1))
    rw [h2, mul_assoc, ← pow_add]
    have hexp : l + 1 - extComps.card + (Fintype.card V - 1) =
        (Fintype.card V - H.κ F) + 2 * l := by rw [hκF_eq]; omega
    rw [hexp, pow_add, ← mul_assoc, h1, ← pow_add, hF_card]
  change evSet.card * 2 ^ (l + 1 - l / 5) ≤ H.cycleSpace.card
  rw [hev_card, ← hpow_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

/-! ## Step 4: Nonbacktracking Walks and Circuit Counting Through `v` (`≤ 3 * 2^(l - 6)`) -/

/-- Endpoint after traversing edge list `es` starting from vertex `v`. -/
def walkEnd (H : Multigraph V E) : V → List E → V
  | v, [] => v
  | v, e :: es => walkEnd H (if H.a e = v then H.b e else H.a e) es

/-- Predicate: `es` is a nonbacktracking walk starting at `v`. -/
def IsNBWalk (H : Multigraph V E) : V → List E → Prop
  | _, [] => True
  | v, [e] => e ∈ H.starAt v
  | v, e₁ :: e₂ :: rest =>
      e₁ ∈ H.starAt v ∧ e₁ ≠ e₂ ∧ IsNBWalk H (if H.a e₁ = v then H.b e₁ else H.a e₁) (e₂ :: rest)

/-- Exact count of nonbacktracking edge-walks of length `m ≥ 1` starting at `v` in a cubic graph:
`|(NBWalks H v m)| = 3 * 2 ^ (m - 1)`! -/
lemma card_nbWalks (H : Multigraph V E) (hC : H.Cubic) (v : V) (m : ℕ) (hm : 1 ≤ m) :
    (Finset.univ.filter fun w : Fin m → E => IsNBWalk H v (List.ofFn w)).card = 3 * 2 ^ (m - 1) := by
  -- Prove by induction on `m ≥ 1`!
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction n generalizing v with
  | zero =>
    -- `m = 1`: `w 0 ∈ H.starAt v`, card `= 3`!
    have hbij : (Finset.univ.filter fun w : Fin 1 → E => IsNBWalk H v (List.ofFn w)).card = (H.starAt v).card := by
      refine Finset.card_bij (fun w _ => w 0) ?_ ?_ ?_
      · intro w hw
        have h := (mem_filter.mp hw).2
        simpa [List.ofFn_succ, IsNBWalk] using h
      · intro w₁ _ w₂ _ h; ext i; fin_cases i; exact h
      · intro e he
        refine ⟨fun _ => e, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        simpa [List.ofFn_succ, IsNBWalk] using he
    rw [hbij]; simpa [deg] using hC v
  | succ k ih =>
    -- `m = k + 2`: split `w` into `e₀ = w 0 ∈ H.starAt v` and `tail = w ∘ Fin.succ` (length `k + 1 ≥ 1`,
    -- starting at `otherEnd v e₀`, with first edge `≠ e₀`)!
    -- Even easier: at `e₀ ∈ H.starAt v`, split off the FIRST edge `e₀`? Wait: at `u = otherEnd v e₀`,
    -- `tail` is an NBWalk from `u` of length `k + 1` whose first edge `≠ e₀`!
    -- Wait: instead, prove the stronger inductive statement for `e_forbid ∈ H.starAt v`:
    -- count of NBWalks of length `m ≥ 1` from `v` with `w 0 ≠ e_forbid` is `2 ^ m`!
    -- Let's prove THAT 10-line helper first!
    have hforb : ∀ (t : ℕ) (u : V) (ef : E), ef ∈ H.starAt u →
        (Finset.univ.filter fun w : Fin (t + 1) → E =>
          IsNBWalk H u (List.ofFn w) ∧ w 0 ≠ ef).card = 2 ^ (t + 1) := by
      intro t
      induction t with
      | zero =>
        intro u ef hef
        have hbij : (Finset.univ.filter fun w : Fin 1 → E =>
            IsNBWalk H u (List.ofFn w) ∧ w 0 ≠ ef).card = ((H.starAt u).erase ef).card := by
          refine Finset.card_bij (fun w _ => w 0) ?_ ?_ ?_
          · intro w hw
            obtain ⟨hnb, hne⟩ := (mem_filter.mp hw).2
            refine mem_erase.mpr ⟨hne, ?_⟩
            simpa [List.ofFn_succ, IsNBWalk] using hnb
          · intro w₁ _ w₂ _ h; ext i; fin_cases i; exact h
          · intro e he
            obtain ⟨hne, hst⟩ := mem_erase.mp he
            refine ⟨fun _ => e, mem_filter.mpr ⟨mem_univ _, ?_, hne⟩, rfl⟩
            simpa [List.ofFn_succ, IsNBWalk] using hst
        rw [hbij, card_erase_of_mem hef]
        have hd := hC u; unfold deg at hd; omega
      | succ r ihr =>
        intro u ef hef
        let dom := ((H.starAt u).erase ef).sigma fun e₀ =>
          Finset.univ.filter fun w' : Fin (r + 1) → E =>
            IsNBWalk H (if H.a e₀ = u then H.b e₀ else H.a e₀) (List.ofFn w') ∧ w' 0 ≠ e₀
        have hdom_card : dom.card = 2 ^ (r + 2) := by
          rw [card_sigma]
          have hterm : ∀ e₀ ∈ (H.starAt u).erase ef,
              (Finset.univ.filter fun w' : Fin (r + 1) → E =>
                IsNBWalk H (if H.a e₀ = u then H.b e₀ else H.a e₀) (List.ofFn w') ∧ w' 0 ≠ e₀).card =
              2 ^ (r + 1) := by
            intro e₀ he₀
            apply ihr
            have hst := (mem_erase.mp he₀).2
            rw [H.mem_starAt]; split_ifs with ha
            · exact Or.inr rfl
            · exact Or.inl rfl
          calc ∑ e₀ ∈ (H.starAt u).erase ef, _ = ∑ _e₀ ∈ (H.starAt u).erase ef, 2 ^ (r + 1) :=
                sum_congr rfl hterm
            _ = ((H.starAt u).erase ef).card * 2 ^ (r + 1) := by rw [sum_const, smul_eq_mul]
            _ = 2 ^ (r + 2) := by
                rw [card_erase_of_mem hef]
                have hd := hC u; unfold deg at hd
                rw [show (H.starAt u).card - 1 = 2 by omega, mul_comm, ← pow_succ]
        rw [← hdom_card]
        refine (Finset.card_bij (fun x _ => Fin.cons x.1 x.2) ?_ ?_ ?_).symm
        · intro ⟨e₀, w'⟩ hx
          obtain ⟨he₀, hw'⟩ := mem_sigma.mp hx
          obtain ⟨hnb', hne'⟩ := (mem_filter.mp hw').2
          refine mem_filter.mpr ⟨mem_univ _, ?_, (mem_erase.mp he₀).1⟩
          rw [List.ofFn_succ, List.ofFn_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          refine ⟨(mem_erase.mp he₀).2, hne'.symm, ?_⟩
          simpa [List.ofFn_succ] using hnb'
        · intro ⟨e₁, w₁⟩ _ ⟨e₂, w₂⟩ _ h
          have he : e₁ = e₂ := by simpa using congrFun h 0
          have hw : w₁ = w₂ := by ext i; simpa using congrFun h i.succ
          cases he; cases hw; rfl
        · intro w hw
          obtain ⟨hnb, hne⟩ := (mem_filter.mp hw).2
          rw [List.ofFn_succ, List.ofFn_succ] at hnb
          obtain ⟨hst0, hne01, hrest⟩ := hnb
          refine ⟨⟨w 0, fun i => w i.succ⟩, mem_sigma.mpr ⟨mem_erase.mpr ⟨hne, hst0⟩,
            mem_filter.mpr ⟨mem_univ _, ?_, hne01.symm⟩⟩, ?_⟩
          · simpa [List.ofFn_succ] using hrest
          · ext i; cases i using Fin.cases <;> rfl
    -- Now split `Fin (k + 2) → E` by `w 0 ∈ H.starAt v` and apply `hforb k`!
    let dom := (H.starAt v).sigma fun e₀ =>
      Finset.univ.filter fun w' : Fin (k + 1) → E =>
        IsNBWalk H (if H.a e₀ = v then H.b e₀ else H.a e₀) (List.ofFn w') ∧ w' 0 ≠ e₀
    have hdom_card : dom.card = 3 * 2 ^ (k + 1) := by
      rw [card_sigma]
      have hterm : ∀ e₀ ∈ H.starAt v,
          (Finset.univ.filter fun w' : Fin (k + 1) → E =>
            IsNBWalk H (if H.a e₀ = v then H.b e₀ else H.a e₀) (List.ofFn w') ∧ w' 0 ≠ e₀).card =
          2 ^ (k + 1) := by
        intro e₀ he₀
        apply hforb
        rw [H.mem_starAt]; split_ifs with ha
        · exact Or.inr rfl
        · exact Or.inl rfl
      calc ∑ e₀ ∈ H.starAt v, _ = ∑ _e₀ ∈ H.starAt v, 2 ^ (k + 1) := sum_congr rfl hterm
        _ = (H.starAt v).card * 2 ^ (k + 1) := by rw [sum_const, smul_eq_mul]
        _ = 3 * 2 ^ (k + 1) := by have := hC v; unfold deg at this; rw [this]
    have hsub_eq : k + 1 + 1 - 1 = k + 1 := by omega
    rw [hsub_eq, ← hdom_card]
    refine (Finset.card_bij (fun x _ => Fin.cons x.1 x.2) ?_ ?_ ?_).symm
    · intro ⟨e₀, w'⟩ hx
      obtain ⟨he₀, hw'⟩ := mem_sigma.mp hx
      obtain ⟨hnb', hne'⟩ := (mem_filter.mp hw').2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine ⟨he₀, hne'.symm, ?_⟩
      simpa [List.ofFn_succ] using hnb'
    · intro ⟨e₁, w₁⟩ _ ⟨e₂, w₂⟩ _ h
      have he : e₁ = e₂ := by simpa using congrFun h 0
      have hw : w₁ = w₂ := by ext i; simpa using congrFun h i.succ
      cases he; cases hw; rfl
    · intro w hw
      have hnb := (mem_filter.mp hw).2
      rw [List.ofFn_succ, List.ofFn_succ] at hnb
      obtain ⟨hst0, hne01, hrest⟩ := hnb
      refine ⟨⟨w 0, fun i => w i.succ⟩, mem_sigma.mpr ⟨hst0,
        mem_filter.mpr ⟨mem_univ _, ?_, hne01.symm⟩⟩, ?_⟩
      · simpa [List.ofFn_succ] using hrest
      · ext i; cases i using Fin.cases <;> rfl

/-- Distinct circuit edge-sets of length `l` passing through `v`. -/
def circSetsAt (H : Multigraph V E) (v : V) (l : ℕ) : Finset (Finset E) :=
  Finset.univ.filter fun S => ∃ D : Circuit H l, D.v ⟨0, by have := D.hk; omega⟩ = v ∧ D.edges = S

/-- **Circuit Count Bound**: At most `3 * 2 ^ (l - 6)` circuits of length `l ≥ 9` pass through `v`
in a simple cubic graph of girth `≥ 9`! -/
lemma card_circSetsAt_le (H : Multigraph V E) (hC : H.Cubic) (hS : H.Simple)
    (hg9 : H.HasNoCycleBelow 9) (v : V) {l : ℕ} (hl9 : 9 ≤ l) :
    2 * (circSetsAt H v l).card ≤ 3 * 2 ^ (l - 5) := by
  let m := l - 4
  have hm_ge5 : 5 ≤ m := by omega
  let nbSet := Finset.univ.filter fun w : Fin m → E => IsNBWalk H v (List.ofFn w)
  have hnb_card : nbSet.card = 3 * 2 ^ (l - 5) := by
    have := card_nbWalks H hC v m (by omega)
    simpa [m, show l - 4 - 1 = l - 5 by omega] using this
  rw [← hnb_card]
  -- Pick a canonical `Circuit H l` for each `S ∈ circSetsAt H v l`!
  let getD (S : Finset E) (h : S ∈ circSetsAt H v l) : Circuit H l := (mem_filter.mp h).2.choose
  have hgetD_v : ∀ S h, (getD S h).v ⟨0, by omega⟩ = v := fun S h => (mem_filter.mp h).2.choose_spec.1
  have hgetD_e : ∀ S h, (getD S h).edges = S := fun S h => (mem_filter.mp h).2.choose_spec.2
  -- Map `(S, b) ∈ circSetsAt H v l ×ˢ univ` to forward (`b = false`) or backward (`b = true`) walk of length `m`!
  let mkWalk (D : Circuit H l) (b : Bool) (t : Fin m) : E :=
    if b then D.e ⟨l - 1 - t.val, by omega⟩ else D.e ⟨t.val, by omega⟩
  -- Helper: `mkWalk D b` IS a nonbacktracking walk from `D.v 0`!
  have hmk_nb : ∀ (D : Circuit H l) (b : Bool),
      IsNBWalk H (D.v ⟨0, by omega⟩) (List.ofFn (mkWalk D b)) := by
    intro D b
    -- Prove by induction on suffix length `r` starting at offset `s`!
    have hother_adj : ∀ (u w : V) (e : E), ({H.a e, H.b e} : Finset V) = {u, w} → u ≠ w →
        e ∈ H.starAt u ∧ (if H.a e = u then H.b e else H.a e) = w := by
      intro u w e hp huw
      have ha : H.a e ∈ ({u, w} : Finset V) := by rw [← hp]; simp
      have hb : H.b e ∈ ({u, w} : Finset V) := by rw [← hp]; simp
      have hlo := H.loopless e
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with h1 | h1 <;> rcases hb with h2 | h2
      · exact absurd (h1.trans h2.symm) hlo
      · exact ⟨(H.mem_starAt u e).mpr (Or.inl h1), by simp [h1, h2]⟩
      · exact ⟨(H.mem_starAt u e).mpr (Or.inr h2), by simp [h1, huw.symm]⟩
      · exact absurd (h1.trans h2.symm) hlo
    -- Generalize to `∀ n (hn : n ≥ 1) (s : ℕ) (hs : s + n ≤ m)`, `IsNBWalk` from `D.v (start s)`!
    have hfwd : ∀ (n : ℕ), 1 ≤ n → ∀ (s : ℕ) (hs : s + n ≤ m),
        IsNBWalk H (D.v ⟨s, by omega⟩) (List.ofFn fun t : Fin n => D.e ⟨s + t.val, by omega⟩) := by
      intro n hn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
      induction r with
      | zero =>
        intro s hs
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, add_zero, IsNBWalk]
        exact D.e_mem_starAt_left ⟨s, by omega⟩
      | succ r' ih =>
        intro s hs
        rw [List.ofFn_succ, List.ofFn_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ, IsNBWalk]
        have hnx : nextFin (by omega) (⟨s, by omega⟩ : Fin l) = ⟨s + 1, by omega⟩ := by
          ext; dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega : s + 1 < l)
        have hp := D.adj ⟨s, by omega⟩; rw [hnx] at hp
        have hne_v : D.v ⟨s, by omega⟩ ≠ D.v ⟨s + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (D.v_inj h); dsimp only at this; omega
        obtain ⟨hst, hoth⟩ := hother_adj _ _ _ hp hne_v
        refine ⟨hst, fun h => by have := congrArg Fin.val (D.e_inj hS h); dsimp only at this; omega, ?_⟩
        rw [hoth]
        have hsub := ih (by omega) (s + 1) (by omega)
        rw [List.ofFn_succ] at hsub
        convert hsub using 2
        · congr 1
        · apply congrArg List.ofFn; funext i; congr 1; exact Fin.ext (by dsimp; omega)
    have hbwd : ∀ (n : ℕ), 1 ≤ n → ∀ (s : ℕ) (hs : s + n ≤ m),
        IsNBWalk H (D.v ⟨(l - s) % l, Nat.mod_lt _ (by omega)⟩)
          (List.ofFn fun t : Fin n => D.e ⟨l - 1 - (s + t.val), by omega⟩) := by
      intro n hn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
      induction r with
      | zero =>
        intro s hs
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, add_zero, IsNBWalk]
        have hnx : nextFin (by omega) (⟨l - 1 - s, by omega⟩ : Fin l) = ⟨(l - s) % l, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only [nextFin]
          have : l - 1 - s + 1 = l - s := by omega
          rw [this]
        have h := D.e_mem_starAt_right ⟨l - 1 - s, by omega⟩
        rwa [hnx] at h
      | succ r' ih =>
        intro s hs
        rw [List.ofFn_succ, List.ofFn_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ, IsNBWalk]
        have hnx : nextFin (by omega) (⟨l - 1 - s, by omega⟩ : Fin l) = ⟨(l - s) % l, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only [nextFin]
          have : l - 1 - s + 1 = l - s := by omega
          rw [this]
        have hp : ({H.a (D.e ⟨l - 1 - s, by omega⟩), H.b (D.e ⟨l - 1 - s, by omega⟩)} : Finset V) =
            {D.v ⟨(l - s) % l, Nat.mod_lt _ (by omega)⟩, D.v ⟨l - 1 - s, by omega⟩} := by
          have := D.adj ⟨l - 1 - s, by omega⟩
          rw [hnx] at this
          exact this.trans (Finset.pair_comm _ _)
        have hne_v : D.v ⟨(l - s) % l, Nat.mod_lt _ (by omega)⟩ ≠ D.v ⟨l - 1 - s, by omega⟩ := fun h => by
          have hv := congrArg Fin.val (D.v_inj h)
          dsimp only at hv
          by_cases hs0 : s = 0
          · subst hs0; simp at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        obtain ⟨hst, hoth⟩ := hother_adj _ _ _ hp hne_v
        refine ⟨hst, fun h => by have := congrArg Fin.val (D.e_inj hS h); dsimp only at this; omega, ?_⟩
        rw [hoth]
        have hsub := ih (by omega) (s + 1) (by omega)
        have hmod : (⟨(l - (s + 1)) % l, Nat.mod_lt _ (by omega)⟩ : Fin l) = ⟨l - 1 - s, by omega⟩ := by
          ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hmod, List.ofFn_succ] at hsub
        convert hsub using 2
        · congr 1
        · apply congrArg List.ofFn; funext i; congr 1; exact Fin.ext (by dsimp; omega)
    cases b
    · simpa [mkWalk] using hfwd m (by omega) 0 (by omega)
    · have h0 : (⟨(l - 0) % l, Nat.mod_lt _ (by omega)⟩ : Fin l) = ⟨0, by omega⟩ := by ext; simp
      have hb := hbwd m (by omega) 0 (by omega)
      rw [h0] at hb
      simpa [mkWalk] using hb
  -- Now inject `(circSetsAt H v l) ×ˢ (Finset.univ : Finset Bool)` into `nbSet`!
  have hle : ((circSetsAt H v l) ×ˢ (Finset.univ : Finset Bool)).card ≤ nbSet.card := by
    have he₀_ex : (H.starAt v).Nonempty := card_pos.mp (by have := hC v; unfold deg at this; omega)
    obtain ⟨e₀, _⟩ := he₀_ex
    refine Finset.card_le_card_of_injOn
      (fun x => if h : x.1 ∈ circSetsAt H v l then mkWalk (getD x.1 h) x.2 else fun _ => e₀) ?_ ?_
    · intro ⟨S, b⟩ hx
      have hS_mem : S ∈ circSetsAt H v l := (mem_product.mp hx).1
      simp only [hS_mem, ↓reduceDIte]
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have h := hmk_nb (getD S hS_mem) b
      rwa [hgetD_v S hS_mem] at h
    · intro ⟨S₁, b₁⟩ h1 ⟨S₂, b₂⟩ h2 heq
      have hS₁ : S₁ ∈ circSetsAt H v l := (mem_product.mp h1).1
      have hS₂ : S₂ ∈ circSetsAt H v l := (mem_product.mp h2).1
      simp only [hS₁, hS₂, ↓reduceDIte] at heq
      set D₁ := getD S₁ hS₁
      set D₂ := getD S₂ hS₂
      -- First prove `S₁ = S₂` via `symmDiff S₁ S₂ = symmDiff (S₁ \ P) (S₂ \ P)` having card `≤ 8`!
      have hSeq : S₁ = S₂ := by
        by_contra hne
        let P : Finset E := Finset.univ.image (mkWalk D₁ b₁)
        have hP_sub1 : P ⊆ S₁ := by
          rw [← hgetD_e S₁ hS₁]
          intro e he; rcases mem_image.mp he with ⟨t, _, rfl⟩
          dsimp only [mkWalk]; split_ifs <;> exact mem_image_of_mem D₁.e (mem_univ _)
        have hP_sub2 : P ⊆ S₂ := by
          rw [← hgetD_e S₂ hS₂]
          intro e he; rcases mem_image.mp he with ⟨t, _, rfl⟩
          rw [heq]; dsimp only [mkWalk]; split_ifs <;> exact mem_image_of_mem D₂.e (mem_univ _)
        have hP_card : P.card = l - 4 := by
          have hinj : Function.Injective (mkWalk D₁ b₁) := fun t₁ t₂ h => by
            dsimp only [mkWalk] at h
            cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
            · have := congrArg (fun x : Fin l => x.val) (D₁.e_inj hS h); dsimp only at this; exact Fin.ext this
            · have := congrArg (fun x : Fin l => x.val) (D₁.e_inj hS h); dsimp only at this; exact Fin.ext (by omega)
          rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
        have hQ1_card : (S₁ \ P).card = 4 := by
          rw [card_sdiff, inter_eq_left.mpr hP_sub1, ← hgetD_e S₁ hS₁, D₁.card_edges hS, hP_card]; omega
        have hQ2_card : (S₂ \ P).card = 4 := by
          rw [card_sdiff, inter_eq_left.mpr hP_sub2, ← hgetD_e S₂ hS₂, D₂.card_edges hS, hP_card]; omega
        have hsd_sub : symmDiff S₁ S₂ ⊆ (S₁ \ P) ∪ (S₂ \ P) := by
          intro e he
          rcases mem_symmDiff.mp he with ⟨h1', h2'⟩ | ⟨h2', h1'⟩
          · exact mem_union_left _ (mem_sdiff.mpr ⟨h1', fun hP => h2' (hP_sub2 hP)⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨h2', fun hP => h1' (hP_sub1 hP)⟩)
        have hsd_card : (symmDiff S₁ S₂).card ≤ 8 := by
          calc (symmDiff S₁ S₂).card ≤ ((S₁ \ P) ∪ (S₂ \ P)).card := card_le_card hsd_sub
            _ ≤ (S₁ \ P).card + (S₂ \ P).card := card_union_le _ _
            _ = 8 := by omega
        have hsd_ne : (symmDiff S₁ S₂).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h0; exact hne (symmDiff_eq_bot.mp h0)
        have hsd_ev : H.EvenSubgraph (symmDiff S₁ S₂) := by
          rw [← hgetD_e S₁ hS₁, ← hgetD_e S₂ hS₂]
          exact H.symmDiff_evenSubgraph (D₁.edges_evenSubgraph hS) (D₂.edges_evenSubgraph hS)
        obtain ⟨r, Dr, hr_le⟩ := exists_circuit_of_nonempty_evenSubgraph H hC hS hsd_ev hsd_ne
        exact (hg9 r Dr.hk (by omega)).false Dr
      -- Now `S₁ = S₂`, so `D₁ = D₂`, and comparing at `t = 0` gives `b₁ = b₂`!
      subst hSeq
      have h0 := congrFun heq ⟨0, by omega⟩
      dsimp only [mkWalk] at h0
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at h0
        have := congrArg (fun x : Fin l => x.val) (D₁.e_inj hS h0); dsimp only at this; omega
      · exfalso
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at h0
        have := congrArg (fun x : Fin l => x.val) (D₁.e_inj hS h0); dsimp only at this; omega
      · rfl
  rw [card_product, card_univ, Fintype.card_bool, mul_comm] at hle
  exact hle

/-! ## Step 5: Main High-Girth Theorem (`satisfiesC0_of_long_girth`) -/

/-- **High-Girth Case (`girth ≥ 9`) of Lemma `C0`**:
Every simple 3-edge-connected cubic graph `H` with no proper 3- or 4-cut and girth at least 9
satisfies `E_H[c_+] ≤ N / 16 ≤ (N + 10) / 16`, hence `H.SatisfiesC0`! -/
theorem satisfiesC0_of_long_girth (H : Multigraph V E) (hC : H.Cubic) (hS : H.Simple)
    (h3 : H.KEdgeConnected 3) (hno3 : H.NoProperThreeCut) (hno4 : H.NoProperFourCut)
    (hg9 : H.HasNoCycleBelow 9) :
    H.SatisfiesC0 := by
  rw [satisfiesC0_iff_avg]
  let μ := Law.uniform H.cycleSpace H.cycleSpace_nonempty
  -- Express `μ.avg cPlus` as sum over vertices `v : V` of expected reciprocal length!
  have hcharge : μ.avg (fun A => (H.cPlus A : ℝ)) =
      ∑ v : V, μ.avg (fun A => if v ∈ H.isoSet A then (0 : ℝ) else 1 / ((H.reachSet A v).card : ℝ)) := by
    rw [← μ.avg_sum]
    refine sum_congr rfl fun A _ => ?_
    congr 1; exact cPlus_eq_sum_inv_reachSet H A
  rw [hcharge]
  -- Bound the expected charge at EVERY vertex `v : V` by `1 / 16`!
  have hv_bound : ∀ v : V,
      μ.avg (fun A => if v ∈ H.isoSet A then (0 : ℝ) else 1 / ((H.reachSet A v).card : ℝ)) ≤ 1 / 16 := by
    intro v
    -- Define `p l := Pr(v ∉ isoSet A ∧ (H.reachSet A v).card = l)`!
    let evL (l : ℕ) : Finset (Finset E) :=
      H.cycleSpace.filter fun A => v ∉ H.isoSet A ∧ (H.reachSet A v).card = l
    let p (l : ℕ) : ℝ := ((evL l).card : ℝ) / (H.cycleSpace.card : ℝ)
    have hCpos : (0 : ℝ) < (H.cycleSpace.card : ℝ) := Nat.cast_pos.mpr H.cycleSpace_nonempty.card_pos
    -- Step A: For every `A ∈ H.cycleSpace` with `v ∉ H.isoSet A`, `9 ≤ (H.reachSet A v).card`!
    have hge9 : ∀ A ∈ H.cycleSpace, v ∉ H.isoSet A → 9 ≤ (H.reachSet A v).card := by
      intro A hA hvni
      obtain ⟨l, D, hl, _, _, _⟩ := circuit_of_reachSet H hC hS (mem_filter.mp hA).2 hvni
      by_contra hlt
      exact (hg9 l D.hk (by omega)).false D
    -- Step B: Pointwise bound on `1 / (H.reachSet A v).card` using `1/15` + excess on `l ∈ {9, 10, 11, 12, 13, 14}`!
    have hpt : ∀ A ∈ H.cycleSpace,
        (if v ∈ H.isoSet A then (0 : ℝ) else 1 / ((H.reachSet A v).card : ℝ)) ≤
        (if v ∉ H.isoSet A then (1 / 15 : ℝ) else 0) +
        ∑ l ∈ ({9, 10, 11, 12, 13, 14} : Finset ℕ),
          (if v ∉ H.isoSet A ∧ (H.reachSet A v).card = l then (1 / (l : ℝ) - 1 / 15) else 0) := by
      intro A hA
      by_cases hv : v ∈ H.isoSet A
      · simp [hv]
      · simp only [hv, not_false_eq_true, ↓reduceIte, true_and]
        have h9 := hge9 A hA hv
        by_cases h14 : (H.reachSet A v).card ≤ 14
        · have hmem : (H.reachSet A v).card ∈ ({9, 10, 11, 12, 13, 14} : Finset ℕ) := by
            simp only [mem_insert, mem_singleton]; omega
          rw [Finset.sum_eq_single (H.reachSet A v).card]
          · simp
          · intro l _ hne; simp [hne.symm]
          · intro hnm; exact absurd hmem hnm
        · have hsum0 : ∑ l ∈ ({9, 10, 11, 12, 13, 14} : Finset ℕ),
              (if (H.reachSet A v).card = l then (1 / (l : ℝ) - 1 / 15) else 0) = 0 :=
            sum_eq_zero fun l hl => if_neg (by simp only [mem_insert, mem_singleton] at hl; omega)
          rw [hsum0, add_zero]
          have h15 : (15 : ℝ) ≤ ((H.reachSet A v).card : ℝ) := by exact_mod_cast (by omega : 15 ≤ (H.reachSet A v).card)
          exact one_div_le_one_div_of_le (by norm_num) h15
    -- Step C: Take expectation of `hpt`!
    have hexp_le :
        μ.avg (fun A => if v ∈ H.isoSet A then (0 : ℝ) else 1 / ((H.reachSet A v).card : ℝ)) ≤
        3 / 4 * (1 / 15) + ∑ l ∈ ({9, 10, 11, 12, 13, 14} : Finset ℕ), p l * (1 / (l : ℝ) - 1 / 15) := by
      have h1 := μ.avg_mono hpt
      rw [μ.avg_add, μ.avg_sum] at h1
      -- First term `= 3 / 4 * (1 / 15) = 1 / 20`:
      have hterm0 : μ.avg (fun A => if v ∉ H.isoSet A then (1 / 15 : ℝ) else 0) = 3 / 4 * (1 / 15) := by
        rw [Law.uniform_avg]
        have hnum : ∑ A ∈ H.cycleSpace, (if v ∉ H.isoSet A then (1 / 15 : ℝ) else 0) =
            ((H.cycleSpace.filter fun A => v ∉ H.isoSet A).card : ℝ) * (1 / 15) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
        rw [hnum]
        have hq := card_iso_eq_quarter H hC h3 v
        have htot : (H.cycleSpace.filter fun A => v ∈ H.isoSet A).card +
            (H.cycleSpace.filter fun A => v ∉ H.isoSet A).card = H.cycleSpace.card := by
          have hd : Disjoint (H.cycleSpace.filter fun A => v ∈ H.isoSet A)
              (H.cycleSpace.filter fun A => v ∉ H.isoSet A) := by
            rw [Finset.disjoint_left]; intro A h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
          have hu : (H.cycleSpace.filter fun A => v ∈ H.isoSet A) ∪
              (H.cycleSpace.filter fun A => v ∉ H.isoSet A) = H.cycleSpace := by
            ext A; simp only [mem_union, mem_filter]; tauto
          rw [← card_union_of_disjoint hd, hu]
        have h34 : 4 * (H.cycleSpace.filter fun A => v ∉ H.isoSet A).card = 3 * H.cycleSpace.card := by omega
        have h34R : 4 * ((H.cycleSpace.filter fun A => v ∉ H.isoSet A).card : ℝ) =
            3 * (H.cycleSpace.card : ℝ) := by exact_mod_cast h34
        field_simp [hCpos.ne']
        linarith
      have hterm_l : ∀ l : ℕ,
          μ.avg (fun A => if v ∉ H.isoSet A ∧ (H.reachSet A v).card = l then (1 / (l : ℝ) - 1 / 15) else 0) =
          p l * (1 / (l : ℝ) - 1 / 15) := by
        intro l
        rw [Law.uniform_avg]
        have hnum : ∑ A ∈ H.cycleSpace,
            (if v ∉ H.isoSet A ∧ (H.reachSet A v).card = l then (1 / (l : ℝ) - 1 / 15) else 0) =
            ((evL l).card : ℝ) * (1 / (l : ℝ) - 1 / 15) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
        rw [hnum, mul_div_right_comm]
      rw [hterm0] at h1
      simp_rw [hterm_l] at h1
      exact h1
    -- Step D: Bound `p l` for `9 ≤ l ≤ 14`!
    have hp_bound : ∀ l : ℕ, 9 ≤ l → l ≤ 14 →
        p l ≤ (3 : ℝ) * (2 : ℝ) ^ (l / 5) / 128 := by
      intro l hl9 hl14
      -- Every `A ∈ evL l` has `H.inside (H.reachSet A v) ∩ A ∈ circSetsAt H v l`!
      have hmaps_ev : ∀ A ∈ evL l, H.inside (H.reachSet A v) ∩ A ∈ circSetsAt H v l := by
        intro A hA
        obtain ⟨hAev, hvni, hl_eq⟩ := mem_filter.mp hA
        obtain ⟨l', D', hl', hv0, _, hedges⟩ := circuit_of_reachSet H hC hS (mem_filter.mp hAev).2 hvni
        have hll' : l' = l := hl'.trans hl_eq
        subst hll'
        exact mem_filter.mpr ⟨mem_univ _, D', hv0, hedges⟩
      -- Group `evL l` by `S ∈ circSetsAt H v l`!
      have hcard_ev : (evL l).card ≤ ∑ S ∈ circSetsAt H v l,
          (H.cycleSpace.filter fun A => H.inside (H.reachSet A v) ∩ A = S ∧ v ∉ H.isoSet A).card := by
        have h1 : (evL l).card = ∑ S ∈ circSetsAt H v l,
            ((evL l).filter fun A => H.inside (H.reachSet A v) ∩ A = S).card := by
          rw [← card_biUnion]
          · congr 1; ext A; simp only [mem_biUnion, mem_filter]
            exact ⟨fun h => ⟨_, hmaps_ev A h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
          · intro S₁ _ S₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro A h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        rw [h1]
        refine sum_le_sum fun S _ => card_le_card fun A hA => ?_
        obtain ⟨hAev, hS_eq⟩ := mem_filter.mp hA
        obtain ⟨hAC, hvni, _⟩ := mem_filter.mp hAev
        exact mem_filter.mpr ⟨hAC, hS_eq, hvni⟩
      -- Each fiber for `S ∈ circSetsAt H v l` has card `* 2^(l + 1 - l/5) ≤ H.cycleSpace.card`!
      have hfib_le : ∀ S ∈ circSetsAt H v l,
          (H.cycleSpace.filter fun A => H.inside (H.reachSet A v) ∩ A = S ∧ v ∉ H.isoSet A).card *
            2 ^ (l + 1 - l / 5) ≤ H.cycleSpace.card := by
        intro S hS_mem
        obtain ⟨D, hv0, hDe⟩ := (mem_filter.mp hS_mem).2
        have h := card_circuit_component_le H hC hS h3 hno3 hno4 hg9 hl9 hl14 D
        simpa [hv0, hDe] using h
      -- Multiply `hcard_ev` by `2 * 2^(l + 1 - l/5)`!
      have hmul_ev : 2 * (evL l).card * 2 ^ (l + 1 - l / 5) ≤ 3 * 2 ^ (l - 5) * H.cycleSpace.card := by
        have h1 : (evL l).card * 2 ^ (l + 1 - l / 5) ≤ (circSetsAt H v l).card * H.cycleSpace.card := by
          calc (evL l).card * 2 ^ (l + 1 - l / 5)
              ≤ (∑ S ∈ circSetsAt H v l,
                  (H.cycleSpace.filter fun A => H.inside (H.reachSet A v) ∩ A = S ∧ v ∉ H.isoSet A).card) *
                2 ^ (l + 1 - l / 5) := Nat.mul_le_mul_right _ hcard_ev
            _ = ∑ S ∈ circSetsAt H v l,
                  (H.cycleSpace.filter fun A => H.inside (H.reachSet A v) ∩ A = S ∧ v ∉ H.isoSet A).card *
                  2 ^ (l + 1 - l / 5) := sum_mul _ _ _
            _ ≤ ∑ _S ∈ circSetsAt H v l, H.cycleSpace.card := sum_le_sum hfib_le
            _ = (circSetsAt H v l).card * H.cycleSpace.card := by rw [sum_const, smul_eq_mul]
        have h2 := card_circSetsAt_le H hC hS hg9 v hl9
        calc 2 * (evL l).card * 2 ^ (l + 1 - l / 5)
            = 2 * ((evL l).card * 2 ^ (l + 1 - l / 5)) := by ring
          _ ≤ 2 * ((circSetsAt H v l).card * H.cycleSpace.card) := Nat.mul_le_mul_left 2 h1
          _ = (2 * (circSetsAt H v l).card) * H.cycleSpace.card := by ring
          _ ≤ 3 * 2 ^ (l - 5) * H.cycleSpace.card := Nat.mul_le_mul_right _ h2
      -- Note `2 * 2^(l + 1 - l/5) * 2^(l/5) = 2^(l + 2) = 128 * 2^(l - 5)`!
      have h128 : (evL l).card * 128 ≤ 3 * 2 ^ (l / 5) * H.cycleSpace.card := by
        apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ (l - 5))
        have hpow_eq : 128 * 2 ^ (l - 5) = 2 * 2 ^ (l + 1 - l / 5) * 2 ^ (l / 5) := by
          have h1 : 128 = 2 ^ 7 := by norm_num
          rw [h1, ← pow_add, mul_assoc, ← pow_add, ← pow_succ']
          congr 1; omega
        calc (evL l).card * 128 * 2 ^ (l - 5)
            = (evL l).card * (128 * 2 ^ (l - 5)) := by ring
          _ = (2 * (evL l).card * 2 ^ (l + 1 - l / 5)) * 2 ^ (l / 5) := by rw [hpow_eq]; ring
          _ ≤ (3 * 2 ^ (l - 5) * H.cycleSpace.card) * 2 ^ (l / 5) := Nat.mul_le_mul_right _ hmul_ev
          _ = 3 * 2 ^ (l / 5) * H.cycleSpace.card * 2 ^ (l - 5) := by ring
      have h128R : ((evL l).card : ℝ) * 128 ≤ 3 * (2 : ℝ) ^ (l / 5) * (H.cycleSpace.card : ℝ) := by
        exact_mod_cast h128
      dsimp only [p]
      rw [div_le_div_iff₀ hCpos (by norm_num : (0 : ℝ) < 128)]
      linarith
    -- Step E: Plug in the exact rational numbers and close by `norm_num`!
    have hp9 : p 9 ≤ 3 / 64 := by
      have h := hp_bound 9 (by omega) (by omega); norm_num at h; linarith
    have hp10 : p 10 ≤ 3 / 32 := by
      have h := hp_bound 10 (by omega) (by omega); norm_num at h; linarith
    have hp11 : p 11 ≤ 3 / 32 := by
      have h := hp_bound 11 (by omega) (by omega); norm_num at h; linarith
    have hp12 : p 12 ≤ 3 / 32 := by
      have h := hp_bound 12 (by omega) (by omega); norm_num at h; linarith
    have hp13 : p 13 ≤ 3 / 32 := by
      have h := hp_bound 13 (by omega) (by omega); norm_num at h; linarith
    have hp14 : p 14 ≤ 3 / 32 := by
      have h := hp_bound 14 (by omega) (by omega); norm_num at h; linarith
    have hsum_explicit :
        ∑ l ∈ ({9, 10, 11, 12, 13, 14} : Finset ℕ), p l * (1 / (l : ℝ) - 1 / 15) =
        p 9 * (1 / 9 - 1 / 15) + p 10 * (1 / 10 - 1 / 15) + p 11 * (1 / 11 - 1 / 15) +
        p 12 * (1 / 12 - 1 / 15) + p 13 * (1 / 13 - 1 / 15) + p 14 * (1 / 14 - 1 / 15) := by
      rw [sum_insert (by decide : (9 : ℕ) ∉ ({10, 11, 12, 13, 14} : Finset ℕ)),
          sum_insert (by decide : (10 : ℕ) ∉ ({11, 12, 13, 14} : Finset ℕ)),
          sum_insert (by decide : (11 : ℕ) ∉ ({12, 13, 14} : Finset ℕ)),
          sum_insert (by decide : (12 : ℕ) ∉ ({13, 14} : Finset ℕ)),
          sum_insert (by decide : (13 : ℕ) ∉ ({14} : Finset ℕ)),
          sum_singleton]
      norm_num; ring
    rw [hsum_explicit] at hexp_le
    linarith
  calc ∑ v : V, μ.avg (fun A => if v ∈ H.isoSet A then (0 : ℝ) else 1 / ((H.reachSet A v).card : ℝ))
      ≤ ∑ _v : V, (1 / 16 : ℝ) := sum_le_sum fun v _ => hv_bound v
    _ = (Fintype.card V : ℝ) / 16 := by simp [div_eq_mul_inv]
    _ ≤ ((Fintype.card V : ℝ) + 10) / 16 := by linarith

end LongGirth

end CubicTSP.Multigraph
