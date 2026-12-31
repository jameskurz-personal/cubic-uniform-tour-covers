module
public import CubicTSP.C0FourCut

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace CubicTSP.Multigraph

/-! # Cycles, 2-Regular Component Tracing, and Lemma C0 Short-Cycle Reduction (`4 ≤ k ≤ 8`)

This module provides:
1. **Shared Cycle Infrastructure** (reused by `C0LongGirth` and `CubicC0Main`):
   - `Circuit H k`: simple cycle of length `k ≥ 3` in `H`,
   - `HasNoCycleBelow H g`: girth at least `g`,
   - `circuit_of_reachSet`: in a simple cubic graph, every nonempty component of an even subgraph
     is a `Circuit H l` with `l = |reachSet A v₀|`,
   - `cyclicDist`, cyclic pigeonhole (`exists_pair_cyclicDist_le`), and chord/bridge shortcut
     constructions (`chordless_of_hasNoCycleBelow`, `circuit_of_path_two`, `circuit_of_path_three`).
2. **Short-Cycle Deletion & Suppression (`suppressEdge`)**:
   - Deleting an edge `f = xy` on a shortest circuit `B` of length `4 ≤ k ≤ 8` and suppressing
     `x, y` yields a loopless 3-edge-connected cubic multigraph `H_f` of order `N - 2` whose
     expected `c_+` equals `E_H[c_+ | f ∉ A]`.
3. **Exact Loss Bound (`satisfiesC0_of_short_cycle`)**:
   - Under `NoProperThreeCut` and `NoProperFourCut`, `H - V(B)` is connected, so exits are
     uniform over all `2^{k-1}` even subsets, and the mean loss is at most
     `1/16, 1/16, 1/16, 3/32, 27/256 ≤ 1/8 = 2/16` for `k = 4, 5, 6, 7, 8`.
-/

/-! ## Section 1: Simple Circuits and 2-Regular Component Tracing -/

section Circuits

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Successor in `Fin k` (wrap-around `i ↦ (i + 1) % k`). -/
def nextFin {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

/-- Predecessor in `Fin k` (wrap-around `i ↦ (i + k - 1) % k`). -/
def prevFin {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩

lemma nextFin_prevFin {k : ℕ} (hk : 0 < k) (i : Fin k) :
    nextFin hk (prevFin hk i) = i := by
  ext; simp only [nextFin, prevFin]
  by_cases h0 : i.val = 0
  · have hk1 : k - 1 + 1 = k := by omega
    simp [h0, hk1]
  · have h1 : (i.val + k - 1) % k = i.val - 1 := by
      have : i.val + k - 1 = (i.val - 1) + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

lemma prevFin_nextFin {k : ℕ} (hk : 0 < k) (i : Fin k) :
    prevFin hk (nextFin hk i) = i := by
  ext; simp only [nextFin, prevFin]
  by_cases hlast : i.val + 1 = k
  · have hi : k - 1 = i.val := by omega
    simp [hlast, hi, Nat.mod_eq_of_lt i.isLt]
  · have h1 : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : i.val + 1 + k - 1 = i.val + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma nextFin_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    nextFin (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextFin] at hv
  by_cases hlast : i.val + 1 = k
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- A simple circuit (elementary cycle) of length `k ≥ 3` in `H`. -/
structure Circuit (H : Multigraph V E) (k : ℕ) where
  hk : 3 ≤ k
  v : Fin k → V
  e : Fin k → E
  v_inj : Function.Injective v
  adj : ∀ i : Fin k, ({H.a (e i), H.b (e i)} : Finset V) = {v i, v (nextFin (by omega) i)}

namespace Circuit

variable {H : Multigraph V E} {k : ℕ} (D : Circuit H k)

def verts : Finset V := Finset.univ.image D.v
def edges : Finset E := Finset.univ.image D.e

lemma card_verts : D.verts.card = k := by
  unfold verts
  rw [card_image_of_injective _ D.v_inj, card_univ, Fintype.card_fin]

lemma e_inj (hS : H.Simple) : Function.Injective D.e := by
  intro i j hij
  have hpair := (D.adj i).symm.trans ((congrArg (fun e => ({H.a e, H.b e} : Finset V)) hij).trans (D.adj j))
  have hi_mem : D.v i ∈ ({D.v j, D.v (nextFin (by have := D.hk; omega) j)} : Finset V) := by
    rw [← hpair]; simp
  have hni_mem : D.v (nextFin (by have := D.hk; omega) i) ∈
      ({D.v j, D.v (nextFin (by have := D.hk; omega) j)} : Finset V) := by
    rw [← hpair]; simp
  simp only [mem_insert, mem_singleton] at hi_mem hni_mem
  rcases hi_mem with h1 | h1
  · exact D.v_inj h1
  · rcases hni_mem with h2 | h2
    · -- `i = nextFin j` and `nextFin i = j`, so `nextFin (nextFin j) = j`, impossible for `k ≥ 3`!
      have h1' : i = nextFin (by have := D.hk; omega) j := D.v_inj h1
      have h2' : nextFin (by have := D.hk; omega) i = j := D.v_inj h2
      rw [h1'] at h2'
      have hval := congrArg Fin.val h2'
      simp only [nextFin] at hval
      have hk := D.hk
      have hj := j.isLt
      by_cases h1 : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt h1] at hval
        by_cases h2 : j.val + 1 + 1 < k
        · rw [Nat.mod_eq_of_lt h2] at hval; omega
        · have : j.val + 1 + 1 = k := by omega
          rw [this, Nat.mod_self] at hval; omega
      · have : j.val + 1 = k := by omega
        rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · have h1' : i = nextFin (by have := D.hk; omega) j := D.v_inj h1
      have h2' : nextFin (by have := D.hk; omega) i = nextFin (by have := D.hk; omega) j := D.v_inj h2
      exact absurd (h2'.trans h1'.symm) (nextFin_ne_self (by have := D.hk; omega) i)

lemma card_edges (hS : H.Simple) : D.edges.card = k := by
  unfold edges
  rw [card_image_of_injective _ (D.e_inj hS), card_univ, Fintype.card_fin]

lemma e_mem_starAt_left (i : Fin k) : D.e i ∈ H.starAt (D.v i) := by
  rw [H.mem_starAt]
  have hmem : D.v i ∈ ({H.a (D.e i), H.b (D.e i)} : Finset V) := by rw [D.adj i]; simp
  simp only [mem_insert, mem_singleton] at hmem
  exact hmem.imp Eq.symm Eq.symm

lemma e_mem_starAt_right (i : Fin k) : D.e i ∈ H.starAt (D.v (nextFin (by have := D.hk; omega) i)) := by
  rw [H.mem_starAt]
  have hmem : D.v (nextFin (by have := D.hk; omega) i) ∈ ({H.a (D.e i), H.b (D.e i)} : Finset V) := by
    rw [D.adj i]; simp
  simp only [mem_insert, mem_singleton] at hmem
  exact hmem.imp Eq.symm Eq.symm

lemma edges_subset_inside : D.edges ⊆ H.inside D.verts := by
  intro e he
  rcases mem_image.mp he with ⟨i, _, rfl⟩
  have ha : H.a (D.e i) ∈ ({D.v i, D.v (nextFin (by have := D.hk; omega) i)} : Finset V) := by
    rw [← D.adj i]; simp
  have hb : H.b (D.e i) ∈ ({D.v i, D.v (nextFin (by have := D.hk; omega) i)} : Finset V) := by
    rw [← D.adj i]; simp
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · simp only [mem_insert, mem_singleton] at ha
    rcases ha with h | h <;> rw [h] <;> exact mem_image_of_mem D.v (mem_univ _)
  · simp only [mem_insert, mem_singleton] at hb
    rcases hb with h | h <;> rw [h] <;> exact mem_image_of_mem D.v (mem_univ _)

lemma starAt_inter_edges (hS : H.Simple) (i : Fin k) :
    H.starAt (D.v i) ∩ D.edges = {D.e (prevFin (by have := D.hk; omega) i), D.e i} := by
  ext e
  simp only [mem_inter, edges, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hstar, j, rfl⟩
    have hmem : D.v i ∈ ({D.v j, D.v (nextFin (by have := D.hk; omega) j)} : Finset V) := by
      rw [← D.adj j]
      rcases (H.mem_starAt _ _).mp hstar with ha | hb
      · rw [ha]; simp
      · rw [hb]; simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h1
    · right; exact congrArg D.e (D.v_inj h1.symm)
    · left
      have hj : i = nextFin (by have := D.hk; omega) j := D.v_inj h1
      have : prevFin (by have := D.hk; omega) i = j := by rw [hj, prevFin_nextFin]
      rw [this]
  · rintro (rfl | rfl)
    · refine ⟨?_, prevFin (by have := D.hk; omega) i, rfl⟩
      have h := D.e_mem_starAt_right (prevFin (by have := D.hk; omega) i)
      rwa [nextFin_prevFin] at h
    · exact ⟨D.e_mem_starAt_left i, i, rfl⟩

lemma edges_evenSubgraph (hS : H.Simple) : H.EvenSubgraph D.edges := by
  intro v
  by_cases hv : v ∈ D.verts
  · rcases mem_image.mp hv with ⟨i, _, rfl⟩
    rw [D.starAt_inter_edges hS i]
    have hne : D.e (prevFin (by have := D.hk; omega) i) ≠ D.e i := fun h => by
      have h1 := D.e_inj hS h
      have h2 := congrArg (nextFin (by have := D.hk; omega)) h1
      rw [nextFin_prevFin] at h2
      exact nextFin_ne_self (by have := D.hk; omega) i h2.symm
    rw [card_pair hne]; exact even_two
  · have hempty : H.starAt v ∩ D.edges = ∅ := by
      ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hstar he
      have hins := (mem_filter.mp (D.edges_subset_inside he)).2
      rcases (H.mem_starAt v e).mp hstar with rfl | rfl <;> [exact hv hins.1; exact hv hins.2]
    rw [hempty, card_empty]; exact Even.zero

lemma reach_edges (i j : Fin k) : H.reach D.edges (D.v i) (D.v j) := by
  -- Every `v t` is reachable from `v 0` by induction on `t.val`!
  have h0 : ∀ n : ℕ, (hn : n < k) → H.reach D.edges (D.v ⟨0, by have := D.hk; omega⟩) (D.v ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro _; exact H.reach_refl _ _
    | succ m ih =>
      intro hm
      have hstep : H.adjIn D.edges (D.v ⟨m, by omega⟩) (D.v ⟨m + 1, hm⟩) := by
        refine ⟨D.e ⟨m, by omega⟩, mem_image_of_mem D.e (mem_univ _), ?_⟩
        have hpair := D.adj ⟨m, by omega⟩
        have hnx : nextFin (by have := D.hk; omega) ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
          ext; simp [nextFin, Nat.mod_eq_of_lt hm]
        rw [hnx] at hpair
        have ha : H.a (D.e ⟨m, by omega⟩) ∈ ({D.v ⟨m, by omega⟩, D.v ⟨m + 1, hm⟩} : Finset V) := by
          rw [← hpair]; simp
        have hb : H.b (D.e ⟨m, by omega⟩) ∈ ({D.v ⟨m, by omega⟩, D.v ⟨m + 1, hm⟩} : Finset V) := by
          rw [← hpair]; simp
        have hne : H.a (D.e ⟨m, by omega⟩) ≠ H.b (D.e ⟨m, by omega⟩) := H.loopless _
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with h1 | h1 <;> rcases hb with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hne
      exact H.reach_trans (ih (by omega)) (Relation.ReflTransGen.single hstep)
  exact H.reach_trans (H.reach_symm (h0 i.val i.isLt)) (h0 j.val j.isLt)

end Circuit

/-- `H` has girth at least `g`: no simple circuit of length `3 ≤ m < g`. -/
def HasNoCycleBelow (H : Multigraph V E) (g : ℕ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → m < g → IsEmpty (Circuit H m)

/-- **2-Regular Component Tracing**:
In a simple cubic graph `H`, for any even subgraph `A` and any non-isolated vertex `v₀`,
the connected component `H.reachSet A v₀` is a simple circuit `D : Circuit H l` with
`l = (H.reachSet A v₀).card`, `D.v 0 = v₀`, `D.verts = H.reachSet A v₀`, and
`D.edges = H.inside (H.reachSet A v₀) ∩ A`! -/
theorem circuit_of_reachSet (H : Multigraph V E) (hC : H.Cubic) (hS : H.Simple)
    {A : Finset E} (hA : H.EvenSubgraph A) {v₀ : V} (hv₀ : v₀ ∉ H.isoSet A) :
    ∃ (l : ℕ) (D : Circuit H l),
      l = (H.reachSet A v₀).card ∧
      D.v ⟨0, by have := D.hk; omega⟩ = v₀ ∧
      D.verts = H.reachSet A v₀ ∧
      D.edges = H.inside (H.reachSet A v₀) ∩ A := by
  -- Every vertex in `H` has degree `0` or `2` in `A`.
  have hdeg02 : ∀ v : V, (H.starAt v ∩ A).card = 0 ∨ (H.starAt v ∩ A).card = 2 := by
    intro v
    have hle : (H.starAt v ∩ A).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (hC v))
    rcases hA v with ⟨k, hk⟩; omega
  -- Helper: the other endpoint of an edge incident to `v`.
  let otherEnd (v : V) (e : E) : V := if H.a e = v then H.b e else H.a e
  have hother_spec : ∀ v e, e ∈ H.starAt v →
      otherEnd v e ≠ v ∧ ({H.a e, H.b e} : Finset V) = {v, otherEnd v e} := by
    intro v e hstar
    dsimp only [otherEnd]
    split_ifs with ha
    · exact ⟨fun hb => H.loopless e (ha.trans hb.symm), by rw [ha]⟩
    · have hb : H.b e = v := ((H.mem_starAt v e).mp hstar).resolve_left ha
      exact ⟨ha, by rw [hb, Finset.pair_comm]⟩
  have hother_star : ∀ v e, e ∈ H.starAt v → e ∈ H.starAt (otherEnd v e) := by
    intro v e hstar
    rw [H.mem_starAt]
    dsimp only [otherEnd]
    split_ifs with ha
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hother_invol : ∀ v e, e ∈ H.starAt v → otherEnd (otherEnd v e) e = v := by
    intro v e hstar
    dsimp only [otherEnd]
    by_cases h1 : H.a e = v
    · simp only [h1, ↓reduceIte]
      have hne : v ≠ H.b e := h1 ▸ H.loopless e
      simp only [hne, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      exact ((H.mem_starAt v e).mp hstar).resolve_left h1
  -- Define the type of darts `(v, e)` with `e ∈ H.starAt v ∩ A`.
  let Dart := {p : V × E // p.2 ∈ H.starAt p.1 ∩ A}
  -- For any dart `(v, e)`, there is a unique other edge `otherEdge (v, e)` in `starAt v ∩ A`!
  have hotherEdge_ex : ∀ d : Dart, ∃! e' : E, e' ∈ H.starAt d.1.1 ∩ A ∧ e' ≠ d.1.2 := by
    intro d
    have hpos : 0 < (H.starAt d.1.1 ∩ A).card := card_pos.mpr ⟨d.1.2, d.2⟩
    have hdeg2 : (H.starAt d.1.1 ∩ A).card = 2 := (hdeg02 d.1.1).resolve_left (by omega)
    have her1 : ((H.starAt d.1.1 ∩ A).erase d.1.2).card = 1 := by
      rw [card_erase_of_mem d.2, hdeg2]
    obtain ⟨e', he'eq⟩ := card_eq_one.mp her1
    refine ⟨e', ?_, ?_⟩
    · have hm : e' ∈ (H.starAt d.1.1 ∩ A).erase d.1.2 := he'eq ▸ mem_singleton_self e'
      exact ⟨(mem_erase.mp hm).2, (mem_erase.mp hm).1⟩
    · rintro e'' ⟨hm'', hne''⟩
      have hm : e'' ∈ (H.starAt d.1.1 ∩ A).erase d.1.2 := mem_erase.mpr ⟨hne'', hm''⟩
      rw [he'eq] at hm; exact mem_singleton.mp hm
  let nextE (d : Dart) : E := (hotherEdge_ex d).choose
  have hnextE_mem : ∀ d : Dart, nextE d ∈ H.starAt d.1.1 ∩ A := fun d => (hotherEdge_ex d).choose_spec.1.1
  have hnextE_ne : ∀ d : Dart, nextE d ≠ d.1.2 := fun d => (hotherEdge_ex d).choose_spec.1.2
  have hnextE_uniq : ∀ d : Dart, ∀ e', e' ∈ H.starAt d.1.1 ∩ A → e' ≠ d.1.2 → e' = nextE d :=
    fun d e' hm hne => (hotherEdge_ex d).choose_spec.2 e' ⟨hm, hne⟩
  -- Define `nextDart d = (otherEnd d.v (nextE d), nextE d)`!
  let nextDart (d : Dart) : Dart :=
    ⟨(otherEnd d.1.1 (nextE d), nextE d),
     mem_inter.mpr ⟨hother_star _ _ (mem_inter.mp (hnextE_mem d)).1, (mem_inter.mp (hnextE_mem d)).2⟩⟩
  -- `nextDart` is injective!
  have hnextDart_inj : Function.Injective nextDart := by
    intro d₁ d₂ heq
    have hE : nextE d₁ = nextE d₂ := congrArg (fun d => d.1.2) heq
    have hV : otherEnd d₁.1.1 (nextE d₁) = otherEnd d₂.1.1 (nextE d₂) := congrArg (fun d => d.1.1) heq
    have hv_eq : d₁.1.1 = d₂.1.1 := by
      have h1 := hother_invol d₁.1.1 (nextE d₁) (mem_inter.mp (hnextE_mem d₁)).1
      have h2 := hother_invol d₂.1.1 (nextE d₂) (mem_inter.mp (hnextE_mem d₂)).1
      rw [hV, hE] at h1; exact h1.symm.trans h2
    -- Now `d₁.1.1 = d₂.1.1`, and `d₁.1.2` and `d₂.1.2` are both in `(starAt v ∩ A) \ {nextE d₁}`!
    have hpos : 0 < (H.starAt d₁.1.1 ∩ A).card := card_pos.mpr ⟨d₁.1.2, d₁.2⟩
    have hdeg2 : (H.starAt d₁.1.1 ∩ A).card = 2 := (hdeg02 d₁.1.1).resolve_left (by omega)
    have hpair : H.starAt d₁.1.1 ∩ A = {d₁.1.2, nextE d₁} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact d₁.2
        · exact mem_singleton.mp hx ▸ hnextE_mem d₁
      · rw [card_pair (hnextE_ne d₁).symm, hdeg2]
    have hd2_mem : d₂.1.2 ∈ ({d₁.1.2, nextE d₁} : Finset E) := by
      rw [← hpair, hv_eq]; exact d₂.2
    have hd2_ne : d₂.1.2 ≠ nextE d₁ := by rw [hE]; exact (hnextE_ne d₂).symm
    have he_eq : d₁.1.2 = d₂.1.2 := by
      simp only [mem_insert, mem_singleton] at hd2_mem
      exact (hd2_mem.resolve_right hd2_ne).symm
    exact Subtype.ext (Prod.ext hv_eq he_eq)
  -- Pick initial dart `d₀` at `v₀`!
  have hv₀_ne : (H.starAt v₀ ∩ A).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h => hv₀ (mem_filter.mpr ⟨mem_univ _, h⟩)
  obtain ⟨e₀, he₀⟩ := hv₀_ne
  let d₀ : Dart := ⟨(v₀, e₀), he₀⟩
  -- Since `Dart` is finite and `nextDart` is injective, `∃ r > 0, nextDart^[r] d₀ = d₀`!
  have hex_per : ∃ r : ℕ, 0 < r ∧ nextDart^[r] d₀ = d₀ := by
    obtain ⟨m, n, hmn_ne, hmn_eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => nextDart^[n] d₀)
    wlog hlt : m < n generalizing m n
    · exact this n m (Ne.symm hmn_ne) hmn_eq.symm (by omega)
    refine ⟨n - m, by omega, ?_⟩
    have hcomp : nextDart^[m] (nextDart^[n - m] d₀) = nextDart^[m] d₀ := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, hmn_eq]
    exact hnextDart_inj.iterate m hcomp
  let r : ℕ := Nat.find hex_per
  have hr_pos : 0 < r := (Nat.find_spec hex_per).1
  have hr_eq : nextDart^[r] d₀ = d₀ := (Nat.find_spec hex_per).2
  have hr_min : ∀ t, 0 < t → t < r → nextDart^[t] d₀ ≠ d₀ := fun t ht0 htr =>
    fun h => (Nat.find_min hex_per htr) ⟨ht0, h⟩
  let seq (t : ℕ) : Dart := nextDart^[t] d₀
  have hseq_succ : ∀ t, seq (t + 1) = nextDart (seq t) := fun t => Function.iterate_succ_apply' _ t d₀
  -- Reflection lemma: if `(seq t).1.1 = (seq s).1.1` and `(seq t).1.2 = nextE (seq s)`, contradiction!
  have hno_rev : ∀ k : ℕ, ∀ s t : ℕ, t = s + k →
      (seq t).1.1 = (seq s).1.1 → (seq t).1.2 = nextE (seq s) → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s t hts hv_eq he_eq
      rcases k with _ | k'
      · -- `t = s`: `(seq s).1.2 = nextE (seq s)`, contradicting `hnextE_ne`!
        have hts' : t = s := by omega
        subst hts'; exact hnextE_ne (seq t) he_eq.symm
      · rcases k' with _ | k''
        · -- `t = s + 1`: `(seq (s+1)).1.1 = otherEnd (seq s).1.1 (nextE (seq s)) ≠ (seq s).1.1`!
          subst hts
          rw [hseq_succ] at hv_eq
          exact (hother_spec _ _ (mem_inter.mp (hnextE_mem (seq s))).1).1 hv_eq
        · -- `t = s + k'' + 2`: step inward to `s + 1` and `t - 1` (difference `k'' < k'' + 2`)!
          have ht1 : t = (t - 1) + 1 := by omega
          have hseq_t : seq t = nextDart (seq (t - 1)) := by
            conv_lhs => rw [ht1]
            exact hseq_succ (t - 1)
          have hnext_tm1 : nextE (seq (t - 1)) = nextE (seq s) := by
            have := congrArg (fun d => d.1.2) hseq_t; exact this.symm.trans he_eq
          have hv_tm1 : (seq (t - 1)).1.1 = (seq (s + 1)).1.1 := by
            have h1 : (seq t).1.1 = otherEnd (seq (t - 1)).1.1 (nextE (seq (t - 1))) :=
              congrArg (fun d => d.1.1) hseq_t
            have h2 := hother_invol (seq (t - 1)).1.1 (nextE (seq (t - 1)))
              (mem_inter.mp (hnextE_mem (seq (t - 1)))).1
            rw [← h1, hv_eq, hnext_tm1] at h2
            rw [hseq_succ]; exact h2.symm
          -- At vertex `(seq (s + 1)).1.1`, the two incident edges of `A` are `nextE (seq s)` and `nextE (seq (s + 1))`!
          -- Since `(seq (t - 1)).1.2 ≠ nextE (seq (t - 1)) = nextE (seq s)`, we MUST have
          -- `(seq (t - 1)).1.2 = nextE (seq (s + 1))`!
          have he_tm1 : (seq (t - 1)).1.2 = nextE (seq (s + 1)) := by
            apply hnextE_uniq (seq (s + 1))
            · rw [← hv_tm1]; exact (seq (t - 1)).2
            · have hseq_s1 : (seq (s + 1)).1.2 = nextE (seq s) := congrArg (fun d => d.1.2) (hseq_succ s)
              rw [hseq_s1, ← hnext_tm1]
              exact (hnextE_ne (seq (t - 1))).symm
          exact ih k'' (by omega) (s + 1) (t - 1) (by omega) hv_tm1 he_tm1
  -- Hence `t ↦ (seq t).1.1` is INJECTIVE on `{0, ..., r - 1}`!
  have hv_inj_r : ∀ s t : ℕ, s < r → t < r → (seq s).1.1 = (seq t).1.1 → s = t := by
    intro s t hs ht hveq
    by_contra hne
    wlog hlt : s < t generalizing s t
    · exact this t s ht hs hveq.symm (Ne.symm hne) (by omega)
    -- At `(seq s).1.1`, the two edges in `starAt ∩ A` are `(seq s).1.2` and `nextE (seq s)`.
    have hpos : 0 < (H.starAt (seq s).1.1 ∩ A).card := card_pos.mpr ⟨(seq s).1.2, (seq s).2⟩
    have hdeg2 : (H.starAt (seq s).1.1 ∩ A).card = 2 := (hdeg02 (seq s).1.1).resolve_left (by omega)
    have hpair : H.starAt (seq s).1.1 ∩ A = {(seq s).1.2, nextE (seq s)} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact (seq s).2
        · exact mem_singleton.mp hx ▸ hnextE_mem (seq s)
      · rw [card_pair (hnextE_ne (seq s)).symm, hdeg2]
    have ht_mem : (seq t).1.2 ∈ ({(seq s).1.2, nextE (seq s)} : Finset E) := by
      rw [← hpair, hveq]; exact (seq t).2
    simp only [mem_insert, mem_singleton] at ht_mem
    rcases ht_mem with he_eq | he_eq
    · -- `seq t = seq s`, contradicting minimality of `r`!
      have hd_eq : seq t = seq s := Subtype.ext (Prod.ext hveq.symm he_eq)
      have hcomp : nextDart^[s] (nextDart^[t - s] d₀) = nextDart^[s] d₀ := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hd_eq
      exact hr_min (t - s) (by omega) (by omega) (hnextDart_inj.iterate s hcomp)
    · exact hno_rev (t - s) s t (by omega) hveq.symm he_eq
  -- Also `3 ≤ r` (since `H` is loopless and simple)!
  have hr_ge3 : 3 ≤ r := by
    by_contra hlt
    have hr12 : r = 1 ∨ r = 2 := by omega
    rcases hr12 with hr1 | hr2
    · -- `r = 1`: `nextDart d₀ = d₀`, impossible since `otherEnd v₀ (nextE d₀) ≠ v₀`!
      have h1eq : nextDart d₀ = d₀ := by simpa [hr1] using hr_eq
      have h1 : (nextDart d₀).1.1 = d₀.1.1 := congrArg (fun d => d.1.1) h1eq
      exact (hother_spec _ _ (mem_inter.mp (hnextE_mem d₀)).1).1 h1
    · -- `r = 2`: `nextE d₀` and `nextE (seq 1)` are two DISTINCT edges joining `v₀` and `(seq 1).1.1`, contradicting `H.Simple`!
      have h2 : nextDart (seq 1) = d₀ := by simpa [hr2, seq, Function.iterate_succ_apply'] using hr_eq
      have hE0 : (seq 1).1.2 = nextE d₀ := rfl
      have hE1 : nextE (seq 1) = d₀.1.2 := congrArg (fun d => d.1.2) h2
      have hne_e : nextE d₀ ≠ nextE (seq 1) := by rw [← hE0]; exact (hnextE_ne (seq 1)).symm
      have hpair0 := (hother_spec d₀.1.1 (nextE d₀) (mem_inter.mp (hnextE_mem d₀)).1).2
      have hpair1 := (hother_spec (seq 1).1.1 (nextE (seq 1)) (mem_inter.mp (hnextE_mem (seq 1))).1).2
      have hV1 : otherEnd (seq 1).1.1 (nextE (seq 1)) = d₀.1.1 := congrArg (fun d => d.1.1) h2
      rw [hV1] at hpair1
      have hpair1' : ({H.a (nextE (seq 1)), H.b (nextE (seq 1))} : Finset V) = {d₀.1.1, (seq 1).1.1} :=
        hpair1.trans (Finset.pair_comm _ _)
      exact hne_e (hS _ _ (hpair0.trans hpair1'.symm))
  -- Build `D : Circuit H r`!
  let D : Circuit H r := {
    hk := hr_ge3
    v := fun i => (seq i.val).1.1
    e := fun i => nextE (seq i.val)
    v_inj := fun i j h => Fin.ext (hv_inj_r i.val j.val i.isLt j.isLt h)
    adj := fun i => by
      have hspec := (hother_spec (seq i.val).1.1 (nextE (seq i.val))
        (mem_inter.mp (hnextE_mem (seq i.val))).1).2
      rw [hspec]
      congr 1
      have hnx : (seq (nextFin (by omega) i).val).1.1 = otherEnd (seq i.val).1.1 (nextE (seq i.val)) := by
        simp only [nextFin]
        by_cases hlast : i.val + 1 = r
        · rw [hlast, Nat.mod_self]
          have : (seq r).1.1 = (seq 0).1.1 := congrArg (fun d => d.1.1) hr_eq
          rw [← hlast, hseq_succ] at this
          exact this.symm
        · rw [Nat.mod_eq_of_lt (by omega), hseq_succ]
      rw [hnx]
  }
  -- Show `D.verts = H.reachSet A v₀` and `D.edges = H.inside (H.reachSet A v₀) ∩ A`!
  have hD_sub_A : D.edges ⊆ A := by
    intro e he; rcases mem_image.mp he with ⟨i, _, rfl⟩
    exact (mem_inter.mp (hnextE_mem (seq i.val))).2
  have hD_verts_eq : D.verts = H.reachSet A v₀ := by
    ext w
    constructor
    · intro hw
      rcases mem_image.mp hw with ⟨i, _, rfl⟩
      refine mem_filter.mpr ⟨mem_univ _, H.reach_mono hD_sub_A ?_⟩
      exact D.reach_edges ⟨0, by omega⟩ i
    · intro hw
      have hcut0 : H.cut D.verts ∩ A = ∅ := by
        ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
        intro hcut heA
        have hc := (mem_filter.mp hcut).2
        have hinc : ∀ u ∈ D.verts, e ∈ H.starAt u → e ∈ D.edges := by
          intro u hu hstar
          rcases mem_image.mp hu with ⟨i, _, rfl⟩
          have hpair := D.starAt_inter_edges hS i
          have hdeg2 : (H.starAt (D.v i) ∩ A).card = 2 := by
            have hpos : 0 < (H.starAt (D.v i) ∩ A).card := card_pos.mpr ⟨e, mem_inter.mpr ⟨hstar, heA⟩⟩
            exact (hdeg02 (D.v i)).resolve_left (by omega)
          have hsub : H.starAt (D.v i) ∩ D.edges ⊆ H.starAt (D.v i) ∩ A :=
            Finset.inter_subset_inter Subset.rfl hD_sub_A
          have hne_e : D.e (prevFin (by omega) i) ≠ D.e i := fun h => by
            have h1 := D.e_inj hS h
            have h2 := congrArg (nextFin (by omega)) h1
            rw [nextFin_prevFin] at h2
            exact nextFin_ne_self (by omega) i h2.symm
          have hcard2 : (H.starAt (D.v i) ∩ D.edges).card = 2 := by rw [hpair, card_pair hne_e]
          have heq := eq_of_subset_of_card_le hsub (by omega)
          have : e ∈ H.starAt (D.v i) ∩ D.edges := heq ▸ mem_inter.mpr ⟨hstar, heA⟩
          exact (mem_inter.mp this).2
        by_cases ha : H.a e ∈ D.verts
        · have heD := hinc (H.a e) ha ((H.mem_starAt _ _).mpr (Or.inl rfl))
          have hb := (mem_filter.mp (D.edges_subset_inside heD)).2.2
          exact hc (iff_of_true ha hb)
        · have hb : H.b e ∈ D.verts := by tauto
          have heD := hinc (H.b e) hb ((H.mem_starAt _ _).mpr (Or.inr rfl))
          have ha' := (mem_filter.mp (D.edges_subset_inside heD)).2.1
          exact ha ha'
      -- Since `v₀ ∈ D.verts` and `cut D.verts ∩ A = ∅`, every vertex reachable from `v₀` in `A` lies in `D.verts`!
      have hr := (mem_filter.mp hw).2
      have hv0_in : v₀ ∈ D.verts := mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
      suffices ∀ z, H.reach A v₀ z → z ∈ D.verts from this w hr
      intro z hrz
      induction hrz with
      | refl => exact hv0_in
      | @tail y z' _ hyz ih =>
        rcases hyz with ⟨e, heA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · by_contra hz
          have : e ∈ H.cut D.verts ∩ A := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun h => hz (h.mp ih)⟩, heA⟩
          rw [hcut0] at this; exact notMem_empty e this
        · by_contra hz
          have : e ∈ H.cut D.verts ∩ A := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun h => hz (h.mpr ih)⟩, heA⟩
          rw [hcut0] at this; exact notMem_empty e this
  have hD_edges_eq : D.edges = H.inside (H.reachSet A v₀) ∩ A := by
    rw [← hD_verts_eq]
    ext e
    constructor
    · intro he; exact mem_inter.mpr ⟨D.edges_subset_inside he, hD_sub_A he⟩
    · intro he
      obtain ⟨hins, heA⟩ := mem_inter.mp he
      have haD := (mem_filter.mp hins).2.1
      rcases mem_image.mp haD with ⟨i, _, hi⟩
      have hpair := D.starAt_inter_edges hS i
      have hdeg2 : (H.starAt (D.v i) ∩ A).card = 2 := by
        have hpos : 0 < (H.starAt (D.v i) ∩ A).card :=
          card_pos.mpr ⟨e, mem_inter.mpr ⟨(H.mem_starAt _ _).mpr (Or.inl hi.symm), heA⟩⟩
        exact (hdeg02 (D.v i)).resolve_left (by omega)
      have hsub : H.starAt (D.v i) ∩ D.edges ⊆ H.starAt (D.v i) ∩ A :=
        Finset.inter_subset_inter Subset.rfl hD_sub_A
      have hne_e : D.e (prevFin (by omega) i) ≠ D.e i := fun h => by
        have h1 := D.e_inj hS h
        have h2 := congrArg (nextFin (by omega)) h1
        rw [nextFin_prevFin] at h2
        exact nextFin_ne_self (by omega) i h2.symm
      have heq := eq_of_subset_of_card_le hsub (by rw [hpair, card_pair hne_e, hdeg2])
      have : e ∈ H.starAt (D.v i) ∩ D.edges :=
        heq ▸ mem_inter.mpr ⟨(H.mem_starAt _ _).mpr (Or.inl hi.symm), heA⟩
      exact (mem_inter.mp this).2
  exact ⟨r, D, by rw [← hD_verts_eq, D.card_verts], rfl, hD_verts_eq, hD_edges_eq⟩

/-- Every nonempty even subgraph `A` of a simple cubic graph contains a simple circuit of length `≤ A.card`! -/
theorem exists_circuit_of_nonempty_evenSubgraph (H : Multigraph V E) (hC : H.Cubic) (hS : H.Simple)
    {A : Finset E} (hA : H.EvenSubgraph A) (hAne : A.Nonempty) :
    ∃ (l : ℕ) (_ : Circuit H l), l ≤ A.card := by
  obtain ⟨e, heA⟩ := hAne
  have hv₀ : H.a e ∉ H.isoSet A := fun hiso => by
    have : e ∈ H.starAt (H.a e) ∩ A := mem_inter.mpr ⟨(H.mem_starAt _ _).mpr (Or.inl rfl), heA⟩
    rw [(mem_filter.mp hiso).2] at this; exact notMem_empty e this
  obtain ⟨l, D, _, _, _, hD_edges⟩ := circuit_of_reachSet H hC hS hA hv₀
  refine ⟨l, D, ?_⟩
  rw [← D.card_edges hS, hD_edges]
  exact card_le_card inter_subset_right

end Circuits

/-! ## Section 2: Cyclic Distance, Pigeonhole, Chordlessness, and Bridge Shortcuts -/

section Shortcuts

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Cyclic distance between two indices in `Fin k`. -/
def cyclicDist (k : ℕ) (i j : Fin k) : ℕ :=
  min ((j.val + k - i.val) % k) ((i.val + k - j.val) % k)

lemma cyclicDist_symm (k : ℕ) (i j : Fin k) : cyclicDist k i j = cyclicDist k j i := by
  unfold cyclicDist; exact min_comm _ _

lemma cyclicDist_pos {k : ℕ} {i j : Fin k} (hij : i ≠ j) : 0 < cyclicDist k i j := by
  unfold cyclicDist
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hi := i.isLt; have hj := j.isLt
  have h1 : 0 < (j.val + k - i.val) % k := by
    by_cases h : i.val < j.val
    · have : j.val + k - i.val = (j.val - i.val) + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : 0 < (i.val + k - j.val) % k := by
    by_cases h : j.val < i.val
    · have : i.val + k - j.val = (i.val - j.val) + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  exact lt_min h1 h2

lemma cyclicDist_le_half {k : ℕ} (i j : Fin k) : cyclicDist k i j ≤ k / 2 := by
  unfold cyclicDist
  by_cases hij : i = j
  · subst hij; have : (i.val + k - i.val) % k = 0 := by rw [Nat.add_sub_cancel_left, Nat.mod_self]
    simp [this]
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hi := i.isLt; have hj := j.isLt
    have hsum : (j.val + k - i.val) % k + (i.val + k - j.val) % k = k := by
      by_cases h : i.val < j.val
      · have h1 : j.val + k - i.val = (j.val - i.val) + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · have h1 : i.val + k - j.val = (i.val - j.val) + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    omega

/-- **Cyclic Pigeonhole**: Any `r ≥ 2` distinct elements of `Fin k` contain two distinct elements
at cyclic distance at most `k / r`! -/
lemma exists_pair_cyclicDist_le {k r : ℕ} (hr : 2 ≤ r) {S : Finset (Fin k)} (hS : S.card = r) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ cyclicDist k i j ≤ k / r := by
  let emb : Fin r ↪o Fin k := S.orderEmbOfFin hS
  have hmem : ∀ t : Fin r, emb t ∈ S := fun t => orderEmbOfFin_mem S hS t
  -- Define the `r` cyclic forward gaps!
  let gap (t : Fin r) : ℕ :=
    if h : t.val + 1 < r then (emb ⟨t.val + 1, h⟩).val - (emb t).val
    else k + (emb ⟨0, by omega⟩).val - (emb t).val
  -- Sum of all `r` gaps telescopes to `k`!
  have hsum_gap : ∑ t : Fin r, gap t = k := by
    have hpart : ∀ m : ℕ, (hm : m < r) →
        ∑ t ∈ Finset.univ.filter (fun t : Fin r => t.val < m), gap t =
          (emb ⟨m, hm⟩).val - (emb ⟨0, by omega⟩).val := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hfilt : (Finset.univ.filter fun t : Fin r => t.val < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter fun t : Fin r => t.val < m) := by
          ext t; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        have hnm : (⟨m, by omega⟩ : Fin r) ∉ Finset.univ.filter (fun t : Fin r => t.val < m) := by simp
        rw [hfilt, sum_insert hnm, ih (by omega)]
        have hgm : gap ⟨m, by omega⟩ = (emb ⟨m + 1, hm⟩).val - (emb ⟨m, by omega⟩).val := by
          dsimp only [gap]; simp [hm]
        rw [hgm]
        have hle1 : (emb ⟨0, by omega⟩).val ≤ (emb ⟨m, by omega⟩).val :=
          emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le m))
        have hle2 : (emb ⟨m, by omega⟩).val ≤ (emb ⟨m + 1, hm⟩).val :=
          emb.monotone (Fin.mk_le_mk.mpr (Nat.le_succ m))
        omega
    have hlast : (Finset.univ : Finset (Fin r)) =
        insert ⟨r - 1, by omega⟩ (Finset.univ.filter fun t : Fin r => t.val < r - 1) := by
      ext t; simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff, Fin.ext_iff]; omega
    have hnm : (⟨r - 1, by omega⟩ : Fin r) ∉ Finset.univ.filter (fun t : Fin r => t.val < r - 1) := by simp
    rw [hlast, sum_insert hnm, hpart (r - 1) (by omega)]
    have hgl : gap ⟨r - 1, by omega⟩ = k + (emb ⟨0, by omega⟩).val - (emb ⟨r - 1, by omega⟩).val := by
      dsimp only [gap]; rw [dif_neg (by omega)]
    rw [hgl]
    have hle1 : (emb ⟨0, by omega⟩).val ≤ (emb ⟨r - 1, by omega⟩).val :=
      emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hlt2 : (emb ⟨r - 1, by omega⟩).val < k := (emb ⟨r - 1, by omega⟩).isLt
    omega
  -- By pigeonhole, some `t : Fin r` has `gap t ≤ k / r`!
  have hex_t : ∃ t : Fin r, gap t ≤ k / r := by
    by_contra! hall
    have hge : ∀ t : Fin r, k / r + 1 ≤ gap t := fun t => hall t
    have hle : r * (k / r + 1) ≤ ∑ t : Fin r, gap t := by
      calc r * (k / r + 1) = ∑ _t : Fin r, (k / r + 1) := by simp [mul_comm]
        _ ≤ ∑ t : Fin r, gap t := sum_le_sum fun t _ => hge t
    rw [hsum_gap] at hle
    have hdiv := Nat.lt_mul_div_succ k (by omega : 0 < r)
    linarith
  obtain ⟨t, ht⟩ := hex_t
  let t' : Fin r := nextFin (by omega) t
  have htt' : t ≠ t' := (nextFin_ne_self hr t).symm
  refine ⟨emb t, hmem t, emb t', hmem t', fun h => htt' (emb.injective h), ?_⟩
  -- Show `cyclicDist k (emb t) (emb t') ≤ gap t`!
  have hle_gap : cyclicDist k (emb t) (emb t') ≤ gap t := by
    unfold cyclicDist
    apply le_trans (min_le_left _ _)
    dsimp only [gap, t', nextFin]
    by_cases hlt : t.val + 1 < r
    · simp only [hlt, ↓reduceDIte]
      have hmod : (t.val + 1) % r = t.val + 1 := Nat.mod_eq_of_lt hlt
      have hfin : (⟨(t.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨t.val + 1, hlt⟩ := Fin.ext hmod
      rw [hfin]
      have hmono : (emb t).val < (emb ⟨t.val + 1, hlt⟩).val := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hlt_k : (emb ⟨t.val + 1, hlt⟩).val < k := (emb ⟨t.val + 1, hlt⟩).isLt
      have h1 : (emb ⟨t.val + 1, hlt⟩).val + k - (emb t).val =
          ((emb ⟨t.val + 1, hlt⟩).val - (emb t).val) + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [hlt, ↓reduceDIte]
      have hlast : t.val + 1 = r := by omega
      have hfin : (⟨(t.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨0, by omega⟩ := by
        ext; simp [hlast]
      rw [hfin]
      have hmono : (emb ⟨0, by omega⟩).val < (emb t).val := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hlt_k : (emb t).val < k := (emb t).isLt
      have h1 : (emb ⟨0, by omega⟩).val + k - (emb t).val =
          k + (emb ⟨0, by omega⟩).val - (emb t).val := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  exact hle_gap.trans ht

/-- Helper: given `D : Circuit H k` and two distinct indices `i, j : Fin k` with forward arc length
`d = (j.val + k - i.val) % k` (`1 ≤ d < k`), extract the simple forward arc `arcV : Fin (d+1) → V`
and `arcE : Fin d → E` from `D.v i` to `D.v j`! -/
lemma forward_arc_exists {H : Multigraph V E} {k : ℕ} (D : Circuit H k)
    (i j : Fin k) (hij : i ≠ j) :
    let d := (j.val + k - i.val) % k
    1 ≤ d ∧ d < k ∧
    ∃ (av : Fin (d + 1) → V) (ae : Fin d → E),
      Function.Injective av ∧
      av ⟨0, by omega⟩ = D.v i ∧
      av ⟨d, by omega⟩ = D.v j ∧
      (∀ t : Fin (d + 1), av t ∈ D.verts) ∧
      (∀ t : Fin d, ({H.a (ae t), H.b (ae t)} : Finset V) =
        {av ⟨t.val, by omega⟩, av ⟨t.val + 1, by omega⟩}) := by
  have hk := D.hk
  set d := (j.val + k - i.val) % k with hd_def
  have hd_lt : d < k := Nat.mod_lt _ (by omega)
  have hd_pos : 1 ≤ d := by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hi := i.isLt; have hj := j.isLt
    by_cases h : i.val < j.val
    · have : j.val + k - i.val = (j.val - i.val) + k := by omega
      rw [hd_def, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hd_def, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hd_pos, hd_lt, ?_⟩
  let idx (t : ℕ) : Fin k := ⟨(i.val + t) % k, Nat.mod_lt _ (by omega)⟩
  let av (t : Fin (d + 1)) : V := D.v (idx t.val)
  let ae (t : Fin d) : E := D.e (idx t.val)
  refine ⟨av, ae, ?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ h
    have hidx : idx t₁.val = idx t₂.val := D.v_inj h
    have hv := congrArg Fin.val hidx
    simp only [idx] at hv
    -- Both `t₁, t₂ ≤ d < k`, so `(i + t₁) % k = (i + t₂) % k` implies `t₁ = t₂`!
    have h1 := t₁.isLt; have h2 := t₂.isLt; have hi := i.isLt
    have hmod : ∀ a < k, (i.val + a) % k = if i.val + a < k then i.val + a else i.val + a - k := by
      intro a ha
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have h1' : i.val + a = (i.val + a - k) + k := by omega
        conv_lhs => rw [h1']
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod t₁.val (by omega), hmod t₂.val (by omega)] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  · dsimp only [av, idx]
    congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt]
  · dsimp only [av, idx]
    congr 1; ext
    change (i.val + d) % k = j.val
    have hi := i.isLt; have hj := j.isLt
    by_cases h : i.val < j.val
    · have hd_eq : d = j.val - i.val := by
        have : j.val + k - i.val = (j.val - i.val) + k := by omega
        rw [hd_def, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hd_eq, Nat.add_sub_cancel' h.le, Nat.mod_eq_of_lt hj]
    · have hd_eq : d = j.val + k - i.val := by rw [hd_def, Nat.mod_eq_of_lt (by omega)]
      have hsum : i.val + (j.val + k - i.val) = j.val + k := by omega
      rw [hd_eq, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · intro t; exact mem_image_of_mem D.v (mem_univ _)
  · intro t
    have hadj := D.adj (idx t.val)
    have hnx : nextFin (by omega) (idx t.val) = idx (t.val + 1) := by
      ext; simp only [nextFin, idx]; rw [Nat.mod_add_mod, Nat.add_assoc]
    rwa [hnx] at hadj

/-- **Shortest-arc extraction**: For any `i ≠ j : Fin k` on `D : Circuit H k`, there is an arc
of length `d = cyclicDist k i j` (`1 ≤ d ≤ k / 2`) between `D.v i` and `D.v j` (in one direction)! -/
lemma shortest_arc_exists {H : Multigraph V E} {k : ℕ} (D : Circuit H k)
    (i j : Fin k) (hij : i ≠ j) :
    let d := cyclicDist k i j
    1 ≤ d ∧ d ≤ k / 2 ∧
    ∃ (av : Fin (d + 1) → V) (ae : Fin d → E),
      Function.Injective av ∧
      ((av ⟨0, by omega⟩ = D.v i ∧ av ⟨d, by omega⟩ = D.v j) ∨
       (av ⟨0, by omega⟩ = D.v j ∧ av ⟨d, by omega⟩ = D.v i)) ∧
      (∀ t : Fin (d + 1), av t ∈ D.verts) ∧
      (∀ t : Fin d, ({H.a (ae t), H.b (ae t)} : Finset V) =
        {av ⟨t.val, by omega⟩, av ⟨t.val + 1, by omega⟩}) := by
  have hd_pos : 1 ≤ cyclicDist k i j := cyclicDist_pos hij
  have hd_half : cyclicDist k i j ≤ k / 2 := cyclicDist_le_half i j
  refine ⟨hd_pos, hd_half, ?_⟩
  by_cases hle : (j.val + k - i.val) % k ≤ (i.val + k - j.val) % k
  · have hdeq : (j.val + k - i.val) % k = cyclicDist k i j := (min_eq_left hle).symm
    obtain ⟨_, _, av, ae, hinj, h0, hd, hverts, hadj⟩ := forward_arc_exists D i j hij
    refine ⟨fun t => av (Fin.cast (by omega) t), fun t => ae (Fin.cast hdeq.symm t), ?_, Or.inl ⟨?_, ?_⟩, ?_, ?_⟩
    · intro t₁ t₂ h; exact Fin.cast_injective _ (hinj h)
    · exact h0
    · convert hd using 2; exact Fin.ext hdeq.symm
    · intro t; exact hverts _
    · intro t; exact hadj (Fin.cast hdeq.symm t)
  · have hdeq : (i.val + k - j.val) % k = cyclicDist k i j := (min_eq_right (le_of_not_ge hle)).symm
    obtain ⟨_, _, av, ae, hinj, h0, hd, hverts, hadj⟩ := forward_arc_exists D j i hij.symm
    refine ⟨fun t => av (Fin.cast (by omega) t), fun t => ae (Fin.cast hdeq.symm t), ?_, Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro t₁ t₂ h; exact Fin.cast_injective _ (hinj h)
    · exact h0
    · convert hd using 2; exact Fin.ext hdeq.symm
    · intro t; exact hverts _
    · intro t; exact hadj (Fin.cast hdeq.symm t)

/-- **Chord shortcut**: If `D : Circuit H k` has a chord `f ∉ D.edges` with both endpoints in `D.verts`,
then `H` has a circuit of length `≤ k / 2 + 1`! -/
lemma exists_shorter_circuit_of_chord {H : Multigraph V E} (hS : H.Simple) {k : ℕ}
    (D : Circuit H k) {f : E} (hf_in : f ∈ H.inside D.verts) (hf_not : f ∉ D.edges) :
    ∃ (m : ℕ) (_ : Circuit H m), 3 ≤ m ∧ m ≤ k / 2 + 1 := by
  obtain ⟨haD, hbD⟩ := (mem_filter.mp hf_in).2
  rcases mem_image.mp haD with ⟨i, _, hi⟩
  rcases mem_image.mp hbD with ⟨j, _, hj⟩
  have hij : i ≠ j := fun h => H.loopless f (hi.symm.trans ((congrArg D.v h).trans hj))
  let d := cyclicDist k i j
  obtain ⟨hd_pos, hd_half, av, ae, hinj, hends, _, hadj⟩ := shortest_arc_exists D i j hij
  -- Note `d ≥ 2` (if `d = 1`, `i, j` are adjacent on `D`, contradicting `H.Simple`!).
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    have hadj_ij : j = nextFin (by have := D.hk; omega) i ∨ i = nextFin (by have := D.hk; omega) j := by
      have hmin : (j.val + k - i.val) % k = 1 ∨ (i.val + k - j.val) % k = 1 := by
        have : min ((j.val + k - i.val) % k) ((i.val + k - j.val) % k) = 1 := hd1
        omega
      rcases hmin with h1 | h1
      · left; ext; simp only [nextFin]
        have hi' := i.isLt; have hj' := j.isLt; have hk := D.hk
        by_cases hlt' : i.val < j.val
        · have : j.val + k - i.val = (j.val - i.val) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
          rw [show i.val + 1 = j.val by omega, Nat.mod_eq_of_lt hj']
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          have : i.val + 1 = k := by omega
          rw [this, Nat.mod_self]; omega
      · right; ext; simp only [nextFin]
        have hi' := i.isLt; have hj' := j.isLt; have hk := D.hk
        by_cases hlt' : j.val < i.val
        · have : i.val + k - j.val = (i.val - j.val) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
          rw [show j.val + 1 = i.val by omega, Nat.mod_eq_of_lt hi']
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          have : j.val + 1 = k := by omega
          rw [this, Nat.mod_self]; omega
    rcases hadj_ij with hj_eq | hi_eq
    · have heq : f = D.e i := hS f (D.e i) (by rw [D.adj i, ← hj_eq, hi, hj])
      exact hf_not (heq ▸ mem_image_of_mem D.e (mem_univ i))
    · have heq : f = D.e j := hS f (D.e j) (by rw [D.adj j, ← hi_eq, hi, hj, Finset.pair_comm])
      exact hf_not (heq ▸ mem_image_of_mem D.e (mem_univ j))
  -- Build `Circuit H (d + 1)` using `av` and `ae` plus closing edge `f`!
  have h0lt : 0 < d + 1 := by omega
  have hdlt : d < d + 1 := Nat.lt_succ_self d
  refine ⟨d + 1, {
    hk := by omega
    v := av
    e := fun t => if h : t.val < d then ae ⟨t.val, h⟩ else f
    v_inj := hinj
    adj := fun t => by
      by_cases h : t.val < d
      · simp only [h, ↓reduceDIte]
        have hnx : nextFin (by omega) t = ⟨t.val + 1, by omega⟩ := by
          ext; simp [nextFin, Nat.mod_eq_of_lt (by omega : t.val + 1 < d + 1)]
        rw [hnx]
        have hav_t : av t = av ⟨t.val, by omega⟩ := congrArg av (Fin.ext rfl)
        rw [hav_t]; exact hadj ⟨t.val, h⟩
      · simp only [h, ↓reduceDIte]
        have htv : t.val = d := by have := t.isLt; omega
        have htd : t = ⟨d, hdlt⟩ := Fin.ext htv
        have hnx : nextFin (by omega) t = ⟨0, h0lt⟩ := by
          ext; simp [nextFin, htv]
        rw [hnx, htd, ← hi, ← hj]
        rcases hends with ⟨h0, hd'⟩ | ⟨h0, hd'⟩
        · rw [h0, hd', Finset.pair_comm]
        · rw [h0, hd']
  }, by omega, by omega⟩

/-- **Chordlessness**: If `H` is simple and `HasNoCycleBelow H (k / 2 + 2)`, then any `D : Circuit H k`
is chordless (`H.inside D.verts = D.edges`), and if `H` is cubic, `(H.cut D.verts).card = k`! -/
lemma chordless_of_hasNoCycleBelow {H : Multigraph V E} (hS : H.Simple) {k : ℕ}
    (D : Circuit H k) (hg : H.HasNoCycleBelow (k / 2 + 2)) :
    H.inside D.verts = D.edges := by
  apply eq_of_subset_of_card_le _ (card_le_card D.edges_subset_inside)
  intro f hf
  by_contra hnf
  obtain ⟨m, Dm, hm3, hmle⟩ := exists_shorter_circuit_of_chord hS D hf hnf
  exact (hg m hm3 (by omega)).false Dm

lemma card_cut_circuit_of_chordless {H : Multigraph V E} (hC : H.Cubic) (hS : H.Simple) {k : ℕ}
    (D : Circuit H k) (hch : H.inside D.verts = D.edges) :
    (H.cut D.verts).card = k := by
  have h := H.cubic_cut_count hC D.verts
  rw [D.card_verts, hch, D.card_edges hS] at h
  omega

/-- **2-Edge Bridge Shortcut**: A vertex `w ∉ D.verts` with edges `f₁, f₂` to `D.v i` and `D.v j` (`i ≠ j`)
creates a circuit of length `cyclicDist k i j + 2`! -/
lemma circuit_of_path_two {H : Multigraph V E} {k : ℕ} (D : Circuit H k)
    {w : V} (hw : w ∉ D.verts) {i j : Fin k} (hij : i ≠ j)
    {f₁ f₂ : E}
    (hf₁ : ({H.a f₁, H.b f₁} : Finset V) = {w, D.v i})
    (hf₂ : ({H.a f₂, H.b f₂} : Finset V) = {w, D.v j}) :
    ∃ (_ : Circuit H (cyclicDist k i j + 2)), True := by
  let d := cyclicDist k i j
  obtain ⟨hd_pos, _, av, ae, hinj, hends, hverts, hadj⟩ := shortest_arc_exists D i j hij
  -- Swap `f₁, f₂` if `hends` goes `j → i`:
  have hex_f : ∃ g₁ g₂ : E,
      ({H.a g₁, H.b g₁} : Finset V) = {av ⟨d, by omega⟩, w} ∧
      ({H.a g₂, H.b g₂} : Finset V) = {w, av ⟨0, by omega⟩} := by
    rcases hends with ⟨h0, hd'⟩ | ⟨h0, hd'⟩
    · exact ⟨f₂, f₁, by rw [hd', hf₂, Finset.pair_comm], by rw [h0, hf₁]⟩
    · exact ⟨f₁, f₂, by rw [hd', hf₁, Finset.pair_comm], by rw [h0, hf₂]⟩
  obtain ⟨g₁, g₂, hg₁, hg₂⟩ := hex_f
  refine ⟨{
    hk := by omega
    v := fun t => if h : t.val ≤ d then av ⟨t.val, by omega⟩ else w
    e := fun t => if h1 : t.val < d then ae ⟨t.val, h1⟩
                  else if t.val = d then g₁ else g₂
    v_inj := fun t₁ t₂ heq => by
      dsimp only at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (congrArg (fun x : Fin (d + 1) => x.val) (hinj heq))
      · exact absurd (heq ▸ hverts ⟨t₁.val, by omega⟩) hw
      · exact absurd (heq.symm ▸ hverts ⟨t₂.val, by omega⟩) hw
      · exact Fin.ext (by omega)
    adj := fun t => by
      by_cases h1 : t.val < d
      · simp only [h1, ↓reduceDIte]
        have hle1 : t.val ≤ d := by omega
        have hnx : nextFin (by omega) t = ⟨t.val + 1, by omega⟩ := by
          ext; dsimp only [nextFin, d]; exact Nat.mod_eq_of_lt (by dsimp only [d] at h1; omega)
        rw [hnx]; simp only [hle1, show t.val + 1 ≤ d by omega, ↓reduceDIte]
        exact hadj ⟨t.val, h1⟩
      · by_cases h2 : t.val = d
        · have hnx : nextFin (by omega) t = ⟨d + 1, by omega⟩ := by
            ext; dsimp only [nextFin, d]; rw [h2]; exact Nat.mod_eq_of_lt (by dsimp only [d]; omega)
          rw [hnx]
          simp only [h2, lt_irrefl, le_refl, show ¬ (d + 1 ≤ d) by omega, ↓reduceDIte, ↓reduceIte]
          exact hg₁
        · have ht : t.val = d + 1 := by omega
          have hnx : nextFin (by omega) t = ⟨0, by omega⟩ := by
            ext; dsimp only [nextFin]; rw [ht]; exact Nat.mod_self (d + 2)
          rw [hnx]
          simp only [ht, show ¬ (d + 1 < d) by omega, show ¬ (d + 1 = d) by omega,
            show ¬ (d + 1 ≤ d) by omega, Nat.zero_le d, ↓reduceDIte, ↓reduceIte]
          exact hg₂
  }, trivial⟩

/-- **3-Edge Bridge Shortcut**: Two distinct adjacent vertices `w₁, w₂ ∉ D.verts` (edge `g`)
with `f₁` joining `w₁` to `D.v i` and `f₂` joining `w₂` to `D.v j` (`i ≠ j`) create a circuit
of length `cyclicDist k i j + 3`! -/
lemma circuit_of_path_three {H : Multigraph V E} {k : ℕ} (D : Circuit H k)
    {w₁ w₂ : V} (hw12 : w₁ ≠ w₂) (hw₁ : w₁ ∉ D.verts) (hw₂ : w₂ ∉ D.verts)
    {i j : Fin k} (hij : i ≠ j) {g f₁ f₂ : E}
    (hg : ({H.a g, H.b g} : Finset V) = {w₁, w₂})
    (hf₁ : ({H.a f₁, H.b f₁} : Finset V) = {w₁, D.v i})
    (hf₂ : ({H.a f₂, H.b f₂} : Finset V) = {w₂, D.v j}) :
    ∃ (_ : Circuit H (cyclicDist k i j + 3)), True := by
  let d := cyclicDist k i j
  obtain ⟨hd_pos, _, av, ae, hinj, hends, hverts, hadj⟩ := shortest_arc_exists D i j hij
  -- Orient `(u₁, u₂)` so `av d — u₁ — u₂ — av 0`!
  have hex_u : ∃ (u₁ u₂ : V) (e₁ e₂ e₃ : E),
      u₁ ≠ u₂ ∧ u₁ ∉ D.verts ∧ u₂ ∉ D.verts ∧
      ({H.a e₁, H.b e₁} : Finset V) = {av ⟨d, by omega⟩, u₁} ∧
      ({H.a e₂, H.b e₂} : Finset V) = {u₁, u₂} ∧
      ({H.a e₃, H.b e₃} : Finset V) = {u₂, av ⟨0, by omega⟩} := by
    rcases hends with ⟨h0, hd'⟩ | ⟨h0, hd'⟩
    · exact ⟨w₂, w₁, f₂, g, f₁, hw12.symm, hw₂, hw₁,
        by rw [hd', hf₂, Finset.pair_comm], by rw [hg, Finset.pair_comm], by rw [h0, hf₁]⟩
    · exact ⟨w₁, w₂, f₁, g, f₂, hw12, hw₁, hw₂,
        by rw [hd', hf₁, Finset.pair_comm], hg, by rw [h0, hf₂]⟩
  obtain ⟨u₁, u₂, e₁, e₂, e₃, hu12, hu₁, hu₂, he₁, he₂, he₃⟩ := hex_u
  refine ⟨{
    hk := by omega
    v := fun t => if h : t.val ≤ d then av ⟨t.val, by omega⟩
                  else if t.val = d + 1 then u₁ else u₂
    e := fun t => if h1 : t.val < d then ae ⟨t.val, h1⟩
                  else if t.val = d then e₁
                  else if t.val = d + 1 then e₂ else e₃
    v_inj := fun t₁ t₂ heq => by
      dsimp only at heq
      split_ifs at heq with h1 h2 h2 h3 h4 h4
      · exact Fin.ext (congrArg (fun x : Fin (d + 1) => x.val) (hinj heq))
      · exact absurd (heq ▸ hverts ⟨t₁.val, by omega⟩) hu₁
      · exact absurd (heq ▸ hverts ⟨t₁.val, by omega⟩) hu₂
      · exact absurd (heq.symm ▸ hverts ⟨t₂.val, by omega⟩) hu₁
      · exact Fin.ext (by omega)
      · exact absurd heq hu12
      · exact absurd (heq.symm ▸ hverts ⟨t₂.val, by omega⟩) hu₂
      · exact absurd heq.symm hu12
      · exact Fin.ext (by omega)
    adj := fun t => by
      by_cases h1 : t.val < d
      · simp only [h1, ↓reduceDIte]
        have hnx : nextFin (by omega) t = ⟨t.val + 1, by omega⟩ := by
          ext; dsimp only [nextFin, d]; exact Nat.mod_eq_of_lt (by dsimp only [d] at h1; omega)
        rw [hnx]; simp only [show t.val ≤ d by omega, show t.val + 1 ≤ d by omega, ↓reduceDIte]
        exact hadj ⟨t.val, h1⟩
      · by_cases h2 : t.val = d
        · have hnx : nextFin (by omega) t = ⟨d + 1, by omega⟩ := by
            ext; dsimp only [nextFin, d]; rw [h2]; exact Nat.mod_eq_of_lt (by dsimp only [d]; omega)
          rw [hnx]
          simp only [h2, lt_irrefl, le_refl, show ¬ (d + 1 ≤ d) by omega, ↓reduceDIte, ↓reduceIte]
          exact he₁
        · by_cases h3 : t.val = d + 1
          · have hnx : nextFin (by omega) t = ⟨d + 2, by omega⟩ := by
              ext; dsimp only [nextFin, d]; rw [h3]; exact Nat.mod_eq_of_lt (by dsimp only [d]; omega)
            rw [hnx]
            simp only [h3, show ¬ (d + 1 < d) by omega, show ¬ (d + 1 = d) by omega,
              show ¬ (d + 1 ≤ d) by omega, show ¬ (d + 2 ≤ d) by omega,
              show d + 2 ≠ d + 1 by omega, ↓reduceDIte, ↓reduceIte]
            exact he₂
          · have ht : t.val = d + 2 := by omega
            have hnx : nextFin (by omega) t = ⟨0, by omega⟩ := by
              ext; dsimp only [nextFin]; rw [ht]; exact Nat.mod_self (d + 3)
            rw [hnx]
            simp only [ht, show ¬ (d + 2 < d) by omega, show ¬ (d + 2 = d) by omega,
              show ¬ (d + 2 = d + 1) by omega, show ¬ (d + 2 ≤ d) by omega,
              Nat.zero_le d, ↓reduceDIte, ↓reduceIte]
            exact he₃
  }, trivial⟩

end Shortcuts

/-! ## Section 3: Edge Deletion & Endpoint Suppression (`suppressEdge`) -/

section SuppressEdge

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Vertices surviving after suppressing the endpoints `x, y` of edge `f`. -/
abbrev SupV (x y : V) := {v : V // v ≠ x ∧ v ≠ y}

/-- Edges surviving in `H_f`: edges not incident to `x` or `y`, plus two new suppressed edges (`Bool`). -/
abbrev SupE (H : Multigraph V E) (x y : V) :=
  {e : E // e ∉ H.starAt x ∧ e ∉ H.starAt y} ⊕ Bool

/-- Data for suppressing an edge `f` between `x` and `y` in a simple cubic graph with no triangle
containing `f`: the two other edges `ex₁, ex₂` at `x` (to `x₁, x₂ ∉ {x, y}`) and `ey₁, ey₂` at `y`
(to `y₁, y₂ ∉ {x, y}`). -/
structure SuppressData (H : Multigraph V E) (f : E) where
  ex₁ : E
  ex₂ : E
  ey₁ : E
  ey₂ : E
  x₁ : SupV (H.a f) (H.b f)
  x₂ : SupV (H.a f) (H.b f)
  y₁ : SupV (H.a f) (H.b f)
  y₂ : SupV (H.a f) (H.b f)
  hx12 : x₁ ≠ x₂
  hy12 : y₁ ≠ y₂
  starX : H.starAt (H.a f) = {f, ex₁, ex₂}
  starY : H.starAt (H.b f) = {f, ey₁, ey₂}
  hex1_pair : ({H.a ex₁, H.b ex₁} : Finset V) = {H.a f, x₁.1}
  hex2_pair : ({H.a ex₂, H.b ex₂} : Finset V) = {H.a f, x₂.1}
  hey1_pair : ({H.a ey₁, H.b ey₁} : Finset V) = {H.b f, y₁.1}
  hey2_pair : ({H.a ey₂, H.b ey₂} : Finset V) = {H.b f, y₂.1}
  hdisj_xy : Disjoint ({ex₁, ex₂} : Finset E) ({ey₁, ey₂} : Finset E)
  hf_ne_ex1 : f ≠ ex₁
  hf_ne_ex2 : f ≠ ex₂
  hex12 : ex₁ ≠ ex₂
  hf_ne_ey1 : f ≠ ey₁
  hf_ne_ey2 : f ≠ ey₂
  hey12 : ey₁ ≠ ey₂

/-- Construct `SuppressData` for any edge `f` of a simple cubic graph! -/
lemma exists_suppressData (H : Multigraph V E) (hC : H.Cubic) (hS : H.Simple) (f : E) :
    Nonempty (SuppressData H f) := by
  let x := H.a f; let y := H.b f
  have hxy : x ≠ y := H.loopless f
  have hfx : f ∈ H.starAt x := (H.mem_starAt x f).mpr (Or.inl rfl)
  have hfy : f ∈ H.starAt y := (H.mem_starAt y f).mpr (Or.inr rfl)
  have hx_card : ((H.starAt x).erase f).card = 2 := by
    rw [card_erase_of_mem hfx]; exact by have := hC x; unfold deg at this; omega
  have hy_card : ((H.starAt y).erase f).card = 2 := by
    rw [card_erase_of_mem hfy]; exact by have := hC y; unfold deg at this; omega
  obtain ⟨ex₁, ex₂, hex12, hstarX_er⟩ := card_eq_two.mp hx_card
  obtain ⟨ey₁, ey₂, hey12, hstarY_er⟩ := card_eq_two.mp hy_card
  have hex1_er : ex₁ ∈ (H.starAt x).erase f := hstarX_er ▸ mem_insert_self ex₁ {ex₂}
  have hex2_er : ex₂ ∈ (H.starAt x).erase f := hstarX_er ▸ mem_insert_of_mem (mem_singleton_self ex₂)
  have hey1_er : ey₁ ∈ (H.starAt y).erase f := hstarY_er ▸ mem_insert_self ey₁ {ey₂}
  have hey2_er : ey₂ ∈ (H.starAt y).erase f := hstarY_er ▸ mem_insert_of_mem (mem_singleton_self ey₂)
  have hstarX : H.starAt x = {f, ex₁, ex₂} := by
    rw [← insert_erase hfx, hstarX_er]
  have hstarY : H.starAt y = {f, ey₁, ey₂} := by
    rw [← insert_erase hfy, hstarY_er]
  let other (u : V) (e : E) : V := if H.a e = u then H.b e else H.a e
  have hother_spec : ∀ u e, e ∈ H.starAt u →
      other u e ≠ u ∧ ({H.a e, H.b e} : Finset V) = {u, other u e} := by
    intro u e hst; dsimp only [other]; split_ifs with h
    · exact ⟨fun hb => H.loopless e (h.trans hb.symm), by rw [h]⟩
    · have hb : H.b e = u := ((H.mem_starAt u e).mp hst).resolve_left h
      exact ⟨h, by rw [hb, Finset.pair_comm]⟩
  have hne_other : ∀ (u w : V) (e : E), e ∈ H.starAt u → e ≠ f →
      ({H.a f, H.b f} : Finset V) = {u, w} → other u e ≠ w := by
    intro u w e hst hnef hfp hEq
    apply hnef
    exact hS e f ((hother_spec u e hst).2.trans (by rw [hEq, hfp]))
  let x₁ : SupV x y := ⟨other x ex₁,
    (hother_spec x ex₁ (mem_erase.mp hex1_er).2).1,
    hne_other x y ex₁ (mem_erase.mp hex1_er).2 (mem_erase.mp hex1_er).1 rfl⟩
  let x₂ : SupV x y := ⟨other x ex₂,
    (hother_spec x ex₂ (mem_erase.mp hex2_er).2).1,
    hne_other x y ex₂ (mem_erase.mp hex2_er).2 (mem_erase.mp hex2_er).1 rfl⟩
  let y₁ : SupV x y := ⟨other y ey₁,
    hne_other y x ey₁ (mem_erase.mp hey1_er).2 (mem_erase.mp hey1_er).1 (Finset.pair_comm x y),
    (hother_spec y ey₁ (mem_erase.mp hey1_er).2).1⟩
  let y₂ : SupV x y := ⟨other y ey₂,
    hne_other y x ey₂ (mem_erase.mp hey2_er).2 (mem_erase.mp hey2_er).1 (Finset.pair_comm x y),
    (hother_spec y ey₂ (mem_erase.mp hey2_er).2).1⟩
  have hx12 : x₁ ≠ x₂ := fun h => hex12 (hS ex₁ ex₂ (by
    have hval : other x ex₁ = other x ex₂ := congrArg Subtype.val h
    rw [(hother_spec x ex₁ (mem_erase.mp hex1_er).2).2,
        (hother_spec x ex₂ (mem_erase.mp hex2_er).2).2, hval]))
  have hy12 : y₁ ≠ y₂ := fun h => hey12 (hS ey₁ ey₂ (by
    have hval : other y ey₁ = other y ey₂ := congrArg Subtype.val h
    rw [(hother_spec y ey₁ (mem_erase.mp hey1_er).2).2,
        (hother_spec y ey₂ (mem_erase.mp hey2_er).2).2, hval]))
  have hdisj : Disjoint ({ex₁, ex₂} : Finset E) ({ey₁, ey₂} : Finset E) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hstX : e ∈ (H.starAt x).erase f := hstarX_er ▸ h1
    have hstY : e ∈ (H.starAt y).erase f := hstarY_er ▸ h2
    -- Then `e` is incident to both `x` and `y` and `e ≠ f`, contradicting `H.Simple`!
    have hpair : ({H.a e, H.b e} : Finset V) = {x, y} := by
      rcases (H.mem_starAt x e).mp (mem_erase.mp hstX).2 with ha | hb <;>
        rcases (H.mem_starAt y e).mp (mem_erase.mp hstY).2 with ha' | hb'
      · exact absurd (ha.symm.trans ha') hxy
      · rw [ha, hb']
      · rw [ha', hb, Finset.pair_comm]
      · exact absurd (hb.symm.trans hb') hxy
    exact (mem_erase.mp hstX).1 (hS e f hpair)
  exact ⟨{
    ex₁, ex₂, ey₁, ey₂, x₁, x₂, y₁, y₂, hx12, hy12,
    starX := hstarX, starY := hstarY,
    hex1_pair := (hother_spec x ex₁ (mem_erase.mp hex1_er).2).2
    hex2_pair := (hother_spec x ex₂ (mem_erase.mp hex2_er).2).2
    hey1_pair := (hother_spec y ey₁ (mem_erase.mp hey1_er).2).2
    hey2_pair := (hother_spec y ey₂ (mem_erase.mp hey2_er).2).2
    hdisj_xy := hdisj
    hf_ne_ex1 := (mem_erase.mp hex1_er).1.symm
    hf_ne_ex2 := (mem_erase.mp hex2_er).1.symm
    hex12 := hex12
    hf_ne_ey1 := (mem_erase.mp hey1_er).1.symm
    hf_ne_ey2 := (mem_erase.mp hey2_er).1.symm
    hey12 := hey12
  }⟩

/-- The multigraph `H_f` obtained by deleting edge `f` and suppressing its endpoints `H.a f, H.b f`. -/
def suppressEdge (H : Multigraph V E) (f : E) (sd : SuppressData H f) :
    Multigraph (SupV (H.a f) (H.b f)) (SupE H (H.a f) (H.b f)) where
  a e := match e with
    | Sum.inl ⟨e', he'⟩ => ⟨H.a e', fun h => he'.1 ((H.mem_starAt _ _).mpr (Or.inl h)),
                                     fun h => he'.2 ((H.mem_starAt _ _).mpr (Or.inl h))⟩
    | Sum.inr false => sd.x₁
    | Sum.inr true => sd.y₁
  b e := match e with
    | Sum.inl ⟨e', he'⟩ => ⟨H.b e', fun h => he'.1 ((H.mem_starAt _ _).mpr (Or.inr h)),
                                     fun h => he'.2 ((H.mem_starAt _ _).mpr (Or.inr h))⟩
    | Sum.inr false => sd.x₂
    | Sum.inr true => sd.y₂
  loopless e := by
    cases e with
    | inl e' => intro h; exact H.loopless e'.1 (congrArg Subtype.val h)
    | inr b => cases b <;> [exact sd.hx12; exact sd.hy12]

lemma suppressEdge_cubic (H : Multigraph V E) (hC : H.Cubic) (f : E) (sd : SuppressData H f) :
    (suppressEdge H f sd).Cubic := by
  intro v
  let Hf := suppressEdge H f sd
  -- Compare `Hf.starAt v` and `H.starAt v.1`:
  -- `H.starAt v.1` splits into `surviving` (`∉ starAt x ∪ starAt y`), `{ex₁, ex₂} ∩ starAt v.1`, and `{ey₁, ey₂} ∩ starAt v.1`!
  have hnotf : f ∉ H.starAt v.1 := by
    rw [H.mem_starAt]; rintro (h | h) <;> [exact v.2.1 h.symm; exact v.2.2 h.symm]
  have hmem_ex1 : sd.ex₁ ∈ H.starAt v.1 ↔ v = sd.x₁ := by
    rw [H.mem_starAt]
    have hp := sd.hex1_pair
    constructor
    · rintro (ha | hb)
      · have : v.1 ∈ ({H.a f, sd.x₁.1} : Finset V) := by rw [← hp, ← ha]; simp
        simp only [mem_insert, mem_singleton] at this
        exact Subtype.ext (this.resolve_left v.2.1)
      · have : v.1 ∈ ({H.a f, sd.x₁.1} : Finset V) := by rw [← hp, ← hb]; simp
        simp only [mem_insert, mem_singleton] at this
        exact Subtype.ext (this.resolve_left v.2.1)
    · rintro rfl
      have : sd.x₁.1 ∈ ({H.a sd.ex₁, H.b sd.ex₁} : Finset V) := by rw [hp]; simp
      simp only [mem_insert, mem_singleton] at this
      exact this.imp Eq.symm Eq.symm
  have hmem_ex2 : sd.ex₂ ∈ H.starAt v.1 ↔ v = sd.x₂ := by
    rw [H.mem_starAt]
    have hp := sd.hex2_pair
    constructor
    · rintro (ha | hb)
      · have : v.1 ∈ ({H.a f, sd.x₂.1} : Finset V) := by rw [← hp, ← ha]; simp
        simp only [mem_insert, mem_singleton] at this; exact Subtype.ext (this.resolve_left v.2.1)
      · have : v.1 ∈ ({H.a f, sd.x₂.1} : Finset V) := by rw [← hp, ← hb]; simp
        simp only [mem_insert, mem_singleton] at this; exact Subtype.ext (this.resolve_left v.2.1)
    · rintro rfl
      have : sd.x₂.1 ∈ ({H.a sd.ex₂, H.b sd.ex₂} : Finset V) := by rw [hp]; simp
      simp only [mem_insert, mem_singleton] at this; exact this.imp Eq.symm Eq.symm
  have hmem_ey1 : sd.ey₁ ∈ H.starAt v.1 ↔ v = sd.y₁ := by
    rw [H.mem_starAt]
    have hp := sd.hey1_pair
    constructor
    · rintro (ha | hb)
      · have : v.1 ∈ ({H.b f, sd.y₁.1} : Finset V) := by rw [← hp, ← ha]; simp
        simp only [mem_insert, mem_singleton] at this; exact Subtype.ext (this.resolve_left v.2.2)
      · have : v.1 ∈ ({H.b f, sd.y₁.1} : Finset V) := by rw [← hp, ← hb]; simp
        simp only [mem_insert, mem_singleton] at this; exact Subtype.ext (this.resolve_left v.2.2)
    · rintro rfl
      have : sd.y₁.1 ∈ ({H.a sd.ey₁, H.b sd.ey₁} : Finset V) := by rw [hp]; simp
      simp only [mem_insert, mem_singleton] at this; exact this.imp Eq.symm Eq.symm
  have hmem_ey2 : sd.ey₂ ∈ H.starAt v.1 ↔ v = sd.y₂ := by
    rw [H.mem_starAt]
    have hp := sd.hey2_pair
    constructor
    · rintro (ha | hb)
      · have : v.1 ∈ ({H.b f, sd.y₂.1} : Finset V) := by rw [← hp, ← ha]; simp
        simp only [mem_insert, mem_singleton] at this; exact Subtype.ext (this.resolve_left v.2.2)
      · have : v.1 ∈ ({H.b f, sd.y₂.1} : Finset V) := by rw [← hp, ← hb]; simp
        simp only [mem_insert, mem_singleton] at this; exact Subtype.ext (this.resolve_left v.2.2)
    · rintro rfl
      have : sd.y₂.1 ∈ ({H.a sd.ey₂, H.b sd.ey₂} : Finset V) := by rw [hp]; simp
      simp only [mem_insert, mem_singleton] at this; exact this.imp Eq.symm Eq.symm
  -- Partition `Hf.starAt v` into `inl` edges, `inr false`, `inr true`!
  let S_inl := (Hf.starAt v).filter fun e => match e with | Sum.inl _ => true | Sum.inr _ => false
  let S_old := (H.starAt v.1).filter fun e => e ∉ H.starAt (H.a f) ∧ e ∉ H.starAt (H.b f)
  have hcard_inl : S_inl.card = S_old.card := by
    refine Finset.card_bij (fun e he => match e with
      | Sum.inl e' => e'.1
      | Sum.inr _ => absurd (by simp [S_inl] at he) id) ?_ ?_ ?_
    · intro e he
      cases e with
      | inr b => simp [S_inl] at he
      | inl e' =>
        have hst := (mem_filter.mp he).1
        rw [Hf.mem_starAt] at hst
        refine mem_filter.mpr ⟨(H.mem_starAt _ _).mpr ?_, e'.2⟩
        rcases hst with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
    · intro e₁ h1 e₂ h2 heq
      cases e₁ with
      | inr _ => simp [S_inl] at h1
      | inl e₁' =>
        cases e₂ with
        | inr _ => simp [S_inl] at h2
        | inl e₂' => exact congrArg Sum.inl (Subtype.ext heq)
    · intro e he
      obtain ⟨hst, hnot⟩ := mem_filter.mp he
      refine ⟨Sum.inl ⟨e, hnot⟩, mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      rw [Hf.mem_starAt]
      rcases (H.mem_starAt v.1 e).mp hst with ha | hb
      · exact Or.inl (Subtype.ext ha)
      · exact Or.inr (Subtype.ext hb)
  have hcard_Hf : (Hf.starAt v).card = S_inl.card +
      (if v = sd.x₁ ∨ v = sd.x₂ then 1 else 0) + (if v = sd.y₁ ∨ v = sd.y₂ then 1 else 0) := by
    have hcard (T : Finset (SupE H (H.a f) (H.b f))) :
        T.card = (T.filter fun e => match e with | Sum.inl _ => true | Sum.inr _ => false).card +
                 (if Sum.inr false ∈ T then 1 else 0) + (if Sum.inr true ∈ T then 1 else 0) := by
      have h1 : T = (T.filter fun e => match e with | Sum.inl _ => true | Sum.inr _ => false) ∪
          (T.filter fun e => e = Sum.inr false) ∪ (T.filter fun e => e = Sum.inr true) := by
        ext e; cases e with
        | inl _ => simp
        | inr b => cases b <;> simp
      have hd1 : Disjoint (T.filter fun e => match e with | Sum.inl _ => true | Sum.inr _ => false)
          (T.filter fun e => e = Sum.inr false) := by
        rw [Finset.disjoint_left]; intro e h1 h2; rw [(mem_filter.mp h2).2] at h1; simp at h1
      have hd2 : Disjoint ((T.filter fun e => match e with | Sum.inl _ => true | Sum.inr _ => false) ∪
          (T.filter fun e => e = Sum.inr false)) (T.filter fun e => e = Sum.inr true) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rw [(mem_filter.mp h2).2] at h1; simp at h1
      have hf' : (T.filter fun e => e = Sum.inr false).card = if Sum.inr false ∈ T then 1 else 0 := by
        by_cases h : Sum.inr false ∈ T
        · have : (T.filter fun e => e = Sum.inr false) = {Sum.inr false} := by
            ext x; simp only [mem_filter, mem_singleton]; exact ⟨fun hx => hx.2, fun hx => ⟨hx ▸ h, hx⟩⟩
          rw [this, card_singleton, if_pos h]
        · have : (T.filter fun e => e = Sum.inr false) = ∅ := by
            ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hx heq; exact h (heq ▸ hx)
          rw [this, card_empty, if_neg h]
      have ht' : (T.filter fun e => e = Sum.inr true).card = if Sum.inr true ∈ T then 1 else 0 := by
        by_cases h : Sum.inr true ∈ T
        · have : (T.filter fun e => e = Sum.inr true) = {Sum.inr true} := by
            ext x; simp only [mem_filter, mem_singleton]; exact ⟨fun hx => hx.2, fun hx => ⟨hx ▸ h, hx⟩⟩
          rw [this, card_singleton, if_pos h]
        · have : (T.filter fun e => e = Sum.inr true) = ∅ := by
            ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hx heq; exact h (heq ▸ hx)
          rw [this, card_empty, if_neg h]
      conv_lhs => rw [h1]
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hf', ht']
    rw [hcard (Hf.starAt v)]
    have hf_iff : Sum.inr false ∈ Hf.starAt v ↔ v = sd.x₁ ∨ v = sd.x₂ := by
      rw [Hf.mem_starAt]; simp [Hf, suppressEdge, eq_comm]
    have ht_iff : Sum.inr true ∈ Hf.starAt v ↔ v = sd.y₁ ∨ v = sd.y₂ := by
      rw [Hf.mem_starAt]; simp [Hf, suppressEdge, eq_comm]
    change (S_inl.card + if Sum.inr false ∈ Hf.starAt v then 1 else 0) +
      (if Sum.inr true ∈ Hf.starAt v then 1 else 0) = _
    rw [if_congr hf_iff rfl rfl, if_congr ht_iff rfl rfl]
  have hcard_H : (H.starAt v.1).card = S_old.card +
      (if v = sd.x₁ ∨ v = sd.x₂ then 1 else 0) + (if v = sd.y₁ ∨ v = sd.y₂ then 1 else 0) := by
    have hsplit : H.starAt v.1 = S_old ∪ (H.starAt v.1 ∩ {sd.ex₁, sd.ex₂}) ∪ (H.starAt v.1 ∩ {sd.ey₁, sd.ey₂}) := by
      ext e
      simp only [S_old, mem_union, mem_filter, mem_inter, mem_insert, mem_singleton]
      constructor
      · intro hst
        by_cases hx : e ∈ H.starAt (H.a f)
        · rw [sd.starX] at hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact absurd hst hnotf
          · exact Or.inl (Or.inr ⟨hst, Or.inl rfl⟩)
          · exact Or.inl (Or.inr ⟨hst, Or.inr rfl⟩)
        · by_cases hy : e ∈ H.starAt (H.b f)
          · rw [sd.starY] at hy
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact absurd hst hnotf
            · exact Or.inr ⟨hst, Or.inl rfl⟩
            · exact Or.inr ⟨hst, Or.inr rfl⟩
          · exact Or.inl (Or.inl ⟨hst, hx, hy⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint S_old (H.starAt v.1 ∩ {sd.ex₁, sd.ex₂}) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hx : e ∈ H.starAt (H.a f) := by
        rw [sd.starX]; rcases mem_insert.mp (mem_inter.mp h2).2 with rfl | h2'
        · simp
        · rw [mem_singleton.mp h2']; simp
      exact (mem_filter.mp h1).2.1 hx
    have hd2 : Disjoint (S_old ∪ (H.starAt v.1 ∩ {sd.ex₁, sd.ex₂})) (H.starAt v.1 ∩ {sd.ey₁, sd.ey₂}) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hy : e ∈ H.starAt (H.b f) := by
        rw [sd.starY]; rcases mem_insert.mp (mem_inter.mp h2).2 with rfl | h2'
        · simp
        · rw [mem_singleton.mp h2']; simp
      rcases mem_union.mp h1 with h1' | h1'
      · exact (mem_filter.mp h1').2.2 hy
      · exact Finset.disjoint_left.mp sd.hdisj_xy (mem_inter.mp h1').2 (mem_inter.mp h2).2
    have hX : (H.starAt v.1 ∩ {sd.ex₁, sd.ex₂}).card = if v = sd.x₁ ∨ v = sd.x₂ then 1 else 0 := by
      by_cases h1 : v = sd.x₁
      · have h2 : v ≠ sd.x₂ := h1 ▸ sd.hx12
        have : H.starAt v.1 ∩ {sd.ex₁, sd.ex₂} = {sd.ex₁} := by
          ext e; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hst, he⟩ => he.resolve_right (fun h => h2 (hmem_ex2.mp (h ▸ hst))),
                 fun he => ⟨he ▸ hmem_ex1.mpr h1, Or.inl he⟩⟩
        rw [this, card_singleton, if_pos (Or.inl h1)]
      · by_cases h2 : v = sd.x₂
        · have : H.starAt v.1 ∩ {sd.ex₁, sd.ex₂} = {sd.ex₂} := by
            ext e; simp only [mem_inter, mem_insert, mem_singleton]
            exact ⟨fun ⟨hst, he⟩ => he.resolve_left (fun h => h1 (hmem_ex1.mp (h ▸ hst))),
                   fun he => ⟨he ▸ hmem_ex2.mpr h2, Or.inr he⟩⟩
          rw [this, card_singleton, if_pos (Or.inr h2)]
        · have : H.starAt v.1 ∩ {sd.ex₁, sd.ex₂} = ∅ := by
            ext e; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
            rintro hst (rfl | rfl) <;> [exact h1 (hmem_ex1.mp hst); exact h2 (hmem_ex2.mp hst)]
          rw [this, card_empty, if_neg (by tauto)]
    have hY : (H.starAt v.1 ∩ {sd.ey₁, sd.ey₂}).card = if v = sd.y₁ ∨ v = sd.y₂ then 1 else 0 := by
      by_cases h1 : v = sd.y₁
      · have h2 : v ≠ sd.y₂ := h1 ▸ sd.hy12
        have : H.starAt v.1 ∩ {sd.ey₁, sd.ey₂} = {sd.ey₁} := by
          ext e; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hst, he⟩ => he.resolve_right (fun h => h2 (hmem_ey2.mp (h ▸ hst))),
                 fun he => ⟨he ▸ hmem_ey1.mpr h1, Or.inl he⟩⟩
        rw [this, card_singleton, if_pos (Or.inl h1)]
      · by_cases h2 : v = sd.y₂
        · have : H.starAt v.1 ∩ {sd.ey₁, sd.ey₂} = {sd.ey₂} := by
            ext e; simp only [mem_inter, mem_insert, mem_singleton]
            exact ⟨fun ⟨hst, he⟩ => he.resolve_left (fun h => h1 (hmem_ey1.mp (h ▸ hst))),
                   fun he => ⟨he ▸ hmem_ey2.mpr h2, Or.inr he⟩⟩
          rw [this, card_singleton, if_pos (Or.inr h2)]
        · have : H.starAt v.1 ∩ {sd.ey₁, sd.ey₂} = ∅ := by
            ext e; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
            rintro hst (rfl | rfl) <;> [exact h1 (hmem_ey1.mp hst); exact h2 (hmem_ey2.mp hst)]
          rw [this, card_empty, if_neg (by tauto)]
    conv_lhs => rw [hsplit]
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hX, hY]
  unfold deg
  have h3 := hC v.1; unfold deg at h3
  change (Hf.starAt v).card = 3
  omega

/-- Suppressing an edge `f` in a 3-edge-connected simple cubic graph with NO proper 3-cut
preserves 3-edge-connectivity! -/
lemma suppressEdge_threeEdgeConnected (H : Multigraph V E) (hC : H.Cubic)
    (h3 : H.KEdgeConnected 3) (hno3 : H.NoProperThreeCut)
    (f : E) (sd : SuppressData H f) :
    (suppressEdge H f sd).KEdgeConnected 3 := by
  let Hf := suppressEdge H f sd
  let x := H.a f; let y := H.b f
  intro U hU
  by_contra hlt
  have hle2 : (Hf.cut U).card ≤ 2 := by change ¬ (3 ≤ (Hf.cut U).card) at hlt; omega
  -- Lift `U` to `U' ⊆ V` by placing `x` on the side of `sd.x₁` and `y` on the side of `sd.y₁`!
  let U' : Finset V := Finset.univ.filter fun v =>
    if h : v ≠ x ∧ v ≠ y then ⟨v, h⟩ ∈ U
    else if v = x then sd.x₁ ∈ U
    else sd.y₁ ∈ U
  have hU'_sup : ∀ w : SupV x y, w.1 ∈ U' ↔ w ∈ U := fun w => by
    simp [U', w.2]
  have hxy : x ≠ y := H.loopless f
  have hU'_x : x ∈ U' ↔ sd.x₁ ∈ U := by simp [U']
  have hU'_y : y ∈ U' ↔ sd.y₁ ∈ U := by simp [U', hxy.symm]
  -- Count `H.cut U'` vs `Hf.cut U`:
  -- Every `e ∈ H.cut U'` is either `f`, `ex₂` (only if `Sum.inr false ∈ Hf.cut U`), `ey₂` (only if `Sum.inr true ∈ Hf.cut U`),
  -- or a surviving edge `Sum.inl ⟨e, _⟩ ∈ Hf.cut U`! (`ex₁` and `ey₁` NEVER cross `U'`!)
  have hex1_nc : sd.ex₁ ∉ H.cut U' := by
    simp only [cut, mem_filter, mem_univ, true_and, not_not]
    have hp := sd.hex1_pair
    have ha : H.a sd.ex₁ ∈ ({x, sd.x₁.1} : Finset V) := by rw [← hp]; simp
    have hb : H.b sd.ex₁ ∈ ({x, sd.x₁.1} : Finset V) := by rw [← hp]; simp
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rw [h1, h2]
    · rw [hU'_x, hU'_sup]
    · rw [hU'_sup, hU'_x]
  have hey1_nc : sd.ey₁ ∉ H.cut U' := by
    simp only [cut, mem_filter, mem_univ, true_and, not_not]
    have hp := sd.hey1_pair
    have ha : H.a sd.ey₁ ∈ ({y, sd.y₁.1} : Finset V) := by rw [← hp]; simp
    have hb : H.b sd.ey₁ ∈ ({y, sd.y₁.1} : Finset V) := by rw [← hp]; simp
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rw [h1, h2]
    · rw [hU'_y, hU'_sup]
    · rw [hU'_sup, hU'_y]
  have hex2_iff : sd.ex₂ ∈ H.cut U' ↔ Sum.inr false ∈ Hf.cut U := by
    simp only [cut, mem_filter, mem_univ, true_and, Hf, suppressEdge]
    have hp := sd.hex2_pair
    have hne := H.loopless sd.ex₂
    have ha : H.a sd.ex₂ ∈ ({x, sd.x₂.1} : Finset V) := by rw [← hp]; simp
    have hb : H.b sd.ex₂ ∈ ({x, sd.x₂.1} : Finset V) := by rw [← hp]; simp
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2, hU'_x, hU'_sup]
    · rw [h1, h2, hU'_sup, hU'_x]; tauto
    · exact absurd (h1.trans h2.symm) hne
  have hey2_iff : sd.ey₂ ∈ H.cut U' ↔ Sum.inr true ∈ Hf.cut U := by
    simp only [cut, mem_filter, mem_univ, true_and, Hf, suppressEdge]
    have hp := sd.hey2_pair
    have hne := H.loopless sd.ey₂
    have ha : H.a sd.ey₂ ∈ ({y, sd.y₂.1} : Finset V) := by rw [← hp]; simp
    have hb : H.b sd.ey₂ ∈ ({y, sd.y₂.1} : Finset V) := by rw [← hp]; simp
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2, hU'_y, hU'_sup]
    · rw [h1, h2, hU'_sup, hU'_y]; tauto
    · exact absurd (h1.trans h2.symm) hne
  have hcut_er_le : ((H.cut U').erase f).card ≤ (Hf.cut U).card := by
    let φ (e : E) : SupE H x y :=
      if h : e ∉ H.starAt x ∧ e ∉ H.starAt y then Sum.inl ⟨e, h⟩
      else if e = sd.ex₂ then Sum.inr false else Sum.inr true
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro e he
      obtain ⟨hnef, hec⟩ := mem_erase.mp he
      dsimp only [φ]
      by_cases hnot : e ∉ H.starAt x ∧ e ∉ H.starAt y
      · rw [dif_pos hnot]
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only [Hf, suppressEdge]
        rw [← hU'_sup, ← hU'_sup]; exact (mem_filter.mp hec).2
      · rw [dif_neg hnot]
        by_cases hx2 : e = sd.ex₂
        · rw [if_pos hx2]; exact hex2_iff.mp (hx2 ▸ hec)
        · rw [if_neg hx2]
          have hey2 : e = sd.ey₂ := by
            by_cases hx : e ∈ H.starAt x
            · rw [sd.starX] at hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact absurd rfl hnef
              · exact absurd hec hex1_nc
              · exact absurd rfl hx2
            · have hy : e ∈ H.starAt y := by_contra fun hy => hnot ⟨hx, hy⟩
              rw [sd.starY] at hy; simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              · exact absurd rfl hnef
              · exact absurd hec hey1_nc
              · rfl
          exact hey2_iff.mp (hey2 ▸ hec)
    · intro e₁ h1 e₂ h2 heq
      obtain ⟨hnef1, hec1⟩ := mem_erase.mp h1
      obtain ⟨hnef2, hec2⟩ := mem_erase.mp h2
      dsimp only [φ] at heq
      by_cases hnot1 : e₁ ∉ H.starAt x ∧ e₁ ∉ H.starAt y <;>
        by_cases hnot2 : e₂ ∉ H.starAt x ∧ e₂ ∉ H.starAt y
      · rw [dif_pos hnot1, dif_pos hnot2] at heq
        exact congrArg (fun z : {e : E // e ∉ H.starAt x ∧ e ∉ H.starAt y} => z.1) (Sum.inl.inj heq)
      · rw [dif_pos hnot1, dif_neg hnot2] at heq; split_ifs at heq
      · rw [dif_neg hnot1, dif_pos hnot2] at heq; split_ifs at heq
      · rw [dif_neg hnot1, dif_neg hnot2] at heq
        have hcase : ∀ e, e ≠ f → e ∈ H.cut U' → ¬(e ∉ H.starAt x ∧ e ∉ H.starAt y) →
            e = sd.ex₂ ∨ e = sd.ey₂ := by
          intro e hnef hec hnot
          by_cases hx : e ∈ H.starAt x
          · rw [sd.starX] at hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact absurd rfl hnef
            · exact absurd hec hex1_nc
            · exact Or.inl rfl
          · have hy : e ∈ H.starAt y := by_contra fun hy => hnot ⟨hx, hy⟩
            rw [sd.starY] at hy; simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact absurd rfl hnef
            · exact absurd hec hey1_nc
            · exact Or.inr rfl
        have hc1 := hcase e₁ hnef1 hec1 hnot1
        have hc2 := hcase e₂ hnef2 hec2 hnot2
        have hne_x2y2 : sd.ex₂ ≠ sd.ey₂ := fun h =>
          Finset.disjoint_left.mp sd.hdisj_xy (by simp : sd.ex₂ ∈ ({sd.ex₁, sd.ex₂} : Finset E))
            (by simp [h] : sd.ex₂ ∈ ({sd.ey₁, sd.ey₂} : Finset E))
        rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
        · rfl
        · simp [hne_x2y2.symm] at heq
        · simp [hne_x2y2.symm] at heq
        · rfl
  -- Note `U'` is proper in `H` since `U` is proper in `Hf`:
  have hU'_prop : Proper U' := by
    obtain ⟨w₁, hw₁⟩ := hU.1
    have hex2 : ∃ w₂ : SupV x y, w₂ ∉ U := by
      by_contra! hall; exact hU.2 (eq_univ_iff_forall.mpr hall)
    obtain ⟨w₂, hw₂⟩ := hex2
    exact ⟨⟨w₁.1, (hU'_sup w₁).mpr hw₁⟩, fun hall => hw₂ ((hU'_sup w₂).mp (hall ▸ mem_univ w₂.1))⟩
  have hU'3 := h3 U' hU'_prop
  -- Hence `f ∈ H.cut U'` and `(H.cut U').card = 3`!
  have hf_cut : f ∈ H.cut U' := by
    by_contra hnf
    rw [erase_eq_of_notMem hnf] at hcut_er_le; omega
  have hcutU'3 : (H.cut U').card = 3 := by
    have := card_erase_of_mem hf_cut; omega
  -- Since `f ∈ H.cut U'`, `x` and `y` are on OPPOSITE sides of `U'`, and `x` shares a side with `sd.x₁`
  -- while `y` shares a side with `sd.y₁`, so BOTH `U'` and `U'ᶜ` have cardinality `≥ 2`!
  have hfc := (mem_filter.mp hf_cut).2
  have hU'_ge2 : 2 ≤ U'.card := by
    by_cases hxU : x ∈ U'
    · have hx1U : sd.x₁.1 ∈ U' := (hU'_sup sd.x₁).mpr (hU'_x.mp hxU)
      calc 2 = ({x, sd.x₁.1} : Finset V).card := (card_pair sd.x₁.2.1.symm).symm
        _ ≤ U'.card := card_le_card (by intro v hv; rcases mem_insert.mp hv with rfl | hv; exact hxU; exact mem_singleton.mp hv ▸ hx1U)
    · have hyU : y ∈ U' := by tauto
      have hy1U : sd.y₁.1 ∈ U' := (hU'_sup sd.y₁).mpr (hU'_y.mp hyU)
      calc 2 = ({y, sd.y₁.1} : Finset V).card := (card_pair sd.y₁.2.2.symm).symm
        _ ≤ U'.card := card_le_card (by intro v hv; rcases mem_insert.mp hv with rfl | hv; exact hyU; exact mem_singleton.mp hv ▸ hy1U)
  have hU'c_ge2 : 2 ≤ U'ᶜ.card := by
    by_cases hxU : x ∈ U'
    · have hyU : y ∉ U' := fun h => hfc (iff_of_true hxU h)
      have hy1U : sd.y₁.1 ∉ U' := fun h => hyU (hU'_y.mpr ((hU'_sup sd.y₁).mp h))
      calc 2 = ({y, sd.y₁.1} : Finset V).card := (card_pair sd.y₁.2.2.symm).symm
        _ ≤ U'ᶜ.card := card_le_card (by
          intro v hv; simp only [mem_compl]
          rcases mem_insert.mp hv with rfl | hv; exact hyU; exact mem_singleton.mp hv ▸ hy1U)
    · have hx1U : sd.x₁.1 ∉ U' := fun h => hxU (hU'_x.mpr ((hU'_sup sd.x₁).mp h))
      calc 2 = ({x, sd.x₁.1} : Finset V).card := (card_pair sd.x₁.2.1.symm).symm
        _ ≤ U'ᶜ.card := card_le_card (by
          intro v hv; simp only [mem_compl]
          rcases mem_insert.mp hv with rfl | hv; exact hxU; exact mem_singleton.mp hv ▸ hx1U)
  have h4 := hno3 U' hU'_ge2 hU'c_ge2
  omega

/-- Map an even subgraph `A` of `H` avoiding `f` to an even subgraph of `suppressEdge H f sd`
with the EXACT same `cPlus`! -/
def suppressSubgraph (H : Multigraph V E) (f : E) (sd : SuppressData H f) (A : Finset E) :
    Finset (SupE H (H.a f) (H.b f)) :=
  Finset.univ.filter fun e => match e with
    | Sum.inl e' => e'.1 ∈ A
    | Sum.inr false => sd.ex₁ ∈ A
    | Sum.inr true => sd.ey₁ ∈ A

set_option maxHeartbeats 800000 in
/-- Bijection between `{A ∈ H.cycleSpace | f ∉ A}` and `(suppressEdge H f sd).cycleSpace`,
preserving `cPlus`! -/
theorem sum_suppressEdge_cPlus (H : Multigraph V E) (hC : H.Cubic) (hS : H.Simple)
    (f : E) (sd : SuppressData H f) :
    (suppressEdge H f sd).cycleSpace.card = (H.cycleSpace.filter fun A => f ∉ A).card ∧
    ∑ B ∈ (suppressEdge H f sd).cycleSpace, ((suppressEdge H f sd).cPlus B : ℝ) =
      ∑ A ∈ H.cycleSpace.filter (fun A => f ∉ A), (H.cPlus A : ℝ) := by
  let Hf := suppressEdge H f sd
  let x := H.a f; let y := H.b f
  -- Helper: for `A ∈ H.cycleSpace` with `f ∉ A`, `ex₁ ∈ A ↔ ex₂ ∈ A` and `ey₁ ∈ A ↔ ey₂ ∈ A`!
  have hpair_iff : ∀ A ∈ H.cycleSpace.filter (fun A => f ∉ A),
      (sd.ex₁ ∈ A ↔ sd.ex₂ ∈ A) ∧ (sd.ey₁ ∈ A ↔ sd.ey₂ ∈ A) := by
    intro A hA
    obtain ⟨hAev, hnf⟩ := mem_filter.mp hA
    have hAev' := (mem_filter.mp hAev).2
    have hcard_pair : ∀ (u : V) (e₁ e₂ : E), H.starAt u = {f, e₁, e₂} → e₁ ≠ e₂ →
        (e₁ ∈ A ↔ e₂ ∈ A) := by
      intro u e₁ e₂ hst h12
      have hev := hAev' u
      have hinter : H.starAt u ∩ A = ({e₁, e₂} : Finset E).filter (fun e => e ∈ A) := by
        rw [hst]; ext e; simp only [mem_inter, mem_insert, mem_singleton, mem_filter]
        constructor
        · rintro ⟨rfl | h | h, heA⟩
          · exact absurd heA hnf
          · exact ⟨Or.inl h, heA⟩
          · exact ⟨Or.inr h, heA⟩
        · rintro ⟨h | h, heA⟩ <;> [exact ⟨Or.inr (Or.inl h), heA⟩; exact ⟨Or.inr (Or.inr h), heA⟩]
      rw [hinter] at hev
      by_cases h1 : e₁ ∈ A <;> by_cases h2 : e₂ ∈ A <;> simp [h1, h2] at hev ⊢
      · have : ({e₁, e₂} : Finset E).filter (fun e => e ∈ A) = {e₁} := by
          ext e; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, heA⟩ => h.resolve_right (fun h' => h2 (h' ▸ heA)), fun h => ⟨Or.inl h, h ▸ h1⟩⟩
        rw [this, card_singleton] at hev; exact absurd hev (by decide)
      · have : ({e₁, e₂} : Finset E).filter (fun e => e ∈ A) = {e₂} := by
          ext e; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, heA⟩ => h.resolve_left (fun h' => h1 (h' ▸ heA)), fun h => ⟨Or.inr h, h ▸ h2⟩⟩
        rw [this, card_singleton] at hev; exact absurd hev (by decide)
    exact ⟨hcard_pair x sd.ex₁ sd.ex₂ sd.starX sd.hex12,
           hcard_pair y sd.ey₁ sd.ey₂ sd.starY sd.hey12⟩
  -- Check that `suppressSubgraph` maps into `Hf.cycleSpace`, is bijective, and preserves `cPlus`!
  have hmem_ex1 : ∀ v : SupV x y, sd.ex₁ ∈ H.starAt v.1 ↔ v = sd.x₁ := fun v => by
    rw [H.mem_starAt]; have hp := sd.hex1_pair
    constructor
    · rintro (h | h) <;>
        (have : v.1 ∈ ({x, sd.x₁.1} : Finset V) := by rw [← hp, ← h]; simp
         simp only [mem_insert, mem_singleton] at this; exact Subtype.ext (this.resolve_left v.2.1))
    · rintro rfl; have : sd.x₁.1 ∈ ({H.a sd.ex₁, H.b sd.ex₁} : Finset V) := by rw [hp]; simp
      simp only [mem_insert, mem_singleton] at this; exact this.imp Eq.symm Eq.symm
  have hmem_ex2 : ∀ v : SupV x y, sd.ex₂ ∈ H.starAt v.1 ↔ v = sd.x₂ := fun v => by
    rw [H.mem_starAt]; have hp := sd.hex2_pair
    constructor
    · rintro (h | h) <;>
        (have : v.1 ∈ ({x, sd.x₂.1} : Finset V) := by rw [← hp, ← h]; simp
         simp only [mem_insert, mem_singleton] at this; exact Subtype.ext (this.resolve_left v.2.1))
    · rintro rfl; have : sd.x₂.1 ∈ ({H.a sd.ex₂, H.b sd.ex₂} : Finset V) := by rw [hp]; simp
      simp only [mem_insert, mem_singleton] at this; exact this.imp Eq.symm Eq.symm
  have hmem_ey1 : ∀ v : SupV x y, sd.ey₁ ∈ H.starAt v.1 ↔ v = sd.y₁ := fun v => by
    rw [H.mem_starAt]; have hp := sd.hey1_pair
    constructor
    · rintro (h | h) <;>
        (have : v.1 ∈ ({y, sd.y₁.1} : Finset V) := by rw [← hp, ← h]; simp
         simp only [mem_insert, mem_singleton] at this; exact Subtype.ext (this.resolve_left v.2.2))
    · rintro rfl; have : sd.y₁.1 ∈ ({H.a sd.ey₁, H.b sd.ey₁} : Finset V) := by rw [hp]; simp
      simp only [mem_insert, mem_singleton] at this; exact this.imp Eq.symm Eq.symm
  have hmem_ey2 : ∀ v : SupV x y, sd.ey₂ ∈ H.starAt v.1 ↔ v = sd.y₂ := fun v => by
    rw [H.mem_starAt]; have hp := sd.hey2_pair
    constructor
    · rintro (h | h) <;>
        (have : v.1 ∈ ({y, sd.y₂.1} : Finset V) := by rw [← hp, ← h]; simp
         simp only [mem_insert, mem_singleton] at this; exact Subtype.ext (this.resolve_left v.2.2))
    · rintro rfl; have : sd.y₂.1 ∈ ({H.a sd.ey₂, H.b sd.ey₂} : Finset V) := by rw [hp]; simp
      simp only [mem_insert, mem_singleton] at this; exact this.imp Eq.symm Eq.symm
  have hstar_card : ∀ (A : Finset E), f ∉ A → (sd.ex₁ ∈ A ↔ sd.ex₂ ∈ A) → (sd.ey₁ ∈ A ↔ sd.ey₂ ∈ A) →
      ∀ v : SupV x y, (Hf.starAt v ∩ suppressSubgraph H f sd A).card = (H.starAt v.1 ∩ A).card := by
    intro A hnf hx_iff hy_iff v
    -- Same partition of `starAt` as in `suppressEdge_cubic`, intersected with `A`!
    let B := suppressSubgraph H f sd A
    let S_inl := (Hf.starAt v ∩ B).filter fun e => match e with | Sum.inl _ => true | Sum.inr _ => false
    let S_old := (H.starAt v.1 ∩ A).filter fun e => e ∉ H.starAt x ∧ e ∉ H.starAt y
    have hcard_inl : S_inl.card = S_old.card := by
      refine Finset.card_bij (fun e he => match e with
        | Sum.inl e' => e'.1
        | Sum.inr _ => absurd (by simp [S_inl] at he) id) ?_ ?_ ?_
      · intro e he
        cases e with
        | inr _ => simp [S_inl] at he
        | inl e' =>
          obtain ⟨hst, heB⟩ := mem_inter.mp (mem_filter.mp he).1
          rw [Hf.mem_starAt] at hst
          refine mem_filter.mpr ⟨mem_inter.mpr ⟨(H.mem_starAt _ _).mpr ?_, (mem_filter.mp heB).2⟩, e'.2⟩
          rcases hst with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
      · intro e₁ h1 e₂ h2 heq
        cases e₁ with
        | inr _ => simp [S_inl] at h1
        | inl e₁' =>
          cases e₂ with
          | inr _ => simp [S_inl] at h2
          | inl e₂' => exact congrArg Sum.inl (Subtype.ext heq)
      · intro e he
        obtain ⟨h1, hnot⟩ := mem_filter.mp he
        obtain ⟨hst, heA⟩ := mem_inter.mp h1
        refine ⟨Sum.inl ⟨e, hnot⟩, mem_filter.mpr ⟨mem_inter.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, heA⟩⟩, rfl⟩, rfl⟩
        rw [Hf.mem_starAt]
        rcases (H.mem_starAt v.1 e).mp hst with ha | hb
        · exact Or.inl (Subtype.ext ha)
        · exact Or.inr (Subtype.ext hb)
    have hcard_B : (Hf.starAt v ∩ B).card = S_inl.card +
        (if (v = sd.x₁ ∨ v = sd.x₂) ∧ sd.ex₁ ∈ A then 1 else 0) +
        (if (v = sd.y₁ ∨ v = sd.y₂) ∧ sd.ey₁ ∈ A then 1 else 0) := by
      have h1 : Hf.starAt v ∩ B = S_inl ∪ ((Hf.starAt v ∩ B).filter fun e => e = Sum.inr false) ∪
          ((Hf.starAt v ∩ B).filter fun e => e = Sum.inr true) := by
        ext e; cases e with
        | inl _ => simp [S_inl]
        | inr b => cases b <;> simp [S_inl]
      have hd1 : Disjoint S_inl ((Hf.starAt v ∩ B).filter fun e => e = Sum.inr false) := by
        rw [Finset.disjoint_left]; intro e h1 h2; rw [(mem_filter.mp h2).2] at h1; simp [S_inl] at h1
      have hd2 : Disjoint (S_inl ∪ ((Hf.starAt v ∩ B).filter fun e => e = Sum.inr false))
          ((Hf.starAt v ∩ B).filter fun e => e = Sum.inr true) := by
        rw [Finset.disjoint_left]; intro e h1 h2; rw [(mem_filter.mp h2).2] at h1; simp [S_inl] at h1
      have hf_in : Sum.inr false ∈ Hf.starAt v ∩ B ↔ (v = sd.x₁ ∨ v = sd.x₂) ∧ sd.ex₁ ∈ A := by
        rw [mem_inter, Hf.mem_starAt]
        simp only [B, suppressSubgraph, mem_filter, mem_univ, true_and, Hf, suppressEdge, eq_comm]
      have ht_in : Sum.inr true ∈ Hf.starAt v ∩ B ↔ (v = sd.y₁ ∨ v = sd.y₂) ∧ sd.ey₁ ∈ A := by
        rw [mem_inter, Hf.mem_starAt]
        simp only [B, suppressSubgraph, mem_filter, mem_univ, true_and, Hf, suppressEdge, eq_comm]
      have hf_c : ((Hf.starAt v ∩ B).filter fun e => e = Sum.inr false).card =
          if (v = sd.x₁ ∨ v = sd.x₂) ∧ sd.ex₁ ∈ A then 1 else 0 := by
        by_cases h : (v = sd.x₁ ∨ v = sd.x₂) ∧ sd.ex₁ ∈ A
        · have hm : Sum.inr false ∈ Hf.starAt v ∩ B := hf_in.mpr h
          have : ((Hf.starAt v ∩ B).filter fun e => e = Sum.inr false) = {Sum.inr false} := by
            ext e; simp only [mem_filter, mem_singleton]; exact ⟨fun hx => hx.2, fun hx => ⟨hx ▸ hm, hx⟩⟩
          rw [this, card_singleton, if_pos h]
        · have hnm : Sum.inr false ∉ Hf.starAt v ∩ B := mt hf_in.mp h
          have : ((Hf.starAt v ∩ B).filter fun e => e = Sum.inr false) = ∅ := by
            ext e; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hx heq; exact hnm (heq ▸ hx)
          rw [this, card_empty, if_neg h]
      have ht_c : ((Hf.starAt v ∩ B).filter fun e => e = Sum.inr true).card =
          if (v = sd.y₁ ∨ v = sd.y₂) ∧ sd.ey₁ ∈ A then 1 else 0 := by
        by_cases h : (v = sd.y₁ ∨ v = sd.y₂) ∧ sd.ey₁ ∈ A
        · have hm : Sum.inr true ∈ Hf.starAt v ∩ B := ht_in.mpr h
          have : ((Hf.starAt v ∩ B).filter fun e => e = Sum.inr true) = {Sum.inr true} := by
            ext e; simp only [mem_filter, mem_singleton]; exact ⟨fun hx => hx.2, fun hx => ⟨hx ▸ hm, hx⟩⟩
          rw [this, card_singleton, if_pos h]
        · have hnm : Sum.inr true ∉ Hf.starAt v ∩ B := mt ht_in.mp h
          have : ((Hf.starAt v ∩ B).filter fun e => e = Sum.inr true) = ∅ := by
            ext e; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hx heq; exact hnm (heq ▸ hx)
          rw [this, card_empty, if_neg h]
      conv_lhs => rw [h1]
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hf_c, ht_c]
    have hcard_A : (H.starAt v.1 ∩ A).card = S_old.card +
        (if (v = sd.x₁ ∨ v = sd.x₂) ∧ sd.ex₁ ∈ A then 1 else 0) +
        (if (v = sd.y₁ ∨ v = sd.y₂) ∧ sd.ey₁ ∈ A then 1 else 0) := by
      have h1 : H.starAt v.1 ∩ A = S_old ∪ ((H.starAt v.1 ∩ A) ∩ {sd.ex₁, sd.ex₂}) ∪
          ((H.starAt v.1 ∩ A) ∩ {sd.ey₁, sd.ey₂}) := by
        ext e
        simp only [S_old, mem_union, mem_filter, mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hst, heA⟩
          by_cases hx : e ∈ H.starAt x
          · rw [sd.starX] at hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact absurd heA hnf
            · exact Or.inl (Or.inr ⟨⟨hst, heA⟩, Or.inl rfl⟩)
            · exact Or.inl (Or.inr ⟨⟨hst, heA⟩, Or.inr rfl⟩)
          · by_cases hy : e ∈ H.starAt y
            · rw [sd.starY] at hy; simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              · exact absurd heA hnf
              · exact Or.inr ⟨⟨hst, heA⟩, Or.inl rfl⟩
              · exact Or.inr ⟨⟨hst, heA⟩, Or.inr rfl⟩
            · exact Or.inl (Or.inl ⟨⟨hst, heA⟩, hx, hy⟩)
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd1 : Disjoint S_old ((H.starAt v.1 ∩ A) ∩ {sd.ex₁, sd.ex₂}) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have hx : e ∈ H.starAt x := by
          rw [sd.starX]; rcases mem_insert.mp (mem_inter.mp h2).2 with rfl | h2' <;> [simp; (rw [mem_singleton.mp h2']; simp)]
        exact (mem_filter.mp h1).2.1 hx
      have hd2 : Disjoint (S_old ∪ ((H.starAt v.1 ∩ A) ∩ {sd.ex₁, sd.ex₂}))
          ((H.starAt v.1 ∩ A) ∩ {sd.ey₁, sd.ey₂}) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have hy : e ∈ H.starAt y := by
          rw [sd.starY]; rcases mem_insert.mp (mem_inter.mp h2).2 with rfl | h2' <;> [simp; (rw [mem_singleton.mp h2']; simp)]
        rcases mem_union.mp h1 with h1' | h1'
        · exact (mem_filter.mp h1').2.2 hy
        · exact Finset.disjoint_left.mp sd.hdisj_xy (mem_inter.mp h1').2 (mem_inter.mp h2).2
      have hX : ((H.starAt v.1 ∩ A) ∩ {sd.ex₁, sd.ex₂}).card =
          if (v = sd.x₁ ∨ v = sd.x₂) ∧ sd.ex₁ ∈ A then 1 else 0 := by
        by_cases hA1 : sd.ex₁ ∈ A
        · have hA2 : sd.ex₂ ∈ A := hx_iff.mp hA1
          by_cases h1 : v = sd.x₁
          · have h2 : v ≠ sd.x₂ := h1 ▸ sd.hx12
            have : (H.starAt v.1 ∩ A) ∩ {sd.ex₁, sd.ex₂} = {sd.ex₁} := by
              ext e; simp only [mem_inter, mem_insert, mem_singleton]
              exact ⟨fun ⟨⟨hst, _⟩, he⟩ => he.resolve_right (fun h => h2 ((hmem_ex2 v).mp (h ▸ hst))),
                     fun h => ⟨⟨h ▸ (hmem_ex1 v).mpr h1, h ▸ hA1⟩, Or.inl h⟩⟩
            rw [this, card_singleton, if_pos ⟨Or.inl h1, hA1⟩]
          · by_cases h2 : v = sd.x₂
            · have : (H.starAt v.1 ∩ A) ∩ {sd.ex₁, sd.ex₂} = {sd.ex₂} := by
                ext e; simp only [mem_inter, mem_insert, mem_singleton]
                exact ⟨fun ⟨⟨hst, _⟩, he⟩ => he.resolve_left (fun h => h1 ((hmem_ex1 v).mp (h ▸ hst))),
                       fun h => ⟨⟨h ▸ (hmem_ex2 v).mpr h2, h ▸ hA2⟩, Or.inr h⟩⟩
              rw [this, card_singleton, if_pos ⟨Or.inr h2, hA1⟩]
            · have : (H.starAt v.1 ∩ A) ∩ {sd.ex₁, sd.ex₂} = ∅ := by
                ext e; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
                rintro ⟨hst, _⟩ (rfl | rfl) <;> [exact h1 ((hmem_ex1 v).mp hst); exact h2 ((hmem_ex2 v).mp hst)]
              rw [this, card_empty, if_neg (by tauto)]
        · have hA2 : sd.ex₂ ∉ A := fun h => hA1 (hx_iff.mpr h)
          have : (H.starAt v.1 ∩ A) ∩ {sd.ex₁, sd.ex₂} = ∅ := by
            ext e; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
            rintro ⟨_, heA⟩ (rfl | rfl) <;> [exact hA1 heA; exact hA2 heA]
          rw [this, card_empty, if_neg (by tauto)]
      have hY : ((H.starAt v.1 ∩ A) ∩ {sd.ey₁, sd.ey₂}).card =
          if (v = sd.y₁ ∨ v = sd.y₂) ∧ sd.ey₁ ∈ A then 1 else 0 := by
        by_cases hA1 : sd.ey₁ ∈ A
        · have hA2 : sd.ey₂ ∈ A := hy_iff.mp hA1
          by_cases h1 : v = sd.y₁
          · have h2 : v ≠ sd.y₂ := h1 ▸ sd.hy12
            have : (H.starAt v.1 ∩ A) ∩ {sd.ey₁, sd.ey₂} = {sd.ey₁} := by
              ext e; simp only [mem_inter, mem_insert, mem_singleton]
              exact ⟨fun ⟨⟨hst, _⟩, he⟩ => he.resolve_right (fun h => h2 ((hmem_ey2 v).mp (h ▸ hst))),
                     fun h => ⟨⟨h ▸ (hmem_ey1 v).mpr h1, h ▸ hA1⟩, Or.inl h⟩⟩
            rw [this, card_singleton, if_pos ⟨Or.inl h1, hA1⟩]
          · by_cases h2 : v = sd.y₂
            · have : (H.starAt v.1 ∩ A) ∩ {sd.ey₁, sd.ey₂} = {sd.ey₂} := by
                ext e; simp only [mem_inter, mem_insert, mem_singleton]
                exact ⟨fun ⟨⟨hst, _⟩, he⟩ => he.resolve_left (fun h => h1 ((hmem_ey1 v).mp (h ▸ hst))),
                       fun h => ⟨⟨h ▸ (hmem_ey2 v).mpr h2, h ▸ hA2⟩, Or.inr h⟩⟩
              rw [this, card_singleton, if_pos ⟨Or.inr h2, hA1⟩]
            · have : (H.starAt v.1 ∩ A) ∩ {sd.ey₁, sd.ey₂} = ∅ := by
                ext e; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
                rintro ⟨hst, _⟩ (rfl | rfl) <;> [exact h1 ((hmem_ey1 v).mp hst); exact h2 ((hmem_ey2 v).mp hst)]
              rw [this, card_empty, if_neg (by tauto)]
        · have hA2 : sd.ey₂ ∉ A := fun h => hA1 (hy_iff.mpr h)
          have : (H.starAt v.1 ∩ A) ∩ {sd.ey₁, sd.ey₂} = ∅ := by
            ext e; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
            rintro ⟨_, heA⟩ (rfl | rfl) <;> [exact hA1 heA; exact hA2 heA]
          rw [this, card_empty, if_neg (by tauto)]
      conv_lhs => rw [h1]
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hX, hY]
    change (Hf.starAt v ∩ B).card = (H.starAt v.1 ∩ A).card
    rw [hcard_B, hcard_A, hcard_inl]
  -- Prove `Hf.cPlus (suppressSubgraph H f sd A) = H.cPlus A` for `A ∈ H.cycleSpace.filter (f ∉ ·)`!
  have hcPlus_eq : ∀ A ∈ H.cycleSpace.filter (fun A => f ∉ A),
      Hf.cPlus (suppressSubgraph H f sd A) = H.cPlus A := by
    intro A hA
    obtain ⟨hAev, hnf⟩ := mem_filter.mp hA
    obtain ⟨hx_iff, hy_iff⟩ := hpair_iff A hA
    let B := suppressSubgraph H f sd A
    -- Helper: reachability on `SupV x y` is IDENTICAL in `(Hf, B)` and `(H, A)`!
    have hpair_step : ∀ (u : V) (w : SupV x y) (e : E),
        ({H.a e, H.b e} : Finset V) = {u, w.1} → e ∈ A → H.adjIn A u w.1 := by
      intro u w e hp heA
      have hne := H.loopless e
      have ha : H.a e ∈ ({u, w.1} : Finset V) := by rw [← hp]; simp
      have hb : H.b e ∈ ({u, w.1} : Finset V) := by rw [← hp]; simp
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with h1 | h1 <;> rcases hb with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact ⟨e, heA, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨e, heA, Or.inr ⟨h1, h2⟩⟩
      · exact absurd (h1.trans h2.symm) hne
    have hreach_iff : ∀ u v : SupV x y, Hf.reach B u v ↔ H.reach A u.1 v.1 := by
      intro u v
      constructor
      · intro hr
        induction hr with
        | refl => exact H.reach_refl A u.1
        | @tail p q _ hpq ih =>
          refine H.reach_trans ih ?_
          rcases hpq with ⟨e, heB, hpair⟩
          cases e with
          | inl e' =>
            have heA : e'.1 ∈ A := (mem_filter.mp heB).2
            refine Relation.ReflTransGen.single ⟨e'.1, heA, ?_⟩
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
          | inr b =>
            cases b
            · have h1 : sd.ex₁ ∈ A := (mem_filter.mp heB).2
              have h2 : sd.ex₂ ∈ A := hx_iff.mp h1
              have hr1 := Relation.ReflTransGen.single (hpair_step x sd.x₁ sd.ex₁ sd.hex1_pair h1)
              have hr2 := Relation.ReflTransGen.single (hpair_step x sd.x₂ sd.ex₂ sd.hex2_pair h2)
              dsimp only [Hf, suppressEdge] at hpair
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact H.reach_trans (H.reach_symm hr1) hr2
              · exact H.reach_trans (H.reach_symm hr2) hr1
            · have h1 : sd.ey₁ ∈ A := (mem_filter.mp heB).2
              have h2 : sd.ey₂ ∈ A := hy_iff.mp h1
              have hr1 := Relation.ReflTransGen.single (hpair_step y sd.y₁ sd.ey₁ sd.hey1_pair h1)
              have hr2 := Relation.ReflTransGen.single (hpair_step y sd.y₂ sd.ey₂ sd.hey2_pair h2)
              dsimp only [Hf, suppressEdge] at hpair
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact H.reach_trans (H.reach_symm hr1) hr2
              · exact H.reach_trans (H.reach_symm hr2) hr1
      · intro hr
        -- Track reachability in `Hf` for every vertex `z` visited by the `H`-walk from `u.1`:
        -- if `z = x`, `u` reaches `sd.x₁`; if `z = y`, `u` reaches `sd.y₁`; else `u` reaches `⟨z, _⟩`!
        suffices ∀ z : V, H.reach A u.1 z →
            (z = x → Hf.reach B u sd.x₁) ∧
            (z = y → Hf.reach B u sd.y₁) ∧
            (∀ hz : z ≠ x ∧ z ≠ y, Hf.reach B u ⟨z, hz⟩) from (this v.1 hr).2.2 v.2
        intro z hrz
        induction hrz with
        | refl =>
          exact ⟨fun h => absurd h u.2.1, fun h => absurd h u.2.2, fun _ => Hf.reach_refl B u⟩
        | @tail p q _ hpq ih =>
          rcases hpq with ⟨e, heA, hpair⟩
          have hnef : e ≠ f := fun h => hnf (h ▸ heA)
          by_cases hnot : e ∉ H.starAt x ∧ e ∉ H.starAt y
          · have hp_ok : p ≠ x ∧ p ≠ y := by
              rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact ⟨fun h => hnot.1 ((H.mem_starAt _ _).mpr (Or.inl h)),
                       fun h => hnot.2 ((H.mem_starAt _ _).mpr (Or.inl h))⟩
              · exact ⟨fun h => hnot.1 ((H.mem_starAt _ _).mpr (Or.inr h)),
                       fun h => hnot.2 ((H.mem_starAt _ _).mpr (Or.inr h))⟩
            have hq_ok : q ≠ x ∧ q ≠ y := by
              rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact ⟨fun h => hnot.1 ((H.mem_starAt _ _).mpr (Or.inr h)),
                       fun h => hnot.2 ((H.mem_starAt _ _).mpr (Or.inr h))⟩
              · exact ⟨fun h => hnot.1 ((H.mem_starAt _ _).mpr (Or.inl h)),
                       fun h => hnot.2 ((H.mem_starAt _ _).mpr (Or.inl h))⟩
            refine ⟨fun h => absurd h hq_ok.1, fun h => absurd h hq_ok.2, fun hq => ?_⟩
            refine Hf.reach_trans (ih.2.2 hp_ok) (Relation.ReflTransGen.single ⟨Sum.inl ⟨e, hnot⟩,
              mem_filter.mpr ⟨mem_univ _, heA⟩, ?_⟩)
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
            · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
          · -- `e ∈ {ex₁, ex₂, ey₁, ey₂}`!
            have hstep_edge : ∀ (u₀ : V) (w₁ w₂ : SupV x y) (e₀ : E),
                ({H.a e₀, H.b e₀} : Finset V) = {u₀, w₂.1} →
                Hf.reach B w₁ w₂ →
                (u₀ = x → w₁ = sd.x₁) → (u₀ = y → w₁ = sd.y₁) →
                (u₀ = x ∨ u₀ = y) →
                (p = u₀ ∧ q = w₂.1 ∨ p = w₂.1 ∧ q = u₀) →
                (q = x → Hf.reach B u sd.x₁) ∧ (q = y → Hf.reach B u sd.y₁) ∧
                (∀ hq : q ≠ x ∧ q ≠ y, Hf.reach B u ⟨q, hq⟩) := by
              intro u₀ w₁ w₂ e₀ _ hr12 hwx hwy hu0 hpq'
              rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · refine ⟨fun h => absurd h w₂.2.1, fun h => absurd h w₂.2.2, fun _ => ?_⟩
                rcases hu0 with rfl | rfl
                · exact Hf.reach_trans (hwx rfl ▸ ih.1 rfl) hr12
                · exact Hf.reach_trans (hwy rfl ▸ ih.2.1 rfl) hr12
              · have hu_r : Hf.reach B u w₁ := Hf.reach_trans (ih.2.2 w₂.2) (Hf.reach_symm hr12)
                rcases hu0 with rfl | rfl
                · refine ⟨fun _ => hwx rfl ▸ hu_r, fun h => absurd h (H.loopless f), fun h => absurd rfl h.1⟩
                · refine ⟨fun h => absurd h (H.loopless f).symm, fun _ => hwy rfl ▸ hu_r, fun h => absurd rfl h.2⟩
            have hpair_pq : ∀ (u₀ v₀ : V), ({H.a e, H.b e} : Finset V) = {u₀, v₀} →
                (p = u₀ ∧ q = v₀) ∨ (p = v₀ ∧ q = u₀) := by
              intro u₀ v₀ hp
              have hne := H.loopless e
              have ha : H.a e ∈ ({u₀, v₀} : Finset V) := by rw [← hp]; simp
              have hb : H.b e ∈ ({u₀, v₀} : Finset V) := by rw [← hp]; simp
              simp only [mem_insert, mem_singleton] at ha hb
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases ha with h1 | h1 <;> rcases hb with h2 | h2
              · exact absurd (h1.trans h2.symm) hne
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h2⟩
              · exact absurd (h1.trans h2.symm) hne
              · exact absurd (h1.trans h2.symm) hne
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩
              · exact absurd (h1.trans h2.symm) hne
            by_cases hx : e ∈ H.starAt x
            · rw [sd.starX] at hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact absurd rfl hnef
              · exact hstep_edge x sd.x₁ sd.x₁ sd.ex₁ sd.hex1_pair (Hf.reach_refl B _)
                  (fun _ => rfl) (fun h => absurd h (H.loopless f)) (Or.inl rfl) (hpair_pq _ _ sd.hex1_pair)
              · have hB_f : Sum.inr false ∈ B := mem_filter.mpr ⟨mem_univ _, hx_iff.mpr heA⟩
                exact hstep_edge x sd.x₁ sd.x₂ sd.ex₂ sd.hex2_pair
                  (Relation.ReflTransGen.single ⟨Sum.inr false, hB_f, Or.inl ⟨rfl, rfl⟩⟩)
                  (fun _ => rfl) (fun h => absurd h (H.loopless f)) (Or.inl rfl) (hpair_pq _ _ sd.hex2_pair)
            · have hy : e ∈ H.starAt y := by tauto
              rw [sd.starY] at hy; simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              · exact absurd rfl hnef
              · exact hstep_edge y sd.y₁ sd.y₁ sd.ey₁ sd.hey1_pair (Hf.reach_refl B _)
                  (fun h => absurd h (H.loopless f).symm) (fun _ => rfl) (Or.inr rfl) (hpair_pq _ _ sd.hey1_pair)
              · have hB_t : Sum.inr true ∈ B := mem_filter.mpr ⟨mem_univ _, hy_iff.mpr heA⟩
                exact hstep_edge y sd.y₁ sd.y₂ sd.ey₂ sd.hey2_pair
                  (Relation.ReflTransGen.single ⟨Sum.inr true, hB_t, Or.inl ⟨rfl, rfl⟩⟩)
                  (fun h => absurd h (H.loopless f).symm) (fun _ => rfl) (Or.inr rfl) (hpair_pq _ _ sd.hey2_pair)
    -- Now `Hf.nonemptyComps B` bijects with `H.nonemptyComps A` via `w ↦ w.1`!
    unfold cPlus
    let φ : Hf.Comp B → H.Comp A :=
      Quotient.lift (fun w => Quotient.mk (H.compSetoid A) w.1)
        (fun _ _ h => Quotient.sound ((hreach_iff _ _).mp h))
    have hφ_inj : Function.Injective φ := by
      intro c₁ c₂ h
      obtain ⟨w₁, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨w₂, rfl⟩ := Quotient.exists_rep c₂
      exact Quotient.sound ((hreach_iff w₁ w₂).mpr (Quotient.exact h))
    refine Finset.card_bij (fun c _ => φ c) ?_ (fun _ _ _ _ h => hφ_inj h) ?_
    · intro c hc
      rcases (mem_filter.mp hc).2 with ⟨e, heB, rfl⟩
      cases e with
      | inl e' =>
        exact mem_filter.mpr ⟨mem_univ _, e'.1, (mem_filter.mp heB).2, rfl⟩
      | inr b =>
        cases b
        · have h1 : sd.ex₁ ∈ A := (mem_filter.mp heB).2
          have hr := Relation.ReflTransGen.single (hpair_step x sd.x₁ sd.ex₁ sd.hex1_pair h1)
          have hax : H.reach A (H.a sd.ex₁) sd.x₁.1 := by
            have ha : H.a sd.ex₁ ∈ ({x, sd.x₁.1} : Finset V) := by rw [← sd.hex1_pair]; simp
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with h | h <;> [exact h ▸ hr; exact h ▸ H.reach_refl A _]
          exact mem_filter.mpr ⟨mem_univ _, sd.ex₁, h1, Quotient.sound hax⟩
        · have h1 : sd.ey₁ ∈ A := (mem_filter.mp heB).2
          have hr := Relation.ReflTransGen.single (hpair_step y sd.y₁ sd.ey₁ sd.hey1_pair h1)
          have hay : H.reach A (H.a sd.ey₁) sd.y₁.1 := by
            have ha : H.a sd.ey₁ ∈ ({y, sd.y₁.1} : Finset V) := by rw [← sd.hey1_pair]; simp
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with h | h <;> [exact h ▸ hr; exact h ▸ H.reach_refl A _]
          exact mem_filter.mpr ⟨mem_univ _, sd.ey₁, h1, Quotient.sound hay⟩
    · intro d hd
      rcases (mem_filter.mp hd).2 with ⟨e, heA, rfl⟩
      have hnef : e ≠ f := fun h => hnf (h ▸ heA)
      by_cases hnot : e ∉ H.starAt x ∧ e ∉ H.starAt y
      · refine ⟨Quotient.mk (Hf.compSetoid B) (Hf.a (Sum.inl ⟨e, hnot⟩)),
          mem_filter.mpr ⟨mem_univ _, Sum.inl ⟨e, hnot⟩, mem_filter.mpr ⟨mem_univ _, heA⟩, rfl⟩, rfl⟩
      · by_cases hx : e ∈ H.starAt x
        · rw [sd.starX] at hx; simp only [mem_insert, mem_singleton] at hx
          have h1 : sd.ex₁ ∈ A := by
            rcases hx with rfl | rfl | rfl
            · exact absurd rfl hnef
            · exact heA
            · exact hx_iff.mpr heA
          have hB_f : Sum.inr false ∈ B := mem_filter.mpr ⟨mem_univ _, h1⟩
          refine ⟨Quotient.mk (Hf.compSetoid B) sd.x₁,
            mem_filter.mpr ⟨mem_univ _, Sum.inr false, hB_f, rfl⟩, ?_⟩
          apply Quotient.sound
          have hr1 := Relation.ReflTransGen.single (hpair_step x sd.x₁ sd.ex₁ sd.hex1_pair h1)
          rcases hx with rfl | rfl | rfl
          · exact absurd rfl hnef
          · have ha : H.a sd.ex₁ ∈ ({x, sd.x₁.1} : Finset V) := by rw [← sd.hex1_pair]; simp
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with h | h <;> [exact h ▸ H.reach_symm hr1; exact h ▸ H.reach_refl A _]
          · have hr2 := Relation.ReflTransGen.single (hpair_step x sd.x₂ sd.ex₂ sd.hex2_pair heA)
            have ha : H.a sd.ex₂ ∈ ({x, sd.x₂.1} : Finset V) := by rw [← sd.hex2_pair]; simp
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with h | h
            · exact h ▸ H.reach_symm hr1
            · exact h ▸ H.reach_trans (H.reach_symm hr1) hr2
        · have hy : e ∈ H.starAt y := by tauto
          rw [sd.starY] at hy; simp only [mem_insert, mem_singleton] at hy
          have h1 : sd.ey₁ ∈ A := by
            rcases hy with rfl | rfl | rfl
            · exact absurd rfl hnef
            · exact heA
            · exact hy_iff.mpr heA
          have hB_t : Sum.inr true ∈ B := mem_filter.mpr ⟨mem_univ _, h1⟩
          refine ⟨Quotient.mk (Hf.compSetoid B) sd.y₁,
            mem_filter.mpr ⟨mem_univ _, Sum.inr true, hB_t, rfl⟩, ?_⟩
          apply Quotient.sound
          have hr1 := Relation.ReflTransGen.single (hpair_step y sd.y₁ sd.ey₁ sd.hey1_pair h1)
          rcases hy with rfl | rfl | rfl
          · exact absurd rfl hnef
          · have ha : H.a sd.ey₁ ∈ ({y, sd.y₁.1} : Finset V) := by rw [← sd.hey1_pair]; simp
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with h | h <;> [exact h ▸ H.reach_symm hr1; exact h ▸ H.reach_refl A _]
          · have hr2 := Relation.ReflTransGen.single (hpair_step y sd.y₂ sd.ey₂ sd.hey2_pair heA)
            have ha : H.a sd.ey₂ ∈ ({y, sd.y₂.1} : Finset V) := by rw [← sd.hey2_pair]; simp
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with h | h
            · exact h ▸ H.reach_symm hr1
            · exact h ▸ H.reach_trans (H.reach_symm hr1) hr2
  -- Check bijectivity of `suppressSubgraph` between `H.cycleSpace.filter (f ∉ ·)` and `Hf.cycleSpace`!
  have hmaps : ∀ A ∈ H.cycleSpace.filter (fun A => f ∉ A), suppressSubgraph H f sd A ∈ Hf.cycleSpace := by
    intro A hA
    obtain ⟨hx_iff, hy_iff⟩ := hpair_iff A hA
    refine mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩
    rw [hstar_card A (mem_filter.mp hA).2 hx_iff hy_iff v]
    exact (mem_filter.mp (mem_filter.mp hA).1).2 v.1
  have hinj : ∀ A₁ ∈ H.cycleSpace.filter (fun A => f ∉ A), ∀ A₂ ∈ H.cycleSpace.filter (fun A => f ∉ A),
      suppressSubgraph H f sd A₁ = suppressSubgraph H f sd A₂ → A₁ = A₂ := by
    intro A₁ h1 A₂ h2 heq
    obtain ⟨hx1, hy1⟩ := hpair_iff A₁ h1
    obtain ⟨hx2, hy2⟩ := hpair_iff A₂ h2
    ext e
    by_cases hnot : e ∉ H.starAt x ∧ e ∉ H.starAt y
    · have := congrArg (fun S => Sum.inl ⟨e, hnot⟩ ∈ S) heq
      simpa [suppressSubgraph] using this
    · by_cases hx : e ∈ H.starAt x
      · rw [sd.starX] at hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact iff_of_false (mem_filter.mp h1).2 (mem_filter.mp h2).2
        · have := congrArg (fun S => Sum.inr false ∈ S) heq; simpa [suppressSubgraph] using this
        · rw [← hx1, ← hx2]
          have := congrArg (fun S => Sum.inr false ∈ S) heq; simpa [suppressSubgraph] using this
      · have hy : e ∈ H.starAt y := by tauto
        rw [sd.starY] at hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact iff_of_false (mem_filter.mp h1).2 (mem_filter.mp h2).2
        · have := congrArg (fun S => Sum.inr true ∈ S) heq; simpa [suppressSubgraph] using this
        · rw [← hy1, ← hy2]
          have := congrArg (fun S => Sum.inr true ∈ S) heq; simpa [suppressSubgraph] using this
  have hsurj : ∀ B ∈ Hf.cycleSpace, ∃ A ∈ H.cycleSpace.filter (fun A => f ∉ A),
      suppressSubgraph H f sd A = B := by
    intro B hB
    let A : Finset E := Finset.univ.filter fun e =>
      if h : e ∉ H.starAt x ∧ e ∉ H.starAt y then Sum.inl ⟨e, h⟩ ∈ B
      else if e = sd.ex₁ ∨ e = sd.ex₂ then Sum.inr false ∈ B
      else if e = sd.ey₁ ∨ e = sd.ey₂ then Sum.inr true ∈ B
      else False
    have hnf : f ∉ A := by
      have hfx : f ∈ H.starAt x := (H.mem_starAt x f).mpr (Or.inl rfl)
      simp [A, hfx, sd.hf_ne_ex1, sd.hf_ne_ex2, sd.hf_ne_ey1, sd.hf_ne_ey2]
    have hx_iff : sd.ex₁ ∈ A ↔ sd.ex₂ ∈ A := by
      have h1 : sd.ex₁ ∈ H.starAt x := by rw [sd.starX]; simp
      have h2 : sd.ex₂ ∈ H.starAt x := by rw [sd.starX]; simp
      simp [A, h1, h2]
    have hy_iff : sd.ey₁ ∈ A ↔ sd.ey₂ ∈ A := by
      have h1 : sd.ey₁ ∈ H.starAt y := by rw [sd.starY]; simp
      have h2 : sd.ey₂ ∈ H.starAt y := by rw [sd.starY]; simp
      have hne1 : sd.ey₁ ≠ sd.ex₁ ∧ sd.ey₁ ≠ sd.ex₂ :=
        ⟨fun h => Finset.disjoint_left.mp sd.hdisj_xy (by simp [h] : sd.ey₁ ∈ ({sd.ex₁, sd.ex₂} : Finset E)) (by simp),
         fun h => Finset.disjoint_left.mp sd.hdisj_xy (by simp [h] : sd.ey₁ ∈ ({sd.ex₁, sd.ex₂} : Finset E)) (by simp)⟩
      have hne2 : sd.ey₂ ≠ sd.ex₁ ∧ sd.ey₂ ≠ sd.ex₂ :=
        ⟨fun h => Finset.disjoint_left.mp sd.hdisj_xy (by simp [h] : sd.ey₂ ∈ ({sd.ex₁, sd.ex₂} : Finset E)) (by simp),
         fun h => Finset.disjoint_left.mp sd.hdisj_xy (by simp [h] : sd.ey₂ ∈ ({sd.ex₁, sd.ex₂} : Finset E)) (by simp)⟩
      simp [A, h1, h2, hne1.1, hne1.2, hne2.1, hne2.2]
    have hAB : suppressSubgraph H f sd A = B := by
      ext e; cases e with
      | inl e' =>
        simp only [suppressSubgraph, A, mem_filter, mem_univ, true_and]
        rw [dif_pos e'.2]
      | inr b =>
        cases b
        · have h1 : sd.ex₁ ∈ H.starAt x := by rw [sd.starX]; simp
          simp [suppressSubgraph, A, h1]
        · have h1 : sd.ey₁ ∈ H.starAt y := by rw [sd.starY]; simp
          have hne1 : sd.ey₁ ≠ sd.ex₁ ∧ sd.ey₁ ≠ sd.ex₂ :=
            ⟨fun h => Finset.disjoint_left.mp sd.hdisj_xy (by simp [h] : sd.ey₁ ∈ ({sd.ex₁, sd.ex₂} : Finset E)) (by simp),
             fun h => Finset.disjoint_left.mp sd.hdisj_xy (by simp [h] : sd.ey₁ ∈ ({sd.ex₁, sd.ex₂} : Finset E)) (by simp)⟩
          simp [suppressSubgraph, A, h1, hne1.1, hne1.2]
    have hAev : H.EvenSubgraph A := by
      intro v
      by_cases hv : v ≠ x ∧ v ≠ y
      · rw [← hstar_card A hnf hx_iff hy_iff ⟨v, hv⟩, hAB]
        exact (mem_filter.mp hB).2 ⟨v, hv⟩
      · have hxy : v = x ∨ v = y := by tauto
        rcases hxy with rfl | rfl
        · have hinter : H.starAt x ∩ A = if sd.ex₁ ∈ A then {sd.ex₁, sd.ex₂} else ∅ := by
            change H.starAt (H.a f) ∩ A = _
            ext e
            by_cases h1 : sd.ex₁ ∈ A
            · simp only [h1, ↓reduceIte, mem_inter, sd.starX, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, heA⟩
                · exact absurd heA hnf
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), h1⟩
                · exact ⟨Or.inr (Or.inr rfl), hx_iff.mp h1⟩
            · simp only [h1, ↓reduceIte, mem_inter, sd.starX, mem_insert, mem_singleton,
                notMem_empty, iff_false, not_and]
              rintro (rfl | rfl | rfl) heA
              · exact hnf heA
              · exact h1 heA
              · exact h1 (hx_iff.mpr heA)
          rw [hinter]; split_ifs
          · rw [card_pair sd.hex12]; exact even_two
          · rw [card_empty]; exact Even.zero
        · have hinter : H.starAt y ∩ A = if sd.ey₁ ∈ A then {sd.ey₁, sd.ey₂} else ∅ := by
            change H.starAt (H.b f) ∩ A = _
            ext e
            by_cases h1 : sd.ey₁ ∈ A
            · simp only [h1, ↓reduceIte, mem_inter, sd.starY, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, heA⟩
                · exact absurd heA hnf
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), h1⟩
                · exact ⟨Or.inr (Or.inr rfl), hy_iff.mp h1⟩
            · simp only [h1, ↓reduceIte, mem_inter, sd.starY, mem_insert, mem_singleton,
                notMem_empty, iff_false, not_and]
              rintro (rfl | rfl | rfl) heA
              · exact hnf heA
              · exact h1 heA
              · exact h1 (hy_iff.mpr heA)
          rw [hinter]; split_ifs
          · rw [card_pair sd.hey12]; exact even_two
          · rw [card_empty]; exact Even.zero
    exact ⟨A, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hAev⟩, hnf⟩, hAB⟩
  constructor
  · exact (Finset.card_bij (fun A _ => suppressSubgraph H f sd A) hmaps hinj
      (fun B hB => let ⟨A, hA, hEq⟩ := hsurj B hB; ⟨A, hA, hEq⟩)).symm
  · refine (Finset.sum_bij (fun A _ => suppressSubgraph H f sd A) hmaps hinj
      (fun B hB => let ⟨A, hA, hEq⟩ := hsurj B hB; ⟨A, hA, hEq⟩) ?_).symm
    intro A hA; exact_mod_cast (hcPlus_eq A hA).symm

end SuppressEdge

/-! ## Section 4: Exterior Connectivity and Exact Short-Cycle Loss Bound (`4 ≤ k ≤ 8`) -/

section ShortCycleC0

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- For a shortest circuit `B` of length `4 ≤ k ≤ 8` in a simple 3-edge-connected cubic graph
with no proper 3- or 4-cut, the exterior `B.vertsᶜ` is nonempty and connected! -/
lemma exterior_connected_of_short_cycle (H : Multigraph V E) (hC : H.Cubic) (hS : H.Simple)
    (h3 : H.KEdgeConnected 3) (hno3 : H.NoProperThreeCut) (hno4 : H.NoProperFourCut)
    {k : ℕ} (hk4 : 4 ≤ k) (hk8 : k ≤ 8) (B : Circuit H k) (hmin : H.HasNoCycleBelow k) :
    B.vertsᶜ.Nonempty ∧ ∀ u ∈ B.vertsᶜ, ∀ v ∈ B.vertsᶜ, H.reach (H.inside B.vertsᶜ) u v := by
  have hch : H.inside B.verts = B.edges :=
    chordless_of_hasNoCycleBelow hS B (fun m hm3 hmlt => hmin m hm3 (by omega))
  have hcut_k : (H.cut B.verts).card = k := card_cut_circuit_of_chordless hC hS B hch
  have hR_ne : B.vertsᶜ.Nonempty := by
    by_contra h
    have h0 : B.vertsᶜ = ∅ := not_nonempty_iff_eq_empty.mp h
    have hu : B.verts = Finset.univ := by simpa using congrArg Compl.compl h0
    rw [hu, H.cut_univ, card_empty] at hcut_k; omega
  refine ⟨hR_ne, fun u hu v hv => ?_⟩
  by_contra hnr
  let X : Finset V := B.vertsᶜ.filter fun w => H.reach (H.inside B.vertsᶜ) u w
  let Y : Finset V := B.vertsᶜ \ X
  have hXne : X.Nonempty := ⟨u, mem_filter.mpr ⟨hu, H.reach_refl _ u⟩⟩
  have hYne : Y.Nonempty := ⟨v, mem_sdiff.mpr ⟨hv, fun h => hnr (mem_filter.mp h).2⟩⟩
  have hcut_sub : ∀ Z : Finset V, Z ⊆ B.vertsᶜ → (∀ a ∈ Z, ∀ b ∈ B.vertsᶜ \ Z, ¬ H.adjIn (H.inside B.vertsᶜ) a b) →
      H.cut Z ⊆ H.cut B.verts := by
    intro Z hZsub hno e he
    have hc := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hsame
    -- One endpoint is in `Z ⊆ B.vertsᶜ`, so both are in `B.vertsᶜ`!
    have hboth : H.a e ∈ B.vertsᶜ ∧ H.b e ∈ B.vertsᶜ := by
      have h1 : H.a e ∈ Z ∨ H.b e ∈ Z := by tauto
      rcases h1 with haZ | hbZ
      · have ha : H.a e ∈ B.vertsᶜ := hZsub haZ
        exact ⟨ha, mem_compl.mpr fun hb => (mem_compl.mp ha) (hsame.mpr hb)⟩
      · have hb : H.b e ∈ B.vertsᶜ := hZsub hbZ
        exact ⟨mem_compl.mpr fun ha => (mem_compl.mp hb) (hsame.mp ha), hb⟩
    have hins : e ∈ H.inside B.vertsᶜ := mem_filter.mpr ⟨mem_univ _, hboth⟩
    by_cases haZ : H.a e ∈ Z
    · have hbZ : H.b e ∉ Z := fun hb => hc (iff_of_true haZ hb)
      exact hno (H.a e) haZ (H.b e) (mem_sdiff.mpr ⟨hboth.2, hbZ⟩) ⟨e, hins, Or.inl ⟨rfl, rfl⟩⟩
    · have hbZ : H.b e ∈ Z := by tauto
      exact hno (H.b e) hbZ (H.a e) (mem_sdiff.mpr ⟨hboth.1, haZ⟩) ⟨e, hins, Or.inr ⟨rfl, rfl⟩⟩
  have hcutX_sub : H.cut X ⊆ H.cut B.verts := hcut_sub X (filter_subset _ _) fun a ha b hb hadj =>
    (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,
      H.reach_trans (mem_filter.mp ha).2 (Relation.ReflTransGen.single hadj)⟩)
  have hcutY_sub : H.cut Y ⊆ H.cut B.verts := hcut_sub Y sdiff_subset fun a ha b hb hadj => by
    have hbX : b ∈ X := by
      have hbR := (mem_sdiff.mp hb).1
      have hbnY := (mem_sdiff.mp hb).2
      by_contra hnbX; exact hbnY (mem_sdiff.mpr ⟨hbR, hnbX⟩)
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,
      H.reach_trans (mem_filter.mp hbX).2 (Relation.ReflTransGen.single (H.adjIn_symm hadj))⟩)
  have hdisj : Disjoint (H.cut X) (H.cut Y) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have hcB := (mem_filter.mp (hcutX_sub h1)).2
    have hc1 := (mem_filter.mp h1).2
    have hc2 := (mem_filter.mp h2).2
    by_cases ha : H.a e ∈ B.verts
    · have haX : H.a e ∉ X := fun h => (mem_compl.mp (mem_filter.mp h).1) ha
      have haY : H.a e ∉ Y := fun h => (mem_compl.mp (mem_sdiff.mp h).1) ha
      have hbX : H.b e ∈ X := by tauto
      have hbY : H.b e ∈ Y := by tauto
      exact (mem_sdiff.mp hbY).2 hbX
    · have hb : H.b e ∈ B.verts := by tauto
      have hbX : H.b e ∉ X := fun h => (mem_compl.mp (mem_filter.mp h).1) hb
      have hbY : H.b e ∉ Y := fun h => (mem_compl.mp (mem_sdiff.mp h).1) hb
      have haX : H.a e ∈ X := by tauto
      have haY : H.a e ∈ Y := by tauto
      exact (mem_sdiff.mp haY).2 haX
  have hsum_le : (H.cut X).card + (H.cut Y).card ≤ k := by
    rw [← hcut_k, ← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hcutX_sub hcutY_sub)
  -- Pick `K ∈ {X, Y}` with `(H.cut K).card ≤ k / 2 ≤ 4`!
  have hex_K : ∃ K : Finset V, K.Nonempty ∧ K ⊆ B.vertsᶜ ∧ H.cut K ⊆ H.cut B.verts ∧
      (H.cut K).card ≤ k / 2 := by
    by_cases hle : (H.cut X).card ≤ (H.cut Y).card
    · exact ⟨X, hXne, filter_subset _ _, hcutX_sub, by omega⟩
    · exact ⟨Y, hYne, sdiff_subset, hcutY_sub, by omega⟩
  obtain ⟨K, hKne, hKsub, hKcut_sub, hKcut_le⟩ := hex_K
  -- Since `B.verts ⊆ Kᶜ`, `|Kᶜ| ≥ k ≥ 4 ≥ 3`, so by `hno3` and `hno4`, `K.card ≤ 2`!
  have hKc_ge4 : 4 ≤ Kᶜ.card := by
    have hsub : B.verts ⊆ Kᶜ := fun w hw => by
      simp only [mem_compl]; intro hK; exact (mem_compl.mp (hKsub hK)) hw
    calc 4 ≤ k := hk4
      _ = B.verts.card := B.card_verts.symm
      _ ≤ Kᶜ.card := card_le_card hsub
  have hK_le2 : K.card ≤ 2 := by
    by_contra hgt
    have hK3 : 3 ≤ K.card := by omega
    have h5 := hno4 K hK3 (by omega)
    omega
  have hK12 : K.card = 1 ∨ K.card = 2 := by have := hKne.card_pos; omega
  rcases hK12 with hK1 | hK2
  · -- `K = {w}`: `w` has 3 distinct neighbors on `B`!
    obtain ⟨w, rfl⟩ := card_eq_one.mp hK1
    have hw_notB : w ∉ B.verts := mem_compl.mp (hKsub (mem_singleton_self w))
    -- Every `e ∈ H.starAt w = H.cut {w}` lies in `H.cut B.verts`, so its other endpoint lies in `B.verts`!
    let otherW (e : E) : V := if H.a e = w then H.b e else H.a e
    have hother_inB : ∀ e ∈ H.starAt w, otherW e ∈ B.verts := fun e he => by
      have hec := hKcut_sub he
      have hc := (mem_filter.mp hec).2
      dsimp only [otherW]
      rcases (H.mem_starAt w e).mp he with ha | hb
      · rw [if_pos ha]; by_contra hnb; exact hc (iff_of_false (ha ▸ hw_notB) hnb)
      · by_cases ha : H.a e = w
        · exact absurd (ha.trans hb.symm) (H.loopless e)
        · rw [if_neg ha]; by_contra hna; exact hc (iff_of_false hna (hb ▸ hw_notB))
    have hother_inj : Set.InjOn otherW (H.starAt w : Set E) := fun e₁ h1 e₂ h2 heq => by
      apply hS e₁ e₂
      have hpair : ∀ e ∈ H.starAt w, ({H.a e, H.b e} : Finset V) = {w, otherW e} := fun e he => by
        dsimp only [otherW]; split_ifs with ha
        · rw [ha]
        · rw [((H.mem_starAt w e).mp he).resolve_left ha, Finset.pair_comm]
      rw [hpair e₁ h1, hpair e₂ h2, heq]
    let S_idx : Finset (Fin k) := Finset.univ.filter fun i => B.v i ∈ (H.starAt w).image otherW
    have hS_card : S_idx.card = 3 := by
      have h3' : ((H.starAt w).image otherW).card = 3 := by
        rw [card_image_of_injOn hother_inj]; exact hC w
      rw [← h3']
      refine Finset.card_bij (fun i _ => B.v i) ?_ (fun _ _ _ _ h => B.v_inj h) ?_
      · intro i hi; exact (mem_filter.mp hi).2
      · intro z hz
        rcases mem_image.mp hz with ⟨e, he, rfl⟩
        rcases mem_image.mp (hother_inB e he) with ⟨i, _, hi⟩
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi ▸ hz⟩, hi⟩
    obtain ⟨i, hi, j, hj, hij, hdist⟩ := exists_pair_cyclicDist_le (r := 3) (by omega) hS_card
    rcases mem_image.mp (mem_filter.mp hi).2 with ⟨f₁, hf₁st, hf₁eq⟩
    rcases mem_image.mp (mem_filter.mp hj).2 with ⟨f₂, hf₂st, hf₂eq⟩
    have hpair : ∀ e ∈ H.starAt w, ({H.a e, H.b e} : Finset V) = {w, otherW e} := fun e he => by
      dsimp only [otherW]; split_ifs with ha
      · rw [ha]
      · rw [((H.mem_starAt w e).mp he).resolve_left ha, Finset.pair_comm]
    obtain ⟨D', _⟩ := circuit_of_path_two B hw_notB hij (hpair f₁ hf₁st |>.trans (by rw [hf₁eq]))
      (hpair f₂ hf₂st |>.trans (by rw [hf₂eq]))
    have hlt : cyclicDist k i j + 2 < k := by omega
    exact (hmin (cyclicDist k i j + 2) (by have := cyclicDist_pos hij; omega) hlt).false D'
  · -- `K = {w₁, w₂}`: `|cut K| ≥ 4` (since `H` is simple, `|inside K| ≤ 1`, and `3*2 = 2*|inside K| + |cut K|`),
    -- so `k = 8` and `|inside K| = 1`, `|cut K| = 4`, and `w₁` has 2 distinct neighbors on `B` at distance `≤ 4`,
    -- giving a cycle of length `≤ 6 < 8`!
    obtain ⟨w₁, w₂, hw12, rfl⟩ := card_eq_two.mp hK2
    have hins_le1 : (H.inside ({w₁, w₂} : Finset V)).card ≤ 1 := by
      by_contra hgt
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.inside ({w₁, w₂} : Finset V)).card)
      have hpair : ∀ e ∈ H.inside ({w₁, w₂} : Finset V), ({H.a e, H.b e} : Finset V) = {w₁, w₂} := fun e he => by
        obtain ⟨ha, hb⟩ := (mem_filter.mp he).2
        have hlo := H.loopless e
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with h1 | h1 <;> rcases hb with h2 | h2
        · exact absurd (h1.trans h2.symm) hlo
        · rw [h1, h2]
        · rw [h1, h2, Finset.pair_comm]
        · exact absurd (h1.trans h2.symm) hlo
      exact hne (hS e₁ e₂ ((hpair e₁ he₁).trans (hpair e₂ he₂).symm))
    have hcnt := H.cubic_cut_count hC {w₁, w₂}
    rw [card_pair hw12] at hcnt
    have hk8_eq : k = 8 := by omega
    have hcut4 : (H.cut ({w₁, w₂} : Finset V)).card = 4 := by omega
    have hw1_notB : w₁ ∉ B.verts := mem_compl.mp (hKsub (mem_insert_self w₁ {w₂}))
    -- Count edges of `H.starAt w₁ ∩ H.cut {w₁, w₂}`: there are 2 of them!
    have hstar1_cut : (H.starAt w₁ ∩ H.cut ({w₁, w₂} : Finset V)).card = 2 := by
      have hdisj1 : Disjoint (H.starAt w₁ ∩ H.cut ({w₁, w₂} : Finset V)) (H.inside ({w₁, w₂} : Finset V)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have hins := (mem_filter.mp h2).2
        exact (mem_filter.mp (mem_inter.mp h1).2).2 (iff_of_true hins.1 hins.2)
      have hun1 : (H.starAt w₁ ∩ H.cut ({w₁, w₂} : Finset V)) ∪ H.inside ({w₁, w₂} : Finset V) = H.starAt w₁ := by
        ext e; simp only [mem_union, mem_inter, cut, inside, mem_filter, mem_univ, true_and,
          mem_insert, mem_singleton]
        constructor
        · rintro (⟨hst, _⟩ | ⟨ha, hb⟩)
          · exact hst
          · rw [H.mem_starAt]
            have hlo := H.loopless e
            rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp_all
        · intro hst
          by_cases hc : ¬((H.a e = w₁ ∨ H.a e = w₂) ↔ (H.b e = w₁ ∨ H.b e = w₂))
          · exact Or.inl ⟨hst, hc⟩
          · push Not at hc
            rcases (H.mem_starAt w₁ e).mp hst with ha | hb
            · exact Or.inr ⟨Or.inl ha, hc.mp (Or.inl ha)⟩
            · exact Or.inr ⟨hc.mpr (Or.inl hb), Or.inl hb⟩
      have hdeg1 := hC w₁; unfold deg at hdeg1
      have hcard_u := card_union_of_disjoint hdisj1
      rw [hun1, hdeg1] at hcard_u
      omega
    obtain ⟨f₁, f₂, hf12, hpair_f⟩ := card_eq_two.mp hstar1_cut
    have hf1_mem : f₁ ∈ H.starAt w₁ ∩ H.cut ({w₁, w₂} : Finset V) := hpair_f ▸ mem_insert_self f₁ {f₂}
    have hf2_mem : f₂ ∈ H.starAt w₁ ∩ H.cut ({w₁, w₂} : Finset V) := hpair_f ▸ mem_insert_of_mem (mem_singleton_self f₂)
    let other1 (e : E) : V := if H.a e = w₁ then H.b e else H.a e
    have hother_inB : ∀ e ∈ H.starAt w₁ ∩ H.cut ({w₁, w₂} : Finset V), other1 e ∈ B.verts := fun e he => by
      have hec := hKcut_sub (mem_inter.mp he).2
      have hc := (mem_filter.mp hec).2
      dsimp only [other1]
      rcases (H.mem_starAt w₁ e).mp (mem_inter.mp he).1 with ha | hb
      · rw [if_pos ha]; by_contra hnb; exact hc (iff_of_false (ha ▸ hw1_notB) hnb)
      · by_cases ha : H.a e = w₁
        · exact absurd (ha.trans hb.symm) (H.loopless e)
        · rw [if_neg ha]; by_contra hna; exact hc (iff_of_false hna (hb ▸ hw1_notB))
    have hpair1 : ∀ e ∈ H.starAt w₁, ({H.a e, H.b e} : Finset V) = {w₁, other1 e} := fun e he => by
      dsimp only [other1]; split_ifs with ha
      · rw [ha]
      · rw [((H.mem_starAt w₁ e).mp he).resolve_left ha, Finset.pair_comm]
    rcases mem_image.mp (hother_inB f₁ hf1_mem) with ⟨i, _, hi⟩
    rcases mem_image.mp (hother_inB f₂ hf2_mem) with ⟨j, _, hj⟩
    have hij : i ≠ j := fun h => hf12 (hS f₁ f₂ (by
      rw [hpair1 f₁ (mem_inter.mp hf1_mem).1, hpair1 f₂ (mem_inter.mp hf2_mem).1, ← hi, ← hj, h]))
    obtain ⟨D', _⟩ := circuit_of_path_two B hw1_notB hij
      (hpair1 f₁ (mem_inter.mp hf1_mem).1 |>.trans (by rw [← hi]))
      (hpair1 f₂ (mem_inter.mp hf2_mem).1 |>.trans (by rw [← hj]))
    have hdist_le : cyclicDist k i j ≤ 4 := by have := cyclicDist_le_half i j; omega
    have hlt : cyclicDist k i j + 2 < k := by omega
    exact (hmin (cyclicDist k i j + 2) (by have := cyclicDist_pos hij; omega) hlt).false D'

/-! ### Exact Computable Loss Sum for `k ∈ {4, 5, 6, 7, 8}` (Pure Kernel `decide`, Zero Extra Axioms!) -/

/-- The alternating arc-set `C₀(W) ⊆ Fin k` for an even subset `W ⊆ Fin k` (avoiding edge `k - 1`). -/
def arcSet0 (k : ℕ) (W : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k =>
    (Finset.univ.filter fun j : Fin k => j.val ≤ i.val ∧ j ∈ W).card % 2 = 1

/-- Bitmask version of `arcSet0` cardinality on `m < 2^k`, for fast pure-kernel `decide`! -/
def maskPopcount (k m : ℕ) : ℕ :=
  (List.range k).countP fun j => (m >>> j) % 2 == 1

def maskArcLen (k m : ℕ) : ℕ :=
  (List.range k).countP fun i =>
    ((List.range (i + 1)).countP fun j => (m >>> j) % 2 == 1) % 2 == 1

def maskLossTerm (k m : ℕ) : ℕ :=
  let pop := maskPopcount k m
  if pop % 2 == 1 then 0
  else if pop == 0 then k
  else Int.natAbs (2 * (maskArcLen k m : ℤ) - (k : ℤ)) * (pop / 2 - 1)

def sumPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, base => f base
  | d + 1, base => sumPow2 f d base + sumPow2 f d (base + 2 ^ d)

def totalMaskLoss (k : ℕ) : ℕ :=
  sumPow2 (maskLossTerm k) k 0

lemma totalMaskLoss_bound_4 : 4 * totalMaskLoss 4 ≤ 4 * 2 ^ 3 := by decide
lemma totalMaskLoss_bound_5 : 4 * totalMaskLoss 5 ≤ 5 * 2 ^ 4 := by decide
lemma totalMaskLoss_bound_6 : 4 * totalMaskLoss 6 ≤ 6 * 2 ^ 5 := by decide
lemma totalMaskLoss_bound_7 : 4 * totalMaskLoss 7 ≤ 7 * 2 ^ 6 := by decide
lemma totalMaskLoss_bound_8 : 4 * totalMaskLoss 8 ≤ 8 * 2 ^ 7 := by decide

/-- Equivalence between `Finset (Fin k)` and bitmasks `m < 2^k` (`m = ∑_{j ∈ W} 2^j`). -/
def finsetToMask {k : ℕ} (W : Finset (Fin k)) : ℕ :=
  ∑ j ∈ W, 2 ^ j.val

lemma finsetToMask_lt {k : ℕ} (W : Finset (Fin k)) : finsetToMask W < 2 ^ k := by
  unfold finsetToMask
  have hle : ∑ j ∈ W, 2 ^ j.val ≤ ∑ j : Fin k, 2 ^ j.val :=
    sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum : ∀ n, ∑ j : Fin n, 2 ^ j.val = 2 ^ n - 1 := fun n => by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [hsum k] at hle
  omega

lemma finsetToMask_testBit {k : ℕ} (W : Finset (Fin k)) (j : Fin k) :
    (finsetToMask W >>> j.val) % 2 = if j ∈ W then 1 else 0 := by
  unfold finsetToMask
  -- Use `Nat.testBit` via `Nat.shiftRight_eq_div_pow`!
  rw [Nat.shiftRight_eq_div_pow]
  -- Split `W` into `< j`, `= j`, and `> j`:
  let Wlt := W.filter fun t : Fin k => t.val < j.val
  let Wgt := W.filter fun t : Fin k => j.val < t.val
  have hWlt_lt : ∑ t ∈ Wlt, 2 ^ t.val < 2 ^ j.val := by
    have h1 : ∑ t ∈ Wlt, 2 ^ t.val ≤ ∑ t ∈ Finset.range j.val, 2 ^ t := by
      calc ∑ t ∈ Wlt, 2 ^ t.val = ∑ t ∈ Wlt.image Fin.val, 2 ^ t :=
            (Finset.sum_image fun a _ b _ h => Fin.ext h).symm
        _ ≤ ∑ t ∈ Finset.range j.val, 2 ^ t :=
            sum_le_sum_of_subset_of_nonneg (fun x hx => by
              rcases mem_image.mp hx with ⟨t, ht, rfl⟩
              exact mem_range.mpr (mem_filter.mp ht).2) (fun _ _ _ => Nat.zero_le _)
    have hgeom : ∀ n, ∑ t ∈ Finset.range n, 2 ^ t = 2 ^ n - 1 := fun n => by
      induction n with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih, pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    rw [hgeom] at h1
    have : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow
    omega
  have hWgt_dvd : 2 ^ (j.val + 1) ∣ ∑ t ∈ Wgt, 2 ^ t.val := by
    apply Finset.dvd_sum
    intro t ht
    exact Nat.pow_dvd_pow 2 (mem_filter.mp ht).2
  obtain ⟨q, hq⟩ := hWgt_dvd
  have hsplit : ∑ t ∈ W, 2 ^ t.val =
      (∑ t ∈ Wlt, 2 ^ t.val) + (if j ∈ W then 2 ^ j.val else 0) + 2 ^ (j.val + 1) * q := by
    rw [← hq]
    have hun : W = Wlt ∪ (W.filter fun t => t = j) ∪ Wgt := by
      ext t; simp only [Wlt, Wgt, mem_union, mem_filter, Fin.ext_iff]
      constructor
      · intro ht; by_cases h1 : t.val < j.val
        · exact Or.inl (Or.inl ⟨ht, h1⟩)
        · by_cases h2 : t.val = j.val
          · exact Or.inl (Or.inr ⟨ht, h2⟩)
          · exact Or.inr ⟨ht, by omega⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint Wlt (W.filter fun t => t = j) := by
      rw [Finset.disjoint_left]; intro t h1 h2; rw [(mem_filter.mp h2).2] at h1; exact lt_irrefl _ (mem_filter.mp h1).2
    have hd2 : Disjoint (Wlt ∪ (W.filter fun t => t = j)) Wgt := by
      rw [Finset.disjoint_left]; intro t h1 h2
      rcases mem_union.mp h1 with h1' | h1'
      · exact lt_asymm (mem_filter.mp h1').2 (mem_filter.mp h2).2
      · rw [(mem_filter.mp h1').2] at h2; exact lt_irrefl _ (mem_filter.mp h2).2
    have hmid : ∑ t ∈ W.filter (fun t => t = j), 2 ^ t.val = if j ∈ W then 2 ^ j.val else 0 := by
      by_cases hj : j ∈ W
      · have : W.filter (fun t => t = j) = {j} := by
          ext t; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩
        rw [this, sum_singleton, if_pos hj]
      · have : W.filter (fun t => t = j) = ∅ := by
          ext t; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro ht heq; exact hj (heq ▸ ht)
        rw [this, sum_empty, if_neg hj]
    conv_lhs => rw [hun]
    rw [sum_union hd2, sum_union hd1, hmid]
  rw [hsplit]
  have hpos : 0 < 2 ^ j.val := Nat.two_pow_pos _
  split_ifs with hj
  · have hrew : (∑ t ∈ Wlt, 2 ^ t.val) + 2 ^ j.val + 2 ^ (j.val + 1) * q =
        (∑ t ∈ Wlt, 2 ^ t.val) + 2 ^ j.val * (1 + 2 * q) := by rw [pow_succ]; ring
    rw [hrew, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hWlt_lt, zero_add]
    omega
  · have hrew : (∑ t ∈ Wlt, 2 ^ t.val) + 0 + 2 ^ (j.val + 1) * q =
        (∑ t ∈ Wlt, 2 ^ t.val) + 2 ^ j.val * (2 * q) := by rw [pow_succ]; ring
    rw [hrew, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hWlt_lt, zero_add]
    omega

/-- The computable loss term on `Finset (Fin k)`. -/
def lossTerm (k : ℕ) (W : Finset (Fin k)) : ℕ :=
  if W = ∅ then k
  else Int.natAbs (2 * ((arcSet0 k W).card : ℤ) - (k : ℤ)) * (W.card / 2 - 1)

lemma sum_lossTerm_le_totalMaskLoss (k : ℕ) :
    ∑ W ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun W => Even W.card), lossTerm k W ≤
      totalMaskLoss k := by
  -- Every even `W` maps injectively to `m = finsetToMask W < 2^k` with `lossTerm k W = maskLossTerm k m`!
  have hcountP : ∀ (n : ℕ) (hn : n ≤ k) (p : Fin k → Bool),
      ((List.range n).countP fun j => if h : j < k then p ⟨j, h⟩ else false) =
      (Finset.univ.filter fun j : Fin k => j.val < n ∧ p j = true).card := by
    intro n hn p
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.countP_append, ih (by omega)]
      simp only [List.countP_cons, List.countP_nil, show m < k by omega, ↓reduceDIte]
      have hfilt : (Finset.univ.filter fun j : Fin k => j.val < m + 1 ∧ p j = true) =
          (if p ⟨m, by omega⟩ = true then insert ⟨m, by omega⟩ else id)
            (Finset.univ.filter fun j : Fin k => j.val < m ∧ p j = true) := by
        split_ifs with hp
        · ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hlt, hpj⟩
            by_cases hm : j.val = m
            · exact Or.inl hm
            · exact Or.inr ⟨by omega, hpj⟩
          · rintro (hm | ⟨hlt, hpj⟩)
            · refine ⟨by omega, ?_⟩
              have : j = ⟨m, by omega⟩ := Fin.ext hm; rw [this]; exact hp
            · exact ⟨by omega, hpj⟩
        · ext j; simp only [id, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hpj⟩
            refine ⟨?_, hpj⟩
            by_contra hge
            have : j = ⟨m, by omega⟩ := Fin.ext (show j.val = m by omega)
            rw [this] at hpj; exact hp hpj
          · rintro ⟨hlt, hpj⟩; exact ⟨by omega, hpj⟩
      rw [hfilt]
      cases hp : p ⟨m, by omega⟩
      · simp
      · simp only [↓reduceIte]
        have hnm : (⟨m, by omega⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k => j.val < m ∧ p j = true) := by simp
        rw [card_insert_of_notMem hnm]
  have hpop : ∀ W : Finset (Fin k), maskPopcount k (finsetToMask W) = W.card := fun W => by
    unfold maskPopcount
    have heq : (List.range k).countP (fun j => (finsetToMask W >>> j) % 2 == 1) =
        (List.range k).countP (fun j => if h : j < k then decide (⟨j, h⟩ ∈ W) else false) := by
      apply List.countP_congr
      intro j hj
      have hjk : j < k := List.mem_range.mp hj
      simp only [hjk, ↓reduceDIte]
      rw [finsetToMask_testBit W ⟨j, hjk⟩]
      by_cases hm : (⟨j, hjk⟩ : Fin k) ∈ W <;> simp [hm]
    rw [heq, hcountP k le_rfl (fun j => decide (j ∈ W))]
    congr 1; ext j; simp [j.isLt]
  have harc : ∀ W : Finset (Fin k), maskArcLen k (finsetToMask W) = (arcSet0 k W).card := fun W => by
    unfold maskArcLen arcSet0
    have hinner : ∀ i : Fin k,
        ((List.range (i.val + 1)).countP fun j => (finsetToMask W >>> j) % 2 == 1) =
        (Finset.univ.filter fun j : Fin k => j.val ≤ i.val ∧ j ∈ W).card := fun i => by
      have heq : (List.range (i.val + 1)).countP (fun j => (finsetToMask W >>> j) % 2 == 1) =
          (List.range (i.val + 1)).countP (fun j => if h : j < k then decide (⟨j, h⟩ ∈ W) else false) := by
        apply List.countP_congr
        intro j hj
        have hjk : j < k := Nat.lt_of_lt_of_le (List.mem_range.mp hj) (by omega)
        simp only [hjk, ↓reduceDIte]
        rw [finsetToMask_testBit W ⟨j, hjk⟩]
        by_cases hm : (⟨j, hjk⟩ : Fin k) ∈ W <;> simp [hm]
      rw [heq, hcountP (i.val + 1) (by omega) (fun j => decide (j ∈ W))]
      apply congrArg Finset.card
      ext j; simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, Nat.lt_succ_iff]
    have heq2 : (List.range k).countP (fun i =>
          ((List.range (i + 1)).countP fun j => (finsetToMask W >>> j) % 2 == 1) % 2 == 1) =
        (List.range k).countP (fun i => if h : i < k then
          decide ((Finset.univ.filter fun j : Fin k => j.val ≤ i ∧ j ∈ W).card % 2 = 1) else false) := by
      apply List.countP_congr
      intro i hi
      have hik : i < k := List.mem_range.mp hi
      simp only [hik, ↓reduceDIte, hinner ⟨i, hik⟩]
      by_cases hp : (Finset.univ.filter fun j : Fin k => j.val ≤ i ∧ j ∈ W).card % 2 = 1 <;> simp [hp]
    rw [heq2, hcountP k le_rfl (fun i => decide ((Finset.univ.filter fun j : Fin k => j.val ≤ i.val ∧ j ∈ W).card % 2 = 1))]
    congr 1; ext i; simp [i.isLt]
  have hterm : ∀ W : Finset (Fin k), Even W.card → lossTerm k W = maskLossTerm k (finsetToMask W) := by
    intro W hW
    unfold lossTerm maskLossTerm
    rw [hpop W, harc W]
    have hmod0 : W.card % 2 = 0 := Nat.even_iff.mp hW
    simp only [hmod0, beq_iff_eq, zero_ne_one, ↓reduceIte]
    by_cases h0 : W = ∅
    · simp [h0]
    · have hne0 : W.card ≠ 0 := by intro h; exact h0 (card_eq_zero.mp h)
      simp [h0, hne0]
  have hinj : Function.Injective (finsetToMask (k := k)) := by
    intro W₁ W₂ heq
    ext j
    have h1 := finsetToMask_testBit W₁ j
    have h2 := finsetToMask_testBit W₂ j
    rw [heq] at h1
    have := h1.symm.trans h2
    by_cases h1' : j ∈ W₁ <;> by_cases h2' : j ∈ W₂ <;> simp_all
  -- Rewrite `totalMaskLoss k = ∑ m ∈ Finset.range (2^k), maskLossTerm k m`!
  have htot' : totalMaskLoss k = ∑ m ∈ Finset.range (2 ^ k), maskLossTerm k m := by
    unfold totalMaskLoss
    have hIco : ∀ (d base : ℕ) (f : ℕ → ℕ),
        sumPow2 f d base = ∑ m ∈ Finset.Ico base (base + 2 ^ d), f m := by
      intro d
      induction d with
      | zero =>
        intro base f
        simp [sumPow2]
      | succ d ih =>
        intro base f
        simp only [sumPow2, ih]
        have hadd : base + 2 ^ (d + 1) = base + 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
        rw [hadd, Finset.sum_Ico_consecutive _ (Nat.le_add_right base (2 ^ d)) (Nat.le_add_right (base + 2 ^ d) (2 ^ d))]
    rw [hIco k 0 (maskLossTerm k), zero_add, Nat.Ico_zero_eq_range]
  rw [htot']
  calc ∑ W ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun W => Even W.card), lossTerm k W
      = ∑ W ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun W => Even W.card),
          maskLossTerm k (finsetToMask W) :=
        sum_congr rfl fun W hW => hterm W (mem_filter.mp hW).2
    _ = ∑ m ∈ ((Finset.univ : Finset (Finset (Fin k))).filter (fun W => Even W.card)).image finsetToMask,
          maskLossTerm k m := (sum_image fun a _ b _ h => hinj h).symm
    _ ≤ ∑ m ∈ Finset.range (2 ^ k), maskLossTerm k m :=
        sum_le_sum_of_subset_of_nonneg (fun m hm => by
          rcases mem_image.mp hm with ⟨W, _, rfl⟩
          exact mem_range.mpr (finsetToMask_lt W)) (fun _ _ _ => Nat.zero_le _)

lemma sum_lossTerm_le (k : ℕ) (hk4 : 4 ≤ k) (hk8 : k ≤ 8) :
    4 * ∑ W ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun W => Even W.card), lossTerm k W ≤
      k * 2 ^ (k - 1) := by
  have h1 := Nat.mul_le_mul_left 4 (sum_lossTerm_le_totalMaskLoss k)
  interval_cases k
  · exact h1.trans totalMaskLoss_bound_4
  · exact h1.trans totalMaskLoss_bound_5
  · exact h1.trans totalMaskLoss_bound_6
  · exact h1.trans totalMaskLoss_bound_7
  · exact h1.trans totalMaskLoss_bound_8

/-- **Short-Cycle Induction Step for Lemma `C0`** (`4 ≤ k ≤ 8`):
If `H` is a simple 3-edge-connected cubic graph with no proper 3- or 4-cut, and `B : Circuit H k`
is a shortest circuit of length `4 ≤ k ≤ 8`, and every smaller 3-edge-connected cubic multigraph
satisfies `C0`, then `H` satisfies `C0`! -/
theorem satisfiesC0_of_short_cycle {V : Type u₁} {E : Type u₂}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : Multigraph V E) (hC : H.Cubic) (hS : H.Simple)
    (h3 : H.KEdgeConnected 3) (hno3 : H.NoProperThreeCut) (hno4 : H.NoProperFourCut)
    {k : ℕ} (hk4 : 4 ≤ k) (hk8 : k ≤ 8) (B : Circuit H k) (hmin : H.HasNoCycleBelow k)
    (ih : ∀ {V' : Type u₁} {E' : Type u₂} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H' : Multigraph V' E'), Fintype.card V' < Fintype.card V → 2 ≤ Fintype.card V' →
      H'.Cubic → H'.KEdgeConnected 3 → H'.SatisfiesC0) :
    H.SatisfiesC0 := by
  haveI : Nonempty V := ⟨B.v ⟨0, by omega⟩⟩
  have h2ec : H.KEdgeConnected 2 := fun S hS => le_trans (by omega) (h3 S hS)
  have hch : H.inside B.verts = B.edges :=
    chordless_of_hasNoCycleBelow hS B (fun m hm3 hmlt => hmin m hm3 (by omega))
  have hcut_k : (H.cut B.verts).card = k := card_cut_circuit_of_chordless hC hS B hch
  obtain ⟨hR_ne, hR_conn⟩ := exterior_connected_of_short_cycle H hC hS h3 hno3 hno4 hk4 hk8 B hmin
  -- Step 1: Identify the unique exit edge `exit i` at each vertex `B.v i`!
  have hexit_ex : ∀ i : Fin k, ∃! e : E, e ∈ H.starAt (B.v i) ∩ H.cut B.verts := by
    intro i
    have hstB := B.starAt_inter_edges hS i
    have hne : B.e (prevFin (by omega) i) ≠ B.e i := fun h => by
      have h1 := B.e_inj hS h
      have h2 := congrArg (nextFin (by omega)) h1
      rw [nextFin_prevFin] at h2
      exact nextFin_ne_self (by omega) i h2.symm
    have hdisj : Disjoint (H.starAt (B.v i) ∩ B.edges) (H.starAt (B.v i) ∩ H.cut B.verts) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hins := (mem_filter.mp (B.edges_subset_inside (mem_inter.mp h1).2)).2
      exact (mem_filter.mp (mem_inter.mp h2).2).2 (iff_of_true hins.1 hins.2)
    have hun : (H.starAt (B.v i) ∩ B.edges) ∪ (H.starAt (B.v i) ∩ H.cut B.verts) = H.starAt (B.v i) := by
      ext e; simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hst
        by_cases hc : e ∈ H.cut B.verts
        · exact Or.inr ⟨hst, hc⟩
        · left; refine ⟨hst, ?_⟩
          rw [← hch]
          have hsame : H.a e ∈ B.verts ↔ H.b e ∈ B.verts := by
            by_contra h; exact hc (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hvi : B.v i ∈ B.verts := mem_image_of_mem B.v (mem_univ i)
          rcases (H.mem_starAt _ _).mp hst with ha | hb
          · exact mem_filter.mpr ⟨mem_univ _, ha ▸ hvi, hsame.mp (ha ▸ hvi)⟩
          · exact mem_filter.mpr ⟨mem_univ _, hsame.mpr (hb ▸ hvi), hb ▸ hvi⟩
    have hdeg3 := hC (B.v i); unfold deg at hdeg3
    have hcard1 : (H.starAt (B.v i) ∩ H.cut B.verts).card = 1 := by
      have := card_union_of_disjoint hdisj
      rw [hun, hdeg3, hstB, card_pair hne] at this; omega
    obtain ⟨e, heeq⟩ := card_eq_one.mp hcard1
    exact ⟨e, heeq ▸ mem_singleton_self e, fun e' he' => mem_singleton.mp (heeq ▸ he')⟩
  let exit (i : Fin k) : E := (hexit_ex i).choose
  have hexit_star : ∀ i, exit i ∈ H.starAt (B.v i) := fun i => (mem_inter.mp (hexit_ex i).choose_spec.1).1
  have hexit_cut : ∀ i, exit i ∈ H.cut B.verts := fun i => (mem_inter.mp (hexit_ex i).choose_spec.1).2
  have hexit_inj : Function.Injective exit := fun i j heq => by
    by_contra hij
    have hvi : B.v i ≠ B.v j := fun h => hij (B.v_inj h)
    have h1 := (H.mem_starAt (B.v i) (exit i)).mp (hexit_star i)
    have h2 := (H.mem_starAt (B.v j) (exit i)).mp (heq ▸ hexit_star j)
    have hcut := (mem_filter.mp (hexit_cut i)).2
    have hbi : B.v i ∈ B.verts := mem_image_of_mem B.v (mem_univ i)
    have hbj : B.v j ∈ B.verts := mem_image_of_mem B.v (mem_univ j)
    rcases h1 with ha | hb <;> rcases h2 with ha' | hb'
    · exact hvi (ha.symm.trans ha')
    · exact hcut (iff_of_true (ha ▸ hbi) (hb' ▸ hbj))
    · exact hcut (iff_of_true (ha' ▸ hbj) (hb ▸ hbi))
    · exact hvi (hb.symm.trans hb')
  have hcut_eq_exits : H.cut B.verts = Finset.univ.image exit := by
    apply (eq_of_subset_of_card_le _ _).symm
    · intro e he; rcases mem_image.mp he with ⟨i, _, rfl⟩; exact hexit_cut i
    · rw [card_image_of_injective _ hexit_inj, card_univ, Fintype.card_fin, hcut_k]
  -- Step 2: By IH on `suppressEdge H (B.e i) sd`, get `E_{H_f}[c_+] ≤ (N - 2 + 10) / 16` for every `i : Fin k`!
  have hV_ge5 : 5 ≤ Fintype.card V := by
    have hdisj : Disjoint B.verts B.vertsᶜ := disjoint_compl_right
    have hcard := card_add_card_compl B.verts
    rw [B.card_verts] at hcard
    have := hR_ne.card_pos; omega
  have havg_del : ∀ i : Fin k,
      (∑ A ∈ H.cycleSpace.filter (fun A => B.e i ∉ A), (H.cPlus A : ℝ)) * 2 ≤
        ((Fintype.card V : ℝ) + 8) / 16 * (H.cycleSpace.card : ℝ) := by
    intro i
    obtain ⟨sd⟩ := exists_suppressData H hC hS (B.e i)
    let Hf := suppressEdge H (B.e i) sd
    have hHf_card : Fintype.card (SupV (H.a (B.e i)) (H.b (B.e i))) = Fintype.card V - 2 := by
      have h1 : (Finset.univ.filter fun v : V => v ≠ H.a (B.e i) ∧ v ≠ H.b (B.e i)) =
          Finset.univ \ {H.a (B.e i), H.b (B.e i)} := by
        ext v; simp [not_or]
      rw [Fintype.card_subtype, h1, card_sdiff, inter_univ, card_univ, card_pair (H.loopless _)]
    have hHfC0 := ih Hf (by omega) (by omega)
      (suppressEdge_cubic H hC (B.e i) sd)
      (suppressEdge_threeEdgeConnected H hC h3 hno3 (B.e i) sd)
    rw [satisfiesC0_iff_avg, Law.uniform_avg, hHf_card] at hHfC0
    obtain ⟨hcard_eq, hsum_eq⟩ := sum_suppressEdge_cPlus H hC hS (B.e i) sd
    rw [hcard_eq, hsum_eq] at hHfC0
    have hfair : 2 * (H.cycleSpace.filter fun A => B.e i ∉ A).card = H.cycleSpace.card := by
      have hf := H.nonBridge_fairness (H.nonBridge_of_twoEdgeConnected h2ec (B.e i))
      have htot : (H.cycleSpace.filter fun A => B.e i ∈ A).card +
          (H.cycleSpace.filter fun A => B.e i ∉ A).card = H.cycleSpace.card := by
        have hd : Disjoint (H.cycleSpace.filter fun A => B.e i ∈ A)
            (H.cycleSpace.filter fun A => B.e i ∉ A) := by
          rw [Finset.disjoint_left]; intro A h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hu : (H.cycleSpace.filter fun A => B.e i ∈ A) ∪
            (H.cycleSpace.filter fun A => B.e i ∉ A) = H.cycleSpace := by
          ext A; simp only [mem_union, mem_filter]; tauto
        rw [← card_union_of_disjoint hd, hu]
      omega
    have hcard_pos : (0 : ℝ) < ((H.cycleSpace.filter fun A => B.e i ∉ A).card : ℝ) := by
      have : 0 < H.cycleSpace.card := H.cycleSpace_nonempty.card_pos
      exact_mod_cast (by omega : 0 < (H.cycleSpace.filter fun A => B.e i ∉ A).card)
    have hfairR : 2 * ((H.cycleSpace.filter fun A => B.e i ∉ A).card : ℝ) = (H.cycleSpace.card : ℝ) := by
      exact_mod_cast hfair
    have hVcast : ((Fintype.card V - 2 : ℕ) : ℝ) + 10 = (Fintype.card V : ℝ) + 8 := by
      rw [Nat.cast_sub (by omega : 2 ≤ Fintype.card V)]; push_cast; ring
    rw [hVcast, div_le_iff₀ hcard_pos] at hHfC0
    nlinarith
  -- Step 3: Decompose `H.cycleSpace` into `(W : even subset of Fin k, Z_R ∈ extFiber W, b : Bool)`!
  let evenFink : Finset (Finset (Fin k)) := Finset.univ.filter fun W => Even W.card
  let exitEdges (W : Finset (Fin k)) : Finset E := W.image exit
  let extOdds (W : Finset (Fin k)) : Finset V :=
    B.vertsᶜ.filter fun v => (H.starAt v ∩ exitEdges W).card % 2 = 1
  let extFiber (W : Finset (Fin k)) : Finset (Finset E) :=
    Finset.univ.filter fun ZR => ZR ⊆ H.inside B.vertsᶜ ∧ H.TJoin (extOdds W) ZR
  let cR : ℕ := (H.cycleSpaceIn (H.inside B.vertsᶜ)).card
  have hcR_pos : 0 < cR := card_pos.mpr ⟨∅, mem_filter.mpr ⟨H.empty_mem_cycleSpace, empty_subset _⟩⟩
  have hextFiber_card : ∀ W ∈ evenFink, (extFiber W).card = cR := by
    intro W hW
    -- `extOdds W` has even cardinality because `∑_{v ∈ R} |starAt v ∩ exitEdges W| = |W|`!
    have hodd_even : Even (extOdds W).card := by
      have hh := H.handshake_subset B.vertsᶜ (exitEdges W)
      have hins0 : H.inside B.vertsᶜ ∩ exitEdges W = ∅ := by
        ext e; simp only [mem_inter, exitEdges, mem_image, notMem_empty, iff_false, not_and]
        rintro hins ⟨i, _, rfl⟩
        have hb := (mem_filter.mp hins).2
        exact (mem_filter.mp (hexit_cut i)).2 (iff_of_false (mem_compl.mp hb.1) (mem_compl.mp hb.2))
      have hcut_eq : H.cut B.vertsᶜ ∩ exitEdges W = exitEdges W := by
        rw [H.cut_compl, inter_eq_right]
        intro e he; rcases mem_image.mp he with ⟨i, _, rfl⟩; exact hexit_cut i
      rw [hins0, card_empty, mul_zero, zero_add, hcut_eq, card_image_of_injective _ hexit_inj] at hh
      have hcard_mod : (extOdds W).card % 2 = (∑ v ∈ B.vertsᶜ, (H.starAt v ∩ exitEdges W).card) % 2 := by
        rw [Finset.sum_nat_mod]
        have : (extOdds W).card = ∑ v ∈ B.vertsᶜ, (H.starAt v ∩ exitEdges W).card % 2 := by
          calc (extOdds W).card
              = ∑ v ∈ B.vertsᶜ, if (H.starAt v ∩ exitEdges W).card % 2 = 1 then 1 else 0 := by
                rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
            _ = ∑ v ∈ B.vertsᶜ, (H.starAt v ∩ exitEdges W).card % 2 := sum_congr rfl fun v _ => by
                have := Nat.mod_two_eq_zero_or_one (H.starAt v ∩ exitEdges W).card
                rcases this with h | h <;> simp [h]
        rw [this]
      rw [Nat.even_iff, hcard_mod, hh]
      exact Nat.even_iff.mp (mem_filter.mp hW).2
    obtain ⟨Z₀, hZ₀sub, hZ₀T⟩ := H.exists_TJoin_subset_of_even (extOdds W) hodd_even
      (fun u hu v hv => hR_conn u (mem_filter.mp hu).1 v (mem_filter.mp hv).1)
    have hfib0 : extFiber ∅ = H.cycleSpaceIn (H.inside B.vertsᶜ) := by
      ext Z; simp only [extFiber, cycleSpaceIn, cycleSpace, extOdds, exitEdges, image_empty,
        inter_empty, card_empty, Nat.zero_mod, zero_ne_one, filter_false, H.TJoin_empty_iff,
        mem_filter, mem_univ, true_and]; tauto
    dsimp only [cR]
    rw [← hfib0]
    refine (Finset.card_bij (fun Z _ => symmDiff Z₀ Z) ?_ ?_ ?_).symm
    · intro Z hZ
      obtain ⟨hZsub, hZev⟩ := (mem_filter.mp hZ).2
      have hZev' : H.EvenSubgraph Z := by
        simpa [extOdds, exitEdges, H.TJoin_empty_iff] using hZev
      refine mem_filter.mpr ⟨mem_univ _, ?_, H.symmDiff_TJoin_even hZ₀T hZev'⟩
      intro e he; rcases mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact hZ₀sub h1; exact hZsub h2]
    · intro Z₁ _ Z₂ _ h; have := congrArg (symmDiff Z₀) h; simpa [symmDiff_assoc] using this
    · intro Z hZ
      obtain ⟨hZsub, hZT⟩ := (mem_filter.mp hZ).2
      refine ⟨symmDiff Z₀ Z, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by simp⟩
      · intro e he; rcases mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact hZ₀sub h1; exact hZsub h2]
      · have h := H.symmDiff_TJoin hZ₀T hZT
        rw [symmDiff_self, bot_eq_empty] at h
        simpa [extOdds, exitEdges] using h
  -- For each even `W`, `arcSet0 k W` and `Finset.univ \ arcSet0 k W` are the two complementary `B`-edge sets!
  let arcEdges (W : Finset (Fin k)) (b : Bool) : Finset E :=
    (if b then Finset.univ \ arcSet0 k W else arcSet0 k W).image B.e
  let fullA (W : Finset (Fin k)) (ZR : Finset E) (b : Bool) : Finset E :=
    ZR ∪ exitEdges W ∪ arcEdges W b
  -- Verify `arcSet0 k W` has the exact right parity at every vertex `B.v i`!
  have harc_parity : ∀ (W : Finset (Fin k)), Even W.card → ∀ (i : Fin k),
      ((if prevFin (by omega) i ∈ arcSet0 k W then 1 else 0) +
       (if i ∈ arcSet0 k W then 1 else 0) +
       (if i ∈ W then 1 else 0)) % 2 = 0 := by
    intro W hW i
    unfold arcSet0
    simp only [mem_filter, mem_univ, true_and]
    by_cases hi0 : i.val = 0
    · -- `prevFin i = k - 1`, so `|{j ≤ k-1 | j ∈ W}| = W.card` (even!), hence `prevFin i ∉ arcSet0`!
      have hprev : (prevFin (by omega) i).val = k - 1 := by
        simp only [prevFin, hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hfilt_last : (Finset.univ.filter fun j : Fin k => j.val ≤ (prevFin (by omega) i).val ∧ j ∈ W) = W := by
        ext j; simp only [mem_filter, mem_univ, true_and, hprev]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      have hmod0 : (Finset.univ.filter fun j : Fin k => j.val ≤ (prevFin (by omega) i).val ∧ j ∈ W).card % 2 = 0 := by
        rw [hfilt_last]; exact Nat.even_iff.mp hW
      have hfilt_0 : (Finset.univ.filter fun j : Fin k => j.val ≤ i.val ∧ j ∈ W) = if i ∈ W then {i} else ∅ := by
        ext j; simp only [mem_filter, mem_univ, true_and, hi0]
        split_ifs with h
        · simp only [mem_singleton, Fin.ext_iff, hi0]
          exact ⟨fun ⟨hj, _⟩ => by omega, fun hj => ⟨by omega, by have : j = i := Fin.ext (by omega); exact this ▸ h⟩⟩
        · simp only [notMem_empty, iff_false, not_and]; intro hj hjW
          have : j = i := Fin.ext (by omega); exact h (this ▸ hjW)
      rw [hmod0, hfilt_0]
      by_cases hiW : i ∈ W <;> simp [hiW]
    · -- `0 < i.val`, so `(prevFin i).val = i.val - 1`, and adding `i` toggles parity iff `i ∈ W`!
      have hprev : (prevFin (by omega) i).val = i.val - 1 := by
        simp only [prevFin]
        have : i.val + k - 1 = (i.val - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hfilt_split : (Finset.univ.filter fun j : Fin k => j.val ≤ i.val ∧ j ∈ W) =
          (if i ∈ W then insert i else id)
            (Finset.univ.filter fun j : Fin k => j.val ≤ (prevFin (by omega) i).val ∧ j ∈ W) := by
        rw [hprev]
        split_ifs with h
        · ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hle, hjW⟩
            by_cases hj : j.val = i.val
            · exact Or.inl hj
            · exact Or.inr ⟨by omega, hjW⟩
          · rintro (hj | ⟨hle, hjW⟩)
            · exact ⟨by omega, by have : j = i := Fin.ext hj; exact this ▸ h⟩
            · exact ⟨by omega, hjW⟩
        · ext j; simp only [id, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hle, hjW⟩; refine ⟨?_, hjW⟩
            by_contra hgt; have : j = i := Fin.ext (by omega); exact h (this ▸ hjW)
          · rintro ⟨hle, hjW⟩; exact ⟨by omega, hjW⟩
      have hnm : i ∉ Finset.univ.filter (fun j : Fin k => j.val ≤ (prevFin (by omega) i).val ∧ j ∈ W) := by
        simp [hprev]; omega
      rw [hfilt_split]
      by_cases hiW : i ∈ W
      · simp only [hiW, ↓reduceIte, card_insert_of_notMem hnm]
        generalize (Finset.univ.filter fun j : Fin k => j.val ≤ (prevFin (by omega) i).val ∧ j ∈ W).card = m
        have := Nat.mod_two_eq_zero_or_one m
        rcases this with hm | hm <;> (have h1 : (m + 1) % 2 = 1 - m % 2 := by omega) <;> simp [hm, h1]
      · simp only [hiW, ↓reduceIte, id]
        generalize (Finset.univ.filter fun j : Fin k => j.val ≤ (prevFin (by omega) i).val ∧ j ∈ W).card = m
        have := Nat.mod_two_eq_zero_or_one m
        rcases this with hm | hm <;> simp [hm]
  -- Bijection between `evenFink × extFiber W × Bool` and `H.cycleSpace`!
  have hsum_decomp : ∀ (g : Finset E → ℝ),
      ∑ A ∈ H.cycleSpace, g A =
        ∑ W ∈ evenFink, ∑ ZR ∈ extFiber W, (g (fullA W ZR false) + g (fullA W ZR true)) := by
    intro g
    let dom := evenFink.sigma fun W => (extFiber W) ×ˢ (Finset.univ : Finset Bool)
    have hdom : ∑ x ∈ dom, g (fullA x.1 x.2.1 x.2.2) =
        ∑ W ∈ evenFink, ∑ ZR ∈ extFiber W, (g (fullA W ZR false) + g (fullA W ZR true)) := by
      rw [Finset.sum_sigma]
      refine sum_congr rfl fun W _ => ?_
      rw [Finset.sum_product]
      refine sum_congr rfl fun ZR _ => by simp [add_comm]
    rw [← hdom]
    -- Helper: `H.inside B.vertsᶜ`, `H.cut B.verts`, and `B.edges` partition `E`!
    have hdisj_ins_cut : ∀ e, e ∈ H.inside B.vertsᶜ → e ∉ H.cut B.verts := fun e hins hcut =>
      (mem_filter.mp hcut).2 (iff_of_false (mem_compl.mp (mem_filter.mp hins).2.1) (mem_compl.mp (mem_filter.mp hins).2.2))
    have hdisj_ins_B : ∀ e, e ∈ H.inside B.vertsᶜ → e ∉ B.edges := fun e hins heB =>
      (mem_compl.mp (mem_filter.mp hins).2.1) (mem_filter.mp (B.edges_subset_inside heB)).2.1
    have hdisj_cut_B : ∀ e, e ∈ H.cut B.verts → e ∉ B.edges := fun e hcut heB =>
      (mem_filter.mp hcut).2 (iff_of_true (mem_filter.mp (B.edges_subset_inside heB)).2.1
        (mem_filter.mp (B.edges_subset_inside heB)).2.2)
    refine (Finset.sum_bij (fun x _ => fullA x.1 x.2.1 x.2.2) ?_ ?_ ?_ ?_).symm
    · -- Maps into `H.cycleSpace`:
      intro ⟨W, ZR, b⟩ hx
      obtain ⟨hW, hZRb⟩ := mem_sigma.mp hx
      obtain ⟨hZR, _⟩ := mem_product.mp hZRb
      obtain ⟨hZRsub, hZRT⟩ := (mem_filter.mp hZR).2
      refine mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩
      by_cases hvB : v ∈ B.verts
      · rcases mem_image.mp hvB with ⟨i, _, rfl⟩
        have hZR0 : H.starAt (B.v i) ∩ ZR = ∅ := by
          ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro hst heZR; have hb := (mem_filter.mp (hZRsub heZR)).2
          rcases (H.mem_starAt _ _).mp hst with ha | hb'
          · exact (mem_compl.mp hb.1) (ha ▸ hvB)
          · exact (mem_compl.mp hb.2) (hb' ▸ hvB)
        have hdisj_ex_arc : Disjoint (H.starAt (B.v i) ∩ exitEdges W) (H.starAt (B.v i) ∩ arcEdges W b) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          rcases mem_image.mp (mem_inter.mp h1).2 with ⟨j, _, rfl⟩
          rcases mem_image.mp (mem_inter.mp h2).2 with ⟨t, _, ht⟩
          exact hdisj_cut_B (exit j) (hexit_cut j) (ht ▸ mem_image_of_mem B.e (mem_univ t))
        have hcard_ex : (H.starAt (B.v i) ∩ exitEdges W).card = if i ∈ W then 1 else 0 := by
          by_cases hiW : i ∈ W
          · have : H.starAt (B.v i) ∩ exitEdges W = {exit i} := by
              ext e; simp only [mem_inter, exitEdges, mem_image, mem_singleton]
              constructor
              · rintro ⟨hst, j, _, rfl⟩
                exact (hexit_ex i).choose_spec.2 (exit j) (mem_inter.mpr ⟨hst, hexit_cut j⟩)
              · rintro rfl; exact ⟨hexit_star i, i, hiW, rfl⟩
            rw [this, card_singleton, if_pos hiW]
          · have : H.starAt (B.v i) ∩ exitEdges W = ∅ := by
              ext e; simp only [mem_inter, exitEdges, mem_image, notMem_empty, iff_false, not_and]
              rintro hst ⟨j, hjW, rfl⟩
              have hjeq := (hexit_ex i).choose_spec.2 (exit j) (mem_inter.mpr ⟨hst, hexit_cut j⟩)
              exact hiW ((hexit_inj hjeq) ▸ hjW)
            rw [this, card_empty, if_neg hiW]
        let S_b := if b then Finset.univ \ arcSet0 k W else arcSet0 k W
        have hcard_arc : (H.starAt (B.v i) ∩ arcEdges W b).card =
            (if prevFin (by omega) i ∈ S_b then 1 else 0) + (if i ∈ S_b then 1 else 0) := by
          have hne_prev : B.e (prevFin (by omega) i) ≠ B.e i := fun h => by
            have h1 := B.e_inj hS h
            have h2 := congrArg (nextFin (by omega)) h1
            rw [nextFin_prevFin] at h2; exact nextFin_ne_self (by omega) i h2.symm
          have hinter : H.starAt (B.v i) ∩ arcEdges W b =
              ({B.e (prevFin (by omega) i), B.e i} : Finset E).filter (fun e => e ∈ arcEdges W b) := by
            have hstB := B.starAt_inter_edges hS i
            ext e; simp only [mem_inter, mem_filter]
            constructor
            · rintro ⟨hst, heA⟩
              have heB : e ∈ B.edges := by
                rcases mem_image.mp heA with ⟨t, _, rfl⟩; exact mem_image_of_mem B.e (mem_univ t)
              exact ⟨hstB ▸ mem_inter.mpr ⟨hst, heB⟩, heA⟩
            · rintro ⟨h1, heA⟩
              rw [← hstB] at h1; exact ⟨(mem_inter.mp h1).1, heA⟩
          have hmem_e : ∀ t : Fin k, B.e t ∈ arcEdges W b ↔ t ∈ S_b := fun t => by
            simp only [arcEdges, mem_image, S_b]
            exact ⟨fun ⟨s, hs, hse⟩ => (B.e_inj hS hse) ▸ hs, fun ht => ⟨t, ht, rfl⟩⟩
          rw [hinter]
          have hsum_pair : (({B.e (prevFin (by omega) i), B.e i} : Finset E).filter
              (fun e => e ∈ arcEdges W b)).card =
              ∑ e ∈ ({B.e (prevFin (by omega) i), B.e i} : Finset E),
                if e ∈ arcEdges W b then 1 else 0 := by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          rw [hsum_pair, sum_pair hne_prev]
          simp only [hmem_e]
        dsimp only [fullA]
        rw [inter_union_distrib_left, inter_union_distrib_left, hZR0, empty_union,
            card_union_of_disjoint hdisj_ex_arc, hcard_ex, hcard_arc, Nat.even_iff]
        have hp := harc_parity W (mem_filter.mp hW).2 i
        cases b
        · dsimp only [S_b]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · dsimp only [S_b]; simp only [↓reduceIte, mem_sdiff, mem_univ, true_and]
          by_cases h1 : prevFin (by omega) i ∈ arcSet0 k W <;>
            by_cases h2 : i ∈ arcSet0 k W <;>
            by_cases h3 : i ∈ W <;> simp [h1, h2, h3] at hp ⊢
      · -- `v ∈ B.vertsᶜ`: `starAt v ∩ arcEdges = ∅`, and `ZR` is an `extOdds W`-join!
        have harc0 : H.starAt v ∩ arcEdges W b = ∅ := by
          ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro hst heA
          rcases mem_image.mp heA with ⟨t, _, rfl⟩
          have hb := (mem_filter.mp (B.edges_subset_inside (mem_image_of_mem B.e (mem_univ t)))).2
          rcases (H.mem_starAt _ _).mp hst with rfl | rfl <;> [exact hvB hb.1; exact hvB hb.2]
        have hdisj_zr_ex : Disjoint (H.starAt v ∩ ZR) (H.starAt v ∩ exitEdges W) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          rcases mem_image.mp (mem_inter.mp h2).2 with ⟨j, _, rfl⟩
          exact hdisj_ins_cut (exit j) (hZRsub (mem_inter.mp h1).2) (hexit_cut j)
        dsimp only [fullA]
        rw [inter_union_distrib_left, inter_union_distrib_left, harc0, union_empty,
            card_union_of_disjoint hdisj_zr_ex, Nat.even_iff]
        have hT' := hZRT v
        have hv_ext : v ∈ extOdds W ↔ (H.starAt v ∩ exitEdges W).card % 2 = 1 := by
          simp [extOdds, mem_compl.mpr hvB]
        have hmod := Nat.mod_two_eq_zero_or_one (H.starAt v ∩ exitEdges W).card
        rcases hmod with h0 | h1
        · have hn : v ∉ extOdds W := by rw [hv_ext]; omega
          simp only [hn, ↓reduceIte] at hT'; omega
        · have hm : v ∈ extOdds W := hv_ext.mpr h1
          simp only [hm, ↓reduceIte] at hT'; omega
    · -- Injective:
      intro ⟨W₁, ZR₁, b₁⟩ hx₁ ⟨W₂, ZR₂, b₂⟩ hx₂ heq
      obtain ⟨hW₁, h1'⟩ := mem_sigma.mp hx₁
      obtain ⟨hZR₁, _⟩ := mem_product.mp h1'
      obtain ⟨hW₂, h2'⟩ := mem_sigma.mp hx₂
      obtain ⟨hZR₂, _⟩ := mem_product.mp h2'
      have h1sub := (mem_filter.mp hZR₁).2.1
      have h2sub := (mem_filter.mp hZR₂).2.1
      have hW_eq : W₁ = W₂ := by
        ext i
        have hmem := congrArg (fun X => exit i ∈ X) heq
        have hnoZ : ∀ Z, Z ⊆ H.inside B.vertsᶜ → exit i ∉ Z := fun Z hZ h =>
          hdisj_ins_cut (exit i) (hZ h) (hexit_cut i)
        have hnoA : ∀ W b, exit i ∉ arcEdges W b := fun W b h => by
          rcases mem_image.mp h with ⟨t, _, ht⟩
          exact hdisj_cut_B (exit i) (hexit_cut i) (ht ▸ mem_image_of_mem B.e (mem_univ t))
        simp only [fullA, mem_union, hnoZ ZR₁ h1sub, hnoZ ZR₂ h2sub, hnoA W₁ b₁, hnoA W₂ b₂,
          false_or, or_false, exitEdges, mem_image] at hmem
        constructor
        · intro hi; rcases hmem.mp ⟨i, hi, rfl⟩ with ⟨j, hj, hje⟩; exact (hexit_inj hje) ▸ hj
        · intro hi; rcases hmem.mpr ⟨i, hi, rfl⟩ with ⟨j, hj, hje⟩; exact (hexit_inj hje) ▸ hj
      have hZR_eq : ZR₁ = ZR₂ := by
        ext e
        by_cases hins : e ∈ H.inside B.vertsᶜ
        · have hmem := congrArg (fun X => e ∈ X) heq
          have hnoE : ∀ W, e ∉ exitEdges W := fun W h => by
            rcases mem_image.mp h with ⟨i, _, rfl⟩; exact hdisj_ins_cut (exit i) hins (hexit_cut i)
          have hnoA : ∀ W b, e ∉ arcEdges W b := fun W b h => by
            rcases mem_image.mp h with ⟨t, _, rfl⟩
            exact hdisj_ins_B (B.e t) hins (mem_image_of_mem B.e (mem_univ t))
          simp only [fullA, mem_union, hnoE W₁, hnoE W₂, hnoA W₁ b₁, hnoA W₂ b₂, or_false] at hmem
          exact iff_of_eq hmem
        · exact iff_of_false (fun h => hins (h1sub h)) (fun h => hins (h2sub h))
      -- Compare `B.e ⟨k - 1, _⟩`: it is NOT in `arcSet0 k W₁` (since `W₁` is even!), so `b₁ = true ↔ B.e ⟨k-1,_⟩ ∈ fullA`!
      have hlast_not : (⟨k - 1, by omega⟩ : Fin k) ∉ arcSet0 k W₁ := by
        simp only [arcSet0, mem_filter, mem_univ, true_and]
        have hfilt : (Finset.univ.filter fun j : Fin k => j.val ≤ k - 1 ∧ j ∈ W₁) = W₁ := by
          ext j; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
        rw [hfilt, Nat.even_iff.mp (mem_filter.mp hW₁).2]; decide
      have hb_eq : b₁ = b₂ := by
        subst hW_eq
        have hmem := congrArg (fun X => B.e ⟨k - 1, by omega⟩ ∈ X) heq
        have hnoZ : ∀ Z, Z ⊆ H.inside B.vertsᶜ → B.e ⟨k - 1, by omega⟩ ∉ Z := fun Z hZ h =>
          hdisj_ins_B _ (hZ h) (mem_image_of_mem B.e (mem_univ _))
        have hnoE : B.e ⟨k - 1, by omega⟩ ∉ exitEdges W₁ := fun h => by
          rcases mem_image.mp h with ⟨i, _, hi⟩
          exact hdisj_cut_B (exit i) (hexit_cut i) (hi ▸ mem_image_of_mem B.e (mem_univ _))
        simp only [fullA, mem_union, hnoZ ZR₁ h1sub, hnoZ ZR₂ h2sub, hnoE, false_or,
          arcEdges, mem_image] at hmem
        have hiff_b : ∀ b : Bool, (∃ a ∈ (if b then Finset.univ \ arcSet0 k W₁ else arcSet0 k W₁),
            B.e a = B.e ⟨k - 1, by omega⟩) ↔ b = true := fun b => by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, iff_false, not_exists, not_and]
            intro a ha hEq; exact hlast_not ((B.e_inj hS hEq) ▸ ha)
          · simp only [↓reduceIte, iff_true]
            exact ⟨⟨k - 1, by omega⟩, mem_sdiff.mpr ⟨mem_univ _, hlast_not⟩, rfl⟩
        rw [hiff_b b₁, hiff_b b₂] at hmem
        cases b₁ <;> cases b₂ <;> simp_all
      cases hW_eq; cases hZR_eq; cases hb_eq; rfl
    · -- Surjective:
      intro A hA
      have hAev := (mem_filter.mp hA).2
      let W : Finset (Fin k) := Finset.univ.filter fun i => exit i ∈ A
      let ZR : Finset E := A ∩ H.inside B.vertsᶜ
      let b : Bool := decide (B.e ⟨k - 1, by omega⟩ ∈ A)
      have hWev : Even W.card := by
        have hcard : W.card = (H.cut B.verts ∩ A).card := by
          refine Finset.card_bij (fun i _ => exit i) ?_ (fun _ _ _ _ h => hexit_inj h) ?_
          · intro i hi; exact mem_inter.mpr ⟨hexit_cut i, (mem_filter.mp hi).2⟩
          · intro e he
            obtain ⟨hcut, heA⟩ := mem_inter.mp he
            rw [hcut_eq_exits] at hcut
            rcases mem_image.mp hcut with ⟨i, _, rfl⟩
            exact ⟨i, mem_filter.mpr ⟨mem_univ _, heA⟩, rfl⟩
        rw [hcard]; exact H.even_cut_of_evenSubgraph hAev B.verts
      have hZRT : H.TJoin (extOdds W) ZR := by
        intro v
        by_cases hvB : v ∈ B.verts
        · have hnot : v ∉ extOdds W := fun h => (mem_compl.mp (mem_filter.mp h).1) hvB
          have hempty : H.starAt v ∩ ZR = ∅ := by
            ext e; simp only [mem_inter, ZR, notMem_empty, iff_false, not_and]
            intro hst _ hins; have hb := (mem_filter.mp hins).2
            rcases (H.mem_starAt _ _).mp hst with rfl | rfl <;>
              [exact (mem_compl.mp hb.1) hvB; exact (mem_compl.mp hb.2) hvB]
          simp [hnot, hempty]
        · have hsplit : H.starAt v ∩ A = (H.starAt v ∩ ZR) ∪ (H.starAt v ∩ exitEdges W) := by
            ext e; simp only [mem_inter, mem_union, ZR, exitEdges, mem_image, W, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hst, heA⟩
              by_cases hcut : e ∈ H.cut B.verts
              · rw [hcut_eq_exits] at hcut
                rcases mem_image.mp hcut with ⟨i, _, rfl⟩
                exact Or.inr ⟨hst, i, heA, rfl⟩
              · refine Or.inl ⟨hst, heA, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
                have hsame : H.a e ∈ B.verts ↔ H.b e ∈ B.verts := by
                  by_contra h; exact hcut (mem_filter.mpr ⟨mem_univ _, h⟩)
                rcases (H.mem_starAt _ _).mp hst with ha | hb
                · exact ⟨mem_compl.mpr (ha ▸ hvB), mem_compl.mpr fun h => hvB (ha ▸ hsame.mpr h)⟩
                · exact ⟨mem_compl.mpr fun h => hvB (hb ▸ hsame.mp h), mem_compl.mpr (hb ▸ hvB)⟩
            · rintro (⟨hst, heA, _⟩ | ⟨hst, i, hiA, rfl⟩) <;> exact ⟨hst, by assumption⟩
          have hdisj : Disjoint (H.starAt v ∩ ZR) (H.starAt v ∩ exitEdges W) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            rcases mem_image.mp (mem_inter.mp h2).2 with ⟨i, _, rfl⟩
            exact hdisj_ins_cut (exit i) (mem_inter.mp (mem_inter.mp h1).2).2 (hexit_cut i)
          have hev := Nat.even_iff.mp (hAev v)
          rw [hsplit, card_union_of_disjoint hdisj] at hev
          have hv_ext : v ∈ extOdds W ↔ (H.starAt v ∩ exitEdges W).card % 2 = 1 := by
            simp [extOdds, mem_compl.mpr hvB]
          have hmod := Nat.mod_two_eq_zero_or_one (H.starAt v ∩ exitEdges W).card
          rcases hmod with h0 | h1
          · have hn : v ∉ extOdds W := by rw [hv_ext]; omega
            simp only [hn, ↓reduceIte]; omega
          · have hm : v ∈ extOdds W := hv_ext.mpr h1
            simp only [hm, ↓reduceIte]; omega
      -- Show `A ∩ B.edges = arcEdges W b` by induction on `i = 0, ..., k - 1` (since `B.e (k-1) ∈ A ↔ b = true`)!
      have harc_eq : ∀ i : Fin k, B.e i ∈ A ↔ B.e i ∈ arcEdges W b := by
        -- Prove by induction on `t : ℕ` (`t < k`)!
        have hstep : ∀ i : Fin k,
            ((if B.e (prevFin (by omega) i) ∈ A then 1 else 0) +
             (if B.e i ∈ A then 1 else 0) +
             (if i ∈ W then 1 else 0)) % 2 = 0 := by
          intro i
          have hne_prev : B.e (prevFin (by omega) i) ≠ B.e i := fun h => by
            have h1 := B.e_inj hS h
            have h2 := congrArg (nextFin (by omega)) h1
            rw [nextFin_prevFin] at h2; exact nextFin_ne_self (by omega) i h2.symm
          have hstar_eq : H.starAt (B.v i) = {B.e (prevFin (by omega) i), B.e i, exit i} := by
            have hstB := B.starAt_inter_edges hS i
            have hex_notB : exit i ∉ ({B.e (prevFin (by omega) i), B.e i} : Finset E) := fun h => by
              have heB : exit i ∈ B.edges := by
                rcases mem_insert.mp h with h1 | h1
                · exact h1 ▸ mem_image_of_mem B.e (mem_univ _)
                · exact (mem_singleton.mp h1) ▸ mem_image_of_mem B.e (mem_univ _)
              exact hdisj_cut_B (exit i) (hexit_cut i) heB
            apply (eq_of_subset_of_card_le _ _).symm
            · intro e he
              rcases mem_insert.mp he with rfl | he
              · have h := B.e_mem_starAt_right (prevFin (by omega) i); rwa [nextFin_prevFin] at h
              · rcases mem_insert.mp he with rfl | he
                · exact B.e_mem_starAt_left i
                · exact (mem_singleton.mp he) ▸ hexit_star i
            · have hcard3 : ({B.e (prevFin (by omega) i), B.e i, exit i} : Finset E).card = 3 := by
                have h1 : B.e (prevFin (by omega) i) ∉ ({B.e i, exit i} : Finset E) := by
                  simp only [mem_insert, mem_singleton, not_or]
                  exact ⟨hne_prev, fun h => hex_notB (by simp [← h])⟩
                have h2 : B.e i ∉ ({exit i} : Finset E) := by
                  simp only [mem_singleton]; intro h; exact hex_notB (by simp [← h])
                rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_singleton]
              have hdeg3 := hC (B.v i); unfold deg at hdeg3; omega
          have hev := Nat.even_iff.mp (hAev (B.v i))
          have hcard_inter : (H.starAt (B.v i) ∩ A).card =
              (if B.e (prevFin (by omega) i) ∈ A then 1 else 0) +
              (if B.e i ∈ A then 1 else 0) +
              (if exit i ∈ A then 1 else 0) := by
            have h1 : (H.starAt (B.v i) ∩ A).card = ∑ e ∈ H.starAt (B.v i), if e ∈ A then 1 else 0 := by
              rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]
            rw [h1, hstar_eq]
            have hex_notB : exit i ∉ ({B.e (prevFin (by omega) i), B.e i} : Finset E) := fun h => by
              have heB : exit i ∈ B.edges := by
                rcases mem_insert.mp h with h1 | h1
                · exact h1 ▸ mem_image_of_mem B.e (mem_univ _)
                · exact (mem_singleton.mp h1) ▸ mem_image_of_mem B.e (mem_univ _)
              exact hdisj_cut_B (exit i) (hexit_cut i) heB
            have h1' : B.e (prevFin (by omega) i) ∉ ({B.e i, exit i} : Finset E) := by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨hne_prev, fun h => hex_notB (by simp [← h])⟩
            have h2' : B.e i ∉ ({exit i} : Finset E) := by
              simp only [mem_singleton]; intro h; exact hex_notB (by simp [← h])
            rw [sum_insert h1', sum_insert h2', sum_singleton, add_assoc]
          have hiW : i ∈ W ↔ exit i ∈ A := by simp [W]
          rw [hcard_inter] at hev; simp only [hiW]; omega
        have hstep_arc : ∀ i : Fin k,
            ((if B.e (prevFin (by omega) i) ∈ arcEdges W b then 1 else 0) +
             (if B.e i ∈ arcEdges W b then 1 else 0) +
             (if i ∈ W then 1 else 0)) % 2 = 0 := by
          intro i
          have hp := harc_parity W hWev i
          have hmem : ∀ t : Fin k, B.e t ∈ arcEdges W b ↔
              t ∈ (if b then Finset.univ \ arcSet0 k W else arcSet0 k W) := fun t => by
            simp only [arcEdges, mem_image]
            exact ⟨fun ⟨s, hs, hse⟩ => (B.e_inj hS hse) ▸ hs, fun ht => ⟨t, ht, rfl⟩⟩
          simp only [hmem]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hp
          · simp only [↓reduceIte, mem_sdiff, mem_univ, true_and]
            by_cases h1 : prevFin (by omega) i ∈ arcSet0 k W <;>
              by_cases h2 : i ∈ arcSet0 k W <;>
              by_cases h3 : i ∈ W <;> simp [h1, h2, h3] at hp ⊢
        -- Base at `k - 1`: `B.e ⟨k - 1, _⟩ ∈ A ↔ B.e ⟨k - 1, _⟩ ∈ arcEdges W b`!
        have hlast_not : (⟨k - 1, by omega⟩ : Fin k) ∉ arcSet0 k W := by
          simp only [arcSet0, mem_filter, mem_univ, true_and]
          have hfilt : (Finset.univ.filter fun j : Fin k => j.val ≤ k - 1 ∧ j ∈ W) = W := by
            ext j; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
          rw [hfilt, Nat.even_iff.mp hWev]; decide
        have hbase : B.e ⟨k - 1, by omega⟩ ∈ A ↔ B.e ⟨k - 1, by omega⟩ ∈ arcEdges W b := by
          have hmem : B.e ⟨k - 1, by omega⟩ ∈ arcEdges W b ↔ b = true := by
            simp only [arcEdges, mem_image]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, iff_false, not_exists, not_and]
              intro a ha hEq; exact hlast_not ((B.e_inj hS hEq) ▸ ha)
            · simp only [↓reduceIte, iff_true]
              exact ⟨⟨k - 1, by omega⟩, mem_sdiff.mpr ⟨mem_univ _, hlast_not⟩, rfl⟩
          rw [hmem]; simp [b]
        -- Induct on `t = 0, 1, ..., k - 1`!
        have hind : ∀ t : ℕ, (ht : t < k) → (B.e ⟨t, ht⟩ ∈ A ↔ B.e ⟨t, ht⟩ ∈ arcEdges W b) := by
          intro t
          induction t with
          | zero =>
            intro h0
            have hp0 : prevFin (by omega) ⟨0, h0⟩ = ⟨k - 1, by omega⟩ := by
              ext; simp [prevFin, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
            have h1 := hstep ⟨0, h0⟩; have h2 := hstep_arc ⟨0, h0⟩
            rw [hp0] at h1 h2
            by_cases hA0 : B.e ⟨0, h0⟩ ∈ A <;> by_cases hB0 : B.e ⟨0, h0⟩ ∈ arcEdges W b <;>
              by_cases hL : B.e ⟨k - 1, by omega⟩ ∈ A <;> by_cases hW0 : (⟨0, h0⟩ : Fin k) ∈ W <;>
              simp [hA0, hB0, hL, hbase.mp, mt hbase.mpr, hW0] at h1 h2 ⊢
          | succ m ih =>
            intro hm
            have hpm : prevFin (by omega) ⟨m + 1, hm⟩ = ⟨m, by omega⟩ := by
              ext; simp only [prevFin]
              have : m + 1 + k - 1 = m + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h1 := hstep ⟨m + 1, hm⟩; have h2 := hstep_arc ⟨m + 1, hm⟩
            rw [hpm] at h1 h2
            have ihm := ih (by omega)
            by_cases hA1 : B.e ⟨m + 1, hm⟩ ∈ A <;> by_cases hB1 : B.e ⟨m + 1, hm⟩ ∈ arcEdges W b <;>
              by_cases hM : B.e ⟨m, by omega⟩ ∈ A <;> by_cases hWm : (⟨m + 1, hm⟩ : Fin k) ∈ W <;>
              simp [hA1, hB1, hM, ihm.mp, mt ihm.mpr, hWm] at h1 h2 ⊢
        intro i; exact hind i.val i.isLt
      refine ⟨⟨W, ZR, b⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hWev⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, inter_subset_right, hZRT⟩, mem_univ b⟩⟩, ?_⟩
      ext e
      simp only [fullA, mem_union, ZR, mem_inter, exitEdges, mem_image, W, mem_filter, mem_univ, true_and]
      constructor
      · rintro ((⟨heA, _⟩ | ⟨i, hiA, rfl⟩) | heArc)
        · exact heA
        · exact hiA
        · rcases mem_image.mp heArc with ⟨t, _, rfl⟩
          exact (harc_eq t).mpr heArc
      · intro heA
        by_cases ha : H.a e ∈ B.verts <;> by_cases hb : H.b e ∈ B.verts
        · have heB : e ∈ B.edges := hch ▸ mem_filter.mpr ⟨mem_univ _, ha, hb⟩
          rcases mem_image.mp heB with ⟨t, _, rfl⟩
          exact Or.inr ((harc_eq t).mp heA)
        · have hcut : e ∈ H.cut B.verts := mem_filter.mpr ⟨mem_univ _, by tauto⟩
          rw [hcut_eq_exits] at hcut
          rcases mem_image.mp hcut with ⟨i, _, rfl⟩
          exact Or.inl (Or.inr ⟨i, heA, rfl⟩)
        · have hcut : e ∈ H.cut B.verts := mem_filter.mpr ⟨mem_univ _, by tauto⟩
          rw [hcut_eq_exits] at hcut
          rcases mem_image.mp hcut with ⟨i, _, rfl⟩
          exact Or.inl (Or.inr ⟨i, heA, rfl⟩)
        · exact Or.inl (Or.inl ⟨heA, mem_filter.mpr ⟨mem_univ _, mem_compl.mpr ha, mem_compl.mpr hb⟩⟩)
    · intro _ _; rfl
  -- Step 4: Bound `(2a - k) * (cPlus A₀ - cPlus A₁) ≤ lossTerm k W` for every even `W` and `ZR ∈ extFiber W`!
  have hpair_loss : ∀ W ∈ evenFink, ∀ ZR ∈ extFiber W,
      let A₀ := fullA W ZR false
      let A₁ := fullA W ZR true
      let a := (arcSet0 k W).card
      ((k : ℝ) * ((H.cPlus A₀ : ℝ) + (H.cPlus A₁ : ℝ)) -
       2 * (((k - a : ℕ) : ℝ) * (H.cPlus A₀ : ℝ) + (a : ℝ) * (H.cPlus A₁ : ℝ))) ≤
      (lossTerm k W : ℝ) := by
    intro W hW ZR hZR
    dsimp only
    set A₀ := fullA W ZR false
    set A₁ := fullA W ZR true
    set a := (arcSet0 k W).card
    have ha_le : a ≤ k := by calc a ≤ (Finset.univ : Finset (Fin k)).card := card_le_univ _
      _ = k := by simp
    have hdiff_id : (k : ℝ) * ((H.cPlus A₀ : ℝ) + (H.cPlus A₁ : ℝ)) -
        2 * (((k - a : ℕ) : ℝ) * (H.cPlus A₀ : ℝ) + (a : ℝ) * (H.cPlus A₁ : ℝ)) =
        (2 * (a : ℝ) - (k : ℝ)) * ((H.cPlus A₀ : ℝ) - (H.cPlus A₁ : ℝ)) := by
      rw [Nat.cast_sub ha_le]; ring
    rw [hdiff_id]
    have hZRsub := (mem_filter.mp hZR).2.1
    -- Both `A₀` and `A₁` are even subgraphs of `H`!
    -- Helper: components of `A_b` NOT meeting `B.verts` are IDENTICAL for `b = false` and `b = true`!
    have hA_even : ∀ b : Bool, H.EvenSubgraph (fullA W ZR b) := by
      intro b
      -- We already proved `fullA W ZR b ∈ H.cycleSpace` implicitly in `hsum_decomp`; deduce via `sum_decomp`?
      -- Even simpler: prove directly from `hsum_decomp (fun A => if A = fullA W ZR b then 1 else 0)`!
      by_contra hnot
      have h1 := hsum_decomp (fun A => if A = fullA W ZR b then (1 : ℝ) else 0)
      have hLHS0 : ∑ A ∈ H.cycleSpace, (if A = fullA W ZR b then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun A hA => by
          rw [if_neg]; intro heq; exact hnot (heq ▸ (mem_filter.mp hA).2)
      have hRHS_pos : (1 : ℝ) ≤ ∑ W' ∈ evenFink, ∑ ZR' ∈ extFiber W',
          ((if fullA W' ZR' false = fullA W ZR b then (1 : ℝ) else 0) +
           (if fullA W' ZR' true = fullA W ZR b then (1 : ℝ) else 0)) := by
        have hterm : (1 : ℝ) ≤ (if fullA W ZR false = fullA W ZR b then (1 : ℝ) else 0) +
            (if fullA W ZR true = fullA W ZR b then (1 : ℝ) else 0) := by
          cases b
          · simp only [↓reduceIte]
            have : (0 : ℝ) ≤ if fullA W ZR true = fullA W ZR false then 1 else 0 := by split_ifs <;> norm_num
            linarith
          · simp only [↓reduceIte]
            have : (0 : ℝ) ≤ if fullA W ZR false = fullA W ZR true then 1 else 0 := by split_ifs <;> norm_num
            linarith
        have hinner : (1 : ℝ) ≤ ∑ ZR' ∈ extFiber W,
            ((if fullA W ZR' false = fullA W ZR b then (1 : ℝ) else 0) +
             (if fullA W ZR' true = fullA W ZR b then (1 : ℝ) else 0)) :=
          hterm.trans (Finset.single_le_sum (f := fun ZR' =>
            (if fullA W ZR' false = fullA W ZR b then (1 : ℝ) else 0) +
            (if fullA W ZR' true = fullA W ZR b then (1 : ℝ) else 0))
            (fun _ _ => by split_ifs <;> norm_num) hZR)
        exact hinner.trans (Finset.single_le_sum (f := fun W' => ∑ ZR' ∈ extFiber W',
            ((if fullA W' ZR' false = fullA W ZR b then (1 : ℝ) else 0) +
             (if fullA W' ZR' true = fullA W ZR b then (1 : ℝ) else 0)))
            (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) hW)
      linarith
    -- Split `H.nonemptyComps (fullA W ZR b)` into `offB b` (disjoint from `B.verts`) and `onB b` (meeting `B.verts`).
    let offB (b : Bool) := (H.nonemptyComps (fullA W ZR b)).filter fun c =>
      ∀ v ∈ B.verts, Quotient.mk (H.compSetoid (fullA W ZR b)) v ≠ c
    let onB (b : Bool) := (H.nonemptyComps (fullA W ZR b)).filter fun c =>
      ∃ v ∈ B.verts, Quotient.mk (H.compSetoid (fullA W ZR b)) v = c
    have hsplit_b : ∀ b : Bool, H.cPlus (fullA W ZR b) = (offB b).card + (onB b).card := fun b => by
      have hd : Disjoint (offB b) (onB b) := by
        rw [Finset.disjoint_left]; intro c h1 h2
        rcases (mem_filter.mp h2).2 with ⟨v, hv, rfl⟩; exact (mem_filter.mp h1).2 v hv rfl
      have hu : offB b ∪ onB b = H.nonemptyComps (fullA W ZR b) := by
        ext c; simp only [offB, onB, mem_union, mem_filter]
        by_cases h : ∃ v ∈ B.verts, Quotient.mk (H.compSetoid (fullA W ZR b)) v = c
        · simp [h]
        · have hall : ∀ v ∈ B.verts, Quotient.mk (H.compSetoid (fullA W ZR b)) v ≠ c := fun v hv heq => h ⟨v, hv, heq⟩
          exact ⟨fun hc => hc.elim And.left And.left, fun hc => Or.inl ⟨hc, hall⟩⟩
      rw [← card_union_of_disjoint hd, hu]; rfl
    -- Prove `(offB false).card = (offB true).card`!
    -- Any walk in `fullA W ZR b` starting at `u ∈ B.vertsᶜ` that never touches `B.verts` uses ONLY edges of `ZR`!
    have hoff_reach : ∀ (b : Bool) (u : V), u ∉ B.verts →
        (∀ v ∈ B.verts, ¬ H.reach (fullA W ZR b) u v) →
        ∀ z : V, H.reach (fullA W ZR b) u z ↔ H.reach ZR u z := by
      intro b u hu hno z
      constructor
      · intro hr
        induction hr with
        | refl => exact H.reach_refl ZR u
        | @tail p q hrp hpq ih =>
          rcases hpq with ⟨e, heA, hpair⟩
          have hp_notB : p ∉ B.verts := fun hp => hno p hp hrp
          have hq_notB : q ∉ B.verts := fun hq =>
            hno q hq (H.reach_trans hrp (Relation.ReflTransGen.single ⟨e, heA, hpair⟩))
          have heZR : e ∈ ZR := by
            rcases mem_union.mp heA with h12 | heArc
            · rcases mem_union.mp h12 with heZ | heEx
              · exact heZ
              · exfalso
                rcases mem_image.mp heEx with ⟨i, _, rfl⟩
                have hc := (mem_filter.mp (hexit_cut i)).2
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hc (iff_of_false hp_notB hq_notB)
                · exact hc (iff_of_false hq_notB hp_notB)
            · exfalso
              rcases mem_image.mp heArc with ⟨t, _, rfl⟩
              have hb := (mem_filter.mp (B.edges_subset_inside (mem_image_of_mem B.e (mem_univ t)))).2
              rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact hp_notB hb.1
              · exact hp_notB hb.2
          exact H.reach_trans ih (Relation.ReflTransGen.single ⟨e, heZR, hpair⟩)
      · intro hr; exact H.reach_mono (subset_union_left.trans subset_union_left) hr
    have hoff_eq : (offB false).card = (offB true).card := by
      -- Both biject with `{c ∈ H.nonemptyComps ZR | ∀ v ∈ B.verts, ¬ reach (fullA false) ...}` — even simpler,
      -- map directly from `offB false` to `offB true` via representative edge `e ∈ ZR`!
      have hedge_in_ZR : ∀ (b : Bool) (c : H.Comp (fullA W ZR b)), c ∈ offB b →
          ∃ e ∈ ZR, Quotient.mk (H.compSetoid (fullA W ZR b)) (H.a e) = c := by
        intro b c hc
        obtain ⟨hcne, hnoB⟩ := mem_filter.mp hc
        rcases (mem_filter.mp hcne).2 with ⟨e, heA, rfl⟩
        have ha_notB : H.a e ∉ B.verts := fun h => hnoB (H.a e) h rfl
        have hb_notB : H.b e ∉ B.verts := fun h =>
          hnoB (H.b e) h (Quotient.sound (Relation.ReflTransGen.single ⟨e, heA, Or.inr ⟨rfl, rfl⟩⟩))
        have heZR : e ∈ ZR := by
          rcases mem_union.mp heA with h12 | heArc
          · rcases mem_union.mp h12 with heZ | heEx
            · exact heZ
            · exfalso; rcases mem_image.mp heEx with ⟨i, _, rfl⟩
              exact (mem_filter.mp (hexit_cut i)).2 (iff_of_false ha_notB hb_notB)
          · exfalso; rcases mem_image.mp heArc with ⟨t, _, rfl⟩
            exact ha_notB (mem_filter.mp (B.edges_subset_inside (mem_image_of_mem B.e (mem_univ t)))).2.1
        exact ⟨e, heZR, rfl⟩
      have hnoB_transfer : ∀ (b₁ b₂ : Bool) (u : V), u ∉ B.verts →
          (∀ v ∈ B.verts, ¬ H.reach (fullA W ZR b₁) u v) →
          ∀ z : V, H.reach (fullA W ZR b₂) u z → H.reach ZR u z ∧ z ∉ B.verts := by
        intro b₁ b₂ u hu hno₁ z hrz
        induction hrz with
        | refl => exact ⟨H.reach_refl ZR u, hu⟩
        | @tail p q _ hpq ih =>
          rcases hpq with ⟨e, heA2, hpair⟩
          rcases mem_union.mp heA2 with h12 | heArc
          · rcases mem_union.mp h12 with heZ | heEx
            · have hb := (mem_filter.mp (hZRsub heZ)).2
              have hq_notB : q ∉ B.verts := by
                rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact mem_compl.mp hb.2; exact mem_compl.mp hb.1]
              exact ⟨H.reach_trans ih.1 (Relation.ReflTransGen.single ⟨e, heZ, hpair⟩), hq_notB⟩
            · exfalso
              -- `e ∈ exitEdges W ⊆ fullA W ZR b₁` connects `p ∉ B.verts` to `q ∈ B.verts`!
              rcases mem_image.mp heEx with ⟨i, hiW, rfl⟩
              have hc := (mem_filter.mp (hexit_cut i)).2
              have hqB : q ∈ B.verts := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [by_contra h; by_contra h]
                · exact hc (iff_of_false ih.2 h)
                · exact hc (iff_of_false h ih.2)
              have hr1 : H.reach (fullA W ZR b₁) u q :=
                H.reach_trans (H.reach_mono (subset_union_left.trans subset_union_left) ih.1)
                  (Relation.ReflTransGen.single ⟨exit i, mem_union_left _ (mem_union_right _ heEx), hpair⟩)
              exact hno₁ q hqB hr1
          · exfalso; rcases mem_image.mp heArc with ⟨t, _, rfl⟩
            have hb := (mem_filter.mp (B.edges_subset_inside (mem_image_of_mem B.e (mem_univ t)))).2
            rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact ih.2 hb.1; exact ih.2 hb.2]
      refine Finset.card_bij
        (fun c hc => Quotient.mk (H.compSetoid (fullA W ZR true)) (H.a (hedge_in_ZR false c hc).choose))
        ?_ ?_ ?_
      · intro c hc
        set e := (hedge_in_ZR false c hc).choose
        have heZ : e ∈ ZR := (hedge_in_ZR false c hc).choose_spec.1
        have hce : Quotient.mk (H.compSetoid (fullA W ZR false)) (H.a e) = c := (hedge_in_ZR false c hc).choose_spec.2
        have ha_notB : H.a e ∉ B.verts := mem_compl.mp (mem_filter.mp (hZRsub heZ)).2.1
        have hno0 : ∀ v ∈ B.verts, ¬ H.reach (fullA W ZR false) (H.a e) v := fun v hv hr =>
          (mem_filter.mp hc).2 v hv ((Quotient.sound (H.reach_symm hr)).trans hce)
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, e,
          mem_union_left _ (mem_union_left _ heZ), rfl⟩, ?_⟩
        intro v hv hEq
        exact (hnoB_transfer false true (H.a e) ha_notB hno0 v (H.reach_symm (Quotient.exact hEq))).2 hv
      · intro c₁ hc₁ c₂ hc₂ heq
        set e₁ := (hedge_in_ZR false c₁ hc₁).choose
        have he₁Z : e₁ ∈ ZR := (hedge_in_ZR false c₁ hc₁).choose_spec.1
        have hc₁e : Quotient.mk (H.compSetoid (fullA W ZR false)) (H.a e₁) = c₁ := (hedge_in_ZR false c₁ hc₁).choose_spec.2
        set e₂ := (hedge_in_ZR false c₂ hc₂).choose
        have hc₂e : Quotient.mk (H.compSetoid (fullA W ZR false)) (H.a e₂) = c₂ := (hedge_in_ZR false c₂ hc₂).choose_spec.2
        have ha₁_notB : H.a e₁ ∉ B.verts := mem_compl.mp (mem_filter.mp (hZRsub he₁Z)).2.1
        have hno1 : ∀ v ∈ B.verts, ¬ H.reach (fullA W ZR false) (H.a e₁) v := fun v hv hr =>
          (mem_filter.mp hc₁).2 v hv ((Quotient.sound (H.reach_symm hr)).trans hc₁e)
        have hrZ := (hnoB_transfer false true (H.a e₁) ha₁_notB hno1 (H.a e₂) (Quotient.exact heq)).1
        rw [← hc₁e, ← hc₂e]
        exact Quotient.sound (H.reach_mono (subset_union_left.trans subset_union_left) hrZ)
      · intro d hd
        obtain ⟨e, heZ, hde⟩ := hedge_in_ZR true d hd
        have ha_notB : H.a e ∉ B.verts := mem_compl.mp (mem_filter.mp (hZRsub heZ)).2.1
        have hno1 : ∀ v ∈ B.verts, ¬ H.reach (fullA W ZR true) (H.a e) v := fun v hv hr =>
          (mem_filter.mp hd).2 v hv ((Quotient.sound (H.reach_symm hr)).trans hde)
        let c := Quotient.mk (H.compSetoid (fullA W ZR false)) (H.a e)
        have hc_mem : c ∈ offB false := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, e,
            mem_union_left _ (mem_union_left _ heZ), rfl⟩, ?_⟩
          intro v hv hEq
          exact (hnoB_transfer true false (H.a e) ha_notB hno1 v (H.reach_symm (Quotient.exact hEq))).2 hv
        refine ⟨c, hc_mem, ?_⟩
        set e₀ := (hedge_in_ZR false c hc_mem).choose
        have hc₀ : Quotient.mk (H.compSetoid (fullA W ZR false)) (H.a e₀) = c := (hedge_in_ZR false c hc_mem).choose_spec.2
        have hrZ := (hnoB_transfer true false (H.a e) ha_notB hno1 (H.a e₀) (H.reach_symm (Quotient.exact hc₀))).1
        rw [← hde]
        exact Quotient.sound (H.reach_mono (subset_union_left.trans subset_union_left) (H.reach_symm hrZ))
    -- Now split on `W = ∅` vs `W ≠ ∅`!
    by_cases hW0 : W = ∅
    · -- `W = ∅`: `arcSet0 k ∅ = ∅` (`a = 0`), `onB false = ∅`, `onB true` has card `1` (the circuit `B`)!
      have ha0 : a = 0 := by
        simp [a, arcSet0, hW0]
      have hon0 : (onB false).card = 0 := by
        rw [card_eq_zero]; ext c; simp only [onB, mem_filter, notMem_empty, iff_false, not_and]
        rintro hcne ⟨v, hvB, rfl⟩
        -- Every `v ∈ B.verts` is isolated in `fullA ∅ ZR false = ZR`!
        have hiso : v ∈ H.isoSet (fullA W ZR false) := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          ext e; simp only [mem_inter, fullA, hW0, exitEdges, image_empty, union_empty, arcEdges,
            Bool.false_eq_true, ↓reduceIte, arcSet0, notMem_empty, iff_false, not_and]
          have h0 : (Finset.univ.filter fun i : Fin k => (Finset.univ.filter fun j : Fin k => j.val ≤ i.val ∧ False).card % 2 = 1) = ∅ := by
            ext i; simp
          simp only [h0, image_empty, union_empty]
          intro hst heZ
          have hb := (mem_filter.mp (hZRsub heZ)).2
          rcases (H.mem_starAt _ _).mp hst with ha | hb'
          · exact (mem_compl.mp hb.1) (ha ▸ hvB)
          · exact (mem_compl.mp hb.2) (hb' ▸ hvB)
        rcases (mem_filter.mp hcne).2 with ⟨e, heA, heq⟩
        have hve := H.reach_eq_of_mem_isoSet hiso (H.reach_symm (Quotient.exact heq))
        have : e ∈ H.starAt v ∩ fullA W ZR false := mem_inter.mpr ⟨(H.mem_starAt _ _).mpr (Or.inl hve.symm), heA⟩
        rw [(mem_filter.mp hiso).2] at this; exact notMem_empty e this
      have hon1 : (onB true).card = 1 := by
        have harc_all : arcEdges W true = B.edges := by
          have h0 : arcSet0 k W = ∅ := by ext i; simp [arcSet0, hW0]
          simp [arcEdges, h0, Circuit.edges]
        have hB_sub : B.edges ⊆ fullA W ZR true := by rw [← harc_all]; exact subset_union_right
        have heq_on1 : onB true = {Quotient.mk (H.compSetoid (fullA W ZR true)) (B.v ⟨0, by omega⟩)} := by
          ext c; simp only [mem_singleton]
          constructor
          · intro hc
            rcases (mem_filter.mp hc).2 with ⟨v, hvB, rfl⟩
            rcases mem_image.mp hvB with ⟨i, _, rfl⟩
            exact Quotient.sound (H.reach_mono hB_sub (B.reach_edges i ⟨0, by omega⟩))
          · rintro rfl
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, B.e ⟨0, by omega⟩,
              hB_sub (mem_image_of_mem B.e (mem_univ _)), ?_⟩, B.v ⟨0, by omega⟩,
              mem_image_of_mem B.v (mem_univ _), rfl⟩
            apply Quotient.sound
            have ha : H.a (B.e ⟨0, by omega⟩) ∈ ({B.v ⟨0, by omega⟩, B.v (nextFin (by omega) ⟨0, by omega⟩)} : Finset V) := by
              rw [← B.adj ⟨0, by omega⟩]; simp
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with h | h
            · rw [h]
            · rw [h]; exact H.reach_mono hB_sub (B.reach_edges _ _)
        rw [heq_on1, card_singleton]
      have hc0 : H.cPlus A₀ = (offB false).card + (onB false).card := hsplit_b false
      have hc1 : H.cPlus A₁ = (offB true).card + (onB true).card := hsplit_b true
      rw [hon0] at hc0; rw [hon1] at hc1
      have hdiff1 : (H.cPlus A₀ : ℝ) - (H.cPlus A₁ : ℝ) = -1 := by
        have hnat : H.cPlus A₁ = H.cPlus A₀ + 1 := by omega
        rw [hnat]; push_cast; ring
      rw [hdiff1, ha0]
      simp [lossTerm, hW0]
    · -- `W ≠ ∅`: prove `1 ≤ (onB b).card ≤ W.card / 2` for both `b = false` and `b = true`!
      have hW_ne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW0
      have hW_even := (mem_filter.mp hW).2
      have hW_ge2 : 2 ≤ W.card := by have := hW_ne.card_pos; rcases hW_even with ⟨s, hs⟩; omega
      -- Helper: any proper subset `F ⊂ B.edges` is ACYCLIC (contains NO nonempty even subgraph)!
      have hacyclic_B : ∀ (F : Finset E), F ⊂ B.edges → ∀ (C : Finset E), C ⊆ F → H.EvenSubgraph C → C = ∅ := by
        intro F hFss C hCF hCev
        by_contra hCne
        obtain ⟨l, Dc, hl_le⟩ := exists_circuit_of_nonempty_evenSubgraph H hC hS hCev
          (Finset.nonempty_iff_ne_empty.mpr hCne)
        have hF_lt : F.card < k := by rw [← B.card_edges hS]; exact card_lt_card hFss
        have hl_lt : l < k := lt_of_le_of_lt (hl_le.trans (card_le_card hCF)) hF_lt
        exact (hmin l Dc.hk hl_lt).false Dc
      -- Check `arcEdges W false ⊂ B.edges` AND `arcEdges W true ⊂ B.edges`!
      have harc_ss : ∀ b : Bool, arcEdges W b ⊂ B.edges := by
        intro b
        have hsub : arcEdges W b ⊆ B.edges := by
          intro e he; rcases mem_image.mp he with ⟨t, _, rfl⟩; exact mem_image_of_mem B.e (mem_univ t)
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub, fun heq => ?_⟩
        cases b
        · -- `B.e ⟨k-1, _⟩ ∉ arcEdges W false`:
          have hlast_not : (⟨k - 1, by omega⟩ : Fin k) ∉ arcSet0 k W := by
            simp only [arcSet0, mem_filter, mem_univ, true_and]
            have hfilt : (Finset.univ.filter fun j : Fin k => j.val ≤ k - 1 ∧ j ∈ W) = W := by
              ext j; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
            rw [hfilt, Nat.even_iff.mp hW_even]; decide
          have : B.e ⟨k - 1, by omega⟩ ∈ arcEdges W false := heq ▸ mem_image_of_mem B.e (mem_univ _)
          rcases mem_image.mp this with ⟨t, ht, hte⟩
          exact hlast_not ((B.e_inj hS hte) ▸ ht)
        · -- Since `W` is nonempty, its minimum element `i₀ ∈ W` lies in `arcSet0 k W` (parity `1`), so `B.e i₀ ∉ arcEdges W true`!
          let i₀ := W.min' hW_ne
          have hi₀_mem : i₀ ∈ W := min'_mem W hW_ne
          have hi₀_in : i₀ ∈ arcSet0 k W := by
            simp only [arcSet0, mem_filter, mem_univ, true_and]
            have hfilt : (Finset.univ.filter fun j : Fin k => j.val ≤ i₀.val ∧ j ∈ W) = {i₀} := by
              ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
              constructor
              · rintro ⟨hle, hjW⟩
                have hge : i₀ ≤ j := min'_le W j hjW
                exact Fin.ext (le_antisymm hle hge)
              · rintro rfl; exact ⟨le_rfl, hi₀_mem⟩
            rw [hfilt, card_singleton]
          have : B.e i₀ ∈ arcEdges W true := heq ▸ mem_image_of_mem B.e (mem_univ _)
          rcases mem_image.mp this with ⟨t, ht, hte⟩
          exact (mem_sdiff.mp ht).2 ((B.e_inj hS hte) ▸ hi₀_in)
      -- Prove `1 ≤ (onB b).card` and `2 * (onB b).card ≤ W.card` for `b ∈ {false, true}`!
      have hon_bounds : ∀ b : Bool, 1 ≤ (onB b).card ∧ (onB b).card ≤ W.card / 2 := by
        intro b
        let Ab := fullA W ZR b
        have hAbe := hA_even b
        constructor
        · obtain ⟨i₀, hi₀W⟩ := hW_ne
          have hexA : exit i₀ ∈ Ab := mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i₀, hi₀W, rfl⟩))
          refine card_pos.mpr ⟨Quotient.mk (H.compSetoid Ab) (B.v i₀), mem_filter.mpr ⟨?_, B.v i₀,
            mem_image_of_mem B.v (mem_univ i₀), rfl⟩⟩
          refine mem_filter.mpr ⟨mem_univ _, exit i₀, hexA, Quotient.sound ?_⟩
          rcases (H.mem_starAt (B.v i₀) (exit i₀)).mp (hexit_star i₀) with ha | hb
          · rw [ha]
          · exact Relation.ReflTransGen.single ⟨exit i₀, hexA, Or.inl ⟨rfl, hb⟩⟩
        · -- Every `c ∈ onB b` contains at least 2 distinct indices `i ∈ W` (since `cut (S_c ∩ B.verts) ∩ Ab`
          -- is a nonempty even subset of `exitEdges W`!)
          let S_c (c : H.Comp Ab) : Finset V :=
            B.verts.filter fun v => Quotient.mk (H.compSetoid Ab) v = c
          let W_c (c : H.Comp Ab) : Finset (Fin k) :=
            W.filter fun i => Quotient.mk (H.compSetoid Ab) (B.v i) = c
          have hdisj_W : Set.PairwiseDisjoint (onB b : Set (H.Comp Ab)) W_c := by
            intro c₁ _ c₂ _ hne
            change Disjoint (W_c c₁) (W_c c₂)
            rw [Finset.disjoint_left]; intro i h1 h2
            exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
          have hge2_c : ∀ c ∈ onB b, 2 ≤ (W_c c).card := by
            intro c hc
            -- Show `H.cut (S_c c) ∩ Ab = (W_c c).image exit`!
            have hcut_eq : H.cut (S_c c) ∩ Ab = (W_c c).image exit := by
              ext e; simp only [mem_inter, mem_image, W_c, mem_filter]
              constructor
              · rintro ⟨hcut, heA⟩
                have hc' := (mem_filter.mp hcut).2
                -- Endpoints of `e` are in the SAME component of `Ab`!
                have hsame_c : Quotient.mk (H.compSetoid Ab) (H.a e) = Quotient.mk (H.compSetoid Ab) (H.b e) :=
                  Quotient.sound (Relation.ReflTransGen.single ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩)
                -- Hence `e` MUST cross `B.verts` (otherwise `a e ∈ S_c c ↔ b e ∈ S_c c`)!
                have hcrossB : e ∈ H.cut B.verts := by
                  refine mem_filter.mpr ⟨mem_univ _, fun hiff => hc' ?_⟩
                  simp only [S_c, mem_filter, hsame_c, hiff]
                rw [hcut_eq_exits] at hcrossB
                rcases mem_image.mp hcrossB with ⟨i, _, rfl⟩
                -- And `exit i ∈ Ab` implies `i ∈ W`!
                have hiW : i ∈ W := by
                  rcases mem_union.mp heA with h12 | heArc
                  · rcases mem_union.mp h12 with heZ | heEx
                    · exfalso
                      have hb := (mem_filter.mp (hZRsub heZ)).2
                      exact (mem_filter.mp (hexit_cut i)).2 (iff_of_false (mem_compl.mp hb.1) (mem_compl.mp hb.2))
                    · rcases mem_image.mp heEx with ⟨j, hjW, hje⟩; exact (hexit_inj hje) ▸ hjW
                  · exfalso; rcases mem_image.mp heArc with ⟨t, _, ht⟩
                    have hb := (mem_filter.mp (B.edges_subset_inside (ht ▸ mem_image_of_mem B.e (mem_univ t)))).2
                    exact (mem_filter.mp (hexit_cut i)).2 (iff_of_true hb.1 hb.2)
                -- And `B.v i ∈ S_c c`, so `mk (B.v i) = c`!
                have hvi_c : Quotient.mk (H.compSetoid Ab) (B.v i) = c := by
                  have hor : H.a (exit i) ∈ S_c c ∨ H.b (exit i) ∈ S_c c := by tauto
                  rcases hor with ha | hb
                  · have h1 := (mem_filter.mp ha).2
                    rcases (H.mem_starAt (B.v i) (exit i)).mp (hexit_star i) with h | h
                    · exact h ▸ h1
                    · exact h ▸ (hsame_c.symm.trans h1)
                  · have h1 := (mem_filter.mp hb).2
                    rcases (H.mem_starAt (B.v i) (exit i)).mp (hexit_star i) with h | h
                    · exact h ▸ (hsame_c.trans h1)
                    · exact h ▸ h1
                exact ⟨i, ⟨hiW, hvi_c⟩, rfl⟩
              · rintro ⟨i, ⟨hiW, hvi_c⟩, rfl⟩
                have heA : exit i ∈ Ab := mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i, hiW, rfl⟩))
                refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, heA⟩
                have hbi : B.v i ∈ B.verts := mem_image_of_mem B.v (mem_univ i)
                have hcutB := (mem_filter.mp (hexit_cut i)).2
                rcases (H.mem_starAt (B.v i) (exit i)).mp (hexit_star i) with ha | hb
                · have hnb : H.b (exit i) ∉ B.verts := fun h => hcutB (iff_of_true (ha ▸ hbi) h)
                  intro hiff
                  have : H.b (exit i) ∈ S_c c := hiff.mp (mem_filter.mpr ⟨ha ▸ hbi, ha ▸ hvi_c⟩)
                  exact hnb (mem_filter.mp this).1
                · have hna : H.a (exit i) ∉ B.verts := fun h => hcutB (iff_of_true h (hb ▸ hbi))
                  intro hiff
                  have : H.a (exit i) ∈ S_c c := hiff.mpr (mem_filter.mpr ⟨hb ▸ hbi, hb ▸ hvi_c⟩)
                  exact hna (mem_filter.mp this).1
            have hev_W : Even (W_c c).card := by
              have := H.even_cut_of_evenSubgraph hAbe (S_c c)
              rw [hcut_eq, card_image_of_injective _ hexit_inj] at this; exact this
            -- Show `W_c c` is NONEMPTY (otherwise `Ab ∩ H.inside (S_c c)` would be a nonempty even subgraph in `arcEdges W b ⊂ B.edges`!)
            have hne_W : (W_c c).Nonempty := by
              by_contra h0
              have hW0' : W_c c = ∅ := not_nonempty_iff_eq_empty.mp h0
              have hcut0 : H.cut (S_c c) ∩ Ab = ∅ := by rw [hcut_eq, hW0', image_empty]
              let Csub := Ab ∩ H.inside (S_c c)
              have hCsub_ev : H.EvenSubgraph Csub := by
                intro v
                by_cases hv : v ∈ S_c c
                · have heq_st : H.starAt v ∩ Csub = H.starAt v ∩ Ab := by
                    ext e; simp only [mem_inter, Csub]
                    constructor
                    · rintro ⟨hst, heA, _⟩; exact ⟨hst, heA⟩
                    · rintro ⟨hst, heA⟩
                      refine ⟨hst, heA, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
                      have hnc : e ∉ H.cut (S_c c) := fun hc =>
                        notMem_empty e (hcut0 ▸ mem_inter.mpr ⟨hc, heA⟩)
                      have hsame : H.a e ∈ S_c c ↔ H.b e ∈ S_c c := by
                        by_contra h; exact hnc (mem_filter.mpr ⟨mem_univ _, h⟩)
                      rcases (H.mem_starAt _ _).mp hst with ha | hb
                      · exact ⟨ha ▸ hv, hsame.mp (ha ▸ hv)⟩
                      · exact ⟨hsame.mpr (hb ▸ hv), hb ▸ hv⟩
                  rw [heq_st]; exact hAbe v
                · have hempty : H.starAt v ∩ Csub = ∅ := by
                    ext e; simp only [mem_inter, Csub, notMem_empty, iff_false, not_and]
                    intro hst _ hins; have hb := (mem_filter.mp hins).2
                    rcases (H.mem_starAt _ _).mp hst with rfl | rfl <;> [exact hv hb.1; exact hv hb.2]
                  rw [hempty, card_empty]; exact Even.zero
              have hCsub_arc : Csub ⊆ arcEdges W b := by
                intro e he
                obtain ⟨heA, hins⟩ := mem_inter.mp he
                have haB : H.a e ∈ B.verts := (mem_filter.mp (mem_filter.mp hins).2.1).1
                have hbB : H.b e ∈ B.verts := (mem_filter.mp (mem_filter.mp hins).2.2).1
                rcases mem_union.mp heA with h12 | heArc
                · rcases mem_union.mp h12 with heZ | heEx
                  · exact absurd haB (mem_compl.mp (mem_filter.mp (hZRsub heZ)).2.1)
                  · rcases mem_image.mp heEx with ⟨i, _, rfl⟩
                    exact absurd (iff_of_true haB hbB) (mem_filter.mp (hexit_cut i)).2
                · exact heArc
              have hCsub_ne : Csub.Nonempty := by
                -- `c ∈ onB b` means `c` has some vertex `v ∈ B.verts` AND `c ∈ H.nonemptyComps Ab`,
                -- so `v` is NOT isolated in `Ab`, hence has some incident edge `e ∈ Ab` with `a e, b e ∈ S_c c`!
                obtain ⟨hcne, v, hvB, hvc⟩ := mem_filter.mp hc
                have hvS : v ∈ S_c c := mem_filter.mpr ⟨hvB, hvc⟩
                rcases (mem_filter.mp hcne).2 with ⟨e₀, he₀A, he₀c⟩
                have hv_notiso : v ∉ H.isoSet Ab := fun hiso => by
                  have hve := H.reach_eq_of_mem_isoSet hiso (Quotient.exact (hvc.trans he₀c.symm))
                  have : e₀ ∈ H.starAt v ∩ Ab := mem_inter.mpr ⟨(H.mem_starAt _ _).mpr (Or.inl hve.symm), he₀A⟩
                  rw [(mem_filter.mp hiso).2] at this; exact notMem_empty e₀ this
                obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr fun h =>
                  hv_notiso (mem_filter.mpr ⟨mem_univ _, h⟩)
                obtain ⟨hst, heA⟩ := mem_inter.mp he
                have hnc : e ∉ H.cut (S_c c) := fun hc' =>
                  notMem_empty e (hcut0 ▸ mem_inter.mpr ⟨hc', heA⟩)
                have hsame : H.a e ∈ S_c c ↔ H.b e ∈ S_c c := by
                  by_contra h; exact hnc (mem_filter.mpr ⟨mem_univ _, h⟩)
                refine ⟨e, mem_inter.mpr ⟨heA, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
                rcases (H.mem_starAt _ _).mp hst with ha | hb
                · exact ⟨ha ▸ hvS, hsame.mp (ha ▸ hvS)⟩
                · exact ⟨hsame.mpr (hb ▸ hvS), hb ▸ hvS⟩
              have hC0 := hacyclic_B (arcEdges W b) (harc_ss b) Csub hCsub_arc hCsub_ev
              exact hCsub_ne.ne_empty hC0
            have hpos := hne_W.card_pos; rcases hev_W with ⟨m, hm⟩; omega
          have hmul2 : 2 * (onB b).card ≤ W.card := by
            calc 2 * (onB b).card = ∑ _c ∈ onB b, 2 := by simp [mul_comm]
              _ ≤ ∑ c ∈ onB b, (W_c c).card := sum_le_sum hge2_c
              _ = ((onB b).biUnion W_c).card := (card_biUnion hdisj_W).symm
              _ ≤ W.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ W)
          omega
      have hc0 : H.cPlus A₀ = (offB false).card + (onB false).card := hsplit_b false
      have hc1 : H.cPlus A₁ = (offB true).card + (onB true).card := hsplit_b true
      obtain ⟨h0_lo, h0_hi⟩ := hon_bounds false
      obtain ⟨h1_lo, h1_hi⟩ := hon_bounds true
      -- Now `|(H.cPlus A₀ : ℝ) - (H.cPlus A₁ : ℝ)| ≤ (W.card / 2 - 1 : ℕ)`!
      have hdiff_abs : |(H.cPlus A₀ : ℝ) - (H.cPlus A₁ : ℝ)| ≤ ((W.card / 2 - 1 : ℕ) : ℝ) := by
        rw [abs_le]
        have h1 : (H.cPlus A₀ : ℤ) - (H.cPlus A₁ : ℤ) ≤ ((W.card / 2 - 1 : ℕ) : ℤ) := by omega
        have h2 : -((W.card / 2 - 1 : ℕ) : ℤ) ≤ (H.cPlus A₀ : ℤ) - (H.cPlus A₁ : ℤ) := by omega
        exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
      have habs_2ak : |2 * (a : ℝ) - (k : ℝ)| = ((Int.natAbs (2 * (a : ℤ) - (k : ℤ)) : ℕ) : ℝ) := by
        have hZ : (2 * (a : ℝ) - (k : ℝ)) = ((2 * (a : ℤ) - (k : ℤ) : ℤ) : ℝ) := by push_cast; ring
        rw [hZ, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
      calc (2 * (a : ℝ) - (k : ℝ)) * ((H.cPlus A₀ : ℝ) - (H.cPlus A₁ : ℝ))
          ≤ |(2 * (a : ℝ) - (k : ℝ)) * ((H.cPlus A₀ : ℝ) - (H.cPlus A₁ : ℝ))| := le_abs_self _
        _ = |2 * (a : ℝ) - (k : ℝ)| * |(H.cPlus A₀ : ℝ) - (H.cPlus A₁ : ℝ)| := abs_mul _ _
        _ ≤ ((Int.natAbs (2 * (a : ℤ) - (k : ℤ)) : ℕ) : ℝ) * ((W.card / 2 - 1 : ℕ) : ℝ) := by
            rw [habs_2ak]
            exact mul_le_mul_of_nonneg_left hdiff_abs (Nat.cast_nonneg _)
        _ = (lossTerm k W : ℝ) := by simp [lossTerm, hW0, a]
  -- Step 5: Assemble the final sum over all `W ∈ evenFink` and `ZR ∈ extFiber W`!
  -- First compute `∑_{i : Fin k} ∑_{A ∈ C(H), B.e i ∉ A} H.cPlus A` using `hsum_decomp`!
  have hdouble_del :
      ∑ i : Fin k, ∑ A ∈ H.cycleSpace.filter (fun A => B.e i ∉ A), (H.cPlus A : ℝ) =
      ∑ W ∈ evenFink, ∑ ZR ∈ extFiber W,
        (((k - (arcSet0 k W).card : ℕ) : ℝ) * (H.cPlus (fullA W ZR false) : ℝ) +
         ((arcSet0 k W).card : ℝ) * (H.cPlus (fullA W ZR true) : ℝ)) := by
    have hrew : ∀ i : Fin k,
        ∑ A ∈ H.cycleSpace.filter (fun A => B.e i ∉ A), (H.cPlus A : ℝ) =
        ∑ A ∈ H.cycleSpace, if B.e i ∉ A then (H.cPlus A : ℝ) else 0 := fun i => by
      rw [← sum_filter]
    simp_rw [hrew, hsum_decomp]
    rw [sum_comm]
    refine sum_congr rfl fun W hW => ?_
    rw [sum_comm]
    refine sum_congr rfl fun ZR hZR => ?_
    rw [sum_add_distrib]
    have hZRsub := (mem_filter.mp hZR).2.1
    have hmem_i : ∀ (b : Bool) (i : Fin k),
        B.e i ∈ fullA W ZR b ↔ i ∈ (if b then Finset.univ \ arcSet0 k W else arcSet0 k W) := by
      intro b i
      have hnoZ : B.e i ∉ ZR := fun h =>
        (mem_compl.mp (mem_filter.mp (hZRsub h)).2.1)
          (mem_filter.mp (B.edges_subset_inside (mem_image_of_mem B.e (mem_univ i)))).2.1
      have hnoE : B.e i ∉ exitEdges W := fun h => by
        rcases mem_image.mp h with ⟨j, _, hj⟩
        exact (mem_filter.mp (hexit_cut j)).2
          (iff_of_true (hj ▸ (mem_filter.mp (B.edges_subset_inside (mem_image_of_mem B.e (mem_univ i)))).2.1)
                       (hj ▸ (mem_filter.mp (B.edges_subset_inside (mem_image_of_mem B.e (mem_univ i)))).2.2))
      simp only [fullA, mem_union, hnoZ, hnoE, false_or, arcEdges, mem_image]
      exact ⟨fun ⟨t, ht, hte⟩ => (B.e_inj hS hte) ▸ ht, fun hi => ⟨i, hi, rfl⟩⟩
    have h0 : ∑ i : Fin k, (if B.e i ∉ fullA W ZR false then (H.cPlus (fullA W ZR false) : ℝ) else 0) =
        ((k - (arcSet0 k W).card : ℕ) : ℝ) * (H.cPlus (fullA W ZR false) : ℝ) := by
      have h1 : ∀ i : Fin k, (B.e i ∉ fullA W ZR false) ↔ i ∉ arcSet0 k W := fun i => by
        rw [hmem_i false i]; simp
      calc ∑ i : Fin k, (if B.e i ∉ fullA W ZR false then (H.cPlus (fullA W ZR false) : ℝ) else 0)
          = ∑ i : Fin k, (if i ∉ arcSet0 k W then (H.cPlus (fullA W ZR false) : ℝ) else 0) :=
            sum_congr rfl fun i _ => by simp [h1 i]
        _ = (((Finset.univ.filter fun i : Fin k => i ∉ arcSet0 k W).card : ℕ) : ℝ) *
            (H.cPlus (fullA W ZR false) : ℝ) := by rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ = ((k - (arcSet0 k W).card : ℕ) : ℝ) * (H.cPlus (fullA W ZR false) : ℝ) := by
            congr 1; congr 1
            have : (Finset.univ.filter fun i : Fin k => i ∉ arcSet0 k W) = Finset.univ \ arcSet0 k W := by
              ext i; simp
            rw [this, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have h1 : ∑ i : Fin k, (if B.e i ∉ fullA W ZR true then (H.cPlus (fullA W ZR true) : ℝ) else 0) =
        ((arcSet0 k W).card : ℝ) * (H.cPlus (fullA W ZR true) : ℝ) := by
      have h2 : ∀ i : Fin k, (B.e i ∉ fullA W ZR true) ↔ i ∈ arcSet0 k W := fun i => by
        rw [hmem_i true i]; simp
      calc ∑ i : Fin k, (if B.e i ∉ fullA W ZR true then (H.cPlus (fullA W ZR true) : ℝ) else 0)
          = ∑ i : Fin k, (if i ∈ arcSet0 k W then (H.cPlus (fullA W ZR true) : ℝ) else 0) :=
            sum_congr rfl fun i _ => by simp [h2 i]
        _ = (((Finset.univ.filter fun i : Fin k => i ∈ arcSet0 k W).card : ℕ) : ℝ) *
            (H.cPlus (fullA W ZR true) : ℝ) := by rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ = ((arcSet0 k W).card : ℝ) * (H.cPlus (fullA W ZR true) : ℝ) := by simp
    rw [h0, h1]
  -- Exact cardinality of `H.cycleSpace`: `H.cycleSpace.card = 2 * 2^(k-1) * cR`!
  have hevenFink_card : evenFink.card = 2 ^ (k - 1) := by
    -- Biject even and odd subsets of `Fin k` via toggling element `0 : Fin k`!
    let oddFink : Finset (Finset (Fin k)) := Finset.univ.filter fun W => ¬ Even W.card
    have hbij : evenFink.card = oddFink.card := by
      let z0 : Fin k := ⟨0, by omega⟩
      refine Finset.card_bij (fun W _ => symmDiff W {z0}) ?_ ?_ ?_
      · intro W hW
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hWev := (mem_filter.mp hW).2
        by_cases hz : z0 ∈ W
        · have : symmDiff W {z0} = W.erase z0 := by
            ext x; simp only [mem_symmDiff, mem_singleton, mem_erase]; by_cases hx : x = z0 <;> simp [hx, hz]
          rw [this, card_erase_of_mem hz]
          have hpos : 0 < W.card := card_pos.mpr ⟨z0, hz⟩
          rcases hWev with ⟨m, hm⟩; rw [Nat.even_iff]; omega
        · have : symmDiff W {z0} = insert z0 W := by
            ext x; simp only [mem_symmDiff, mem_singleton, mem_insert]; by_cases hx : x = z0 <;> simp [hx, hz]
          rw [this, card_insert_of_notMem hz]
          rcases hWev with ⟨m, hm⟩; rw [Nat.even_iff]; omega
      · intro W₁ _ W₂ _ h; have := congrArg (fun S => symmDiff S {z0}) h; simpa [symmDiff_assoc] using this
      · intro W hW
        have hWodd := (mem_filter.mp hW).2
        refine ⟨symmDiff W {z0}, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [symmDiff_assoc]⟩
        by_cases hz : z0 ∈ W
        · have : symmDiff W {z0} = W.erase z0 := by
            ext x; simp only [mem_symmDiff, mem_singleton, mem_erase]; by_cases hx : x = z0 <;> simp [hx, hz]
          rw [this, card_erase_of_mem hz]
          have hpos : 0 < W.card := card_pos.mpr ⟨z0, hz⟩
          rw [Nat.even_iff] at hWodd ⊢; omega
        · have : symmDiff W {z0} = insert z0 W := by
            ext x; simp only [mem_symmDiff, mem_singleton, mem_insert]; by_cases hx : x = z0 <;> simp [hx, hz]
          rw [this, card_insert_of_notMem hz]
          rw [Nat.even_iff] at hWodd ⊢; omega
    have hsum_eo : evenFink.card + oddFink.card = 2 ^ k := by
      have hd : Disjoint evenFink oddFink := by
        rw [Finset.disjoint_left]; intro W h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hu : evenFink ∪ oddFink = Finset.univ := by
        ext W; simp only [evenFink, oddFink, mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
      rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_finset, Fintype.card_fin]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hcardH : (H.cycleSpace.card : ℝ) = 2 * (2 ^ (k - 1) : ℝ) * (cR : ℝ) := by
    have h1 := hsum_decomp (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one, one_add_one_eq_two] at h1
    rw [h1]
    calc ∑ W ∈ evenFink, ((extFiber W).card : ℝ) * 2
        = ∑ _W ∈ evenFink, (cR : ℝ) * 2 := sum_congr rfl fun W hW => by rw [hextFiber_card W hW]
      _ = (evenFink.card : ℝ) * ((cR : ℝ) * 2) := by rw [sum_const, nsmul_eq_mul]
      _ = 2 * (2 ^ (k - 1) : ℝ) * (cR : ℝ) := by rw [hevenFink_card]; push_cast; ring
  -- Combine `hpair_loss`, `sum_lossTerm_le`, `hdouble_del`, and `havg_del`!
  have hdiff_sum :
      (k : ℝ) * ∑ A ∈ H.cycleSpace, (H.cPlus A : ℝ) -
        2 * ∑ i : Fin k, ∑ A ∈ H.cycleSpace.filter (fun A => B.e i ∉ A), (H.cPlus A : ℝ) ≤
      (cR : ℝ) * ∑ W ∈ evenFink, (lossTerm k W : ℝ) := by
    rw [hsum_decomp (fun A => (H.cPlus A : ℝ)), hdouble_del, mul_sum, mul_sum, ← sum_sub_distrib]
    calc ∑ W ∈ evenFink,
          ((k : ℝ) * ∑ ZR ∈ extFiber W, ((H.cPlus (fullA W ZR false) : ℝ) + (H.cPlus (fullA W ZR true) : ℝ)) -
           2 * ∑ ZR ∈ extFiber W, (((k - (arcSet0 k W).card : ℕ) : ℝ) * (H.cPlus (fullA W ZR false) : ℝ) +
             ((arcSet0 k W).card : ℝ) * (H.cPlus (fullA W ZR true) : ℝ)))
        = ∑ W ∈ evenFink, ∑ ZR ∈ extFiber W,
          ((k : ℝ) * ((H.cPlus (fullA W ZR false) : ℝ) + (H.cPlus (fullA W ZR true) : ℝ)) -
           2 * (((k - (arcSet0 k W).card : ℕ) : ℝ) * (H.cPlus (fullA W ZR false) : ℝ) +
             ((arcSet0 k W).card : ℝ) * (H.cPlus (fullA W ZR true) : ℝ))) :=
          sum_congr rfl fun W _ => by rw [mul_sum, mul_sum, ← sum_sub_distrib]
      _ ≤ ∑ W ∈ evenFink, ∑ _ZR ∈ extFiber W, (lossTerm k W : ℝ) :=
          sum_le_sum fun W hW => sum_le_sum fun ZR hZR => hpair_loss W hW ZR hZR
      _ = ∑ W ∈ evenFink, ((extFiber W).card : ℝ) * (lossTerm k W : ℝ) :=
          sum_congr rfl fun W _ => by rw [sum_const, nsmul_eq_mul]
      _ = ∑ W ∈ evenFink, (cR : ℝ) * (lossTerm k W : ℝ) :=
          sum_congr rfl fun W hW => by rw [hextFiber_card W hW]
      _ = (cR : ℝ) * ∑ W ∈ evenFink, (lossTerm k W : ℝ) := (mul_sum _ _ _).symm
  have hloss_num : 4 * ∑ W ∈ evenFink, (lossTerm k W : ℝ) ≤ (k : ℝ) * (2 ^ (k - 1) : ℝ) := by
    have hnat := sum_lossTerm_le k hk4 hk8
    exact_mod_cast hnat
  have hsum_del_bound :
      2 * ∑ i : Fin k, ∑ A ∈ H.cycleSpace.filter (fun A => B.e i ∉ A), (H.cPlus A : ℝ) ≤
        (k : ℝ) * (((Fintype.card V : ℝ) + 8) / 16) * (H.cycleSpace.card : ℝ) := by
    calc 2 * ∑ i : Fin k, ∑ A ∈ H.cycleSpace.filter (fun A => B.e i ∉ A), (H.cPlus A : ℝ)
        = ∑ i : Fin k, (∑ A ∈ H.cycleSpace.filter (fun A => B.e i ∉ A), (H.cPlus A : ℝ)) * 2 := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ _i : Fin k, ((Fintype.card V : ℝ) + 8) / 16 * (H.cycleSpace.card : ℝ) :=
          sum_le_sum fun i _ => havg_del i
      _ = (k : ℝ) * (((Fintype.card V : ℝ) + 8) / 16) * (H.cycleSpace.card : ℝ) := by
          simp [mul_assoc]
  -- Finish `SatisfiesC0`!
  rw [satisfiesC0_iff_avg, Law.uniform_avg]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hcard_pos : (0 : ℝ) < (H.cycleSpace.card : ℝ) := Nat.cast_pos.mpr H.cycleSpace_nonempty.card_pos
  have hcR_nn : (0 : ℝ) ≤ (cR : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hcard_pos]
  -- Note `(cR : ℝ) * ∑ lossTerm ≤ (cR : ℝ) * k * 2^(k-1) / 4 = k * (H.cycleSpace.card) / 8`!
  have hloss_cR : (cR : ℝ) * ∑ W ∈ evenFink, (lossTerm k W : ℝ) ≤
      (k : ℝ) * (H.cycleSpace.card : ℝ) / 8 := by
    rw [hcardH]
    nlinarith
  nlinarith

end ShortCycleC0

end CubicTSP.Multigraph
