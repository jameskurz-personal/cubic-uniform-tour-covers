module
public import CubicTSP.CycleSpace
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators Classical

namespace CubicTSP.Multigraph

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E)

/-! # Kruskal Completion Integral Identity and Convex Separation (Joint Completion)

This file proves:
1. The exact discrete Kruskal threshold identity for completing any edge subset `A`
   under any nonnegative edge prices `c : E → ℝ`.
2. Finite-support convex separation (`price_test_to_joint_tour_law`): if every nonnegative
   price vector admits a bounded tour (`W_e ∈ {0, 1, 2}`) of cost at most `c · w`, then
   there exists a single finitely supported law on bounded tours with `E[W_e] ≤ w_e`
   simultaneously for all edges `e`.
3. The Joint Completion Theorem (Proposition 2.6):
   If a law `μ` on even subgraphs satisfies `E[κ(G/π, proj π A) - 1] ≤ b(δπ)` for every
   connected-parts partition `π`, then there exists a single tour law on `{W // TourBounded W}`
   with `E[W_e] ≤ Pr_μ(e ∈ A) + 2 b_e` simultaneously for all edges `e`.
-/

/-! ## Part 1: Greedy Kruskal Completion Forest -/

/-- Greedy Kruskal completion starting from forest `T₀` over base edges `A` along edge list `l`. -/
def kruskalFoldFrom (A T₀ : Finset E) (l : List E) : Finset E :=
  l.foldl (fun T e => if G.reach (A ∪ T) (G.a e) (G.b e) then T else insert e T) T₀

lemma kruskalFoldFrom_append (A T₀ : Finset E) (l₁ l₂ : List E) :
    G.kruskalFoldFrom A T₀ (l₁ ++ l₂) = G.kruskalFoldFrom A (G.kruskalFoldFrom A T₀ l₁) l₂ := by
  simp [kruskalFoldFrom, List.foldl_append]

lemma subset_kruskalFoldFrom (A T₀ : Finset E) (l : List E) :
    T₀ ⊆ G.kruskalFoldFrom A T₀ l := by
  induction l generalizing T₀ with
  | nil => exact Subset.refl T₀
  | cons e rest ih =>
    simp only [kruskalFoldFrom, List.foldl_cons]
    split_ifs
    · exact ih T₀
    · exact (subset_insert e T₀).trans (ih (insert e T₀))

lemma kruskalFoldFrom_subset (A T₀ : Finset E) (l : List E) :
    G.kruskalFoldFrom A T₀ l ⊆ T₀ ∪ l.toFinset := by
  induction l generalizing T₀ with
  | nil => simp [kruskalFoldFrom]
  | cons e rest ih =>
    simp only [kruskalFoldFrom, List.foldl_cons, List.toFinset_cons]
    split_ifs
    · exact (ih T₀).trans (union_subset_union_right (subset_insert e rest.toFinset))
    · refine (ih (insert e T₀)).trans ?_
      intro x hx
      simp only [mem_union, mem_insert] at hx ⊢
      tauto

lemma disjoint_kruskalFoldFrom (A T₀ : Finset E) (l : List E) (hd : Disjoint A T₀) :
    Disjoint A (G.kruskalFoldFrom A T₀ l) := by
  induction l generalizing T₀ with
  | nil => exact hd
  | cons e rest ih =>
    simp only [kruskalFoldFrom, List.foldl_cons]
    split_ifs with h
    · exact ih T₀ hd
    · apply ih (insert e T₀)
      rw [Finset.disjoint_insert_right]
      refine ⟨?_, hd⟩
      intro heA
      exact h (Relation.ReflTransGen.single ⟨e, mem_union_left T₀ heA, Or.inl ⟨rfl, rfl⟩⟩)

lemma reach_of_mem_kruskalFoldFrom (A T₀ : Finset E) (l : List E) {e : E} (he : e ∈ l) :
    G.reach (A ∪ G.kruskalFoldFrom A T₀ l) (G.a e) (G.b e) := by
  induction l generalizing T₀ with
  | nil => simp at he
  | cons x rest ih =>
    simp only [kruskalFoldFrom, List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | hrest
    · split_ifs with h
      · exact G.reach_mono (union_subset_union_right (G.subset_kruskalFoldFrom A T₀ rest)) h
      · have hx : e ∈ G.kruskalFoldFrom A (insert e T₀) rest :=
          G.subset_kruskalFoldFrom A (insert e T₀) rest (mem_insert_self e T₀)
        exact Relation.ReflTransGen.single ⟨e, mem_union_right A hx, Or.inl ⟨rfl, rfl⟩⟩
    · split_ifs
      · exact ih T₀ hrest
      · exact ih (insert x T₀) hrest

/-- Exact component-count drop invariant of `kruskalFoldFrom`:
every added edge decreases `κ` by exactly `1`. -/
lemma card_sdiff_kruskalFoldFrom (A T₀ : Finset E) (l : List E) :
    G.κ (A ∪ G.kruskalFoldFrom A T₀ l) ≤ G.κ (A ∪ T₀) ∧
    (G.kruskalFoldFrom A T₀ l \ T₀).card =
      G.κ (A ∪ T₀) - G.κ (A ∪ G.kruskalFoldFrom A T₀ l) := by
  induction l generalizing T₀ with
  | nil =>
    simp [kruskalFoldFrom]
  | cons e rest ih =>
    simp only [kruskalFoldFrom, List.foldl_cons]
    split_ifs with hr
    · exact ih T₀
    · have heT₀ : e ∉ T₀ := by
        intro h
        exact hr (Relation.ReflTransGen.single ⟨e, mem_union_right A h, Or.inl ⟨rfl, rfl⟩⟩)
      have hκ_step : G.κ (A ∪ insert e T₀) + 1 = G.κ (A ∪ T₀) := by
        have hun : A ∪ insert e T₀ = insert e (A ∪ T₀) := by ext x; simp
        rw [hun]
        exact G.κ_insert_add_one_of_not_reach hr
      obtain ⟨hle, hcard⟩ := ih (insert e T₀)
      set Tf := G.kruskalFoldFrom A (insert e T₀) rest
      have heTf : e ∈ Tf := G.subset_kruskalFoldFrom A (insert e T₀) rest (mem_insert_self e T₀)
      have hsdiff_eq : Tf \ T₀ = insert e (Tf \ insert e T₀) := by
        ext x
        simp only [mem_sdiff, mem_insert]
        by_cases hxe : x = e
        · subst hxe; simp [heTf, heT₀]
        · simp [hxe]
      have hnotmem : e ∉ Tf \ insert e T₀ := by simp
      change G.κ (A ∪ Tf) ≤ G.κ (A ∪ T₀) ∧ (Tf \ T₀).card = G.κ (A ∪ T₀) - G.κ (A ∪ Tf)
      refine ⟨by omega, ?_⟩
      rw [hsdiff_eq, card_insert_of_notMem hnotmem, hcard]
      omega

/-- The component quotient map `π_F : V → Comp F` has connected parts! -/
lemma connectedParts_compQuot (F : Finset E) :
    G.ConnectedParts (Quotient.mk (G.compSetoid F)) := by
  refine ⟨Quotient.exists_rep, ?_⟩
  intro q u hu v hv
  have hq_u : Quotient.mk (G.compSetoid F) u = q := (mem_filter.mp hu).2
  have hq_v : Quotient.mk (G.compSetoid F) v = q := (mem_filter.mp hv).2
  have hreachF : G.reach F u v := Quotient.exact (hq_u.trans hq_v.symm)
  -- Every edge along the walk in `F` from `u` to `v` stays inside `fiber q`.
  suffices ∀ {x y : V}, G.reach F x y → x ∈ G.fiber (Quotient.mk (G.compSetoid F)) q →
      G.reach (G.inside (G.fiber (Quotient.mk (G.compSetoid F)) q)) x y from
    this hreachF hu
  intro x y hxy hx
  induction hxy with
  | refl => exact G.reach_refl _ x
  | @tail y z hxy' hyz ih =>
    have hy_fib : y ∈ G.fiber (Quotient.mk (G.compSetoid F)) q := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact (Quotient.sound (G.reach_symm hxy')).trans (mem_filter.mp hx).2
    have hz_fib : z ∈ G.fiber (Quotient.mk (G.compSetoid F)) q := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact (Quotient.sound (G.reach_symm (Relation.ReflTransGen.tail hxy' hyz))).trans
        (mem_filter.mp hx).2
    refine G.reach_trans ih (Relation.ReflTransGen.single ?_)
    rcases hyz with ⟨e, _, hpair⟩
    refine ⟨e, ?_, hpair⟩
    simp only [inside, mem_filter, mem_univ, true_and]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hy_fib, hz_fib⟩
    · exact ⟨hz_fib, hy_fib⟩

/-- `κ(G, A ∪ F)` equals `κ(G/π_F, proj π_F A)` where `π_F` contracts components of `F`. -/
lemma κ_union_eq_κ_quotient (A F : Finset E) :
    G.κ (A ∪ F) =
      (G.quotient (Quotient.mk (G.compSetoid F))).κ
        (G.proj (Quotient.mk (G.compSetoid F)) A) := by
  let π := Quotient.mk (G.compSetoid F)
  have hreach_iff : ∀ u v : V,
      G.reach (A ∪ F) u v ↔ (G.quotient π).reach (G.proj π A) (π u) (π v) := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        refine Relation.ReflTransGen.trans ih ?_
        rcases hyz with ⟨e, heAF, hpair⟩
        rcases mem_union.mp heAF with heA | heF
        · by_cases heq : π y = π z
          · rw [heq]
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Relation.ReflTransGen.single
                ⟨⟨e, heq⟩, mem_filter.mpr ⟨mem_univ _, heA⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact Relation.ReflTransGen.single
                ⟨⟨e, Ne.symm heq⟩, mem_filter.mpr ⟨mem_univ _, heA⟩, Or.inr ⟨rfl, rfl⟩⟩
        · have hstep : G.reach F y z := Relation.ReflTransGen.single ⟨e, heF, hpair⟩
          rw [show π y = π z from Quotient.sound hstep]
    · intro h
      suffices ∀ {c₁ c₂ : G.Comp F},
          (G.quotient π).reach (G.proj π A) c₁ c₂ →
          ∀ x y : V, π x = c₁ → π y = c₂ → G.reach (A ∪ F) x y from
        this h u v rfl rfl
      intro c₁ c₂ hc
      induction hc with
      | refl =>
        intro x y hx hy
        exact G.reach_mono subset_union_right (Quotient.exact (hx.trans hy.symm))
      | @tail d₁ d₂ _ hd ih =>
        intro x y hx hy
        obtain ⟨z, rfl⟩ := Quotient.exists_rep d₁
        refine G.reach_trans (ih x z hx rfl) ?_
        rcases hd with ⟨e', he', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have heA : e'.1 ∈ A := (mem_filter.mp he').2
          have hzx : G.reach F z (G.a e'.1) := Quotient.exact h1.symm
          have hby : G.reach F (G.b e'.1) y := Quotient.exact (h2.trans hy.symm)
          exact G.reach_trans (G.reach_mono subset_union_right hzx)
            (G.reach_trans (Relation.ReflTransGen.single ⟨e'.1, mem_union_left F heA, Or.inl ⟨rfl, rfl⟩⟩)
              (G.reach_mono subset_union_right hby))
        · have heA : e'.1 ∈ A := (mem_filter.mp he').2
          have hzx : G.reach F z (G.b e'.1) := Quotient.exact h2.symm
          have hay : G.reach F (G.a e'.1) y := Quotient.exact (h1.trans hy.symm)
          exact G.reach_trans (G.reach_mono subset_union_right hzx)
            (G.reach_trans (Relation.ReflTransGen.single ⟨e'.1, mem_union_left F heA, Or.inr ⟨rfl, rfl⟩⟩)
              (G.reach_mono subset_union_right hay))
  let φ : G.Comp (A ∪ F) → (G.quotient π).Comp (G.proj π A) :=
    Quotient.lift (fun v => Quotient.mk ((G.quotient π).compSetoid (G.proj π A)) (π v))
      (fun _ _ h => Quotient.sound ((hreach_iff _ _).mp h))
  have hbij : Function.Bijective φ := by
    constructor
    · intro c₁ c₂ h
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨v, rfl⟩ := Quotient.exists_rep c₂
      exact Quotient.sound ((hreach_iff u v).mpr (Quotient.exact h))
    · intro d
      obtain ⟨q, rfl⟩ := Quotient.exists_rep d
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      exact ⟨Quotient.mk (G.compSetoid (A ∪ F)) v, rfl⟩
  unfold κ
  exact Fintype.card_of_bijective hbij

/-- Helper: telescoping sum for a sorted list of distinct real numbers starting at `0`. -/
lemma telescope_sorted_vals (vals : List ℝ) (hpos : 0 < vals.length)
    (h0 : vals[0] = 0) (hinc : vals.Pairwise (· < ·)) :
    ∀ k : Fin vals.length,
      vals[k.1] = ∑ i : Fin (vals.length - 1),
        (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
          if vals[i.1]'(by omega) < vals[k.1] then (1 : ℝ) else 0 := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬ vals[i.1]'(by omega) < 0 := by
      rw [← h0]
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · simp [hi0]
      · exact not_lt.mpr (le_of_lt (List.pairwise_iff_getElem.mp hinc 0 i.1 (by omega) (by omega) hipos))
    simp [hnot]
  | succ k ih =>
    have hk_lt : k < vals.length - 1 := by omega
    have hih := ih (by omega)
    let j : Fin (vals.length - 1) := ⟨k, hk_lt⟩
    -- Compare the `k+1` sum and `k` sum term-by-term: they differ ONLY at `i = j`!
    have hdiff :
        (∑ i : Fin (vals.length - 1),
          (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
            if vals[i.1]'(by omega) < vals[k + 1] then (1 : ℝ) else 0) -
        (∑ i : Fin (vals.length - 1),
          (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
            if vals[i.1]'(by omega) < vals[k] then (1 : ℝ) else 0) =
        vals[k + 1] - vals[k] := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · have hlt : vals[k] < vals[k + 1] :=
          List.pairwise_iff_getElem.mp hinc k (k + 1) (by omega) hk (Nat.lt_succ_self k)
        simp [j, hlt]
      · intro i _ hij
        have hne : i.1 ≠ k := fun h => hij (Fin.ext h)
        by_cases hlt : i.1 < k
        · have h1 : vals[i.1]'(by omega) < vals[k] :=
            List.pairwise_iff_getElem.mp hinc i.1 k (by omega) (by omega) hlt
          have h2 : vals[i.1]'(by omega) < vals[k + 1] :=
            List.pairwise_iff_getElem.mp hinc i.1 (k + 1) (by omega) hk (by omega)
          simp [h1, h2]
        · have hge : k + 1 ≤ i.1 := by omega
          have h1 : ¬ vals[i.1]'(by omega) < vals[k] :=
            not_lt.mpr (le_of_lt (List.pairwise_iff_getElem.mp hinc k i.1 (by omega) (by omega) (by omega)))
          have h2 : ¬ vals[i.1]'(by omega) < vals[k + 1] := by
            rcases eq_or_lt_of_le hge with heq | hlt'
            · simp [heq]
            · exact not_lt.mpr (le_of_lt (List.pairwise_iff_getElem.mp hinc (k + 1) i.1 hk (by omega) hlt'))
          simp [h1, h2]
      · intro hj; exact absurd (mem_univ j) hj
    linarith

lemma mem_takeWhile_true {α : Type*} (p : α → Bool) :
    ∀ (l : List α) {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: t, x, h => by
    simp only [List.takeWhile_cons] at h
    cases hp : p a with
    | false => simp [hp] at h
    | true =>
      simp only [hp, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | ht
      · exact hp
      · exact mem_takeWhile_true p t ht

lemma head_dropWhile_false {α : Type*} (p : α → Bool) :
    ∀ (l : List α) {a : α} {t : List α}, l.dropWhile p = a :: t → p a = false
  | [], _, _, h => by simp at h
  | b :: rest, a, t, h => by
    simp only [List.dropWhile_cons] at h
    cases hp : p b with
    | true =>
      simp only [hp, ↓reduceIte] at h
      exact head_dropWhile_false p rest h
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      exact h.1 ▸ hp

lemma pairwise_lt_sort_real (S : Finset ℝ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  rw [List.nodup_iff_injective_getElem] at hnd
  intro i j hi hj hij
  have h1 := hle i j hi hj hij
  have h2 : (S.sort (· ≤ ·))[i] ≠ (S.sort (· ≤ ·))[j] := fun heq =>
    Nat.ne_of_lt hij (congrArg Fin.val (hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
  exact lt_of_le_of_ne h1 h2

/-- **Discrete Kruskal Completion Identity**:
For any connected multigraph `G`, nonnegative prices `c : E → ℝ`, and any edge set `A`,
there exists a completion edge set `T` disjoint from `A` such that `A ∪ T` is connected
and `∑ e ∈ T, c e` equals the exact threshold integral over connected-parts partitions `π_t`. -/
theorem exists_kruskal_completion [Nonempty V] (hconn : G.Connected)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (A : Finset E) :
    ∃ T : Finset E, Disjoint A T ∧ G.ConnectedSubgraph (A ∪ T) ∧
      let S_vals : Finset ℝ := insert 0 (Finset.univ.image c)
      let vals : List ℝ := S_vals.sort (· ≤ ·)
      ∑ e ∈ T, c e = ∑ i : Fin (vals.length - 1),
        (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
          (((G.quotient (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega))))).κ
            (G.proj (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega)))) A) - 1 : ℕ) : ℝ) := by
  -- Sort all edges of `G` in nondecreasing order of `c`.
  let edges : List E := Finset.univ.toList.mergeSort (fun e₁ e₂ => decide (c e₁ ≤ c e₂))
  have hedges_sorted : edges.Pairwise (fun e₁ e₂ => c e₁ ≤ c e₂) := by
    have hp := List.pairwise_mergeSort (le := fun e₁ e₂ => decide (c e₁ ≤ c e₂))
      (fun a b c' hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (c a) (c b))
      Finset.univ.toList
    exact hp.imp fun h => decide_eq_true_eq.mp h
  have hedges_mem : ∀ e : E, e ∈ edges := by
    intro e
    exact List.mem_mergeSort.mpr (Finset.mem_toList.mpr (mem_univ e))
  let T : Finset E := G.kruskalFoldFrom A ∅ edges
  have hdisj : Disjoint A T := G.disjoint_kruskalFoldFrom A ∅ edges (disjoint_empty_right A)
  have hconnAT : G.ConnectedSubgraph (A ∪ T) := by
    intro u v
    have huv := hconn u v
    induction huv with
    | refl => exact G.reach_refl (A ∪ T) u
    | @tail y z _ hyz ih =>
      refine G.reach_trans ih ?_
      rcases hyz with ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact G.reach_of_mem_kruskalFoldFrom A ∅ edges (hedges_mem e)
      · exact G.reach_symm (G.reach_of_mem_kruskalFoldFrom A ∅ edges (hedges_mem e))
  have hκAT : G.κ (A ∪ T) = 1 := (G.κ_eq_one_iff (A ∪ T)).mpr hconnAT
  -- Key threshold count identity for EVERY real threshold `t`:
  have hthresh : ∀ t : ℝ,
      (T.filter fun e => t < c e).card =
        (G.quotient (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ t)))).κ
          (G.proj (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ t))) A) - 1 := by
    intro t
    let l₁ := edges.takeWhile (fun e => decide (c e ≤ t))
    let l₂ := edges.dropWhile (fun e => decide (c e ≤ t))
    have happ : l₁ ++ l₂ = edges := List.takeWhile_append_dropWhile
    have hl₁_le : ∀ e ∈ l₁, c e ≤ t := fun e he =>
      decide_eq_true_eq.mp (mem_takeWhile_true (fun e => decide (c e ≤ t)) edges he)
    have hl₂_gt : ∀ e ∈ l₂, t < c e := by
      -- Since `edges` is sorted by `c`, once `¬ (c e₀ ≤ t)` at the head of `l₂`,
      -- every element of `l₂` has `t < c e`.
      have hpw : (l₁ ++ l₂).Pairwise (fun e₁ e₂ => c e₁ ≤ c e₂) := happ ▸ hedges_sorted
      have hpw₂ : l₂.Pairwise (fun e₁ e₂ => c e₁ ≤ c e₂) := (List.pairwise_append.mp hpw).2.1
      cases hl₂ : l₂ with
      | nil => intro e he; simp at he
      | cons head tail =>
        have hhead : t < c head := by
          have hfalse : decide (c head ≤ t) = false :=
            head_dropWhile_false (fun e => decide (c e ≤ t)) edges hl₂
          exact not_le.mp (decide_eq_false_iff_not.mp hfalse)
        intro e he
        rcases List.mem_cons.mp he with rfl | htail
        · exact hhead
        · rw [hl₂] at hpw₂
          exact lt_of_lt_of_le hhead ((List.pairwise_cons.mp hpw₂).1 e htail)
    let T₁ := G.kruskalFoldFrom A ∅ l₁
    have hTf : T = G.kruskalFoldFrom A T₁ l₂ := by
      dsimp only [T, T₁]; rw [← happ, G.kruskalFoldFrom_append]
    have hT₁_sub : T₁ ⊆ l₁.toFinset := by
      have h := G.kruskalFoldFrom_subset A ∅ l₁; simpa using h
    have hfilt_eq : T.filter (fun e => t < c e) = T \ T₁ := by
      ext e
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨heT, hgt⟩
        refine ⟨heT, fun heT₁ => ?_⟩
        have := hl₁_le e (List.mem_toFinset.mp (hT₁_sub heT₁))
        linarith
      · rintro ⟨heT, hneT₁⟩
        refine ⟨heT, ?_⟩
        have he_sub : e ∈ T₁ ∪ l₂.toFinset := by
          rw [hTf] at heT; exact G.kruskalFoldFrom_subset A T₁ l₂ heT
        have he_l₂ : e ∈ l₂ := List.mem_toFinset.mp ((mem_union.mp he_sub).resolve_left hneT₁)
        exact hl₂_gt e he_l₂
    rw [hfilt_eq, hTf, (G.card_sdiff_kruskalFoldFrom A T₁ l₂).2, ← hTf, hκAT]
    -- Show `G.κ (A ∪ T₁) = G.κ (A ∪ E_le t)` since `T₁ ⊆ E_le t` and every `e ∈ E_le t` is reached.
    let E_le := Finset.univ.filter fun e => c e ≤ t
    have hT₁_le : T₁ ⊆ E_le := by
      intro e he
      exact mem_filter.mpr ⟨mem_univ _, hl₁_le e (List.mem_toFinset.mp (hT₁_sub he))⟩
    have hE_le_l₁ : ∀ e ∈ E_le, e ∈ l₁ := by
      intro e he
      have hce : c e ≤ t := (mem_filter.mp he).2
      have hmem : e ∈ l₁ ++ l₂ := happ ▸ hedges_mem e
      rcases List.mem_append.mp hmem with h1 | h2
      · exact h1
      · linarith [hl₂_gt e h2]
    have hreach_eq : ∀ u v : V, G.reach (A ∪ T₁) u v ↔ G.reach (A ∪ E_le) u v := by
      intro u v
      constructor
      · exact G.reach_mono (union_subset_union_right hT₁_le)
      · intro h
        induction h with
        | refl => exact G.reach_refl (A ∪ T₁) u
        | @tail y z _ hyz ih =>
          refine G.reach_trans ih ?_
          rcases hyz with ⟨e, he, hpair⟩
          rcases mem_union.mp he with heA | heE
          · exact Relation.ReflTransGen.single ⟨e, mem_union_left T₁ heA, hpair⟩
          · have hr := G.reach_of_mem_kruskalFoldFrom A ∅ l₁ (hE_le_l₁ e heE)
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hr
            · exact G.reach_symm hr
    have hκ_eq : G.κ (A ∪ T₁) = G.κ (A ∪ E_le) := by
      have hset : G.compSetoid (A ∪ T₁) = G.compSetoid (A ∪ E_le) := by
        ext u v; exact hreach_eq u v
      unfold κ Comp; rw [hset]
    rw [hκ_eq, G.κ_union_eq_κ_quotient A E_le]
  -- Now apply the telescoping identity to `S_vals = insert 0 (image c univ)`.
  refine ⟨T, hdisj, hconnAT, ?_⟩
  let S_vals : Finset ℝ := insert 0 (Finset.univ.image c)
  let vals : List ℝ := S_vals.sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ vals := (Finset.mem_sort (· ≤ ·)).mpr (mem_insert_self 0 _)
  have hpos : 0 < vals.length := List.length_pos_iff_exists_mem.mpr ⟨0, h0_mem⟩
  have hinc : vals.Pairwise (· < ·) := pairwise_lt_sort_real S_vals
  have h0 : vals[0] = 0 := by
    have hle0 : vals[0] ≤ (0 : ℝ) := by
      obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp h0_mem
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact le_of_eq hvk
      · exact le_of_lt (hvk ▸ List.pairwise_iff_getElem.mp hinc 0 k hpos hk hkpos)
    have hge0 : (0 : ℝ) ≤ vals[0] := by
      have hmem0 : vals[0] ∈ S_vals := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hpos)
      rcases mem_insert.mp hmem0 with h | h
      · exact le_of_eq h.symm
      · rcases mem_image.mp h with ⟨e, _, heq⟩
        exact heq ▸ hc e
    linarith
  have hce_eq : ∀ e : E,
      c e = ∑ i : Fin (vals.length - 1),
        (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
          if vals[i.1]'(by omega) < c e then (1 : ℝ) else 0 := by
    intro e
    have hmem : c e ∈ vals :=
      (Finset.mem_sort (· ≤ ·)).mpr (mem_insert_of_mem (mem_image_of_mem c (mem_univ e)))
    obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hmem
    simpa [hvk] using telescope_sorted_vals vals hpos h0 hinc ⟨k, hk⟩
  calc ∑ e ∈ T, c e
      = ∑ e ∈ T, ∑ i : Fin (vals.length - 1),
          (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
            if vals[i.1]'(by omega) < c e then (1 : ℝ) else 0 :=
        sum_congr rfl fun e _ => hce_eq e
    _ = ∑ i : Fin (vals.length - 1), ∑ e ∈ T,
          (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
            if vals[i.1]'(by omega) < c e then (1 : ℝ) else 0 := sum_comm
    _ = ∑ i : Fin (vals.length - 1),
          (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
            ((T.filter fun e => vals[i.1]'(by omega) < c e).card : ℝ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ i : Fin (vals.length - 1),
          (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
            (((G.quotient (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega))))).κ
              (G.proj (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega)))) A) - 1 : ℕ) : ℝ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [hthresh (vals[i.1]'(by omega))]

/-- **Partition-Bound to Price-Test Bridge**:
If a law `μ` on even subgraphs satisfies `E[κ(G/π, proj π A) - 1] ≤ ∑_{e ∈ δπ} b e`
for every connected-parts partition `π`, then for every nonnegative price vector `c : E → ℝ`,
there exists a bounded tour `W` (`TourBounded G W`) with
  `∑ e, c e * W e ≤ ∑ e, c e * (Pr_μ(e ∈ A) + 2 b e)`. -/
theorem exists_tourBounded_price_le [Nonempty V] (hconn : G.Connected)
    (μ : Law (Finset E)) (hsupp : ∀ A ∈ μ.support, G.EvenSubgraph A)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e)
    (hpart : ∀ {Q : Type u} [Fintype Q] [DecidableEq Q] (π : V → Q),
      G.ConnectedParts π →
      μ.avg (fun A => (((G.quotient π).κ (G.proj π A) - 1 : ℕ) : ℝ)) ≤
        ∑ e : G.Crossing π, b e.1)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ W : E → ℕ, G.TourBounded W ∧
      ∑ e : E, c e * (W e : ℝ) ≤
        ∑ e : E, c e * (μ.avg (fun A => if e ∈ A then (1 : ℝ) else 0) + 2 * b e) := by
  -- For each `A`, pick a Kruskal completion `T A`.
  have hex : ∀ A : Finset E, ∃ T : Finset E, Disjoint A T ∧ G.ConnectedSubgraph (A ∪ T) ∧
      let S_vals : Finset ℝ := insert 0 (Finset.univ.image c)
      let vals : List ℝ := S_vals.sort (· ≤ ·)
      ∑ e ∈ T, c e = ∑ i : Fin (vals.length - 1),
        (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
          (((G.quotient (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega))))).κ
            (G.proj (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega)))) A) - 1 : ℕ) : ℝ) :=
    fun A => G.exists_kruskal_completion hconn c hc A
  choose T hdisj hconnAT hcostT using hex
  let W (A : Finset E) (e : E) : ℕ := (if e ∈ A then 1 else 0) + 2 * (if e ∈ T A then 1 else 0)
  let S_vals : Finset ℝ := insert 0 (Finset.univ.image c)
  let vals : List ℝ := S_vals.sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ vals := (Finset.mem_sort (· ≤ ·)).mpr (mem_insert_self 0 _)
  have hpos : 0 < vals.length := List.length_pos_iff_exists_mem.mpr ⟨0, h0_mem⟩
  have hinc : vals.Pairwise (· < ·) := pairwise_lt_sort_real S_vals
  have h0 : vals[0] = 0 := by
    have hle0 : vals[0] ≤ (0 : ℝ) := by
      obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp h0_mem
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact le_of_eq hvk
      · exact le_of_lt (hvk ▸ List.pairwise_iff_getElem.mp hinc 0 k hpos hk hkpos)
    have hge0 : (0 : ℝ) ≤ vals[0] := by
      have hmem0 : vals[0] ∈ S_vals := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hpos)
      rcases mem_insert.mp hmem0 with h | h
      · exact le_of_eq h.symm
      · rcases mem_image.mp h with ⟨e, _, heq⟩
        exact heq ▸ hc e
    linarith
  -- Bound the expected Kruskal tree cost `μ.avg (fun A => ∑ e ∈ T A, c e) ≤ ∑ e, c e * b e`.
  have hT_avg : μ.avg (fun A => ∑ e ∈ T A, c e) ≤ ∑ e : E, c e * b e := by
    have h1 : μ.avg (fun A => ∑ e ∈ T A, c e) =
        ∑ i : Fin (vals.length - 1),
          (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
            μ.avg (fun A =>
              (((G.quotient (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega))))).κ
                (G.proj (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega)))) A) - 1 : ℕ) : ℝ)) := by
      simp_rw [hcostT]
      rw [μ.avg_sum]
      refine sum_congr rfl fun i _ => μ.avg_mul _ _
    rw [h1]
    have hstep : ∀ i : Fin (vals.length - 1),
        (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
          μ.avg (fun A =>
            (((G.quotient (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega))))).κ
              (G.proj (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega)))) A) - 1 : ℕ) : ℝ)) ≤
        (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
          ∑ e : E, b e * if vals[i.1]'(by omega) < c e then (1 : ℝ) else 0 := by
      intro i
      have hdiff_nn : 0 ≤ vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega) :=
        sub_nonneg.mpr (le_of_lt (List.pairwise_iff_getElem.mp hinc i.1 (i.1 + 1)
          (by omega) (by omega) (Nat.lt_succ_self i.1)))
      apply mul_le_mul_of_nonneg_left _ hdiff_nn
      let F := Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega)
      have hpb := hpart (Quotient.mk (G.compSetoid F)) (G.connectedParts_compQuot F)
      refine hpb.trans ?_
      -- Every crossing edge of `π_F` is NOT in `F`, hence has `vals[i] < c e`!
      have hsub : (Finset.univ : Finset (G.Crossing (Quotient.mk (G.compSetoid F)))).image Subtype.val ⊆
          Finset.univ.filter fun e => vals[i.1]'(by omega) < c e := by
        intro e he
        rcases mem_image.mp he with ⟨e', _, rfl⟩
        refine mem_filter.mpr ⟨mem_univ _, not_le.mp fun hle => ?_⟩
        apply e'.2
        exact Quotient.sound (Relation.ReflTransGen.single
          ⟨e'.1, mem_filter.mpr ⟨mem_univ _, hle⟩, Or.inl ⟨rfl, rfl⟩⟩)
      calc ∑ e : G.Crossing (Quotient.mk (G.compSetoid F)), b e.1
          = ∑ e ∈ (Finset.univ : Finset (G.Crossing (Quotient.mk (G.compSetoid F)))).image Subtype.val, b e := by
              rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        _ ≤ ∑ e ∈ Finset.univ.filter (fun e => vals[i.1]'(by omega) < c e), b e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hb e
        _ = ∑ e : E, b e * if vals[i.1]'(by omega) < c e then (1 : ℝ) else 0 := by
            rw [Finset.sum_filter]
            refine sum_congr rfl fun e _ => by split_ifs <;> ring
    calc ∑ i : Fin (vals.length - 1),
            (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
              μ.avg (fun A =>
                (((G.quotient (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega))))).κ
                  (G.proj (Quotient.mk (G.compSetoid (Finset.univ.filter fun e => c e ≤ vals[i.1]'(by omega)))) A) - 1 : ℕ) : ℝ))
        ≤ ∑ i : Fin (vals.length - 1),
            (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
              ∑ e : E, b e * if vals[i.1]'(by omega) < c e then (1 : ℝ) else 0 :=
          sum_le_sum fun i _ => hstep i
      _ = ∑ e : E, (∑ i : Fin (vals.length - 1),
            (vals[i.1 + 1]'(by omega) - vals[i.1]'(by omega)) *
              if vals[i.1]'(by omega) < c e then (1 : ℝ) else 0) * b e := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun e _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun i _ => by ring
      _ = ∑ e : E, c e * b e := by
          refine sum_congr rfl fun e _ => ?_
          have hmem : c e ∈ vals :=
            (Finset.mem_sort (· ≤ ·)).mpr (mem_insert_of_mem (mem_image_of_mem c (mem_univ e)))
          obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hmem
          have htel := telescope_sorted_vals vals hpos h0 hinc ⟨k, hk⟩
          rw [hvk] at htel
          rw [← htel]
  -- Now bound `μ.avg (fun A => ∑ e, c e * W A e)`.
  have hW_avg :
      μ.avg (fun A => ∑ e : E, c e * (W A e : ℝ)) ≤
        ∑ e : E, c e * (μ.avg (fun A => if e ∈ A then (1 : ℝ) else 0) + 2 * b e) := by
    have hsplit : ∀ A : Finset E,
        ∑ e : E, c e * (W A e : ℝ) =
          (∑ e : E, c e * if e ∈ A then (1 : ℝ) else 0) + 2 * (∑ e ∈ T A, c e) := by
      intro A
      have hTsum : ∑ e ∈ T A, c e = ∑ e : E, c e * if e ∈ T A then (1 : ℝ) else 0 := by
        have hfeq : T A = Finset.univ.filter fun e => e ∈ T A := by ext e; simp
        conv_lhs => rw [hfeq, Finset.sum_filter]
        refine sum_congr rfl fun e _ => by split_ifs <;> ring
      rw [hTsum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      dsimp only [W]
      split_ifs <;> push_cast <;> ring
    simp_rw [hsplit]
    rw [μ.avg_add, μ.avg_mul, μ.avg_sum]
    have hA_term : (∑ e : E, μ.avg (fun A => c e * if e ∈ A then (1 : ℝ) else 0)) =
        ∑ e : E, c e * μ.avg (fun A => if e ∈ A then (1 : ℝ) else 0) :=
      sum_congr rfl fun e _ => μ.avg_mul (c e) _
    rw [hA_term]
    have hrhs : ∑ e : E, c e * (μ.avg (fun A => if e ∈ A then (1 : ℝ) else 0) + 2 * b e) =
        (∑ e : E, c e * μ.avg (fun A => if e ∈ A then (1 : ℝ) else 0)) + 2 * ∑ e : E, c e * b e := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => by ring
    rw [hrhs]
    linarith
  obtain ⟨A, hAsupp, hAle⟩ := μ.some_le (fun A => ∑ e : E, c e * (W A e : ℝ))
  exact ⟨W A, G.tourBounded_of_even_and_completion (hsupp A hAsupp) (hdisj A) (hconnAT A),
    hAle.trans hW_avg⟩

/-! ## Part 2: Finite-Support Convex Separation (Price Test → Simultaneous Tour Law) -/

/-- Convert a bounded tour `W : E → ℕ` (with `W e ≤ 2`) to a real edge-load vector `E → ℝ`. -/
def tourVec (W : E → ℕ) : E → ℝ := fun e => (W e : ℝ)

/-- **Convex Separation Theorem (Price Test → Joint Tour Law)**:
If for every nonnegative price vector `c : E → ℝ` there exists a bounded tour
`W` (`G.TourBounded W`, i.e., connected spanning Eulerian with `W e ∈ {0, 1, 2}`)
of cost `∑ e, c e * W e ≤ ∑ e, c e * w e`, then there exists a SINGLE finitely supported
probability law `ν : Law {W : E → ℕ // G.TourBounded W}` such that simultaneously for every `e : E`:
  `ν.avg (fun W => (W.1 e : ℝ)) ≤ w e`. -/
theorem price_test_to_joint_tour_law (w : E → ℝ)
    (hprice : ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
      ∃ W : E → ℕ, G.TourBounded W ∧ ∑ e : E, c e * (W e : ℝ) ≤ ∑ e : E, c e * w e) :
    ∃ ν : Law {W : E → ℕ // G.TourBounded W},
      ∀ e : E, ν.avg (fun W => (W.1 e : ℝ)) ≤ w e := by
  -- The set of bounded tour vectors is finite (parameterized by `E → Fin 3`).
  let validFin3 : Finset (E → Fin 3) :=
    Finset.univ.filter fun f => G.TourBounded (fun e => (f e).1)
  let S : Finset (E → ℝ) := validFin3.image (fun f e => ((f e).1 : ℝ))
  let K : Set (E → ℝ) := convexHull ℝ (S : Set (E → ℝ))
  let P : Set (E → ℝ) := {y : E → ℝ | ∀ e : E, 0 ≤ y e}
  let D : Set (E → ℝ) := {x : E → ℝ | ∃ k ∈ K, ∃ p ∈ P, x = k + p}
  -- 1. `K` is compact and convex; `P` is closed and convex.
  have hK_compact : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hK_convex : Convex ℝ K := convex_convexHull ℝ (S : Set (E → ℝ))
  have hP_closed : IsClosed P := by
    have hP_eq : P = ⋂ e : E, {y : E → ℝ | 0 ≤ y e} := by ext y; simp [P]
    rw [hP_eq]
    exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
  have hP_convex : Convex ℝ P := by
    intro x hx y hy a b ha hb _ e
    exact add_nonneg (mul_nonneg ha (hx e)) (mul_nonneg hb (hy e))
  -- 2. `D = K + P` is convex and closed.
  have hD_convex : Convex ℝ D := by
    rintro x₁ ⟨k₁, hk₁, p₁, hp₁, rfl⟩ x₂ ⟨k₂, hk₂, p₂, hp₂, rfl⟩ a b ha hb hab
    refine ⟨a • k₁ + b • k₂, hK_convex hk₁ hk₂ ha hb hab,
            a • p₁ + b • p₂, hP_convex hp₁ hp₂ ha hb hab, ?_⟩
    simp [smul_add, add_assoc, add_left_comm]
  have hD_closed : IsClosed D := by
    rw [← isSeqClosed_iff_isClosed]
    intro u x hu hux
    have hchoose : ∀ n : ℕ, ∃ k ∈ K, ∃ p ∈ P, u n = k + p := hu
    choose k hk p hp hkp using hchoose
    obtain ⟨k₀, hk₀, φ, hφ_mono, hk_tend⟩ := hK_compact.tendsto_subseq hk
    have hu_sub : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) :=
      hux.comp hφ_mono.tendsto_atTop
    have hp_eq : (p ∘ φ) = fun n => u (φ n) - k (φ n) := by
      ext n e; have := congrFun (hkp (φ n)) e; simp at this ⊢; linarith
    have hp_tend : Filter.Tendsto (p ∘ φ) Filter.atTop (nhds (x - k₀)) := by
      rw [hp_eq]
      exact hu_sub.sub hk_tend
    have hp₀ : x - k₀ ∈ P := hP_closed.mem_of_tendsto hp_tend (Filter.Eventually.of_forall fun n => hp (φ n))
    exact ⟨k₀, hk₀, x - k₀, hp₀, by abel⟩
  -- 3. Prove `w ∈ D` by contradiction via Hahn-Banach strict hyperplane separation.
  have hwD : w ∈ D := by
    by_contra hnot
    obtain ⟨f, u, hfw, hfD⟩ := geometric_hahn_banach_point_closed hD_convex hD_closed hnot
    -- Extract coordinate weights `c e := f (Pi.single e 1)`.
    let c : E → ℝ := fun e => f (Pi.single e 1)
    have hf_eval : ∀ x : E → ℝ, f x = ∑ e : E, c e * x e := by
      intro x
      have hx : x = ∑ e : E, x e • Pi.single e (1 : ℝ) := by
        ext e'
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    -- Show `∀ e, 0 ≤ c e` since `D` is closed under adding `t • Pi.single e 1` for `t ≥ 0`.
    have hc_nn : ∀ e : E, 0 ≤ c e := by
      -- First get any tour `W₀` from `hprice 0` so `D` is nonempty!
      obtain ⟨W₀, hW₀, _⟩ := hprice (fun _ => 0) (fun _ => le_refl 0)
      let f₀ : E → Fin 3 := fun e => ⟨W₀ e, Nat.lt_succ_of_le (hW₀.2 e)⟩
      have hf₀_mem : (fun e => ((f₀ e).1 : ℝ)) ∈ S :=
        mem_image.mpr ⟨f₀, mem_filter.mpr ⟨mem_univ _, hW₀⟩, rfl⟩
      have hk₀_mem : (fun e => ((f₀ e).1 : ℝ)) ∈ K := subset_convexHull ℝ (S : Set (E → ℝ)) hf₀_mem
      intro e
      by_contra hneg
      push Not at hneg
      let t : ℝ := max 0 ((u - f (fun e => ((f₀ e).1 : ℝ))) / c e) + 1
      have ht_nn : 0 ≤ t := by positivity
      have hp_mem : t • Pi.single e (1 : ℝ) ∈ P := by
        intro e'
        simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs
        · linarith
        · simp
      have hx_mem : (fun e => ((f₀ e).1 : ℝ)) + t • Pi.single e (1 : ℝ) ∈ D :=
        ⟨_, hk₀_mem, _, hp_mem, rfl⟩
      have hgt := hfD _ hx_mem
      rw [map_add, map_smul, smul_eq_mul] at hgt
      change u < f (fun e => ((f₀ e).1 : ℝ)) + t * c e at hgt
      have ht_ge : (u - f (fun e => ((f₀ e).1 : ℝ))) / c e < t := by
        dsimp only [t]; linarith [le_max_right (0 : ℝ) ((u - f (fun e => ((f₀ e).1 : ℝ))) / c e)]
      have hmul : t * c e < u - f (fun e => ((f₀ e).1 : ℝ)) := by
        have := mul_lt_mul_of_neg_right ht_ge hneg
        rwa [div_mul_cancel₀ _ hneg.ne] at this
      linarith
    -- Now apply `hprice c hc_nn` to contradict `hfD`!
    obtain ⟨W, hW, hcost⟩ := hprice c hc_nn
    let fW : E → Fin 3 := fun e => ⟨W e, Nat.lt_succ_of_le (hW.2 e)⟩
    have hv_memS : (fun e => (W e : ℝ)) ∈ S :=
      mem_image.mpr ⟨fW, mem_filter.mpr ⟨mem_univ _, hW⟩, rfl⟩
    have hv_memD : (fun e => (W e : ℝ)) ∈ D :=
      ⟨_, subset_convexHull ℝ (S : Set (E → ℝ)) hv_memS, 0, fun _ => le_refl 0, by simp⟩
    have hlt := hfw.trans (hfD _ hv_memD)
    rw [hf_eval, hf_eval] at hlt
    linarith
  -- 4. Unpack `w = k + p` with `k ∈ convexHull ℝ S` and `p ≥ 0` into a finite `Law`.
  rcases hwD with ⟨k, hk, p, hp, hkp⟩
  obtain ⟨α, hα_nn, hα_sum, hα_cm⟩ := Finset.mem_convexHull.mp hk
  -- Choose a bounded tour representative `rep y` for each `y ∈ S`.
  have hrep : ∀ y : E → ℝ, y ∈ S → ∃ W : {W : E → ℕ // G.TourBounded W}, ∀ e, (W.1 e : ℝ) = y e := by
    intro y hy
    rcases mem_image.mp hy with ⟨f, hf, rfl⟩
    exact ⟨⟨fun e => (f e).1, (mem_filter.mp hf).2⟩, fun _ => rfl⟩
  choose rep hrep_eq using hrep
  -- Build a law on `S` first, then push forward via `rep` to `{W // G.TourBounded W}`!
  let μS : Law (E → ℝ) := {
    support := S
    w := fun y => if y ∈ S then α y else 0
    nn := fun y => by split_ifs with h; exact hα_nn y h; exact le_refl 0
    total := by
      calc ∑ y ∈ S, (if y ∈ S then α y else 0) = ∑ y ∈ S, α y :=
            sum_congr rfl fun y hy => by simp [hy]
        _ = 1 := hα_sum
  }
  -- Need a default element of `{W // G.TourBounded W}` to define a total function `(E → ℝ) → {W // G.TourBounded W}`.
  obtain ⟨W₀, hW₀, _⟩ := hprice (fun _ => 0) (fun _ => le_refl 0)
  let φ : (E → ℝ) → {W : E → ℕ // G.TourBounded W} :=
    fun y => if hy : y ∈ S then rep y hy else ⟨W₀, hW₀⟩
  refine ⟨μS.map φ, fun e => ?_⟩
  rw [Law.map_avg]
  have havg_eq : μS.avg (fun y => ((φ y).1 e : ℝ)) = k e := by
    unfold Law.avg μS
    dsimp only
    calc ∑ y ∈ S, (if y ∈ S then α y else 0) * ((φ y).1 e : ℝ)
        = ∑ y ∈ S, α y * y e := by
          refine sum_congr rfl fun y hy => ?_
          dsimp only [φ]
          simp only [hy, ↓reduceIte, ↓reduceDIte, hrep_eq y hy]
      _ = (S.centerMass α id) e := by
          simp only [Finset.centerMass, hα_sum, inv_one, id_eq, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, one_mul]
      _ = k e := by rw [hα_cm]
  rw [havg_eq]
  have hwe : w e = k e + p e := congrFun hkp e
  linarith [hp e]

/-- **Joint Completion Theorem (Proposition 2.6)**:
Given any connected multigraph `G`, any law `μ` on even subgraphs, and any nonnegative
capacity vector `b : E → ℝ` satisfying the partition deficiency bound
  `E_μ[κ(G/π, proj π A) - 1] ≤ ∑_{e ∈ δπ} b e`
for every connected-parts partition `π`, there exists a SINGLE finitely supported tour law
`ν : Law {W : E → ℕ // G.TourBounded W}` with
  `E_ν[W e] ≤ Pr_μ(e ∈ A) + 2 b e`
simultaneously for every edge `e : E`. -/
theorem joint_tour_law_of_partition_bound [Nonempty V] (hconn : G.Connected)
    (μ : Law (Finset E)) (hsupp : ∀ A ∈ μ.support, G.EvenSubgraph A)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e)
    (hpart : ∀ {Q : Type u} [Fintype Q] [DecidableEq Q] (π : V → Q),
      G.ConnectedParts π →
      μ.avg (fun A => (((G.quotient π).κ (G.proj π A) - 1 : ℕ) : ℝ)) ≤
        ∑ e : G.Crossing π, b e.1) :
    ∃ ν : Law {W : E → ℕ // G.TourBounded W},
      ∀ e : E, ν.avg (fun W => (W.1 e : ℝ)) ≤
        μ.avg (fun A => if e ∈ A then (1 : ℝ) else 0) + 2 * b e :=
  G.price_test_to_joint_tour_law _ fun c hc =>
    G.exists_tourBounded_price_le hconn μ hsupp b hb hpart c hc

end CubicTSP.Multigraph
