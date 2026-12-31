module
public import CubicTSP.FourTerminalCoset
public import CubicTSP.SmallBaseCasesAndK23
public import CubicTSP.EdgeDeletionAndSplice
public import CubicTSP.QuarticAtomC
public import Mathlib.Tactic

@[expose] public section

/-!
# Heavy-Vertex Expansion and Uniform Tour-Cover Bound for Simple Quartic Atoms

This module formalizes:
1. Connected-parts quotient contractions `G.quotient π`, uniform cycle-space pushforward,
   and nonempty-component monotonicity `C(G / π) ≤ C(G)`.
2. Exact binary cycle-space cardinality `|J_∅(G, F)| * 2^(|V| - κ(G, F)) = 2^|F|` and the
   `k`-edge-connected vertex isolation probability bound
   `2^(deg(v) - deg(v) / k) * |J_iso(v)| ≤ |J_∅(G)|`.
3. Lovász's splitting-off lemma for Eulerian multigraphs preserving 4-edge-cuts.
4. The Heavy-Vertex Expansion Lemma: every connected-parts quotient `J = H / π` of a simple
   quartic atom `H` with at least 3 parts is a connected-parts quotient of a simple quartic
   atom `H*` of order `s + (1 / 2) * ∑_{d_i ≥ 6} d_i`, hence `C(J) ≤ C(H*)`.
5. The main uniform partition bound (`quartic_atom_uniform_partition_bound`) and equivalent
   tour-cover weight bound (`quartic_atom_tour_cover_weight_bound`): for every simple quartic
   atom `H` of order `n ≥ 5` and every connected-parts partition `π` with at least 2 parts,
   `E_U[κ(H / π, proj π A) - 1] ≤ (3 / 32 - 5 / (32 * n)) * m_π`,
   giving the factor `11 / 8 - 5 / (8 * n)` against `x = (1 / 2) · 1_{E(H)}`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace CubicTSP.Coset

namespace Multigraph

/-! ### Section 1: Connected-Parts Quotients, Uniform Pushforward, and `cPlus` Monotonicity -/

section ConnectedQuotient

variable {V E Q : Type*} [Fintype V] [Fintype E] [Fintype Q]
  [DecidableEq V] [DecidableEq E] [DecidableEq Q]

/-- Fiber (part) of a quotient map `π : V → Q` over `q : Q`. -/
def fiber (G : Multigraph V E) (π : V → Q) (q : Q) : Finset V :=
  Finset.univ.filter fun v => π v = q

/-- A vertex partition `π : V → Q` has connected parts if it is surjective and each fiber
induces a connected subgraph of `G`. -/
structure ConnectedPartition (G : Multigraph V E) (π : V → Q) : Prop where
  surj : Function.Surjective π
  conn : ∀ q : Q, ∀ u ∈ G.fiber π q, ∀ v ∈ G.fiber π q,
    (G.toSimpleGraph (G.edgesIn (G.fiber π q))).Reachable u v

/-- Crossing edges of a partition `π : V → Q`: edges whose endpoints lie in distinct fibers. -/
abbrev Crossing (G : Multigraph V E) (π : V → Q) :=
  {e : E // π (G.u e) ≠ π (G.v e)}

/-- Quotient multigraph `G / π` obtained by contracting each fiber of `π` to a single vertex
and retaining all crossing edges with multiplicity. -/
def quotient (G : Multigraph V E) (π : V → Q) : Multigraph Q (G.Crossing π) where
  u e := π (G.u e.1)
  v e := π (G.v e.1)
  loopless e := e.2

/-- Projection of an edge subset `A ⊆ E` to crossing edges of `G / π`. -/
def proj (G : Multigraph V E) (π : V → Q) (A : Finset E) : Finset (G.Crossing π) :=
  Finset.univ.filter fun e => e.1 ∈ A

lemma proj_symmDiff (G : Multigraph V E) (π : V → Q) (A B : Finset E) :
    G.proj π (symmDiff A B) = symmDiff (G.proj π A) (G.proj π B) := by
  ext e
  simp only [proj, mem_filter, mem_univ, true_and, mem_symmDiff]

lemma proj_empty (G : Multigraph V E) (π : V → Q) :
    G.proj π ∅ = ∅ := by
  ext e; simp [proj]

lemma proj_univ (G : Multigraph V E) (π : V → Q) :
    G.proj π Finset.univ = Finset.univ := by
  ext e; simp [proj]

/-- Degree of `q` in `(G / π, proj π A)` equals the number of `A`-edges crossing `fiber π q`. -/
lemma deg_quotient_proj (G : Multigraph V E) (π : V → Q) (A : Finset E) (q : Q) :
    (G.quotient π).deg (G.proj π A) q = (A ∩ G.edgesCut (G.fiber π q)).card := by
  unfold deg proj quotient edgesCut fiber
  apply Finset.card_bij (fun e _ => e.1)
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    refine ⟨he.1, ?_⟩
    rcases he.2 with hu | hv
    · left; exact ⟨hu, fun hv => e.2 (hu.trans hv.symm)⟩
    · right; exact ⟨fun hu => e.2 (hu.trans hv.symm), hv⟩
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    simp only [mem_inter, mem_filter, mem_univ, true_and] at he
    have hne : π (G.u e) ≠ π (G.v e) := by
      rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · intro h; exact hv (h.symm.trans hu)
      · intro h; exact hu (h.trans hv)
    refine ⟨⟨e, hne⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨he.1, ?_⟩
    rcases he.2 with ⟨hu, _⟩ | ⟨_, hv⟩
    · exact Or.inl hu
    · exact Or.inr hv

lemma deg_quotient_univ (G : Multigraph V E) (π : V → Q) (q : Q) :
    (G.quotient π).deg Finset.univ q = (G.edgesCut (G.fiber π q)).card := by
  rw [← G.proj_univ π, G.deg_quotient_proj, Finset.univ_inter]

/-- Every cut `S ⊆ Q` in `G / π` has the same cardinality as its preimage cut in `G`. -/
lemma card_edgesCut_quotient (G : Multigraph V E) (π : V → Q) (S : Finset Q) :
    ((G.quotient π).edgesCut S).card =
      (G.edgesCut (Finset.univ.filter fun v => π v ∈ S)).card := by
  let L : Finset V := Finset.univ.filter fun v => π v ∈ S
  apply Finset.card_bij (fun e _ => e.1)
  · intro e he
    have he' := (mem_filter.mp he).2
    simp only [edgesCut, L, mem_filter, mem_univ, true_and]
    exact he'
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    have he' : (π (G.u e) ∈ S ∧ π (G.v e) ∉ S) ∨ (π (G.u e) ∉ S ∧ π (G.v e) ∈ S) := by
      simp only [edgesCut, L, mem_filter, mem_univ, true_and] at he; exact he
    have hne : π (G.u e) ≠ π (G.v e) := by
      rcases he' with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · intro h; exact hv (h ▸ hu)
      · intro h; exact hu (h.symm ▸ hv)
    refine ⟨⟨e, hne⟩, ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, he'⟩

/-- Every even subgraph of `G` has even intersection with every cut of `G`. -/
lemma even_inter_edgesCut_of_coset_empty (G : Multigraph V E) {A : Finset E}
    (hA : A ∈ G.coset ∅) (X : Finset V) :
    Even (A ∩ G.edgesCut X).card := by
  have hsum : Even (∑ v ∈ X, G.deg A v) := by
    have hev : ∀ v ∈ X, Even (G.deg A v) := fun v _ => G.even_deg_of_mem_coset_empty hA v
    induction X using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact (hev x (mem_insert_self x s)).add (ih fun v hv => hev v (mem_insert_of_mem hv))
  have hh := G.handshake_subset A X
  rcases hsum with ⟨k, hk⟩
  refine ⟨k - (A ∩ G.edgesIn X).card, ?_⟩
  omega

/-- Projecting an even subgraph of `G` yields an even subgraph of `G / π`. -/
lemma proj_mem_coset_empty (G : Multigraph V E) (π : V → Q) {A : Finset E}
    (hA : A ∈ G.coset ∅) :
    G.proj π A ∈ (G.quotient π).coset ∅ := by
  simp only [coset, mem_filter, mem_univ, true_and]
  ext q
  simp only [mem_boundary, notMem_empty, iff_false]
  rw [Nat.not_odd_iff_even, G.deg_quotient_proj]
  exact G.even_inter_edgesCut_of_coset_empty hA (G.fiber π q)

/-- Lifting lemma: when `π` has connected parts, every even subgraph of `G / π`
lifts to an even subgraph of `G`. -/
theorem exists_lift_of_connectedParts (G : Multigraph V E) {π : V → Q}
    (hπ : G.ConnectedPartition π) {B : Finset (G.Crossing π)}
    (hB : B ∈ (G.quotient π).coset ∅) :
    ∃ A ∈ G.coset ∅, G.proj π A = B := by
  let Bup : Finset E := B.image Subtype.val
  have hBup_proj : G.proj π Bup = B := by
    ext e
    simp only [proj, Bup, mem_filter, mem_univ, true_and, mem_image, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨e.2, he⟩⟩
  let T (q : Q) : Finset V := (G.fiber π q).filter fun v => Odd (G.deg Bup v)
  have hT_even : ∀ q : Q, Even (T q).card := by
    intro q
    have hh := G.handshake_subset Bup (G.fiber π q)
    have hins : Bup ∩ G.edgesIn (G.fiber π q) = ∅ := by
      ext e
      simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro h1 h2
      rcases mem_image.mp h1 with ⟨e', _, rfl⟩
      have h3 := (mem_filter.mp h2).2
      have hu : π (G.u e'.1) = q := (mem_filter.mp h3.1).2
      have hv : π (G.v e'.1) = q := (mem_filter.mp h3.2).2
      exact e'.2 (hu.trans hv.symm)
    rw [hins, card_empty, mul_zero, zero_add] at hh
    have hcut_ev : Even (Bup ∩ G.edgesCut (G.fiber π q)).card := by
      rw [← G.deg_quotient_proj, hBup_proj]
      exact (G.quotient π).even_deg_of_mem_coset_empty hB q
    have hsum_mod : (∑ v ∈ G.fiber π q, G.deg Bup v) % 2 = 0 := by
      rw [hh]; exact Nat.even_iff.mp hcut_ev
    have hT_card : (T q).card = ∑ v ∈ G.fiber π q, G.deg Bup v % 2 := by
      calc (T q).card
          = ∑ v ∈ G.fiber π q, if Odd (G.deg Bup v) then 1 else 0 := by
              rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        _ = ∑ v ∈ G.fiber π q, G.deg Bup v % 2 := by
              refine sum_congr rfl fun v _ => ?_
              rcases Nat.mod_two_eq_zero_or_one (G.deg Bup v) with h0 | h1
              · have hnot : ¬ Odd (G.deg Bup v) := by rw [Nat.odd_iff]; omega
                simp [hnot, h0]
              · have hodd : Odd (G.deg Bup v) := Nat.odd_iff.mpr h1
                simp [hodd, h1]
    rw [Nat.even_iff, hT_card, ← Finset.sum_nat_mod, hsum_mod]
  have hP : ∀ q : Q, ∃ P : Finset E, P ∈ G.cosetIn (G.edgesIn (G.fiber π q)) (T q) := by
    intro q
    change (G.cosetIn (G.edgesIn (G.fiber π q)) (T q)).Nonempty
    rw [G.exists_mem_cosetIn_iff]
    intro c
    by_cases hne : ((T q).filter fun v =>
        (G.toSimpleGraph (G.edgesIn (G.fiber π q))).connectedComponentMk v = c).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      have hv₀_mem : v₀ ∈ T q := (mem_filter.mp hv₀).1
      have hv₀_fib : v₀ ∈ G.fiber π q := (mem_filter.mp hv₀_mem).1
      have hv₀_c : (G.toSimpleGraph (G.edgesIn (G.fiber π q))).connectedComponentMk v₀ = c :=
        (mem_filter.mp hv₀).2
      have hfilt_eq : ((T q).filter fun v =>
          (G.toSimpleGraph (G.edgesIn (G.fiber π q))).connectedComponentMk v = c) = T q := by
        ext v
        simp only [mem_filter, and_iff_left_iff_imp]
        intro hv
        have hv_fib : v ∈ G.fiber π q := (mem_filter.mp hv).1
        rw [← hv₀_c]
        exact SimpleGraph.ConnectedComponent.eq.mpr (hπ.conn q v hv_fib v₀ hv₀_fib)
      rw [hfilt_eq]
      exact hT_even q
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact ⟨0, rfl⟩
  choose P hP using hP
  have hPsub : ∀ q, P q ⊆ G.edgesIn (G.fiber π q) := fun q => (mem_filter.mp (hP q)).2
  have hPbd : ∀ q, G.boundary (P q) = T q := fun q => (mem_filter.mp (mem_filter.mp (hP q)).1).2
  let A : Finset E := Bup ∪ Finset.univ.biUnion P
  have hdisj_Bup : ∀ q : Q, Disjoint Bup (P q) := by
    intro q
    rw [Finset.disjoint_left]
    intro e heB heP
    rcases mem_image.mp heB with ⟨e', _, rfl⟩
    have hins := hPsub q heP
    simp only [edgesIn, fiber, mem_filter, mem_univ, true_and] at hins
    exact e'.2 (hins.1.trans hins.2.symm)
  refine ⟨A, ?_, ?_⟩
  · simp only [coset, mem_filter, mem_univ, true_and]
    ext v
    simp only [mem_boundary, notMem_empty, iff_false]
    let q := π v
    have hdeg_split : G.deg A v = G.deg Bup v + G.deg (P q) v := by
      unfold deg
      have hfilt : A.filter (fun e => G.u e = v ∨ G.v e = v) =
          Bup.filter (fun e => G.u e = v ∨ G.v e = v) ∪
          (P q).filter (fun e => G.u e = v ∨ G.v e = v) := by
        ext e
        simp only [A, mem_filter, mem_union, mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨heB | ⟨q', heP⟩, hinc⟩
          · exact Or.inl ⟨heB, hinc⟩
          · have hqq' : q' = q := by
              have hins := hPsub q' heP
              simp only [edgesIn, fiber, mem_filter, mem_univ, true_and] at hins
              rcases hinc with rfl | rfl
              · exact hins.1.symm
              · exact hins.2.symm
            exact Or.inr ⟨hqq' ▸ heP, hinc⟩
        · rintro (⟨heB, hinc⟩ | ⟨heP, hinc⟩)
          · exact ⟨Or.inl heB, hinc⟩
          · exact ⟨Or.inr ⟨q, heP⟩, hinc⟩
      have hdisj_v : Disjoint (Bup.filter fun e => G.u e = v ∨ G.v e = v)
          ((P q).filter fun e => G.u e = v ∨ G.v e = v) :=
        (hdisj_Bup q).mono (filter_subset _ _) (filter_subset _ _)
      rw [hfilt, Finset.card_union_of_disjoint hdisj_v]
    rw [hdeg_split, Nat.odd_add, ← Nat.not_odd_iff_even]
    have hv_fib : v ∈ G.fiber π q := mem_filter.mpr ⟨mem_univ v, rfl⟩
    have hv_oddP : Odd (G.deg (P q) v) ↔ Odd (G.deg Bup v) := by
      rw [← G.mem_boundary (P q) v, hPbd q]
      simp [T, hv_fib]
    tauto
  · ext e
    simp only [proj, A, mem_filter, mem_univ, true_and, mem_union, mem_biUnion]
    constructor
    · rintro (heB | ⟨q, heP⟩)
      · rcases mem_image.mp heB with ⟨e', he'B, heq⟩
        exact Subtype.ext heq ▸ he'B
      · have hins := hPsub q heP
        simp only [edgesIn, fiber, mem_filter, mem_univ, true_and] at hins
        exact absurd (hins.1.trans hins.2.symm) e.2
    · intro heB
      exact Or.inl (mem_image.mpr ⟨e, heB, rfl⟩)

/-- All projection fibers in `G.coset ∅` have equal cardinality under connected-parts contraction. -/
theorem card_proj_fiber_eq (G : Multigraph V E) {π : V → Q} (hπ : G.ConnectedPartition π)
    {B : Finset (G.Crossing π)} (hB : B ∈ (G.quotient π).coset ∅) :
    ((G.coset ∅).filter fun A => G.proj π A = B).card =
      ((G.coset ∅).filter fun A => G.proj π A = ∅).card := by
  obtain ⟨A₀, hA₀, hA₀proj⟩ := G.exists_lift_of_connectedParts hπ hB
  refine (Finset.card_bij (fun A _ => symmDiff A₀ A) ?_ ?_ ?_).symm
  · intro A hA
    obtain ⟨hAev, hAproj⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨?_, ?_⟩
    · simp only [coset, mem_filter, mem_univ, true_and] at hA₀ hAev ⊢
      rw [boundary_symmDiff, hA₀, hAev, symmDiff_self, Finset.bot_eq_empty]
    · rw [G.proj_symmDiff, hA₀proj, hAproj]
      ext x; simp [mem_symmDiff]
  · intro A₁ _ A₂ _ h
    have := congrArg (symmDiff A₀) h
    simpa [symmDiff_symmDiff_cancel_left] using this
  · intro A hA
    obtain ⟨hAev, hAproj⟩ := mem_filter.mp hA
    refine ⟨symmDiff A₀ A, ?_, by simp [symmDiff_symmDiff_cancel_left]⟩
    refine mem_filter.mpr ⟨?_, ?_⟩
    · simp only [coset, mem_filter, mem_univ, true_and] at hA₀ hAev ⊢
      rw [boundary_symmDiff, hA₀, hAev, symmDiff_self, Finset.bot_eq_empty]
    · rw [G.proj_symmDiff, hA₀proj, hAproj, symmDiff_self, Finset.bot_eq_empty]

/-- Uniform pushforward for sums over `G.coset ∅` under connected-parts contraction. -/
theorem sum_proj_eq {M : Type*} [Semiring M]
    (G : Multigraph V E) {π : V → Q} (hπ : G.ConnectedPartition π)
    (f : Finset (G.Crossing π) → M) :
    ∑ A ∈ G.coset ∅, f (G.proj π A) =
      (((G.coset ∅).filter fun A => G.proj π A = ∅).card : M) *
        ∑ B ∈ (G.quotient π).coset ∅, f B := by
  let K := ((G.coset ∅).filter fun A => G.proj π A = ∅).card
  have hmaps : ∀ A ∈ G.coset ∅, G.proj π A ∈ (G.quotient π).coset ∅ :=
    fun A hA => G.proj_mem_coset_empty π hA
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  calc ∑ A ∈ (G.coset ∅).filter (fun A => G.proj π A = B), f (G.proj π A)
      = ∑ _A ∈ (G.coset ∅).filter (fun A => G.proj π A = B), f B :=
        Finset.sum_congr rfl fun A hA => by rw [(mem_filter.mp hA).2]
    _ = (((G.coset ∅).filter (fun A => G.proj π A = B)).card : M) * f B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (K : M) * f B := by rw [G.card_proj_fiber_eq hπ hB]

lemma card_coset_eq_mul_quotient (G : Multigraph V E) {π : V → Q} (hπ : G.ConnectedPartition π) :
    (G.coset ∅).card =
      ((G.coset ∅).filter fun A => G.proj π A = ∅).card * ((G.quotient π).coset ∅).card := by
  have h := G.sum_proj_eq hπ (fun _ => (1 : ℕ))
  simpa using h

lemma card_proj_zero_fiber_pos (G : Multigraph V E) (π : V → Q) :
    0 < ((G.coset ∅).filter fun A => G.proj π A = ∅).card :=
  Finset.card_pos.mpr ⟨∅, mem_filter.mpr ⟨by simp [coset, boundary_empty], G.proj_empty π⟩⟩

/-- Uniform expectation pushforward (rational form) under connected-parts contraction. -/
theorem expect_proj_eq (G : Multigraph V E) {π : V → Q} (hπ : G.ConnectedPartition π)
    (f : Finset (G.Crossing π) → ℚ) :
    (∑ A ∈ G.coset ∅, f (G.proj π A)) / ((G.coset ∅).card : ℚ) =
      (∑ B ∈ (G.quotient π).coset ∅, f B) / (((G.quotient π).coset ∅).card : ℚ) := by
  have hsum := G.sum_proj_eq hπ f
  have hcard := G.card_coset_eq_mul_quotient hπ
  have hKpos : ((((G.coset ∅).filter fun A => G.proj π A = ∅).card : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (G.card_proj_zero_fiber_pos π).ne'
  rw [hsum, hcard, Nat.cast_mul, mul_div_mul_left _ _ hKpos]

/-- Pointwise monotonicity of nonempty connected components under contraction:
`c_+(G / π, proj π A) ≤ c_+(G, A)`. -/
theorem cPlus_proj_le (G : Multigraph V E) (π : V → Q) (A : Finset E) :
    (G.quotient π).cPlus (G.proj π A) ≤ G.cPlus A := by
  rw [G.cPlus_eq_card_nonemptyComps, (G.quotient π).cPlus_eq_card_nonemptyComps]
  have hreach_map : ∀ {x y : V}, (G.toSimpleGraph A).Reachable x y →
      ((G.quotient π).toSimpleGraph (G.proj π A)).Reachable (π x) (π y) := by
    intro x y h
    obtain ⟨w⟩ := h
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases hab : π a = π b
      · rw [hab]
      · rcases hadj with ⟨e, heA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact SimpleGraph.Adj.reachable
            ⟨⟨e, hab⟩, mem_filter.mpr ⟨mem_univ _, heA⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact SimpleGraph.Adj.reachable
            ⟨⟨e, Ne.symm hab⟩, mem_filter.mpr ⟨mem_univ _, heA⟩, Or.inr ⟨rfl, rfl⟩⟩
  let ψ : (G.toSimpleGraph A).ConnectedComponent →
      ((G.quotient π).toSimpleGraph (G.proj π A)).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun v => ((G.quotient π).toSimpleGraph (G.proj π A)).connectedComponentMk (π v))
      (fun _ _ h _ => SimpleGraph.ConnectedComponent.eq.mpr (hreach_map ⟨h⟩))
  -- Every nonempty component of `(G / π, proj π A)` is the `ψ`-image of a nonempty component of `(G, A)`.
  have hsub : (G.quotient π).nonemptyComps (G.proj π A) ⊆ (G.nonemptyComps A).image ψ := by
    intro c hc
    simp only [nonemptyComps, mem_filter, mem_univ, true_and] at hc
    obtain ⟨q, hqc, hdeg_pos⟩ := hc
    unfold deg at hdeg_pos
    obtain ⟨e, he⟩ := Finset.card_pos.mp hdeg_pos
    obtain ⟨he_proj, he_inc⟩ := mem_filter.mp he
    have heA : e.1 ∈ A := (mem_filter.mp he_proj).2
    rcases he_inc with hu | hv
    · refine mem_image.mpr ⟨(G.toSimpleGraph A).connectedComponentMk (G.u e.1), ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, ⟨G.u e.1, rfl, G.deg_pos_of_mem_edge_left heA⟩⟩
      · change ((G.quotient π).toSimpleGraph (G.proj π A)).connectedComponentMk (π (G.u e.1)) = c
        change π (G.u e.1) = q at hu
        rw [hu, hqc]
    · refine mem_image.mpr ⟨(G.toSimpleGraph A).connectedComponentMk (G.v e.1), ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, ⟨G.v e.1, rfl, G.deg_pos_of_mem_edge_right heA⟩⟩
      · change ((G.quotient π).toSimpleGraph (G.proj π A)).connectedComponentMk (π (G.v e.1)) = c
        change π (G.v e.1) = q at hv
        rw [hv, hqc]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Contraction monotonicity for expected nonempty components: `C(G / π) ≤ C(G)` for every
connected-parts partition `π`. -/
theorem C_quotient_le (G : Multigraph V E) {π : V → Q} (hπ : G.ConnectedPartition π) :
    (∑ B ∈ (G.quotient π).coset ∅, ((G.quotient π).cPlus B : ℚ)) /
        (((G.quotient π).coset ∅).card : ℚ) ≤
      (∑ A ∈ G.coset ∅, (G.cPlus A : ℚ)) / ((G.coset ∅).card : ℚ) := by
  rw [← G.expect_proj_eq hπ (fun B => ((G.quotient π).cPlus B : ℚ))]
  have hpos : (0 : ℚ) < ((G.coset ∅).card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, by simp [coset, boundary_empty]⟩)
  refine div_le_div_of_nonneg_right ?_ hpos.le
  refine Finset.sum_le_sum fun A _ => ?_
  exact_mod_cast G.cPlus_proj_le π A

end ConnectedQuotient

/-! ### Section 2: Cycle-Space Cardinality & Isolation Probability Bound -/

section CycleSpaceAndIsolation

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

lemma kappa_insert_eq_of_reach (G : Multigraph V E) {F : Finset E} {e : E}
    (hr : (G.toSimpleGraph F).Reachable (G.u e) (G.v e)) :
    G.kappa (insert e F) = G.kappa F := by
  have hreach_iff : ∀ x y : V,
      (G.toSimpleGraph (insert e F)).Reachable x y ↔ (G.toSimpleGraph F).Reachable x y := by
    intro x y
    constructor
    · intro h
      obtain ⟨w⟩ := h
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        rcases hadj with ⟨f, hf, hpair⟩
        rcases mem_insert.mp hf with rfl | hfF
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hr
          · exact hr.symm
        · exact SimpleGraph.Adj.reachable ⟨f, hfF, hpair⟩
    · intro h
      obtain ⟨w⟩ := h
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj _ ih =>
        rcases hadj with ⟨f, hfF, hpair⟩
        exact SimpleGraph.Reachable.trans
          (SimpleGraph.Adj.reachable ⟨f, mem_insert_of_mem hfF, hpair⟩) ih
  let φ : (G.toSimpleGraph (insert e F)).ConnectedComponent →
      (G.toSimpleGraph F).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift (fun v => (G.toSimpleGraph F).connectedComponentMk v)
      (fun _ _ h _ => SimpleGraph.ConnectedComponent.eq.mpr ((hreach_iff _ _).mp ⟨h⟩))
  have hbij : Function.Bijective φ := by
    constructor
    · intro c₁ c₂ h
      obtain ⟨x, rfl⟩ := c₁.exists_rep
      obtain ⟨y, rfl⟩ := c₂.exists_rep
      exact SimpleGraph.ConnectedComponent.eq.mpr
        ((hreach_iff x y).mpr (SimpleGraph.ConnectedComponent.exact h))
    · intro c
      obtain ⟨x, rfl⟩ := c.exists_rep
      exact ⟨(G.toSimpleGraph (insert e F)).connectedComponentMk x, rfl⟩
  unfold kappa
  exact Fintype.card_of_bijective hbij

lemma kappa_insert_add_one_of_not_reach (G : Multigraph V E) {F : Finset E} {e : E}
    (hnr : ¬ (G.toSimpleGraph F).Reachable (G.u e) (G.v e)) :
    G.kappa (insert e F) + 1 = G.kappa F := by
  let cU := (G.toSimpleGraph F).connectedComponentMk (G.u e)
  let cV := (G.toSimpleGraph F).connectedComponentMk (G.v e)
  have hne : cU ≠ cV := fun h => hnr (SimpleGraph.ConnectedComponent.exact h)
  have hmono : ∀ {x y : V}, (G.toSimpleGraph F).Reachable x y →
      (G.toSimpleGraph (insert e F)).Reachable x y := by
    intro x y h
    obtain ⟨w⟩ := h
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj _ ih =>
      rcases hadj with ⟨f, hfF, hpair⟩
      exact SimpleGraph.Reachable.trans
        (SimpleGraph.Adj.reachable ⟨f, mem_insert_of_mem hfF, hpair⟩) ih
  have hreach_iff : ∀ x y : V,
      (G.toSimpleGraph (insert e F)).Reachable x y ↔
      (G.toSimpleGraph F).Reachable x y ∨
      ((G.toSimpleGraph F).Reachable x (G.u e) ∧ (G.toSimpleGraph F).Reachable (G.v e) y) ∨
      ((G.toSimpleGraph F).Reachable x (G.v e) ∧ (G.toSimpleGraph F).Reachable (G.u e) y) := by
    intro x y
    constructor
    · intro h
      obtain ⟨w⟩ := h
      induction w with
      | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
      | @cons a b c hadj _ ih =>
        rcases hadj with ⟨f, hf, hpair⟩
        rcases mem_insert.mp hf with rfl | hfF
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h1⟩)
            · exact absurd h1.symm hnr
            · exact Or.inl h2
          · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1⟩)
            · exact Or.inl h2
            · exact absurd h1 hnr
        · have hab : (G.toSimpleGraph F).Reachable a b :=
            SimpleGraph.Adj.reachable ⟨f, hfF, hpair⟩
          rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (hab.trans h1)
          · exact Or.inr (Or.inl ⟨hab.trans h1, h2⟩)
          · exact Or.inr (Or.inr ⟨hab.trans h1, h2⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hmono h
      · exact (hmono h1).trans
          ((SimpleGraph.Adj.reachable (G := G.toSimpleGraph (insert e F))
            ⟨e, mem_insert_self e F, Or.inl ⟨rfl, rfl⟩⟩).trans (hmono h2))
      · exact (hmono h1).trans
          ((SimpleGraph.Adj.reachable (G := G.toSimpleGraph (insert e F))
            ⟨e, mem_insert_self e F, Or.inr ⟨rfl, rfl⟩⟩).trans (hmono h2))
  let φ : (G.toSimpleGraph F).ConnectedComponent →
      (G.toSimpleGraph (insert e F)).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun v => (G.toSimpleGraph (insert e F)).connectedComponentMk v)
      (fun _ _ h _ => SimpleGraph.ConnectedComponent.eq.mpr (hmono ⟨h⟩))
  have hbij : (Finset.univ.erase cV).card =
      Fintype.card (G.toSimpleGraph (insert e F)).ConnectedComponent := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun c _ => φ c) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro c₁ hc₁ c₂ hc₂ hfeq
      obtain ⟨x, rfl⟩ := c₁.exists_rep
      obtain ⟨y, rfl⟩ := c₂.exists_rep
      have hxV : ¬ (G.toSimpleGraph F).Reachable x (G.v e) := fun h =>
        (mem_erase.mp hc₁).1 (SimpleGraph.ConnectedComponent.eq.mpr h)
      have hyV : ¬ (G.toSimpleGraph F).Reachable y (G.v e) := fun h =>
        (mem_erase.mp hc₂).1 (SimpleGraph.ConnectedComponent.eq.mpr h)
      rcases (hreach_iff x y).mp (SimpleGraph.ConnectedComponent.exact hfeq) with h | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact SimpleGraph.ConnectedComponent.eq.mpr h
      · exact absurd h2.symm hyV
      · exact absurd h1 hxV
    · intro d _
      obtain ⟨x, rfl⟩ := d.exists_rep
      by_cases hxV : (G.toSimpleGraph F).connectedComponentMk x = cV
      · refine ⟨cU, mem_erase.mpr ⟨hne, mem_univ _⟩, ?_⟩
        have hxv : (G.toSimpleGraph F).Reachable x (G.v e) :=
          SimpleGraph.ConnectedComponent.exact hxV
        exact SimpleGraph.ConnectedComponent.eq.mpr
          ((hreach_iff (G.u e) x).mpr (Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hxv.symm⟩)))
      · exact ⟨(G.toSimpleGraph F).connectedComponentMk x, mem_erase.mpr ⟨hxV, mem_univ _⟩, rfl⟩
  have hcard : (Finset.univ.erase cV).card + 1 =
      Fintype.card (G.toSimpleGraph F).ConnectedComponent := by
    rw [card_erase_of_mem (mem_univ cV), card_univ]
    have hpos : 0 < Fintype.card (G.toSimpleGraph F).ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨cV⟩
    omega
  unfold kappa
  omega

/-- Exact cycle-space cardinality formula for every edge subset `F`:
`|J_∅(G, F)| * 2^(|V| - κ(G, F)) = 2^|F|`. -/
theorem card_cosetIn_mul_pow (G : Multigraph V E) (F : Finset E) :
    (G.cosetIn F ∅).card * 2 ^ (Fintype.card V - G.kappa F) = 2 ^ F.card := by
  induction F using Finset.induction_on with
  | empty =>
    have hempty : G.cosetIn ∅ ∅ = {∅} := by
      ext A; simp only [cosetIn, coset, mem_filter, mem_univ, true_and, mem_singleton, subset_empty]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h, boundary_empty], h⟩⟩
    rw [hempty, card_singleton, G.kappa_empty, Nat.sub_self, card_empty]
    simp
  | @insert e F heF ih =>
    rw [card_insert_of_notMem heF, pow_succ]
    by_cases hr : (G.toSimpleGraph F).Reachable (G.u e) (G.v e)
    · rw [G.kappa_insert_eq_of_reach hr]
      obtain ⟨P, hPF, hPbd⟩ := G.exists_boundary_symmDiff_pair hr
      let C : Finset E := symmDiff P {e}
      have hCe : e ∈ C := mem_symmDiff.mpr (Or.inr ⟨mem_singleton_self e, fun h => heF (hPF h)⟩)
      have hCsub : C ⊆ insert e F := by
        intro x hx
        rcases mem_symmDiff.mp hx with ⟨hxP, _⟩ | ⟨hxe, _⟩
        · exact mem_insert_of_mem (hPF hxP)
        · exact mem_singleton.mp hxe ▸ mem_insert_self e F
      have hCbd : G.boundary C = ∅ := by
        rw [boundary_symmDiff, hPbd, boundary_singleton]
        have hpair : ({G.u e, G.v e} : Finset V) = symmDiff {G.u e} {G.v e} := by
          ext z; have hne := G.loopless e
          simp only [mem_symmDiff, mem_insert, mem_singleton]
          by_cases h1 : z = G.u e <;> by_cases h2 : z = G.v e <;> simp [h1, h2]
          · exact absurd (h1.symm.trans h2) hne
          · subst h1; exact hne
          · subst h2; exact hne.symm
        rw [hpair, symmDiff_self, Finset.bot_eq_empty]
      let S0 := (G.cosetIn (insert e F) ∅).filter fun A => e ∉ A
      let S1 := (G.cosetIn (insert e F) ∅).filter fun A => e ∈ A
      have hS0 : S0 = G.cosetIn F ∅ := by
        ext A; simp only [S0, cosetIn, mem_filter]
        constructor
        · rintro ⟨⟨hA, hAsub⟩, heA⟩
          exact ⟨hA, fun x hx => (mem_insert.mp (hAsub hx)).resolve_left (fun h => heA (h ▸ hx))⟩
        · rintro ⟨hA, hAsub⟩
          exact ⟨⟨hA, hAsub.trans (subset_insert e F)⟩, fun heA => heF (hAsub heA)⟩
      have hS1 : S1.card = (G.cosetIn F ∅).card := by
        refine (Finset.card_bij (fun A _ => symmDiff C A) ?_ ?_ ?_).symm
        · intro A hA
          simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hA
          have heA : e ∉ A := fun h => heF (hA.2 h)
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
          · rw [boundary_symmDiff, hCbd, hA.1, symmDiff_self, Finset.bot_eq_empty]
          · intro x hx
            rcases mem_symmDiff.mp hx with ⟨hxC, _⟩ | ⟨hxA, _⟩
            · exact hCsub hxC
            · exact mem_insert_of_mem (hA.2 hxA)
          · exact mem_symmDiff.mpr (Or.inl ⟨hCe, heA⟩)
        · intro A₁ _ A₂ _ h
          have := congrArg (symmDiff C) h
          simpa [symmDiff_symmDiff_cancel_left] using this
        · intro B hB
          obtain ⟨hBin, heB⟩ := mem_filter.mp hB
          simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hBin
          refine ⟨symmDiff C B, ?_, by simp [symmDiff_symmDiff_cancel_left]⟩
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · rw [boundary_symmDiff, hCbd, hBin.1, symmDiff_self, Finset.bot_eq_empty]
          · intro x hx
            have hxe : x ≠ e := by
              rintro rfl; rw [mem_symmDiff] at hx
              exact hx.elim (fun h => h.2 heB) (fun h => h.2 hCe)
            rcases mem_symmDiff.mp hx with ⟨hxC, _⟩ | ⟨hxB, _⟩
            · exact (mem_insert.mp (hCsub hxC)).resolve_left hxe
            · exact (mem_insert.mp (hBin.2 hxB)).resolve_left hxe
      have hcard_split : (G.cosetIn (insert e F) ∅).card = S0.card + S1.card := by
        have hdisj : Disjoint S0 S1 :=
          Finset.disjoint_left.mpr fun A h0 h1 => (mem_filter.mp h0).2 (mem_filter.mp h1).2
        have hun : S0 ∪ S1 = G.cosetIn (insert e F) ∅ := by
          ext A; simp only [S0, S1, mem_union, mem_filter]; tauto
        rw [← card_union_of_disjoint hdisj, hun]
      rw [hcard_split, hS0, hS1]
      calc ((G.cosetIn F ∅).card + (G.cosetIn F ∅).card) * 2 ^ (Fintype.card V - G.kappa F)
          = ((G.cosetIn F ∅).card * 2 ^ (Fintype.card V - G.kappa F)) * 2 := by ring
        _ = 2 ^ F.card * 2 := by rw [ih]
    · have hκ := G.kappa_insert_add_one_of_not_reach hr
      have hκ_le : G.kappa F ≤ Fintype.card V :=
        Fintype.card_le_of_surjective (G.toSimpleGraph F).connectedComponentMk
          (fun c => ⟨c.out, c.out_eq⟩)
      have hsub_eq : Fintype.card V - G.kappa (insert e F) = (Fintype.card V - G.kappa F) + 1 := by
        omega
      have hCeq : G.cosetIn (insert e F) ∅ = G.cosetIn F ∅ := by
        ext A; simp only [cosetIn, mem_filter]
        constructor
        · rintro ⟨hA, hAsub⟩
          refine ⟨hA, fun x hx => ?_⟩
          rcases mem_insert.mp (hAsub hx) with rfl | hxF
          · exfalso
            let S : Finset V := Finset.univ.filter fun w => (G.toSimpleGraph F).Reachable (G.u x) w
            have hcut_eq : A ∩ G.edgesCut S = {x} := by
              ext f; simp only [mem_inter, mem_singleton]
              constructor
              · rintro ⟨hfA, hfcut⟩
                rcases mem_insert.mp (hAsub hfA) with rfl | hfF
                · rfl
                · exfalso
                  simp only [edgesCut, S, mem_filter, mem_univ, true_and] at hfcut
                  have hadj : (G.toSimpleGraph F).Adj (G.u f) (G.v f) :=
                    ⟨f, hfF, Or.inl ⟨rfl, rfl⟩⟩
                  rcases hfcut with ⟨hu, hv⟩ | ⟨hu, hv⟩
                  · exact hv (hu.trans hadj.reachable)
                  · exact hu (hv.trans hadj.symm.reachable)
              · rintro rfl
                refine ⟨hx, ?_⟩
                simp only [edgesCut, S, mem_filter, mem_univ, true_and]
                exact Or.inl ⟨SimpleGraph.Reachable.refl _, hr⟩
            have hev := G.even_inter_edgesCut_of_coset_empty hA S
            rw [hcut_eq, card_singleton] at hev
            exact absurd hev (by decide)
          · exact hxF
        · rintro ⟨hA, hAsub⟩; exact ⟨hA, hAsub.trans (subset_insert e F)⟩
      rw [hCeq, hsub_eq, pow_succ]
      calc (G.cosetIn F ∅).card * (2 ^ (Fintype.card V - G.kappa F) * 2)
          = ((G.cosetIn F ∅).card * 2 ^ (Fintype.card V - G.kappa F)) * 2 := by ring
        _ = 2 ^ F.card * 2 := by rw [ih]

/-- Connected multigraph specialization: `|J_∅(G)| * 2^(|V| - 1) = 2^|E|`. -/
theorem card_coset_mul_pow (G : Multigraph V E) [Nonempty V] (hconn : G.Connected) :
    (G.coset ∅).card * 2 ^ (Fintype.card V - 1) = 2 ^ Fintype.card E := by
  have h := G.card_cosetIn_mul_pow Finset.univ
  have hκ1 : G.kappa Finset.univ = 1 := by
    unfold kappa
    exact Fintype.card_eq_one_iff.mpr
      ⟨(G.toSimpleGraph Finset.univ).connectedComponentMk (Classical.arbitrary V), fun c => by
        obtain ⟨x, rfl⟩ := c.exists_rep
        exact SimpleGraph.ConnectedComponent.eq.mpr (hconn x (Classical.arbitrary V))⟩
  rw [← G.coset_eq_cosetIn_univ, hκ1, card_univ] at h
  exact h

/-- Number of even subgraphs isolating `v` satisfies `|J_iso(v)| * 2^(d - j) = |J_∅(G)|`,
where `d = deg(v)` and `j = κ(G, E \ starAt v) - 1`. -/
theorem card_iso_mul_pow (G : Multigraph V E) [Nonempty V] (hconn : G.Connected) (v : V) :
    ((G.coset ∅).filter fun A => G.deg A v = 0).card *
      2 ^ (G.deg Finset.univ v - (G.kappa (Finset.univ \ G.starAt v) - 1)) =
      (G.coset ∅).card := by
  let F := Finset.univ \ G.starAt v
  have hfilt : ((G.coset ∅).filter fun A => G.deg A v = 0) = G.cosetIn F ∅ := by
    ext A
    simp only [cosetIn, mem_filter]
    constructor
    · rintro ⟨hA, hdeg0⟩
      refine ⟨hA, fun e he => mem_sdiff.mpr ⟨mem_univ e, fun hstar => ?_⟩⟩
      have hne : (A.filter fun e' => G.u e' = v ∨ G.v e' = v).Nonempty :=
        ⟨e, mem_filter.mpr ⟨he, (mem_filter.mp hstar).2⟩⟩
      have hpos : 0 < G.deg A v := Finset.card_pos.mpr hne
      omega
    · rintro ⟨hA, hsub⟩
      refine ⟨hA, Finset.card_eq_zero.mpr ?_⟩
      ext e; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro heA hinc
      exact (mem_sdiff.mp (hsub heA)).2 (mem_filter.mpr ⟨mem_univ e, hinc⟩)
  rw [hfilt]
  have hF := G.card_cosetIn_mul_pow F
  have hall := G.card_coset_mul_pow hconn
  have hFcard : F.card = Fintype.card E - G.deg Finset.univ v := by
    rw [card_sdiff, inter_univ, card_univ, card_starAt]
  have hdeg_le : G.deg Finset.univ v ≤ Fintype.card E := by
    rw [← G.card_starAt v]; exact card_le_univ _
  have hκ_pos : 1 ≤ G.kappa F := by
    unfold kappa
    exact Fintype.card_pos_iff.mpr ⟨(G.toSimpleGraph F).connectedComponentMk v⟩
  have hκ_le : G.kappa F ≤ Fintype.card V :=
    Fintype.card_le_of_surjective (G.toSimpleGraph F).connectedComponentMk
      (fun c => ⟨c.out, c.out_eq⟩)
  have hκ_diff_le : ∀ S : Finset E, G.kappa (Finset.univ \ S) ≤ 1 + S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [sdiff_empty, card_empty, add_zero]
      have hκ1 : G.kappa Finset.univ = 1 := by
        unfold kappa
        exact Fintype.card_eq_one_iff.mpr
          ⟨(G.toSimpleGraph Finset.univ).connectedComponentMk v, fun c => by
            obtain ⟨x, rfl⟩ := c.exists_rep
            exact SimpleGraph.ConnectedComponent.eq.mpr (hconn x v)⟩
      omega
    | @insert e S heS ih =>
      have heq : Finset.univ \ S = insert e (Finset.univ \ insert e S) := by
        ext x; simp only [mem_sdiff, mem_univ, true_and, mem_insert]
        by_cases hxe : x = e
        · subst hxe; simp [heS]
        · simp [hxe]
      rw [card_insert_of_notMem heS]
      by_cases hr : (G.toSimpleGraph (Finset.univ \ insert e S)).Reachable (G.u e) (G.v e)
      · have h1 := G.kappa_insert_eq_of_reach hr
        rw [← heq] at h1; omega
      · have h1 := G.kappa_insert_add_one_of_not_reach hr
        rw [← heq] at h1; omega
  have hj_le_d : G.kappa F - 1 ≤ G.deg Finset.univ v := by
    have hle : G.kappa F ≤ 1 + (G.starAt v).card := hκ_diff_le (G.starAt v)
    rw [G.card_starAt v] at hle; omega
  have hpow : (G.cosetIn F ∅).card * 2 ^ (G.deg Finset.univ v - (G.kappa F - 1)) *
      2 ^ (Fintype.card V - 1) = (G.coset ∅).card * 2 ^ (Fintype.card V - 1) := by
    rw [hall, mul_assoc, ← pow_add]
    have hexp : G.deg Finset.univ v - (G.kappa F - 1) + (Fintype.card V - 1) =
        (Fintype.card V - G.kappa F) + G.deg Finset.univ v := by omega
    rw [hexp, pow_add, ← mul_assoc, hF, hFcard, ← pow_add, Nat.sub_add_cancel hdeg_le]
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hpow

/-- In a `k`-edge-connected multigraph (`k ≥ 1`), deleting `v` leaves at most `deg(v) / k`
components of `V \ {v}`. -/
theorem deleted_comps_le_div (G : Multigraph V E) {k : ℕ}
    (hconn : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → k ≤ (G.edgesCut X).card) (v : V) :
    k * (G.kappa (Finset.univ \ G.starAt v) - 1) ≤ G.deg Finset.univ v := by
  let F := Finset.univ \ G.starAt v
  let cv := (G.toSimpleGraph F).connectedComponentMk v
  let others : Finset (G.toSimpleGraph F).ConnectedComponent := Finset.univ.erase cv
  have hcard : others.card = G.kappa F - 1 := by
    rw [card_erase_of_mem (mem_univ cv), card_univ]; rfl
  rw [← hcard, ← G.card_starAt v]
  let S (c : (G.toSimpleGraph F).ConnectedComponent) : Finset V :=
    Finset.univ.filter fun w => (G.toSimpleGraph F).connectedComponentMk w = c
  have hv_notin : ∀ c ∈ others, v ∉ S c := fun c hc hvS =>
    (mem_erase.mp hc).1 ((mem_filter.mp hvS).2.symm)
  have hcut_sub : ∀ c ∈ others, G.edgesCut (S c) ⊆ G.starAt v := by
    intro c _ e he
    by_contra hnotstar
    have heF : e ∈ F := mem_sdiff.mpr ⟨mem_univ e, hnotstar⟩
    have hq : (G.toSimpleGraph F).connectedComponentMk (G.u e) =
        (G.toSimpleGraph F).connectedComponentMk (G.v e) :=
      SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩)
    simp only [edgesCut, S, mem_filter, mem_univ, true_and, hq] at he
    tauto
  have hcut_ge : ∀ c ∈ others, k ≤ (G.edgesCut (S c)).card := by
    intro c hc
    obtain ⟨w, rfl⟩ := c.exists_rep
    apply hconn (S ((G.toSimpleGraph F).connectedComponentMk w))
    · exact ⟨w, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    · intro hall; exact hv_notin _ hc (hall ▸ mem_univ v)
  have hdisj : Set.PairwiseDisjoint (others : Set (G.toSimpleGraph F).ConnectedComponent)
      (fun c => G.edgesCut (S c)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (G.edgesCut (S c₁)) (G.edgesCut (S c₂))
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have hve : G.u e = v ∨ G.v e = v := (mem_filter.mp (hcut_sub c₁ hc₁ he₁)).2
    simp only [edgesCut, mem_filter, mem_univ, true_and] at he₁ he₂
    rcases hve with hu | hv
    · have hu1 : G.u e ∉ S c₁ := hu ▸ hv_notin c₁ hc₁
      have hu2 : G.u e ∉ S c₂ := hu ▸ hv_notin c₂ hc₂
      have hv1 : G.v e ∈ S c₁ := by tauto
      have hv2 : G.v e ∈ S c₂ := by tauto
      exact hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
    · have hv1 : G.v e ∉ S c₁ := hv ▸ hv_notin c₁ hc₁
      have hv2 : G.v e ∉ S c₂ := hv ▸ hv_notin c₂ hc₂
      have hu1 : G.u e ∈ S c₁ := by tauto
      have hu2 : G.u e ∈ S c₂ := by tauto
      exact hne ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)
  calc k * others.card = ∑ _c ∈ others, k := by simp [mul_comm]
    _ ≤ ∑ c ∈ others, (G.edgesCut (S c)).card := sum_le_sum hcut_ge
    _ = (others.biUnion (fun c => G.edgesCut (S c))).card := (card_biUnion hdisj).symm
    _ ≤ (G.starAt v).card := card_le_card (biUnion_subset.mpr hcut_sub)

/-- Isolation probability bound in a `k`-edge-connected multigraph (`k ≥ 1`):
`2^(deg(v) - deg(v)/k) * |J_iso(v)| ≤ |J_∅(G)|`. -/
theorem card_iso_bound (G : Multigraph V E) [Nonempty V] {k : ℕ} (hk : 1 ≤ k)
    (hconn : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → k ≤ (G.edgesCut X).card) (v : V) :
    ((G.coset ∅).filter fun A => G.deg A v = 0).card *
      2 ^ (G.deg Finset.univ v - G.deg Finset.univ v / k) ≤ (G.coset ∅).card := by
  have hGconn : G.Connected :=
    G.connected_of_pos_cuts fun X hne huniv => lt_of_lt_of_le (by omega) (hconn X hne huniv)
  have hj : G.kappa (Finset.univ \ G.starAt v) - 1 ≤ G.deg Finset.univ v / k :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact G.deleted_comps_le_div hconn v)
  have h1 := G.card_iso_mul_pow hGconn v
  rw [← h1]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hj _))

lemma card_iso_bound_four_ec_deg4 (G : Multigraph V E) [Nonempty V]
    (h4 : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 4 ≤ (G.edgesCut X).card)
    {v : V} (hd : G.deg Finset.univ v = 4) :
    8 * ((G.coset ∅).filter fun A => G.deg A v = 0).card ≤ (G.coset ∅).card := by
  have h := G.card_iso_bound (by omega : 1 ≤ 4) h4 v
  rw [hd] at h; norm_num at h; omega

lemma card_iso_bound_four_ec_deg_ge6 (G : Multigraph V E) [Nonempty V]
    (h4 : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 4 ≤ (G.edgesCut X).card)
    {v : V} (hd : 6 ≤ G.deg Finset.univ v) :
    32 * ((G.coset ∅).filter fun A => G.deg A v = 0).card ≤ (G.coset ∅).card := by
  have h := G.card_iso_bound (by omega : 1 ≤ 4) h4 v
  have hexp : 5 ≤ G.deg Finset.univ v - G.deg Finset.univ v / 4 := by omega
  have hpow : 32 ≤ 2 ^ (G.deg Finset.univ v - G.deg Finset.univ v / 4) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hexp)
  nlinarith

end CycleSpaceAndIsolation

/-! ### Section 3: Lovász's Splitting-Off Lemma for 4-Edge-Cuts -/

section LovaszSplittingOff

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private lemma bool_cut_posimod (aX aY bX bY : Bool) :
    (if (aX && !aY) != (bX && !bY) then 1 else 0) +
      (if (aY && !aX) != (bY && !bX) then 1 else 0) ≤
    (if aX != bX then 1 else 0) + (if aY != bY then 1 else 0) := by
  cases aX <;> cases aY <;> cases bX <;> cases bY <;> decide

/-- **Lovász's Splitting-Off Lemma (4-edge-cut form):**
Let `J` be an Eulerian loopless multigraph, `v` a vertex of degree `2 * k`, and `R = V \ {v}`.
If every nonempty proper subset `X ⊂ R` has `|δ_J(X)| ≥ 4`, then the edges incident to `v`
can be partitioned into `k` pairs (indexed by `slot : S_v → Fin k`, each fiber of size `2`)
such that after replacing each pair by a direct edge between its endpoints in `R`, every
nonempty proper subset `X ⊂ R` still has cut size at least `4`. -/
theorem lovasz_splitting_off (J : Multigraph V E) (v : V)
    (heven : ∀ x : V, Even (J.deg Finset.univ x))
    (hcut4 : ∀ X : Finset {x : V // x ≠ v}, X.Nonempty → X ≠ Finset.univ →
      4 ≤ (J.edgesCut (X.map ⟨Subtype.val, Subtype.val_injective⟩)).card) :
    let R := {x : V // x ≠ v}
    let Sv := {e : E // J.u e = v ∨ J.v e = v}
    let endpt : Sv → R := fun e =>
      if hu : J.u e.1 = v then ⟨J.v e.1, fun hv => J.loopless e.1 (hu.trans hv.symm)⟩
      else ⟨J.u e.1, hu⟩
    let eR : Finset R → ℕ := fun X =>
      (Finset.univ.filter fun e : E =>
        ∃ (hu : J.u e ≠ v) (hv : J.v e ≠ v),
          (⟨J.u e, hu⟩ ∈ X ∧ ⟨J.v e, hv⟩ ∉ X) ∨ (⟨J.u e, hu⟩ ∉ X ∧ ⟨J.v e, hv⟩ ∈ X)).card
    let k := J.deg Finset.univ v / 2
    ∃ slot : Sv → Fin k,
      (∀ i : Fin k, (Finset.univ.filter fun e : Sv => slot e = i).card = 2) ∧
      (∀ X : Finset R, X.Nonempty → X ≠ Finset.univ →
        4 ≤ eR X + (Finset.univ.filter fun i : Fin k =>
          (∃ e : Sv, slot e = i ∧ endpt e ∈ X) ∧
          (∃ e : Sv, slot e = i ∧ endpt e ∉ X)).card) := by
  intro R Sv endpt eR k
  -- Helper: cut size in `R` with paired list `done : List (Sv × Sv)` and remaining edges `rem : Finset Sv`.
  let pairCut (done : List (Sv × Sv)) (X : Finset R) : ℕ :=
    (done.filter fun p => decide (endpt p.1 ∈ X) != decide (endpt p.2 ∈ X)).length
  let remHit (rem : Finset Sv) (X : Finset R) : ℕ :=
    (rem.filter fun e => endpt e ∈ X).card
  let dCut (done : List (Sv × Sv)) (rem : Finset Sv) (X : Finset R) : ℕ :=
    eR X + pairCut done X + remHit rem X
  -- (1) Initial value: `dCut [] univ X = (J.edgesCut (liftR X)).card`.
  have hinit : ∀ X : Finset R,
      dCut [] Finset.univ X = (J.edgesCut (X.map ⟨Subtype.val, Subtype.val_injective⟩)).card := by
    intro X
    let L := X.map ⟨Subtype.val, Subtype.val_injective⟩
    have hvL : v ∉ L := by
      simp only [L, mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _; exact x.2
    have hmemL : ∀ (w : V) (hw : w ≠ v), w ∈ L ↔ (⟨w, hw⟩ : R) ∈ X := by
      intro w hw
      simp only [L, mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxw⟩ => (show x = ⟨w, hw⟩ from Subtype.ext hxw) ▸ hx, fun hx => ⟨⟨w, hw⟩, hx, rfl⟩⟩
    let cutNoV := (J.edgesCut L).filter fun e => J.u e ≠ v ∧ J.v e ≠ v
    let cutV := (J.edgesCut L).filter fun e => ¬ (J.u e ≠ v ∧ J.v e ≠ v)
    have hpart := Finset.card_filter_add_card_filter_not (s := J.edgesCut L)
      (p := fun e => J.u e ≠ v ∧ J.v e ≠ v)
    have hnoV : eR X = cutNoV.card := by
      dsimp only [eR]; congr 1; ext e
      simp only [cutNoV, edgesCut, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hu, hv, h⟩
        refine ⟨?_, hu, hv⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨(hmemL _ hu).mpr h1, fun h => h2 ((hmemL _ hv).mp h)⟩
        · right; exact ⟨fun h => h1 ((hmemL _ hu).mp h), (hmemL _ hv).mpr h2⟩
      · rintro ⟨h, hu, hv⟩
        refine ⟨hu, hv, ?_⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨(hmemL _ hu).mp h1, fun h => h2 ((hmemL _ hv).mpr h)⟩
        · right; exact ⟨fun h => h1 ((hmemL _ hu).mpr h), (hmemL _ hv).mp h2⟩
    have hV : remHit Finset.univ X = cutV.card := by
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he
        simp only [mem_filter, mem_univ, true_and] at he
        simp only [cutV, edgesCut, mem_filter, mem_univ, true_and, not_and_or, not_not]
        refine ⟨?_, e.2⟩
        by_cases hu : J.u e.1 = v
        · simp only [endpt, dif_pos hu] at he
          have hv : J.v e.1 ≠ v := fun h => J.loopless e.1 (hu.trans h.symm)
          right; exact ⟨by rw [hu]; exact hvL, (hmemL _ hv).mpr he⟩
        · simp only [endpt, dif_neg hu] at he
          have hv : J.v e.1 = v := e.2.resolve_left hu
          left; exact ⟨(hmemL _ hu).mpr he, by rw [hv]; exact hvL⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        simp only [cutV, edgesCut, mem_filter, mem_univ, true_and, not_and_or, not_not] at he
        refine ⟨⟨e, he.2⟩, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        by_cases hu : J.u e = v
        · simp only [endpt, dif_pos hu]
          have hv : J.v e ≠ v := fun h => J.loopless e (hu.trans h.symm)
          have hvL' : J.v e ∈ L := by
            rcases he.1 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd (hu ▸ h1) hvL
            · exact h2
          exact (hmemL _ hv).mp hvL'
        · simp only [endpt, dif_neg hu]
          have hv : J.v e = v := he.2.resolve_left hu
          have huL' : J.u e ∈ L := by
            rcases he.1 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1
            · exact absurd (hv ▸ h2) hvL
          exact (hmemL _ hu).mp huL'
    change eR X + 0 + remHit Finset.univ X = (J.edgesCut L).card
    change cutNoV.card + cutV.card = (J.edgesCut L).card at hpart
    omega
  -- (2) Complement symmetry of `eR`, `pairCut`, `remHit`.
  have heR_compl : ∀ X : Finset R, eR (Finset.univ \ X) = eR X := by
    intro X; dsimp only [eR]; congr 1; ext e
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    constructor <;> rintro ⟨hu, hv, h⟩ <;> exact ⟨hu, hv, by tauto⟩
  have hpair_compl : ∀ (done : List (Sv × Sv)) (X : Finset R),
      pairCut done (Finset.univ \ X) = pairCut done X := by
    intro done X
    simp only [pairCut]
    congr 1; refine List.filter_congr fun p _ => ?_
    by_cases h1 : endpt p.1 ∈ X <;> by_cases h2 : endpt p.2 ∈ X <;> simp [h1, h2]
  have hrem_compl : ∀ (rem : Finset Sv) (X : Finset R),
      remHit rem (Finset.univ \ X) + remHit rem X = rem.card := by
    intro rem X
    have := Finset.card_filter_add_card_filter_not (s := rem) (p := fun e => endpt e ∈ X)
    have h1 : rem.filter (fun e => endpt e ∈ Finset.univ \ X) =
        rem.filter (fun e => ¬ endpt e ∈ X) := by ext e; simp
    change (rem.filter fun e => endpt e ∈ Finset.univ \ X).card +
      (rem.filter fun e => endpt e ∈ X).card = rem.card
    rw [h1]; omega
  -- (3) Step change formula for pairing `(e₁, e₂)` from `rem`.
  have hdCut_step : ∀ (done : List (Sv × Sv)) (rem : Finset Sv) (e₁ e₂ : Sv),
      e₁ ∈ rem → e₂ ∈ rem → e₁ ≠ e₂ → ∀ X : Finset R,
        (endpt e₁ ∈ X ∧ endpt e₂ ∈ X →
          dCut ((e₁, e₂) :: done) ((rem.erase e₁).erase e₂) X + 2 = dCut done rem X) ∧
        (¬ (endpt e₁ ∈ X ∧ endpt e₂ ∈ X) →
          dCut ((e₁, e₂) :: done) ((rem.erase e₁).erase e₂) X = dCut done rem X) := by
    intro done rem e₁ e₂ he₁ he₂ hne X
    have hrem_split : remHit rem X =
        remHit ((rem.erase e₁).erase e₂) X +
        (if endpt e₁ ∈ X then 1 else 0) + (if endpt e₂ ∈ X then 1 else 0) := by
      have he₂' : e₂ ∈ rem.erase e₁ := mem_erase.mpr ⟨hne.symm, he₂⟩
      have h1 : rem = insert e₁ (rem.erase e₁) := (insert_erase he₁).symm
      have h2 : rem.erase e₁ = insert e₂ ((rem.erase e₁).erase e₂) := (insert_erase he₂').symm
      have hnot1 : e₁ ∉ (rem.erase e₁).filter fun e => endpt e ∈ X := by simp
      have hnot2 : e₂ ∉ ((rem.erase e₁).erase e₂).filter fun e => endpt e ∈ X := by simp
      have hstep1 : remHit rem X = remHit (rem.erase e₁) X + (if endpt e₁ ∈ X then 1 else 0) := by
        calc remHit rem X
            = ((insert e₁ (rem.erase e₁)).filter fun e => endpt e ∈ X).card := by rw [← h1]
          _ = _ := by
              rw [filter_insert]
              by_cases hx1 : endpt e₁ ∈ X
              · simp [hx1, card_insert_of_notMem hnot1, remHit]
              · simp [hx1, remHit]
      have hstep2 : remHit (rem.erase e₁) X =
          remHit ((rem.erase e₁).erase e₂) X + (if endpt e₂ ∈ X then 1 else 0) := by
        calc remHit (rem.erase e₁) X
            = ((insert e₂ ((rem.erase e₁).erase e₂)).filter fun e => endpt e ∈ X).card := by rw [← h2]
          _ = _ := by
              rw [filter_insert]
              by_cases hx2 : endpt e₂ ∈ X
              · simp [hx2, card_insert_of_notMem hnot2, remHit]
              · simp [hx2, remHit]
      omega
    have hpair_step : pairCut ((e₁, e₂) :: done) X =
        pairCut done X + (if (decide (endpt e₁ ∈ X) != decide (endpt e₂ ∈ X)) then 1 else 0) := by
      simp only [pairCut, List.filter_cons]
      split_ifs <;> simp [Nat.add_comm]
    unfold dCut
    rw [hpair_step, hrem_split]
    constructor <;> intro h
    · simp only [h.1, h.2, ↓reduceIte, decide_true, bne_self_eq_false, Bool.false_eq_true]; omega
    · by_cases hx1 : endpt e₁ ∈ X <;> by_cases hx2 : endpt e₂ ∈ X
      · exact absurd ⟨hx1, hx2⟩ h
      · simp [hx1, hx2]; omega
      · simp [hx1, hx2]; omega
      · simp [hx1, hx2]
  -- (4) Posi-modularity of `dCut`: `d(X \ Y) + d(Y \ X) + 2 * #{rem in X ∩ Y} ≤ d(X) + d(Y)`.
  have hdCut_posimod : ∀ (done : List (Sv × Sv)) (rem : Finset Sv) (X Y : Finset R),
      dCut done rem (X \ Y) + dCut done rem (Y \ X) +
        2 * (rem.filter fun e => endpt e ∈ X ∧ endpt e ∈ Y).card ≤
      dCut done rem X + dCut done rem Y := by
    intro done rem X Y
    -- Sub-inequality A: `eR (X \ Y) + eR (Y \ X) ≤ eR X + eR Y`.
    have heR_pm : eR (X \ Y) + eR (Y \ X) ≤ eR X + eR Y := by
      have hcard_eq : ∀ Z : Finset R, eR Z = ∑ e : E,
          if ∃ (hu : J.u e ≠ v) (hv : J.v e ≠ v),
            (⟨J.u e, hu⟩ ∈ Z ∧ ⟨J.v e, hv⟩ ∉ Z) ∨ (⟨J.u e, hu⟩ ∉ Z ∧ ⟨J.v e, hv⟩ ∈ Z)
          then 1 else 0 := by
        intro Z; dsimp only [eR]; rw [Finset.card_filter]
      rw [hcard_eq, hcard_eq, hcard_eq, hcard_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases hu : J.u e ≠ v
      · by_cases hv : J.v e ≠ v
        · have hsim : ∀ Z : Finset R,
              (if ∃ (hu' : J.u e ≠ v) (hv' : J.v e ≠ v),
                (⟨J.u e, hu'⟩ ∈ Z ∧ ⟨J.v e, hv'⟩ ∉ Z) ∨ (⟨J.u e, hu'⟩ ∉ Z ∧ ⟨J.v e, hv'⟩ ∈ Z)
               then 1 else 0) =
              if decide ((⟨J.u e, hu⟩ : R) ∈ Z) != decide ((⟨J.v e, hv⟩ : R) ∈ Z) then 1 else 0 := by
            intro Z
            by_cases h1 : (⟨J.u e, hu⟩ : R) ∈ Z <;> by_cases h2 : (⟨J.v e, hv⟩ : R) ∈ Z <;>
              simp [hu, hv, h1, h2]
          rw [hsim, hsim, hsim, hsim]
          have hsd : ∀ z : R, decide (z ∈ X \ Y) = (decide (z ∈ X) && !decide (z ∈ Y)) := by
            intro z; by_cases h1 : z ∈ X <;> by_cases h2 : z ∈ Y <;> simp [h1, h2]
          have hsd' : ∀ z : R, decide (z ∈ Y \ X) = (decide (z ∈ Y) && !decide (z ∈ X)) := by
            intro z; by_cases h1 : z ∈ X <;> by_cases h2 : z ∈ Y <;> simp [h1, h2]
          rw [hsd, hsd, hsd', hsd']
          exact bool_cut_posimod _ _ _ _
        · simp [hv]
      · simp [hu]
    -- Sub-inequality B: `pairCut done (X \ Y) + pairCut done (Y \ X) ≤ pairCut done X + pairCut done Y`.
    have hpair_pm : pairCut done (X \ Y) + pairCut done (Y \ X) ≤
        pairCut done X + pairCut done Y := by
      induction done with
      | nil => simp [pairCut]
      | cons p rest ih =>
        have hstep : ∀ Z : Finset R, pairCut (p :: rest) Z =
            pairCut rest Z + if decide (endpt p.1 ∈ Z) != decide (endpt p.2 ∈ Z) then 1 else 0 := by
          intro Z; simp only [pairCut, List.filter_cons]; split_ifs <;> simp [Nat.add_comm]
        rw [hstep, hstep, hstep, hstep]
        have hsd : ∀ z : R, decide (z ∈ X \ Y) = (decide (z ∈ X) && !decide (z ∈ Y)) := by
          intro z; by_cases h1 : z ∈ X <;> by_cases h2 : z ∈ Y <;> simp [h1, h2]
        have hsd' : ∀ z : R, decide (z ∈ Y \ X) = (decide (z ∈ Y) && !decide (z ∈ X)) := by
          intro z; by_cases h1 : z ∈ X <;> by_cases h2 : z ∈ Y <;> simp [h1, h2]
        have hp := bool_cut_posimod (decide (endpt p.1 ∈ X)) (decide (endpt p.1 ∈ Y))
          (decide (endpt p.2 ∈ X)) (decide (endpt p.2 ∈ Y))
        rw [hsd, hsd, hsd', hsd']
        omega
    -- Sub-equality C: `remHit rem (X \ Y) + remHit rem (Y \ X) + 2 * #{in X ∩ Y} = remHit rem X + remHit rem Y`.
    have hrem_pm : remHit rem (X \ Y) + remHit rem (Y \ X) +
        2 * (rem.filter fun e => endpt e ∈ X ∧ endpt e ∈ Y).card =
        remHit rem X + remHit rem Y := by
      simp only [remHit, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : endpt e ∈ X <;> by_cases h2 : endpt e ∈ Y <;> simp [h1, h2]
    unfold dCut; omega
  -- (5) Induction on `rem.card / 2`: build `done` until `rem = ∅`, preserving:
  --     (a) `rem` and `done` partition `Sv` with all elements of `done` distinct pairs,
  --     (b) `Even (dCut done rem X)` and `4 ≤ dCut done rem X` for every nonempty proper `X ⊂ R`.
  have hbuild : ∀ (m : ℕ) (done : List (Sv × Sv)) (rem : Finset Sv),
      rem.card = 2 * m →
      (∀ e : Sv, e ∈ rem ↔ ¬ (∃ p ∈ done, e = p.1 ∨ e = p.2)) →
      (∀ p ∈ done, p.1 ≠ p.2) →
      (∀ i j (hi : i < done.length) (hj : j < done.length), i ≠ j →
        done[i].1 ≠ done[j].1 ∧ done[i].1 ≠ done[j].2 ∧
        done[i].2 ≠ done[j].1 ∧ done[i].2 ≠ done[j].2) →
      (∀ X : Finset R, Even (dCut done rem X)) →
      (∀ X : Finset R, X.Nonempty → X ≠ Finset.univ → 4 ≤ dCut done rem X) →
      ∃ final : List (Sv × Sv),
        final.length = done.length + m ∧
        (∀ e : Sv, ∃ p ∈ final, e = p.1 ∨ e = p.2) ∧
        (∀ p ∈ final, p.1 ≠ p.2) ∧
        (∀ i j (hi : i < final.length) (hj : j < final.length), i ≠ j →
          final[i].1 ≠ final[j].1 ∧ final[i].1 ≠ final[j].2 ∧
          final[i].2 ≠ final[j].1 ∧ final[i].2 ≠ final[j].2) ∧
        (∀ X : Finset R, X.Nonempty → X ≠ Finset.univ → 4 ≤ dCut final ∅ X) := by
    intro m
    induction m with
    | zero =>
      intro done rem hcard hpart hne_p hdisj _ h4
      have hrem0 : rem = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hrem0
      refine ⟨done, by omega, fun e => ?_, hne_p, hdisj, h4⟩
      by_contra hnot
      exact notMem_empty e ((hpart e).mpr hnot)
    | succ m ih =>
      intro done rem hcard hpart hne_p hdisj hev h4
      have hrem_ge2 : 2 ≤ rem.card := by omega
      obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < rem.card)
      -- Find a partner `e₂ ∈ rem` (`e₂ ≠ e₁`) such that no tight set contains both `endpt e₁` and `endpt e₂`.
      have hex_e2 : ∃ e₂ ∈ rem, e₂ ≠ e₁ ∧
          ∀ X : Finset R, X.Nonempty → X ≠ Finset.univ →
            endpt e₁ ∈ X → endpt e₂ ∈ X → dCut done rem X ≠ 4 := by
        let tightA : Finset (Finset R) := Finset.univ.filter fun X =>
          X.Nonempty ∧ X ≠ Finset.univ ∧ endpt e₁ ∈ X ∧ dCut done rem X = 4
        by_cases ht : tightA.Nonempty
        · obtain ⟨X, hX_mem, hX_max⟩ := Finset.exists_max_image tightA Finset.card ht
          simp only [tightA, mem_filter, mem_univ, true_and] at hX_mem
          obtain ⟨hXne, hXuniv, haX, hXd4⟩ := hX_mem
          -- Not all `e ∈ rem` have `endpt e ∈ X`, else `dCut done rem (univ \ X) ≤ 2 < 4`.
          have hex_out : ∃ e₂ ∈ rem, endpt e₂ ∉ X := by
            by_contra hall
            push Not at hall
            have hhit_all : remHit rem X = rem.card := by
              have : rem.filter (fun e => endpt e ∈ X) = rem := by
                ext e; simp only [mem_filter, and_iff_left_iff_imp]; exact hall e
              unfold remHit; rw [this]
            have hhit_c : remHit rem (Finset.univ \ X) = 0 := by
              have := hrem_compl rem X; omega
            have hc_ne : (Finset.univ \ X).Nonempty := by
              by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
              apply hXuniv; ext z; simp only [mem_univ, iff_true]
              by_contra hz; have : z ∈ Finset.univ \ X := mem_sdiff.mpr ⟨mem_univ z, hz⟩
              rw [he] at this; exact notMem_empty z this
            have hc_univ : Finset.univ \ X ≠ Finset.univ := by
              intro h; obtain ⟨z, hz⟩ := hXne
              have hz_in : z ∈ Finset.univ \ X := by rw [h]; exact mem_univ z
              exact (mem_sdiff.mp hz_in).2 hz
            have hc4 := h4 (Finset.univ \ X) hc_ne hc_univ
            have hce : dCut done rem (Finset.univ \ X) + rem.card = dCut done rem X := by
              unfold dCut; rw [heR_compl, hpair_compl, hhit_c, hhit_all]; omega
            omega
          obtain ⟨e₂, he₂, hbX⟩ := hex_out
          have hne12 : e₂ ≠ e₁ := fun h => hbX (h ▸ haX)
          refine ⟨e₂, he₂, hne12, ?_⟩
          intro Y hYne hYuniv haY hbY hYd4
          -- `X \ Y` is nonempty (else `X ⊂ Y`, contradicting maximality of `X` in `tightA`).
          have hXY_ne : (X \ Y).Nonempty := by
            by_contra he; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
            have hY_tight : Y ∈ tightA :=
              mem_filter.mpr ⟨mem_univ _, hYne, hYuniv, haY, hYd4⟩
            have hcard_le := hX_max Y hY_tight
            have hssub : X ⊂ Y := Finset.ssubset_iff_subset_ne.mpr
              ⟨he, fun h => hbX (h ▸ hbY)⟩
            have hlt := Finset.card_lt_card hssub
            omega
          have hXY_univ : X \ Y ≠ Finset.univ := fun h => by
            have : endpt e₁ ∈ X \ Y := h ▸ mem_univ _
            exact (mem_sdiff.mp this).2 haY
          have hYX_ne : (Y \ X).Nonempty := ⟨endpt e₂, mem_sdiff.mpr ⟨hbY, hbX⟩⟩
          have hYX_univ : Y \ X ≠ Finset.univ := fun h => by
            have : endpt e₁ ∈ Y \ X := h ▸ mem_univ _
            exact (mem_sdiff.mp this).2 haX
          have h1 := h4 (X \ Y) hXY_ne hXY_univ
          have h2 := h4 (Y \ X) hYX_ne hYX_univ
          have hinter : 1 ≤ (rem.filter fun e => endpt e ∈ X ∧ endpt e ∈ Y).card :=
            Finset.card_pos.mpr ⟨e₁, mem_filter.mpr ⟨he₁, haX, haY⟩⟩
          have hpm := hdCut_posimod done rem X Y
          omega
        · -- No tight set contains `endpt e₁`: any `e₂ ∈ rem.erase e₁` works.
          rw [Finset.not_nonempty_iff_eq_empty] at ht
          have her_pos : 0 < (rem.erase e₁).card := by rw [card_erase_of_mem he₁]; omega
          obtain ⟨e₂, he₂_er⟩ := Finset.card_pos.mp her_pos
          obtain ⟨hne21, he₂⟩ := mem_erase.mp he₂_er
          refine ⟨e₂, he₂, hne21, fun X hXne hXuniv haX _ hXd4 => ?_⟩
          have : X ∈ tightA := mem_filter.mpr ⟨mem_univ _, hXne, hXuniv, haX, hXd4⟩
          rw [ht] at this; exact notMem_empty X this
      obtain ⟨e₂, he₂, hne21, hnot_tight⟩ := hex_e2
      have hne12 : e₁ ≠ e₂ := hne21.symm
      let done' := (e₁, e₂) :: done
      let rem' := (rem.erase e₁).erase e₂
      have he₂_er : e₂ ∈ rem.erase e₁ := mem_erase.mpr ⟨hne21, he₂⟩
      have hcard' : rem'.card = 2 * m := by
        simp only [rem', card_erase_of_mem he₂_er, card_erase_of_mem he₁]; omega
      have hpart' : ∀ e : Sv, e ∈ rem' ↔ ¬ (∃ p ∈ done', e = p.1 ∨ e = p.2) := by
        intro e
        have he_old := hpart e
        simp only [rem', done', mem_erase, List.mem_cons]
        constructor
        · rintro ⟨hne2, hne1, hrem⟩ ⟨p, rfl | hp, he⟩
          · exact he.elim hne1 hne2
          · exact (he_old.mp hrem) ⟨p, hp, he⟩
        · intro hnot
          have hne1 : e ≠ e₁ := fun h => hnot ⟨(e₁, e₂), Or.inl rfl, Or.inl h⟩
          have hne2 : e ≠ e₂ := fun h => hnot ⟨(e₁, e₂), Or.inl rfl, Or.inr h⟩
          refine ⟨hne2, hne1, he_old.mpr fun ⟨p, hp, he⟩ => hnot ⟨p, Or.inr hp, he⟩⟩
      have hne_p' : ∀ p ∈ done', p.1 ≠ p.2 := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
        · exact hne12
        · exact hne_p p hp'
      have hdisj' : ∀ i j (hi : i < done'.length) (hj : j < done'.length), i ≠ j →
          done'[i].1 ≠ done'[j].1 ∧ done'[i].1 ≠ done'[j].2 ∧
          done'[i].2 ≠ done'[j].1 ∧ done'[i].2 ≠ done'[j].2 := by
        have he₁_not : ∀ p ∈ done, e₁ ≠ p.1 ∧ e₁ ≠ p.2 := fun p hp =>
          ⟨fun heq => ((hpart e₁).mp he₁) ⟨p, hp, Or.inl heq⟩,
           fun heq => ((hpart e₁).mp he₁) ⟨p, hp, Or.inr heq⟩⟩
        have he₂_not : ∀ p ∈ done, e₂ ≠ p.1 ∧ e₂ ≠ p.2 := fun p hp =>
          ⟨fun heq => ((hpart e₂).mp he₂) ⟨p, hp, Or.inl heq⟩,
           fun heq => ((hpart e₂).mp he₂) ⟨p, hp, Or.inr heq⟩⟩
        intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd rfl hij
          | succ j' =>
            have hj' : j' < done.length := by simp [done'] at hj; omega
            have hmem : done[j'] ∈ done := List.getElem_mem hj'
            have h1 := he₁_not done[j'] hmem
            have h2 := he₂_not done[j'] hmem
            exact ⟨h1.1, h1.2, h2.1, h2.2⟩
        | succ i' =>
          cases j with
          | zero =>
            have hi' : i' < done.length := by simp [done'] at hi; omega
            have hmem : done[i'] ∈ done := List.getElem_mem hi'
            have h1 := he₁_not done[i'] hmem
            have h2 := he₂_not done[i'] hmem
            exact ⟨h1.1.symm, h2.1.symm, h1.2.symm, h2.2.symm⟩
          | succ j' =>
            have hi' : i' < done.length := by simp [done'] at hi; omega
            have hj' : j' < done.length := by simp [done'] at hj; omega
            exact hdisj i' j' hi' hj' (by omega)
      have hev' : ∀ X : Finset R, Even (dCut done' rem' X) := by
        intro X
        have hstep := hdCut_step done rem e₁ e₂ he₁ he₂ hne12 X
        have ho := hev X
        by_cases hboth : endpt e₁ ∈ X ∧ endpt e₂ ∈ X
        · have h : dCut done' rem' X + 2 = dCut done rem X := hstep.1 hboth
          rcases ho with ⟨t, ht⟩; refine ⟨t - 1, ?_⟩; omega
        · have h : dCut done' rem' X = dCut done rem X := hstep.2 hboth
          rw [h]; exact ho
      have h4' : ∀ X : Finset R, X.Nonempty → X ≠ Finset.univ → 4 ≤ dCut done' rem' X := by
        intro X hXne hXuniv
        have hstep := hdCut_step done rem e₁ e₂ he₁ he₂ hne12 X
        have hX4 := h4 X hXne hXuniv
        have hXev := hev X
        by_cases hboth : endpt e₁ ∈ X ∧ endpt e₂ ∈ X
        · have h : dCut done' rem' X + 2 = dCut done rem X := hstep.1 hboth
          have hne4 := hnot_tight X hXne hXuniv hboth.1 hboth.2
          rcases hXev with ⟨t, ht⟩; omega
        · have h : dCut done' rem' X = dCut done rem X := hstep.2 hboth
          rw [h]; exact hX4
      obtain ⟨final, hlen, hcov, hnp, hdj, hfin4⟩ :=
        ih done' rem' hcard' hpart' hne_p' hdisj' hev' h4'
      refine ⟨final, ?_, hcov, hnp, hdj, hfin4⟩
      simp only [done', List.length_cons] at hlen; omega
  -- Apply `hbuild` starting from `done = []`, `rem = Finset.univ`!
  have hSv_card : (Finset.univ : Finset Sv).card = 2 * k := by
    have hcard_eq : (Finset.univ : Finset Sv).card = J.deg Finset.univ v := by
      unfold deg
      apply Finset.card_bij (fun e _ => e.1)
      · intro e _; exact mem_filter.mpr ⟨mem_univ _, e.2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro e he; exact ⟨⟨e, (mem_filter.mp he).2⟩, mem_univ _, rfl⟩
    rcases heven v with ⟨t, ht⟩
    change (Finset.univ : Finset Sv).card = 2 * (J.deg Finset.univ v / 2)
    omega
  obtain ⟨final, hlen, hcov, hnp, hdj, hfin4⟩ :=
    hbuild k [] Finset.univ hSv_card
      (fun e => by simp) (fun _ h => by simp at h) (fun _ _ hi => by simp at hi)
      (fun X => by rw [hinit X]; exact J.even_edgesCut_of_even_deg heven _)
      (fun X hne huniv => by rw [hinit X]; exact hcut4 X hne huniv)
  simp only [List.length_nil, zero_add] at hlen
  -- Define `slot : Sv → Fin k` sending each `e : Sv` to its unique index in `final`.
  have hex_idx : ∀ e : Sv, ∃ i : Fin k, e = (final[i.val]'(by omega)).1 ∨
      e = (final[i.val]'(by omega)).2 := by
    intro e
    obtain ⟨p, hp, he⟩ := hcov e
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨⟨i, by omega⟩, he⟩
  choose slot hslot using hex_idx
  have hslot_uniq : ∀ (e : Sv) (i : Fin k),
      (e = (final[i.val]'(by omega)).1 ∨ e = (final[i.val]'(by omega)).2) → slot e = i := by
    intro e i hi
    by_contra hne
    have hval_ne : (slot e).val ≠ i.val := fun h => hne (Fin.ext h)
    have hdj' := hdj (slot e).val i.val (by omega) (by omega) hval_ne
    have hs := hslot e
    rcases hs with h1 | h1 <;> rcases hi with h2 | h2
    · exact hdj'.1 (h1.symm.trans h2)
    · exact hdj'.2.1 (h1.symm.trans h2)
    · exact hdj'.2.2.1 (h1.symm.trans h2)
    · exact hdj'.2.2.2 (h1.symm.trans h2)
  refine ⟨slot, ?_, ?_⟩
  · intro i
    let p := final[i.val]'(by omega)
    have hfilt : (Finset.univ.filter fun e : Sv => slot e = i) = {p.1, p.2} := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hs; dsimp only [p]; rw [← hs]; exact hslot e
      · rintro (rfl | rfl)
        · exact hslot_uniq p.1 i (Or.inl rfl)
        · exact hslot_uniq p.2 i (Or.inr rfl)
    rw [hfilt, Finset.card_pair (hnp p (List.getElem_mem _))]
  · intro X hXne hXuniv
    have h4X := hfin4 X hXne hXuniv
    -- Show `pairCut final X = #{i : Fin k | pair i splits X}`.
    have hpc : pairCut final X =
        (Finset.univ.filter fun i : Fin k =>
          (∃ e : Sv, slot e = i ∧ endpt e ∈ X) ∧
          (∃ e : Sv, slot e = i ∧ endpt e ∉ X)).card := by
      have hlen_eq : pairCut final X =
          (Finset.univ.filter fun i : Fin k =>
            decide (endpt (final[i.val]'(by omega)).1 ∈ X) !=
            decide (endpt (final[i.val]'(by omega)).2 ∈ X)).card := by
        unfold pairCut
        have hsum_list : ∀ (l : List (Sv × Sv)) (P : Sv × Sv → Bool),
            (l.filter P).length =
              (Finset.univ.filter fun i : Fin l.length => P l[i.val] = true).card := by
          intro l P
          induction l with
          | nil => simp
          | cons a t ih =>
            rw [List.filter_cons, Finset.card_filter]
            have h1 := Fin.sum_univ_succ (fun i : Fin (t.length + 1) =>
              if P (a :: t)[i.val] = true then (1 : ℕ) else 0)
            change (if P a = true then a :: List.filter P t else List.filter P t).length =
              ∑ i : Fin (t.length + 1), if P (a :: t)[i.val] = true then 1 else 0
            rw [h1]
            rw [Finset.card_filter] at ih
            cases hPa : P a <;> simp [ih, hPa, Nat.add_comm]
        rw [hsum_list]
        refine Finset.card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
        · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i hi; refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
      rw [hlen_eq]
      congr 1; ext i
      let p := final[i.val]'(by omega)
      have hp1 : slot p.1 = i := hslot_uniq p.1 i (Or.inl rfl)
      have hp2 : slot p.2 = i := hslot_uniq p.2 i (Or.inr rfl)
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hne
        by_cases h1 : endpt p.1 ∈ X <;> by_cases h2 : endpt p.2 ∈ X
        · simp [p, h1, h2] at hne
        · exact ⟨⟨p.1, hp1, h1⟩, ⟨p.2, hp2, h2⟩⟩
        · exact ⟨⟨p.2, hp2, h2⟩, ⟨p.1, hp1, h1⟩⟩
        · simp [p, h1, h2] at hne
      · rintro ⟨⟨e₁, hs₁, hx₁⟩, ⟨e₂, hs₂, hx₂⟩⟩
        have h1 : e₁ = p.1 ∨ e₁ = p.2 := by have := hslot e₁; rwa [hs₁] at this
        have h2 : e₂ = p.1 ∨ e₂ = p.2 := by have := hslot e₂; rwa [hs₂] at this
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd hx₁ hx₂
        · simp [p, hx₁, hx₂]
        · simp [p, hx₁, hx₂]
        · exact absurd hx₁ hx₂
    have hrem0 : remHit ∅ X = 0 := by simp [remHit]
    unfold dCut at h4X
    rw [hpc, hrem0, add_zero] at h4X
    exact h4X

end LovaszSplittingOff

/-! ### Section 4: Heavy-Vertex Expansion Lemma -/

section HeavyVertexExpansion

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Structural invariant preserved during heavy-vertex expansion:
at least 3 vertices, all degrees even, every cut has size ≥ 4, and every cut of size 4
has a singleton shore (which therefore has degree 4). -/
structure HasSingletonFourCuts (J : Multigraph V E) : Prop where
  card_ge_three : 3 ≤ Fintype.card V
  even_deg : ∀ v : V, Even (J.deg Finset.univ v)
  four_ec : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 4 ≤ (J.edgesCut X).card
  proper_cut_ge_six : ∀ X : Finset V,
    2 ≤ X.card → 2 ≤ (Finset.univ \ X).card → 6 ≤ (J.edgesCut X).card

lemma HasSingletonFourCuts.deg_ge_four {J : Multigraph V E} (hJ : J.HasSingletonFourCuts) (v : V) :
    4 ≤ J.deg Finset.univ v := by
  rw [← J.edgesCut_singleton v]
  apply hJ.four_ec {v} (singleton_nonempty v)
  intro h
  have h1 : ({v} : Finset V).card = Fintype.card V := by rw [h, card_univ]
  rw [card_singleton] at h1
  have := hJ.card_ge_three; omega

lemma HasSingletonFourCuts.deg_eq_four_or_ge_six {J : Multigraph V E}
    (hJ : J.HasSingletonFourCuts) (v : V) :
    J.deg Finset.univ v = 4 ∨ 6 ≤ J.deg Finset.univ v := by
  have h4 := hJ.deg_ge_four v
  rcases hJ.even_deg v with ⟨t, ht⟩
  omega

/-- Every connected-parts quotient of a quartic atom with at least 3 parts satisfies
`HasSingletonFourCuts`. -/
lemma IsQuarticAtom.quotient_hasSingletonFourCuts {Q : Type*} [Fintype Q] [DecidableEq Q]
    {H : Multigraph V E} (hH : H.IsQuarticAtom) {π : V → Q} (hπ : H.ConnectedPartition π)
    (h3 : 3 ≤ Fintype.card Q) :
    (H.quotient π).HasSingletonFourCuts where
  card_ge_three := h3
  even_deg q := by
    rw [H.deg_quotient_univ]
    exact hH.even_cut (H.fiber π q)
  four_ec S hSne hSuniv := by
    rw [H.card_edgesCut_quotient π S]
    let L := Finset.univ.filter fun v => π v ∈ S
    obtain ⟨q₀, hq₀⟩ := hSne
    obtain ⟨v₀, rfl⟩ := hπ.surj q₀
    have hLne : L.Nonempty := ⟨v₀, mem_filter.mpr ⟨mem_univ _, hq₀⟩⟩
    have hLuniv : L ≠ Finset.univ := by
      intro h
      apply hSuniv; ext q; simp only [mem_univ, iff_true]
      obtain ⟨v, rfl⟩ := hπ.surj q
      have : v ∈ L := h ▸ mem_univ v
      exact (mem_filter.mp this).2
    exact hH.four_ec L hLne hLuniv
  proper_cut_ge_six S hS2 hC2 := by
    rw [H.card_edgesCut_quotient π S]
    let L := Finset.univ.filter fun v => π v ∈ S
    have hL2 : 2 ≤ L.card := by
      have hsub : S ⊆ L.image π := by
        intro q hq
        obtain ⟨v, rfl⟩ := hπ.surj q
        exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hq⟩, rfl⟩
      exact hS2.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
    have hLC2 : 2 ≤ (Finset.univ \ L).card := by
      have hsub : Finset.univ \ S ⊆ (Finset.univ \ L).image π := by
        intro q hq
        obtain ⟨v, rfl⟩ := hπ.surj q
        refine mem_image.mpr ⟨v, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        simp only [L, mem_filter, mem_univ, true_and]
        exact (mem_sdiff.mp hq).2
      exact hC2.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
    exact hH.proper_cut_ge_six L hL2 hLC2

lemma Iso.hasSingletonFourCuts_mp {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁]
    [DecidableEq V₁] [DecidableEq E₁] [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]
    {G₁ : Multigraph V₁ E₁} {G₂ : Multigraph V₂ E₂} (φ : Iso G₁ G₂)
    (h1 : G₁.HasSingletonFourCuts) : G₂.HasSingletonFourCuts where
  card_ge_three := by rw [← Fintype.card_congr φ.vEquiv]; exact h1.card_ge_three
  even_deg w := by
    obtain ⟨v, rfl⟩ := φ.vEquiv.surjective w; rw [φ.deg_univ_eq]; exact h1.even_deg v
  four_ec Y hYne hYuniv := by
    let X : Finset V₁ := Finset.univ.filter fun v => φ.vEquiv v ∈ Y
    have hYeq : Y = X.map φ.vEquiv.toEmbedding := by
      ext w; obtain ⟨v, rfl⟩ := φ.vEquiv.surjective w; simp [X]
    have hXne : X.Nonempty := by
      obtain ⟨w, hw⟩ := hYne; obtain ⟨v, rfl⟩ := φ.vEquiv.surjective w
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
    have hXuniv : X ≠ Finset.univ := fun h => hYuniv (by
      rw [hYeq, h]; ext w; obtain ⟨v, rfl⟩ := φ.vEquiv.surjective w; simp)
    rw [hYeq, φ.edgesCut_map, Finset.card_map]
    exact h1.four_ec X hXne hXuniv
  proper_cut_ge_six Y hY2 hC2 := by
    let X : Finset V₁ := Finset.univ.filter fun v => φ.vEquiv v ∈ Y
    have hYeq : Y = X.map φ.vEquiv.toEmbedding := by
      ext w; obtain ⟨v, rfl⟩ := φ.vEquiv.surjective w; simp [X]
    have hXcard : X.card = Y.card := by rw [hYeq, Finset.card_map]
    have hCcard : (Finset.univ \ X).card = (Finset.univ \ Y).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          hXcard, Fintype.card_congr φ.vEquiv]
    rw [hYeq, φ.edgesCut_map, Finset.card_map]
    exact h1.proper_cut_ge_six X (by omega) (by omega)

/-- Target expanded order of a multigraph: `∑ v, (if deg v = 4 then 1 else deg v / 2)`. -/
def expandOrder (J : Multigraph V E) : ℕ :=
  ∑ v : V, if J.deg Finset.univ v = 4 then 1 else J.deg Finset.univ v / 2

/-- Number of heavy vertices (`deg ≥ 6`). -/
def heavyCount (J : Multigraph V E) : ℕ :=
  (Finset.univ.filter fun v : V => 6 ≤ J.deg Finset.univ v).card

lemma Iso.expandOrder_eq {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁]
    [DecidableEq V₁] [DecidableEq E₁] [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]
    {G₁ : Multigraph V₁ E₁} {G₂ : Multigraph V₂ E₂} (φ : Iso G₁ G₂) :
    G₂.expandOrder = G₁.expandOrder := by
  unfold expandOrder
  symm
  refine Fintype.sum_equiv φ.vEquiv _ _ fun v => ?_
  rw [φ.deg_univ_eq]

/-- A simple `k`-cycle (`k ≥ 3`) has at least `2` edges crossing every nonempty proper subset. -/
private lemma cycle_cut_ge_two {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin k))
    (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    2 ≤ (Finset.univ.filter fun i : Fin k =>
      let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)).card := by
  let next (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let step (n : ℕ) (i : Fin k) : Fin k := ⟨(i.val + n) % k, Nat.mod_lt _ (by omega)⟩
  have hstep_succ : ∀ n i, step (n + 1) i = next (step n i) := by
    intro n i; apply Fin.ext; simp [step, next, Nat.add_assoc]
  -- Find `i₁ ∈ S` with `next i₁ ∉ S`, and `i₂ ∉ S` with `next i₂ ∈ S` (clearly `i₁ ≠ i₂`).
  have hex_drop : ∀ (a b : Fin k), a ∈ S → b ∉ S → ∃ i : Fin k, i ∈ S ∧ next i ∉ S := by
    intro a b ha hb
    let d := (b.val + k - a.val) % k
    have hstep_b : step d a = b := by
      apply Fin.ext; dsimp [step, d]
      have ha' := a.isLt; have hb' := b.isLt
      by_cases hle : a.val ≤ b.val
      · have h1 : (b.val + k - a.val) % k = b.val - a.val := by
          have : b.val + k - a.val = (b.val - a.val) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]; have : a.val + (b.val - a.val) = b.val := by omega
        rw [this, Nat.mod_eq_of_lt hb']
      · have h1 : (b.val + k - a.val) % k = b.val + k - a.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1]; have : a.val + (b.val + k - a.val) = b.val + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb']
    have hstep_0 : step 0 a = a := Fin.ext (by simp [step, Nat.mod_eq_of_lt a.isLt])
    suffices ∀ m : ℕ, step m a ∉ S → ∃ i : Fin k, i ∈ S ∧ next i ∉ S from
      this d (hstep_b ▸ hb)
    intro m
    induction m with
    | zero => intro h0; rw [hstep_0] at h0; exact absurd ha h0
    | succ m ih =>
      intro hm1
      by_cases hm : step m a ∈ S
      · exact ⟨step m a, hm, by rwa [← hstep_succ]⟩
      · exact ih hm
  obtain ⟨a, ha⟩ := hSne
  have hex_not : ∃ b : Fin k, b ∉ S := by
    by_contra hall; push Not at hall; apply hSuniv; ext x; simp [hall x]
  obtain ⟨b, hb⟩ := hex_not
  obtain ⟨i₁, hi1S, hi1N⟩ := hex_drop a b ha hb
  -- Dual: find `i₂ ∉ S` with `next i₂ ∈ S` by applying the same to `Finset.univ \ S`.
  have hex_rise : ∃ i : Fin k, i ∉ S ∧ next i ∈ S := by
    let d := (a.val + k - b.val) % k
    have hstep_a : step d b = a := by
      apply Fin.ext; dsimp [step, d]
      have ha' := a.isLt; have hb' := b.isLt
      by_cases hle : b.val ≤ a.val
      · have h1 : (a.val + k - b.val) % k = a.val - b.val := by
          have : a.val + k - b.val = (a.val - b.val) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]; have : b.val + (a.val - b.val) = a.val := by omega
        rw [this, Nat.mod_eq_of_lt ha']
      · have h1 : (a.val + k - b.val) % k = a.val + k - b.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1]; have : b.val + (a.val + k - b.val) = a.val + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha']
    have hstep_0 : step 0 b = b := Fin.ext (by simp [step, Nat.mod_eq_of_lt b.isLt])
    suffices ∀ m : ℕ, step m b ∈ S → ∃ i : Fin k, i ∉ S ∧ next i ∈ S from
      this d (hstep_a ▸ ha)
    intro m
    induction m with
    | zero => intro h0; rw [hstep_0] at h0; exact absurd h0 hb
    | succ m ih =>
      intro hm1
      by_cases hm : step m b ∉ S
      · exact ⟨step m b, hm, by rwa [← hstep_succ]⟩
      · push Not at hm; exact ih hm
  obtain ⟨i₂, hi2N, hi2S⟩ := hex_rise
  have hne : i₁ ≠ i₂ := fun h => hi2N (h ▸ hi1S)
  have hsub : ({i₁, i₂} : Finset (Fin k)) ⊆ Finset.univ.filter (fun i : Fin k =>
      let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    simp only [mem_filter, mem_univ, true_and]
    rcases hx with rfl | rfl
    · exact Or.inl ⟨hi1S, hi1N⟩
    · exact Or.inr ⟨hi2N, hi2S⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_pair hne] at hle

/-- Single heavy-vertex expansion step (in `Type 0`): given `J` with `HasSingletonFourCuts`
and a heavy vertex `v` (`deg(v) ≥ 6`), replace `v` by a cycle of length `k = deg(v) / 2 ≥ 3`
attached via Lovász splitting-off. The resulting multigraph `J'` satisfies `HasSingletonFourCuts`,
has strictly fewer heavy vertices, has the same `expandOrder`, and satisfies `C(J) ≤ C(J')`! -/
private theorem expand_one_heavy_vertex
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (J : Multigraph V E) (hJ : J.HasSingletonFourCuts)
    (v : V) (hv6 : 6 ≤ J.deg Finset.univ v) :
    let k := J.deg Finset.univ v / 2
    ∃ (J' : Multigraph ({x : V // x ≠ v} ⊕ Fin k) (E ⊕ Fin k)),
      J'.HasSingletonFourCuts ∧
      J'.heavyCount < J.heavyCount ∧
      J'.expandOrder = J.expandOrder ∧
      (∑ B ∈ J.coset ∅, (J.cPlus B : ℚ)) / ((J.coset ∅).card : ℚ) ≤
        (∑ A ∈ J'.coset ∅, (J'.cPlus A : ℚ)) / ((J'.coset ∅).card : ℚ) := by
  intro k
  have hk3 : 3 ≤ k := by dsimp [k]; omega
  haveI : Nonempty E := by
    obtain ⟨e, _⟩ := Finset.card_pos.mp (by omega : 0 < J.deg Finset.univ v)
    exact ⟨e⟩
  have hdeg_eq : J.deg Finset.univ v = 2 * k := by
    rcases hJ.even_deg v with ⟨t, ht⟩; dsimp [k]; omega
  let R := {x : V // x ≠ v}
  let Sv := {e : E // J.u e = v ∨ J.v e = v}
  let endpt : Sv → R := fun e =>
    if hu : J.u e.1 = v then ⟨J.v e.1, fun hv => J.loopless e.1 (hu.trans hv.symm)⟩
    else ⟨J.u e.1, hu⟩
  let eR : Finset R → ℕ := fun X =>
    (Finset.univ.filter fun e : E =>
      ∃ (hu : J.u e ≠ v) (hv : J.v e ≠ v),
        (⟨J.u e, hu⟩ ∈ X ∧ ⟨J.v e, hv⟩ ∉ X) ∨ (⟨J.u e, hu⟩ ∉ X ∧ ⟨J.v e, hv⟩ ∈ X)).card
  have hcutR4 : ∀ X : Finset R, X.Nonempty → X ≠ Finset.univ →
      4 ≤ (J.edgesCut (X.map ⟨Subtype.val, Subtype.val_injective⟩)).card := by
    intro X hXne _
    apply hJ.four_ec
    · obtain ⟨x, hx⟩ := hXne; exact ⟨x.1, mem_map.mpr ⟨x, hx, rfl⟩⟩
    · intro h
      have : v ∈ X.map ⟨Subtype.val, Subtype.val_injective⟩ := h ▸ mem_univ v
      rcases mem_map.mp this with ⟨x, _, hxv⟩
      exact x.2 hxv
  obtain ⟨slot, hslot2, hsplit4⟩ := lovasz_splitting_off J v hJ.even_deg hcutR4
  let next (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hnext_ne : ∀ i : Fin k, i ≠ next i := by
    intro i h
    have hv := congrArg Fin.val h
    dsimp [next] at hv
    have hi := i.isLt
    by_cases hlast : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hv; omega
  -- Construct `J'` on `R ⊕ Fin k` with edges `E ⊕ Fin k`.
  let J' : Multigraph (R ⊕ Fin k) (E ⊕ Fin k) :=
    { u := fun e => match e with
        | Sum.inl e₀ => if hu : J.u e₀ = v then Sum.inr (slot ⟨e₀, Or.inl hu⟩)
                        else Sum.inl ⟨J.u e₀, hu⟩
        | Sum.inr i => Sum.inr i
      v := fun e => match e with
        | Sum.inl e₀ => if hv : J.v e₀ = v then Sum.inr (slot ⟨e₀, Or.inr hv⟩)
                        else Sum.inl ⟨J.v e₀, hv⟩
        | Sum.inr i => Sum.inr (next i)
      loopless := fun e => by
        cases e with
        | inl e₀ =>
          by_cases hu : J.u e₀ = v <;> by_cases hv : J.v e₀ = v
          · exact absurd (hu.trans hv.symm) (J.loopless e₀)
          · simp [hu, hv]
          · simp [hu, hv]
          · simp only [dif_neg hu, dif_neg hv, ne_eq, Sum.inl.injEq]
            intro h; exact J.loopless e₀ (congrArg Subtype.val h)
        | inr i =>
          simp only [ne_eq, Sum.inr.injEq]; exact hnext_ne i }
  -- Degree formulas for `J'`.
  have hdeg_inl : ∀ x : R, J'.deg Finset.univ (Sum.inl x) = J.deg Finset.univ x.1 := by
    intro x
    unfold deg
    apply Finset.card_bij (fun e _ => match e with | Sum.inl e₀ => e₀ | Sum.inr _ => Classical.arbitrary E)
    · intro e he
      cases e with
      | inl e₀ =>
        simp only [J', mem_filter, mem_univ, true_and] at he ⊢
        rcases he with hu | hv
        · by_cases h : J.u e₀ = v
          · simp [h] at hu
          · simp [h] at hu; exact Or.inl (congrArg Subtype.val hu)
        · by_cases h : J.v e₀ = v
          · simp [h] at hv
          · simp [h] at hv; exact Or.inr (congrArg Subtype.val hv)
      | inr i =>
        simp only [J', mem_filter, mem_univ, true_and] at he
        rcases he with h | h <;> cases h
    · intro e₁ he₁ e₂ he₂ heq
      cases e₁ with
      | inl a =>
        cases e₂ with
        | inl b => exact congrArg Sum.inl heq
        | inr i =>
          simp only [J', mem_filter, mem_univ, true_and] at he₂
          rcases he₂ with h | h <;> cases h
      | inr i =>
        simp only [J', mem_filter, mem_univ, true_and] at he₁
        rcases he₁ with h | h <;> cases h
    · intro e₀ he₀
      simp only [mem_filter, mem_univ, true_and] at he₀
      refine ⟨Sum.inl e₀, ?_, rfl⟩
      simp only [J', mem_filter, mem_univ, true_and]
      rcases he₀ with hu | hv
      · have hne : J.u e₀ ≠ v := hu ▸ x.2
        left; rw [dif_neg hne]; exact congrArg Sum.inl (Subtype.ext hu)
      · have hne : J.v e₀ ≠ v := hv ▸ x.2
        right; rw [dif_neg hne]; exact congrArg Sum.inl (Subtype.ext hv)
  have hdeg_inr : ∀ i : Fin k, J'.deg Finset.univ (Sum.inr i) = 4 := by
    intro i
    let prev : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    have hnext_prev : next prev = i := by
      apply Fin.ext; dsimp [next, prev]
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · have hmod : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
        have hk1 : k - 1 + 1 = k := by omega
        rw [h0, zero_add, hmod, hk1, Nat.mod_self]
      · have : (i.val + k - 1) % k = i.val - 1 := by
          have : i.val + k - 1 = (i.val - 1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this]; have : i.val - 1 + 1 = i.val := by omega
        rw [this, Nat.mod_eq_of_lt hi]
    have hnext_inj : Function.Injective next := by
      intro a b hab
      have hv := congrArg Fin.val hab; dsimp [next] at hv
      have ha := a.isLt; have hb := b.isLt
      apply Fin.ext
      by_cases h1 : a.val + 1 < k <;> by_cases h2 : b.val + 1 < k
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · have : b.val + 1 = k := by omega
        rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hv; omega
      · have : a.val + 1 = k := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
      · omega
    have hprev_ne : i ≠ prev := fun h => hnext_ne i (by rw [h, hnext_prev, ← h])
    -- Split incident edges at `Sum.inr i` into `Sum.inl` (2 edges via `hslot2 i`) and `Sum.inr` (`{i, prev}`, 2 edges).
    let S_L : Finset (E ⊕ Fin k) :=
      (Finset.univ.filter fun e : Sv => slot e = i).map
        ⟨fun e => Sum.inl e.1, fun _ _ h => Subtype.ext (Sum.inl.inj h)⟩
    let S_R : Finset (E ⊕ Fin k) := {Sum.inr i, Sum.inr prev}
    have hfilt_eq : (Finset.univ.filter fun e : E ⊕ Fin k =>
        J'.u e = Sum.inr i ∨ J'.v e = Sum.inr i) = S_L ∪ S_R := by
      ext e
      cases e with
      | inl e₀ =>
        simp only [S_L, S_R, J', mem_filter, mem_univ, true_and, mem_union, mem_map,
          Function.Embedding.coeFn_mk, mem_insert, mem_singleton, reduceCtorEq, or_false]
        constructor
        · intro h
          rcases h with hu | hv
          · by_cases h1 : J.u e₀ = v
            · simp only [dif_pos h1, Sum.inr.injEq] at hu
              exact ⟨⟨e₀, Or.inl h1⟩, hu, rfl⟩
            · simp [dif_neg h1] at hu
          · by_cases h2 : J.v e₀ = v
            · simp only [dif_pos h2, Sum.inr.injEq] at hv
              exact ⟨⟨e₀, Or.inr h2⟩, hv, rfl⟩
            · simp [dif_neg h2] at hv
        · rintro ⟨⟨e₁, he₁⟩, hsi, heq⟩
          have heq' : e₁ = e₀ := Sum.inl.inj heq
          subst heq'
          by_cases h1 : J.u e₁ = v
          · left; simp [dif_pos h1, hsi]
          · have h2 : J.v e₁ = v := he₁.resolve_left h1
            right; simp [dif_pos h2, hsi]
      | inr j =>
        simp only [S_L, S_R, J', mem_filter, mem_univ, true_and, mem_union, mem_map,
          Function.Embedding.coeFn_mk, mem_insert, mem_singleton, reduceCtorEq, and_false,
          exists_false, false_or, Sum.inr.injEq]
        constructor
        · rintro (rfl | h)
          · exact Or.inl rfl
          · exact Or.inr (hnext_inj (h.trans hnext_prev.symm))
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr hnext_prev
    have hdisj_LR : Disjoint S_L S_R := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases mem_map.mp h1 with ⟨_, _, rfl⟩
      simp [S_R] at h2
    unfold deg
    rw [hfilt_eq, Finset.card_union_of_disjoint hdisj_LR, Finset.card_map, hslot2 i,
        Finset.card_pair (fun h => hprev_ne (Sum.inr.inj h))]
  -- Prove `J'.HasSingletonFourCuts`!
  have hJ'_cut_lower : ∀ (X : Finset (R ⊕ Fin k)), X.Nonempty → X ≠ Finset.univ →
      (2 ≤ X.card ∧ 2 ≤ (Finset.univ \ X).card → 6 ≤ (J'.edgesCut X).card) ∧
      4 ≤ (J'.edgesCut X).card := by
    intro X hXne hXuniv
    let XR : Finset R := Finset.univ.filter fun x : R => Sum.inl x ∈ X
    let XQ : Finset (Fin k) := Finset.univ.filter fun i : Fin k => Sum.inr i ∈ X
    have hXcard : X.card = XR.card + XQ.card := by
      have hdisj : Disjoint (XR.map ⟨Sum.inl, Sum.inl_injective⟩)
          (XQ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        rcases mem_map.mp h1 with ⟨_, _, rfl⟩; rcases mem_map.mp h2 with ⟨_, _, h⟩; cases h
      have hun : X = XR.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ XQ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext y; cases y <;> simp [XR, XQ]
      rw [hun, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    -- Split `J'.edgesCut X` into `E`-edges (`cutE`) and cycle edges (`cutQ`).
    let cutE : Finset E := Finset.univ.filter fun e =>
      (J'.u (Sum.inl e) ∈ X ∧ J'.v (Sum.inl e) ∉ X) ∨
      (J'.u (Sum.inl e) ∉ X ∧ J'.v (Sum.inl e) ∈ X)
    let cutQ : Finset (Fin k) := Finset.univ.filter fun i =>
      (i ∈ XQ ∧ next i ∉ XQ) ∨ (i ∉ XQ ∧ next i ∈ XQ)
    have hcut_split : (J'.edgesCut X).card = cutE.card + cutQ.card := by
      have hdisj : Disjoint (cutE.map ⟨Sum.inl, Sum.inl_injective⟩)
          (cutQ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        rcases mem_map.mp h1 with ⟨_, _, rfl⟩; rcases mem_map.mp h2 with ⟨_, _, h⟩; cases h
      have hun : J'.edgesCut X =
          cutE.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ cutQ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext e; cases e with
        | inl e₀ => simp [edgesCut, cutE]
        | inr i => simp [edgesCut, cutQ, XQ, J']
      rw [hun, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    -- Case split on whether `XQ` is `∅`, `univ`, or nonempty proper!
    by_cases hXQ0 : XQ = ∅
    · -- `XQ = ∅`: `X` is contained in `R`, so `cutE` equals `J.edgesCut (XR.map Subtype.val)`!
      have hXRne : XR.Nonempty := by
        obtain ⟨y, hy⟩ := hXne
        cases y with
        | inl x => exact ⟨x, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
        | inr i =>
          have : i ∈ XQ := mem_filter.mpr ⟨mem_univ _, hy⟩
          rw [hXQ0] at this; exact absurd this (notMem_empty i)
      let L := XR.map ⟨Subtype.val, Subtype.val_injective⟩
      have hLcard : L.card = X.card := by rw [Finset.card_map, hXcard, hXQ0, card_empty, add_zero]
      have hcutE_eq : cutE = J.edgesCut L := by
        ext e
        simp only [cutE, edgesCut, J', L, mem_filter, mem_univ, true_and, mem_map,
          Function.Embedding.coeFn_mk]
        have hinr_not : ∀ i : Fin k, Sum.inr i ∉ X := fun i h => by
          have : i ∈ XQ := mem_filter.mpr ⟨mem_univ _, h⟩
          rw [hXQ0] at this; exact notMem_empty i this
        have hvL : v ∉ L := by
          simp only [L, mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro x _; exact x.2
        have hmem_iff : ∀ (w : V) (hw : w ≠ v),
            (∃ x ∈ XR, x.1 = w) ↔ Sum.inl (⟨w, hw⟩ : R) ∈ X := by
          intro w hw
          simp only [XR, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨x, hx, hxw⟩ => (show x = ⟨w, hw⟩ from Subtype.ext hxw) ▸ hx,
            fun hx => ⟨⟨w, hw⟩, hx, rfl⟩⟩
        by_cases hu : J.u e = v <;> by_cases hv : J.v e = v
        · exact absurd (hu.trans hv.symm) (J.loopless e)
        · rw [dif_pos hu, dif_neg hv]
          simp [hinr_not, hu, hv, XR]
        · rw [dif_neg hu, dif_pos hv]
          simp [hinr_not, hu, hv, XR]
        · rw [dif_neg hu, dif_neg hv]
          rw [hmem_iff _ hu, hmem_iff _ hv]
      have hLne : L.Nonempty := by obtain ⟨x, hx⟩ := hXRne; exact ⟨x.1, mem_map.mpr ⟨x, hx, rfl⟩⟩
      have hLuniv : L ≠ Finset.univ := fun h => by
        have : v ∈ L := h ▸ mem_univ v
        rcases mem_map.mp this with ⟨x, _, hxv⟩; exact x.2 hxv
      have h4 := hJ.four_ec L hLne hLuniv
      rw [hcut_split, hcutE_eq]
      refine ⟨fun ⟨hX2, hC2⟩ => ?_, by omega⟩
      -- If `|L| ≥ 2` and `|univ \ L| ≥ 2`, use `hJ.proper_cut_ge_six`; if `|univ \ L| = 1`, then `univ \ L = {v}` so cut size = `deg(v) ≥ 6`!
      by_cases hLC1 : (Finset.univ \ L).card = 1
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hLC1
        have hwv : w = v := by
          have hv_in : v ∈ Finset.univ \ L := mem_sdiff.mpr ⟨mem_univ _, fun h => by
            rcases mem_map.mp h with ⟨x, _, hxv⟩; exact x.2 hxv⟩
          rw [hw, mem_singleton] at hv_in; exact hv_in.symm
        rw [← J.edgesCut_sdiff_univ L, hw, hwv, J.edgesCut_singleton v]; omega
      · have hLC_pos : 0 < (Finset.univ \ L).card := by
          refine Finset.card_pos.mpr ⟨v, mem_sdiff.mpr ⟨mem_univ _, fun h => by
            rcases mem_map.mp h with ⟨x, _, hxv⟩; exact x.2 hxv⟩⟩
        have h6 := hJ.proper_cut_ge_six L (by omega) (by omega)
        omega
    · by_cases hXQu : XQ = Finset.univ
      · -- `XQ = univ`: symmetric to `XQ = ∅` via complement `Y = univ \ X`!
        let Y := Finset.univ \ X
        have hYQ0 : (Finset.univ.filter fun i : Fin k => Sum.inr i ∈ Y) = ∅ := by
          ext i; simp only [Y, mem_filter, mem_univ, true_and, mem_sdiff, notMem_empty, iff_false, not_not]
          have : i ∈ XQ := hXQu ▸ mem_univ i; exact (mem_filter.mp this).2
        let YR : Finset R := Finset.univ.filter fun x : R => Sum.inl x ∈ Y
        have hYRne : YR.Nonempty := by
          have hYne : Y.Nonempty := by
            by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
            apply hXuniv; ext z; simp only [mem_univ, iff_true]
            by_contra hz; have : z ∈ Y := mem_sdiff.mpr ⟨mem_univ _, hz⟩
            rw [he] at this; exact notMem_empty z this
          obtain ⟨y, hy⟩ := hYne
          cases y with
          | inl x => exact ⟨x, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
          | inr i =>
            have : i ∈ (Finset.univ.filter fun j : Fin k => Sum.inr j ∈ Y) :=
              mem_filter.mpr ⟨mem_univ _, hy⟩
            rw [hYQ0] at this; exact absurd this (notMem_empty i)
        let L := YR.map ⟨Subtype.val, Subtype.val_injective⟩
        have hYcard : Y.card = YR.card := by
          have h1 : Y = YR.map ⟨Sum.inl, Sum.inl_injective⟩ := by
            ext y; cases y with
            | inl x => simp [YR]
            | inr i =>
              simp only [mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
                exists_false, iff_false]
              intro hi
              have : i ∈ (Finset.univ.filter fun j : Fin k => Sum.inr j ∈ Y) :=
                mem_filter.mpr ⟨mem_univ _, hi⟩
              rw [hYQ0] at this; exact notMem_empty i this
          rw [h1, Finset.card_map]
        have hLcard : L.card = Y.card := by rw [Finset.card_map, hYcard]
        have hcut_eq : (J'.edgesCut X).card = (J.edgesCut L).card := by
          rw [← J'.edgesCut_sdiff_univ X]
          change (J'.edgesCut Y).card = (J.edgesCut L).card
          apply Finset.card_bij
            (fun e _ => match e with | Sum.inl e₀ => e₀ | Sum.inr _ => Classical.arbitrary E)
          · intro e he
            cases e with
            | inr i =>
              exfalso
              simp only [edgesCut, J', mem_filter, mem_univ, true_and] at he
              have hnot : ∀ j : Fin k, Sum.inr j ∉ Y := fun j hj => by
                have : j ∈ (Finset.univ.filter fun t : Fin k => Sum.inr t ∈ Y) :=
                  mem_filter.mpr ⟨mem_univ _, hj⟩
                rw [hYQ0] at this; exact notMem_empty j this
              rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hnot i h1
              · exact hnot (next i) h2
            | inl e₀ =>
              simp only [edgesCut, J', mem_filter, mem_univ, true_and] at he
              simp only [edgesCut, L, mem_filter, mem_univ, true_and, mem_map,
                Function.Embedding.coeFn_mk]
              have hnot : ∀ j : Fin k, Sum.inr j ∉ Y := fun j hj => by
                have : j ∈ (Finset.univ.filter fun t : Fin k => Sum.inr t ∈ Y) :=
                  mem_filter.mpr ⟨mem_univ _, hj⟩
                rw [hYQ0] at this; exact notMem_empty j this
              have hmem_iff : ∀ (w : V) (hw : w ≠ v),
                  (∃ x ∈ YR, x.1 = w) ↔ Sum.inl (⟨w, hw⟩ : R) ∈ Y := by
                intro w hw; simp only [YR, mem_filter, mem_univ, true_and]
                exact ⟨fun ⟨x, hx, hxw⟩ => (show x = ⟨w, hw⟩ from Subtype.ext hxw) ▸ hx,
                  fun hx => ⟨⟨w, hw⟩, hx, rfl⟩⟩
              by_cases hu : J.u e₀ = v <;> by_cases hv : J.v e₀ = v
              · exact absurd (hu.trans hv.symm) (J.loopless e₀)
              · rw [dif_pos hu, dif_neg hv] at he
                have he' : Sum.inl (⟨J.v e₀, hv⟩ : R) ∈ Y := by simpa [hnot] using he
                have h1 : ¬ ∃ x ∈ YR, x.1 = J.u e₀ := by rw [hu]; intro ⟨x, _, hx⟩; exact x.2 hx
                exact Or.inr ⟨h1, (hmem_iff _ hv).mpr he'⟩
              · rw [dif_neg hu, dif_pos hv] at he
                have he' : Sum.inl (⟨J.u e₀, hu⟩ : R) ∈ Y := by simpa [hnot] using he
                have h2 : ¬ ∃ x ∈ YR, x.1 = J.v e₀ := by rw [hv]; intro ⟨x, _, hx⟩; exact x.2 hx
                exact Or.inl ⟨(hmem_iff _ hu).mpr he', h2⟩
              · rw [dif_neg hu, dif_neg hv] at he
                rw [hmem_iff _ hu, hmem_iff _ hv]; exact he
          · intro e₁ he₁ e₂ he₂ heq
            have hnot : ∀ j : Fin k, Sum.inr j ∉ Y := fun j hj => by
              have : j ∈ (Finset.univ.filter fun t : Fin k => Sum.inr t ∈ Y) :=
                mem_filter.mpr ⟨mem_univ _, hj⟩
              rw [hYQ0] at this; exact notMem_empty j this
            cases e₁ with
            | inr i =>
              simp only [edgesCut, J', mem_filter, mem_univ, true_and] at he₁
              rcases he₁ with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1 (hnot i)
              · exact absurd h2 (hnot (next i))
            | inl a =>
              cases e₂ with
              | inr i =>
                simp only [edgesCut, J', mem_filter, mem_univ, true_and] at he₂
                rcases he₂ with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact absurd h1 (hnot i)
                · exact absurd h2 (hnot (next i))
              | inl b => exact congrArg Sum.inl heq
          · intro e₀ he₀
            refine ⟨Sum.inl e₀, ?_, rfl⟩
            simp only [edgesCut, L, mem_filter, mem_univ, true_and, mem_map,
              Function.Embedding.coeFn_mk] at he₀
            simp only [edgesCut, J', mem_filter, mem_univ, true_and]
            have hnot : ∀ j : Fin k, Sum.inr j ∉ Y := fun j hj => by
              have : j ∈ (Finset.univ.filter fun t : Fin k => Sum.inr t ∈ Y) :=
                mem_filter.mpr ⟨mem_univ _, hj⟩
              rw [hYQ0] at this; exact notMem_empty j this
            have hmem_iff : ∀ (w : V) (hw : w ≠ v),
                (∃ x ∈ YR, x.1 = w) ↔ Sum.inl (⟨w, hw⟩ : R) ∈ Y := by
              intro w hw; simp only [YR, mem_filter, mem_univ, true_and]
              exact ⟨fun ⟨x, hx, hxw⟩ => (show x = ⟨w, hw⟩ from Subtype.ext hxw) ▸ hx,
                fun hx => ⟨⟨w, hw⟩, hx, rfl⟩⟩
            by_cases hu : J.u e₀ = v <;> by_cases hv : J.v e₀ = v
            · exact absurd (hu.trans hv.symm) (J.loopless e₀)
            · rw [dif_pos hu, dif_neg hv]
              have h1 : ¬ ∃ x ∈ YR, x.1 = J.u e₀ := by rw [hu]; intro ⟨x, _, hx⟩; exact x.2 hx
              have he₀' : ∃ x ∈ YR, x.1 = J.v e₀ := he₀.elim (fun ha => absurd ha.1 h1) (fun hb => hb.2)
              exact Or.inr ⟨hnot _, (hmem_iff _ hv).mp he₀'⟩
            · rw [dif_neg hu, dif_pos hv]
              have h2 : ¬ ∃ x ∈ YR, x.1 = J.v e₀ := by rw [hv]; intro ⟨x, _, hx⟩; exact x.2 hx
              have he₀' : ∃ x ∈ YR, x.1 = J.u e₀ := he₀.elim (fun ha => ha.1) (fun hb => absurd hb.2 h2)
              exact Or.inl ⟨(hmem_iff _ hu).mp he₀', hnot _⟩
            · rw [dif_neg hu, dif_neg hv]
              rw [← hmem_iff _ hu, ← hmem_iff _ hv]; exact he₀
        have hLne : L.Nonempty := by obtain ⟨x, hx⟩ := hYRne; exact ⟨x.1, mem_map.mpr ⟨x, hx, rfl⟩⟩
        have hLuniv : L ≠ Finset.univ := fun h => by
          have : v ∈ L := h ▸ mem_univ v
          rcases mem_map.mp this with ⟨x, _, hxv⟩; exact x.2 hxv
        have h4 := hJ.four_ec L hLne hLuniv
        rw [hcut_eq]
        refine ⟨fun ⟨_, hC2⟩ => ?_, h4⟩
        change L.card = (Finset.univ \ X).card at hLcard
        by_cases hLC1 : (Finset.univ \ L).card = 1
        · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hLC1
          have hwv : w = v := by
            have hv_in : v ∈ Finset.univ \ L := mem_sdiff.mpr ⟨mem_univ _, fun h => by
              rcases mem_map.mp h with ⟨x, _, hxv⟩; exact x.2 hxv⟩
            rw [hw, mem_singleton] at hv_in; exact hv_in.symm
          rw [← J.edgesCut_sdiff_univ L, hw, hwv, J.edgesCut_singleton v]; omega
        · have hLC_pos : 0 < (Finset.univ \ L).card := Finset.card_pos.mpr ⟨v, mem_sdiff.mpr
            ⟨mem_univ _, fun h => by rcases mem_map.mp h with ⟨x, _, hxv⟩; exact x.2 hxv⟩⟩
          exact hJ.proper_cut_ge_six L (by omega) (by omega)
      · -- `XQ` is nonempty AND proper: `cutQ.card ≥ 2`!
        have hXQne : XQ.Nonempty := Finset.ne_empty_iff_nonempty.mp hXQ0
        have hcutQ2 : 2 ≤ cutQ.card := cycle_cut_ge_two hk3 XQ hXQne hXQu
        -- Subcase on `XR`: empty, univ, or nonempty proper!
        by_cases hXR0 : XR = ∅
        · -- Every `e : Sv` with `slot e ∈ XQ` crosses `X` (`2 * XQ.card` edges)!
          have hsub : (Finset.univ.filter fun e : Sv => slot e ∈ XQ).map
              ⟨Subtype.val, Subtype.val_injective⟩ ⊆ cutE := by
            intro e he
            rcases mem_map.mp he with ⟨e₀, he₀, rfl⟩
            simp only [mem_filter, mem_univ, true_and] at he₀
            have hslotX : Sum.inr (slot e₀) ∈ X := (mem_filter.mp he₀).2
            have hinl_not : ∀ x : R, Sum.inl x ∉ X := fun x hx => by
              have : x ∈ XR := mem_filter.mpr ⟨mem_univ _, hx⟩
              rw [hXR0] at this; exact notMem_empty x this
            simp only [cutE, J', mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
            by_cases hu : J.u e₀.1 = v
            · have hv : J.v e₀.1 ≠ v := fun h => J.loopless e₀.1 (hu.trans h.symm)
              rw [dif_pos hu, dif_neg hv]
              have heq_sv : (⟨e₀.1, Or.inl hu⟩ : Sv) = e₀ := Subtype.ext rfl
              rw [heq_sv]
              exact Or.inl ⟨hslotX, hinl_not _⟩
            · have hv : J.v e₀.1 = v := e₀.2.resolve_left hu
              rw [dif_neg hu, dif_pos hv]
              have heq_sv : (⟨e₀.1, Or.inr hv⟩ : Sv) = e₀ := Subtype.ext rfl
              rw [heq_sv]
              exact Or.inr ⟨hinl_not _, hslotX⟩
          have hcard_Sv : (Finset.univ.filter fun e : Sv => slot e ∈ XQ).card = 2 * XQ.card := by
            have hbi : (Finset.univ.filter fun e : Sv => slot e ∈ XQ) =
                XQ.biUnion (fun i => Finset.univ.filter fun e : Sv => slot e = i) := by
              ext e; simp
            have hslot2' : ∀ i : Fin k, (Finset.univ.filter fun e : Sv => slot e = i).card = 2 := hslot2
            rw [hbi, Finset.card_biUnion]
            · simp [hslot2', mul_comm]
            · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
              exact hij (((mem_filter.mp h1).2).symm.trans (mem_filter.mp h2).2)
          have hcutE_ge : 2 * XQ.card ≤ cutE.card := by
            have := Finset.card_le_card hsub; rwa [Finset.card_map, hcard_Sv] at this
          have hXQ_pos : 1 ≤ XQ.card := Finset.card_pos.mpr hXQne
          rw [hcut_split]
          refine ⟨fun ⟨hX2, _⟩ => ?_, by omega⟩
          rw [hXcard, hXR0, card_empty, zero_add] at hX2; omega
        · by_cases hXRu : XR = Finset.univ
          · -- Every `e : Sv` with `slot e ∉ XQ` crosses `X` (`2 * (univ \ XQ).card` edges)!
            have hsub : (Finset.univ.filter fun e : Sv => slot e ∈ Finset.univ \ XQ).map
                ⟨Subtype.val, Subtype.val_injective⟩ ⊆ cutE := by
              intro e he
              rcases mem_map.mp he with ⟨e₀, he₀, rfl⟩
              simp only [mem_filter, mem_univ, true_and, mem_sdiff] at he₀
              have hslot_not : Sum.inr (slot e₀) ∉ X := fun h =>
                he₀ (mem_filter.mpr ⟨mem_univ _, h⟩)
              have hinl_in : ∀ x : R, Sum.inl x ∈ X := fun x => by
                have hx : x ∈ XR := by rw [hXRu]; exact mem_univ x
                exact (mem_filter.mp hx).2
              simp only [cutE, J', mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
              by_cases hu : J.u e₀.1 = v
              · have hv : J.v e₀.1 ≠ v := fun h => J.loopless e₀.1 (hu.trans h.symm)
                rw [dif_pos hu, dif_neg hv]
                have heq_sv : (⟨e₀.1, Or.inl hu⟩ : Sv) = e₀ := Subtype.ext rfl
                rw [heq_sv]
                exact Or.inr ⟨hslot_not, hinl_in _⟩
              · have hv : J.v e₀.1 = v := e₀.2.resolve_left hu
                rw [dif_neg hu, dif_pos hv]
                have heq_sv : (⟨e₀.1, Or.inr hv⟩ : Sv) = e₀ := Subtype.ext rfl
                rw [heq_sv]
                exact Or.inl ⟨hinl_in _, hslot_not⟩
            have hcard_Sv : (Finset.univ.filter fun e : Sv => slot e ∈ Finset.univ \ XQ).card =
                2 * (Finset.univ \ XQ).card := by
              have hbi : (Finset.univ.filter fun e : Sv => slot e ∈ Finset.univ \ XQ) =
                  (Finset.univ \ XQ).biUnion (fun i => Finset.univ.filter fun e : Sv => slot e = i) := by
                ext e; simp
              have hslot2' : ∀ i : Fin k, (Finset.univ.filter fun e : Sv => slot e = i).card = 2 := hslot2
              rw [hbi, Finset.card_biUnion]
              · simp [hslot2', mul_comm]
              · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
                exact hij (((mem_filter.mp h1).2).symm.trans (mem_filter.mp h2).2)
            have hcutE_ge : 2 * (Finset.univ \ XQ).card ≤ cutE.card := by
              have := Finset.card_le_card hsub; rwa [Finset.card_map, hcard_Sv] at this
            have hC_eq : (Finset.univ \ X).card = (Finset.univ \ XQ).card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                  Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                  hXcard, hXRu, Finset.card_univ, Fintype.card_sum]
              omega
            have hC_pos : 1 ≤ (Finset.univ \ XQ).card := by
              by_contra h0; push Not at h0
              have h0eq : Finset.univ \ XQ = ∅ := Finset.card_eq_zero.mp (by omega)
              apply hXQu; ext i; simp only [mem_univ, iff_true]
              by_contra hi; have hi_in : i ∈ Finset.univ \ XQ := mem_sdiff.mpr ⟨mem_univ _, hi⟩
              rw [h0eq] at hi_in; exact notMem_empty i hi_in
            rw [hcut_split]
            refine ⟨fun ⟨_, hC2⟩ => ?_, by omega⟩
            omega
          · -- BOTH `XR` and `XQ` are nonempty and proper: `cutE.card ≥ 4` (by Lovász) and `cutQ.card ≥ 2`!
            have hXRne : XR.Nonempty := Finset.ne_empty_iff_nonempty.mp hXR0
            have hsp4 := hsplit4 XR hXRne hXRu
            let cutE_R : Finset E := Finset.univ.filter fun e : E =>
              ∃ (hu : J.u e ≠ v) (hv : J.v e ≠ v),
                (⟨J.u e, hu⟩ ∈ XR ∧ ⟨J.v e, hv⟩ ∉ XR) ∨ (⟨J.u e, hu⟩ ∉ XR ∧ ⟨J.v e, hv⟩ ∈ XR)
            let splitPairs : Finset (Fin k) := Finset.univ.filter fun i : Fin k =>
              (∃ e : Sv, slot e = i ∧ endpt e ∈ XR) ∧ (∃ e : Sv, slot e = i ∧ endpt e ∉ XR)
            change 4 ≤ eR XR + splitPairs.card at hsp4
            -- For each `i ∈ splitPairs`, pick one edge `pick i : Sv` with `slot = i` that crosses `X`!
            have hex_cross : ∀ i : Fin k, i ∈ splitPairs →
                ∃ e : Sv, slot e = i ∧ e.1 ∈ cutE := by
              intro i hi
              simp only [splitPairs, mem_filter, mem_univ, true_and] at hi
              obtain ⟨⟨e₁, hs1, h1⟩, ⟨e₂, hs2, h2⟩⟩ := hi
              by_cases hiQ : i ∈ XQ
              · -- `Sum.inr i ∈ X`, so `e₂` (whose `R`-end is `∉ XR`) crosses `X`!
                refine ⟨e₂, hs2, ?_⟩
                simp only [cutE, J', mem_filter, mem_univ, true_and]
                have hiX : Sum.inr i ∈ X := (mem_filter.mp hiQ).2
                by_cases hu : J.u e₂.1 = v
                · have hv : J.v e₂.1 ≠ v := fun h => J.loopless e₂.1 (hu.trans h.symm)
                  simp only [endpt, dif_pos hu] at h2
                  rw [dif_pos hu, dif_neg hv]
                  have heq_sv : (⟨e₂.1, Or.inl hu⟩ : Sv) = e₂ := Subtype.ext rfl
                  rw [heq_sv, hs2]
                  exact Or.inl ⟨hiX, fun hx => h2 (mem_filter.mpr ⟨mem_univ _, hx⟩)⟩
                · have hv : J.v e₂.1 = v := e₂.2.resolve_left hu
                  simp only [endpt, dif_neg hu] at h2
                  rw [dif_neg hu, dif_pos hv]
                  have heq_sv : (⟨e₂.1, Or.inr hv⟩ : Sv) = e₂ := Subtype.ext rfl
                  rw [heq_sv, hs2]
                  exact Or.inr ⟨fun hx => h2 (mem_filter.mpr ⟨mem_univ _, hx⟩), hiX⟩
              · -- `Sum.inr i ∉ X`, so `e₁` (whose `R`-end is `∈ XR`) crosses `X`!
                refine ⟨e₁, hs1, ?_⟩
                simp only [cutE, J', mem_filter, mem_univ, true_and]
                have hiX : Sum.inr i ∉ X := fun hx => hiQ (mem_filter.mpr ⟨mem_univ _, hx⟩)
                by_cases hu : J.u e₁.1 = v
                · have hv : J.v e₁.1 ≠ v := fun h => J.loopless e₁.1 (hu.trans h.symm)
                  simp only [endpt, dif_pos hu] at h1
                  rw [dif_pos hu, dif_neg hv]
                  have heq_sv : (⟨e₁.1, Or.inl hu⟩ : Sv) = e₁ := Subtype.ext rfl
                  rw [heq_sv, hs1]
                  exact Or.inr ⟨hiX, (mem_filter.mp h1).2⟩
                · have hv : J.v e₁.1 = v := e₁.2.resolve_left hu
                  simp only [endpt, dif_neg hu] at h1
                  rw [dif_neg hu, dif_pos hv]
                  have heq_sv : (⟨e₁.1, Or.inr hv⟩ : Sv) = e₁ := Subtype.ext rfl
                  rw [heq_sv, hs1]
                  exact Or.inl ⟨(mem_filter.mp h1).2, hiX⟩
            -- `cutE_R` and the chosen `Sv` edges are disjoint subsets of `cutE`.
            let cutE_V : Finset E := cutE.filter fun e => J.u e = v ∨ J.v e = v
            have hcutE_R_sub : cutE_R ⊆ cutE := by
              intro e he
              simp only [cutE_R, mem_filter, mem_univ, true_and] at he
              obtain ⟨hu, hv, h⟩ := he
              simp only [cutE, J', mem_filter, mem_univ, true_and, dif_neg hu, dif_neg hv]
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨(mem_filter.mp h1).2, fun hx => h2 (mem_filter.mpr ⟨mem_univ _, hx⟩)⟩
              · exact Or.inr ⟨fun hx => h1 (mem_filter.mpr ⟨mem_univ _, hx⟩), (mem_filter.mp h2).2⟩
            have hcutE_V_sub : cutE_V ⊆ cutE := filter_subset _ _
            have hdisj_RV : Disjoint cutE_R cutE_V := by
              rw [Finset.disjoint_left]; intro e h1 h2
              simp only [cutE_R, mem_filter, mem_univ, true_and] at h1
              simp only [cutE_V, mem_filter] at h2
              obtain ⟨hu, hv, _⟩ := h1
              exact h2.2.elim hu hv
            have hcard_V : splitPairs.card ≤ cutE_V.card := by
              refine Finset.card_le_card_of_injOn
                (fun i => if hi : i ∈ splitPairs then (hex_cross i hi).choose.1 else Classical.arbitrary E)
                (fun i hi => by
                  have hi' : i ∈ splitPairs := hi
                  change (if hi : i ∈ splitPairs then (hex_cross i hi).choose.1 else Classical.arbitrary E) ∈ cutE_V
                  rw [dif_pos hi']
                  exact mem_filter.mpr ⟨(hex_cross i hi').choose_spec.2, (hex_cross i hi').choose.2⟩)
                (fun i₁ hi₁ i₂ hi₂ heq => by
                  have h1' : i₁ ∈ splitPairs := hi₁
                  have h2' : i₂ ∈ splitPairs := hi₂
                  dsimp only at heq
                  rw [dif_pos h1', dif_pos h2'] at heq
                  have hsub := Subtype.ext heq
                  rw [← (hex_cross i₁ h1').choose_spec.1, ← (hex_cross i₂ h2').choose_spec.1, hsub])
            have hcutE_ge : eR XR + splitPairs.card ≤ cutE.card := by
              have hle := Finset.card_le_card (Finset.union_subset hcutE_R_sub hcutE_V_sub)
              rw [Finset.card_union_of_disjoint hdisj_RV] at hle
              change cutE_R.card + splitPairs.card ≤ cutE.card
              omega
            rw [hcut_split]
            exact ⟨fun _ => by omega, by omega⟩
  have hJ'_sfc : J'.HasSingletonFourCuts :=
    { card_ge_three := by
        rw [Fintype.card_sum, card_subtype_ne, Fintype.card_fin]
        have := hJ.card_ge_three; omega
      even_deg := fun y => by
        cases y with
        | inl x => rw [hdeg_inl]; exact hJ.even_deg x.1
        | inr i => rw [hdeg_inr]; exact ⟨2, rfl⟩
      four_ec := fun X h1 h2 => (hJ'_cut_lower X h1 h2).2
      proper_cut_ge_six := fun X h1 h2 => by
        have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
        have hXuniv : X ≠ Finset.univ := fun h => by
          rw [h, sdiff_self, Finset.bot_eq_empty, card_empty] at h2; omega
        exact (hJ'_cut_lower X hXne hXuniv).1 ⟨h1, h2⟩ }
  -- Heavy count drops by 1!
  have hheavy : J'.heavyCount < J.heavyCount := by
    have hbij : J'.heavyCount =
        ((Finset.univ.filter fun x : V => 6 ≤ J.deg Finset.univ x).erase v).card := by
      unfold heavyCount
      apply Finset.card_bij
        (fun y _ => match y with | Sum.inl x => x.1 | Sum.inr _ => v)
      · intro y hy
        cases y with
        | inl x =>
          simp only [mem_filter, mem_univ, true_and, hdeg_inl] at hy
          exact mem_erase.mpr ⟨x.2, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
        | inr i =>
          simp only [mem_filter, mem_univ, true_and, hdeg_inr] at hy; omega
      · intro y₁ hy₁ y₂ hy₂ heq
        cases y₁ with
        | inr i => simp only [mem_filter, mem_univ, true_and, hdeg_inr] at hy₁; omega
        | inl x₁ =>
          cases y₂ with
          | inr j => simp only [mem_filter, mem_univ, true_and, hdeg_inr] at hy₂; omega
          | inl x₂ => exact congrArg Sum.inl (Subtype.ext heq)
      · intro x hx
        obtain ⟨hxv, hx6⟩ := mem_erase.mp hx
        refine ⟨Sum.inl ⟨x, hxv⟩, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and, hdeg_inl]
        exact (mem_filter.mp hx6).2
    have hv_mem : v ∈ Finset.univ.filter fun x : V => 6 ≤ J.deg Finset.univ x :=
      mem_filter.mpr ⟨mem_univ _, hv6⟩
    rw [hbij, card_erase_of_mem hv_mem]
    have hpos := Finset.card_pos.mpr ⟨v, hv_mem⟩
    unfold heavyCount; omega
  -- `expandOrder` is preserved!
  have hexp_ord : J'.expandOrder = J.expandOrder := by
    unfold expandOrder
    rw [Fintype.sum_sum_type]
    have hR_sum : ∑ x : R, (if J'.deg Finset.univ (Sum.inl x) = 4 then 1 else J'.deg Finset.univ (Sum.inl x) / 2) =
        ∑ x ∈ Finset.univ.erase v, (if J.deg Finset.univ x = 4 then 1 else J.deg Finset.univ x / 2) := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x _; exact mem_erase.mpr ⟨x.2, mem_univ _⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, (mem_erase.mp hx).1⟩, mem_univ _, rfl⟩
      · intro x _; rw [hdeg_inl]
    have hQ_sum : ∑ i : Fin k, (if J'.deg Finset.univ (Sum.inr i) = 4 then 1 else J'.deg Finset.univ (Sum.inr i) / 2) = k := by
      simp [hdeg_inr]
    rw [hR_sum, hQ_sum]
    have hJ_split := Finset.add_sum_erase Finset.univ
      (fun x : V => if J.deg Finset.univ x = 4 then 1 else J.deg Finset.univ x / 2) (mem_univ v)
    have hv_ne4 : J.deg Finset.univ v ≠ 4 := by omega
    rw [if_neg hv_ne4] at hJ_split
    change _ + k = _
    omega
  -- Contraction `π : R ⊕ Fin k → V` sends `Sum.inl x ↦ x.1`, `Sum.inr i ↦ v`,
  -- has connected parts, and `J'.quotient π ≅ J`!
  let π : R ⊕ Fin k → V := fun y => match y with | Sum.inl x => x.1 | Sum.inr _ => v
  have hπ_conn : J'.ConnectedPartition π := by
    refine ⟨fun x => if hx : x = v then ⟨Sum.inr ⟨0, by omega⟩, by simp [π, hx]⟩
                    else ⟨Sum.inl ⟨x, hx⟩, rfl⟩, ?_⟩
    intro q a ha b hb
    simp only [fiber, mem_filter, mem_univ, true_and] at ha hb
    by_cases hqv : q = v
    · subst hqv
      cases a with
      | inl x => simp [π] at ha; exact absurd ha x.2
      | inr i =>
        cases b with
        | inl x => simp [π] at hb; exact absurd hb x.2
        | inr j =>
          -- Every `Sum.inr t` is reachable from `Sum.inr ⟨0, _⟩` via cycle edges inside `fiber π q`.
          have hreach0 : ∀ (m : ℕ) (hm : m < k),
              (J'.toSimpleGraph (J'.edgesIn (J'.fiber π q))).Reachable
                (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨m, hm⟩) := by
            intro m
            induction m with
            | zero => intro _; exact SimpleGraph.Reachable.refl _
            | succ m ih =>
              intro hm
              refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
              let idx : Fin k := ⟨m, by omega⟩
              have hnext_idx : next idx = ⟨m + 1, hm⟩ :=
                Fin.ext (Nat.mod_eq_of_lt hm)
              refine ⟨Sum.inr idx, ?_, Or.inl ⟨rfl, congrArg Sum.inr hnext_idx⟩⟩
              simp [edgesIn, fiber, J', π]
          exact (hreach0 i.val i.isLt).symm.trans (hreach0 j.val j.isLt)
    · cases a with
      | inr i => simp [π] at ha; exact absurd ha.symm hqv
      | inl xa =>
        cases b with
        | inr j => simp [π] at hb; exact absurd hb.symm hqv
        | inl xb =>
          simp [π] at ha hb
          have : xa = xb := Subtype.ext (ha.trans hb.symm)
          subst this; exact SimpleGraph.Reachable.refl _
  -- Construct `Iso (J'.quotient π) J`!
  let eEq : J'.Crossing π ≃ E :=
    { toFun := fun ⟨e, he⟩ => match e, he with
        | Sum.inl e₀, _ => e₀
        | Sum.inr _, he => absurd rfl he
      invFun := fun e₀ => ⟨Sum.inl e₀, by
        simp only [J', π]
        by_cases hu : J.u e₀ = v <;> by_cases hv : J.v e₀ = v
        · exact absurd (hu.trans hv.symm) (J.loopless e₀)
        · simp [dif_pos hu, dif_neg hv, hu ▸ J.loopless e₀]
        · simp [dif_neg hu, dif_pos hv, hv ▸ J.loopless e₀]
        · simp [dif_neg hu, dif_neg hv, J.loopless e₀]⟩
      left_inv := fun ⟨e, he⟩ => by
        cases e with
        | inl e₀ => rfl
        | inr i => exact absurd rfl he
      right_inv := fun _ => rfl }
  let φ : Iso (J'.quotient π) J :=
    { vEquiv := Equiv.refl V
      eEquiv := eEq
      endpoints := fun ⟨e, he⟩ => by
        cases e with
        | inr i => exact absurd rfl he
        | inl e₀ =>
          left
          simp only [Equiv.refl_apply, eEq, Equiv.coe_fn_mk, quotient, J', π]
          constructor
          · by_cases hu : J.u e₀ = v <;> simp [hu]
          · by_cases hv : J.v e₀ = v <;> simp [hv] }
  have hC_le : (∑ B ∈ J.coset ∅, (J.cPlus B : ℚ)) / ((J.coset ∅).card : ℚ) ≤
      (∑ A ∈ J'.coset ∅, (J'.cPlus A : ℚ)) / ((J'.coset ∅).card : ℚ) := by
    have h1 := J'.C_quotient_le hπ_conn
    have h2 : (∑ B ∈ J.coset ∅, (J.cPlus B : ℚ)) / ((J.coset ∅).card : ℚ) =
        (∑ B ∈ (J'.quotient π).coset ∅, ((J'.quotient π).cPlus B : ℚ)) /
          (((J'.quotient π).coset ∅).card : ℚ) := by
      have hsc : (∑ B ∈ (J'.quotient π).coset ∅, ((J'.quotient π).cPlus B : ℚ)) =
          ∑ B ∈ J.coset ∅, (J.cPlus B : ℚ) := by
        exact_mod_cast φ.sum_cPlus_eq.symm
      rw [hsc, ← φ.coset_empty_card_eq]
    linarith
  exact ⟨J', hJ'_sfc, hheavy, hexp_ord, hC_le⟩

/-- Strong induction on `J.heavyCount` in `Type 0`: every multigraph with `HasSingletonFourCuts`
and `5 ≤ J.expandOrder` satisfies `C(J) ≤ J.expandOrder / 16 + 11 / 16`. -/
private theorem hasSingletonFourCuts_C_bound_type0 :
    ∀ (h : ℕ) (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (J : Multigraph V E),
      J.HasSingletonFourCuts → J.heavyCount = h → 5 ≤ J.expandOrder →
      (∑ A ∈ J.coset ∅, (J.cPlus A : ℚ)) / ((J.coset ∅).card : ℚ) ≤
        (J.expandOrder : ℚ) / 16 + 11 / 16 := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro V E _ _ _ _ J hJ hheavy hord5
    by_cases hh0 : h = 0
    · -- Base case: zero heavy vertices, so `J` is 4-regular of order `expandOrder ≥ 5`, hence a quartic atom!
      have hreg : ∀ v : V, J.deg Finset.univ v = 4 := by
        intro v
        rcases hJ.deg_eq_four_or_ge_six v with h4 | h6
        · exact h4
        · exfalso
          have hv : v ∈ Finset.univ.filter fun w : V => 6 ≤ J.deg Finset.univ w :=
            mem_filter.mpr ⟨mem_univ _, h6⟩
          have hpos : 0 < J.heavyCount := Finset.card_pos.mpr ⟨v, hv⟩
          omega
      have hV_eq : Fintype.card V = J.expandOrder := by
        unfold expandOrder
        simp [hreg]
      have hAtom : J.IsQuarticAtom :=
        IsQuarticAtom.mk_of_proper_cut (by omega) hreg hJ.proper_cut_ge_six
      have hC := quartic_atom_C_bound hAtom
      rwa [hV_eq] at hC
    · -- Inductive step: pick a heavy vertex `v`, expand it, and apply IH!
      have hpos : 0 < J.heavyCount := by omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      have hv6 : 6 ≤ J.deg Finset.univ v := (mem_filter.mp hv).2
      obtain ⟨J', hJ'_sfc, hheavy', hord', hC_le⟩ := expand_one_heavy_vertex J hJ v hv6
      have hih := ih J'.heavyCount (by omega) _ _ J' hJ'_sfc rfl (by omega)
      rw [hord'] at hih
      linarith

/-- **Heavy-Vertex Expansion Nonempty Component Bound:**
For every connected-parts quotient `J = H / π` of a simple quartic atom `H` with `|Q| ≥ 3`,
`C(J) ≤ (1 / 16) * (∑ q : Q, if deg_J(q) = 4 then 1 else deg_J(q) / 2) + 11 / 16`. -/
theorem quartic_quotient_C_bound {Q : Type*} [Fintype Q] [DecidableEq Q]
    {H : Multigraph V E} (hH : H.IsQuarticAtom) {π : V → Q} (hπ : H.ConnectedPartition π)
    (h3 : 3 ≤ Fintype.card Q) :
    let J := H.quotient π
    (∑ B ∈ J.coset ∅, (J.cPlus B : ℚ)) / ((J.coset ∅).card : ℚ) ≤
      (J.expandOrder : ℚ) / 16 + 11 / 16 := by
  intro J
  have hJsfc : J.HasSingletonFourCuts := hH.quotient_hasSingletonFourCuts hπ h3
  -- Show `5 ≤ J.expandOrder`:
  -- If `heavyCount = 0`, then `J` is 4-regular and `π` is injective (each fiber has cut size 4, so size 1!), hence `|Q| = |V| ≥ 5`.
  -- If `heavyCount = 1`, then `|Q| ≥ 3` gives at least 2 vertices of degree 4 (`+2`) and 1 heavy vertex (`≥ +3`), total `≥ 5`.
  -- If `heavyCount ≥ 2`, each heavy vertex contributes `≥ 3`, total `≥ 6 ≥ 5`.
  have hord5 : 5 ≤ J.expandOrder := by
    by_cases hh0 : J.heavyCount = 0
    · -- Every `q : Q` has `deg_J(q) = 4`, so `|H.fiber π q| = 1`, hence `|Q| = |V| ≥ 5`!
      have hdeg4 : ∀ q : Q, J.deg Finset.univ q = 4 := fun q => by
        rcases hJsfc.deg_eq_four_or_ge_six q with h4 | h6
        · exact h4
        · exfalso
          have hpos : 0 < (Finset.univ.filter fun w : Q => 6 ≤ J.deg Finset.univ w).card :=
            Finset.card_pos.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, h6⟩⟩
          change 0 < J.heavyCount at hpos; omega
      have hfib1 : ∀ q : Q, (H.fiber π q).card = 1 := by
        intro q
        have hcut4 : (H.edgesCut (H.fiber π q)).card = 4 := by
          rw [← H.deg_quotient_univ]; exact hdeg4 q
        obtain ⟨v₀, hv₀⟩ := hπ.surj q
        have hpos : 1 ≤ (H.fiber π q).card :=
          Finset.card_pos.mpr ⟨v₀, mem_filter.mpr ⟨mem_univ _, hv₀⟩⟩
        by_contra hne1
        have hge2 : 2 ≤ (H.fiber π q).card := by omega
        -- Complement of `fiber π q` has at least 2 vertices (since `|Q| ≥ 3`, at least 2 other fibers!).
        have hC2 : 2 ≤ (Finset.univ \ H.fiber π q).card := by
          have hsub : Finset.univ.erase q ⊆ (Finset.univ \ H.fiber π q).image π := by
            intro q' hq'
            obtain ⟨v', rfl⟩ := hπ.surj q'
            refine mem_image.mpr ⟨v', mem_sdiff.mpr ⟨mem_univ _, ?_⟩, rfl⟩
            simp only [fiber, mem_filter, mem_univ, true_and]
            exact (mem_erase.mp hq').1
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_image_le (f := π) (s := Finset.univ \ H.fiber π q)
          rw [card_erase_of_mem (mem_univ q), card_univ] at h1
          omega
        have h6 := hH.proper_cut_ge_six (H.fiber π q) hge2 hC2
        omega
      have hQeqV : Fintype.card Q = Fintype.card V := by
        have hsum := Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ => mem_univ _)
        simp only [card_univ] at hsum
        have hfib_eq : ∀ q : Q, (Finset.univ.filter fun v => π v = q).card = 1 := hfib1
        simp only [hfib_eq, Finset.sum_const, smul_eq_mul, mul_one, card_univ] at hsum
        exact hsum.symm
      unfold expandOrder
      simp only [hdeg4, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one, card_univ, hQeqV]
      exact hH.card_ge_five
    · -- At least 1 heavy vertex!
      let Hset := Finset.univ.filter fun q : Q => 6 ≤ J.deg Finset.univ q
      let Lset := Finset.univ.filter fun q : Q => ¬ (6 ≤ J.deg Finset.univ q)
      have hsum_split : J.expandOrder =
          (∑ q ∈ Hset, if J.deg Finset.univ q = 4 then 1 else J.deg Finset.univ q / 2) +
          (∑ q ∈ Lset, if J.deg Finset.univ q = 4 then 1 else J.deg Finset.univ q / 2) := by
        unfold expandOrder
        exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hH_ge : 3 * Hset.card ≤
          ∑ q ∈ Hset, if J.deg Finset.univ q = 4 then 1 else J.deg Finset.univ q / 2 := by
        calc 3 * Hset.card = ∑ _q ∈ Hset, 3 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun q hq => by
              have h6 := (mem_filter.mp hq).2
              rw [if_neg (by omega)]; omega
      have hL_ge : Lset.card ≤
          ∑ q ∈ Lset, if J.deg Finset.univ q = 4 then 1 else J.deg Finset.univ q / 2 := by
        calc Lset.card = ∑ _q ∈ Lset, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun q hq => by
              have hlt6 := (mem_filter.mp hq).2
              rcases hJsfc.deg_eq_four_or_ge_six q with h4 | h6
              · simp [h4]
              · exact absurd h6 hlt6
      have htot : Hset.card + Lset.card = Fintype.card Q := by
        rw [Finset.card_filter_add_card_filter_not, card_univ]
      have hHpos : 1 ≤ Hset.card := by change 1 ≤ J.heavyCount; omega
      omega
  -- Lift to `Type 0` via `toFinIso` and apply `hasSingletonFourCuts_C_bound_type0`!
  obtain ⟨J₀, φ⟩ := J.toFinIso
  have hJ₀_sfc : J₀.HasSingletonFourCuts := φ.hasSingletonFourCuts_mp hJsfc
  have hord_eq : J₀.expandOrder = J.expandOrder := φ.expandOrder_eq
  have hbound := hasSingletonFourCuts_C_bound_type0 J₀.heavyCount _ _ J₀ hJ₀_sfc rfl (by omega)
  have hsc : (∑ B ∈ J.coset ∅, (J.cPlus B : ℚ)) = ∑ B ∈ J₀.coset ∅, (J₀.cPlus B : ℚ) := by
    exact_mod_cast φ.sum_cPlus_eq.symm
  rw [hsc, ← φ.coset_empty_card_eq, ← hord_eq]
  exact hbound

end HeavyVertexExpansion

/-! ### Section 5: Case `p = 2` and Main Theorem 2 (`11/8 - 5/(8n)`) -/

section Theorem2

variable {V E Q : Type*} [Fintype V] [Fintype E] [Fintype Q]
  [DecidableEq V] [DecidableEq E] [DecidableEq Q]

/-- Direct bound for 2-part quotients (`|Q| = 2`, `m ≥ 4` parallel edges):
`E_U[κ(J, B) - 1] = 2^(1 - m) ≤ (3 / 32 - 5 / (32 * n)) * m`. -/
private lemma two_part_quotient_bound (J : Multigraph Q E)
    (hQ2 : Fintype.card Q = 2)
    (hm4 : 4 ≤ Fintype.card E)
    {n : ℕ} (hn5 : 5 ≤ n) :
    (∑ B ∈ J.coset ∅, ((J.kappa B - 1 : ℕ) : ℚ)) / ((J.coset ∅).card : ℚ) ≤
      (3 / 32 - 5 / (32 * (n : ℚ))) * (Fintype.card E : ℚ) := by
  -- Every edge connects the two distinct vertices of `Q`, so `J` is connected, `|J.coset ∅| = 2^(m - 1)`,
  -- `kappa ∅ = 2` (`kappa - 1 = 1`), and `kappa B = 1` (`kappa - 1 = 0`) for every nonempty `B`.
  obtain ⟨q₀, q₁, hne, hQeq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_univ (α := Q)]; exact hQ2)
  have hQ_cases : ∀ q : Q, q = q₀ ∨ q = q₁ := fun q => by
    have : q ∈ ({q₀, q₁} : Finset Q) := by
      have : ({q₀, q₁} : Finset Q) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hQ2])
      rw [this]; exact mem_univ q
    simpa using this
  have hedge_ends : ∀ e : E, (J.u e = q₀ ∧ J.v e = q₁) ∨ (J.u e = q₁ ∧ J.v e = q₀) := by
    intro e
    rcases hQ_cases (J.u e) with hu | hu <;> rcases hQ_cases (J.v e) with hv | hv
    · exact absurd (hu.trans hv.symm) (J.loopless e)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd (hu.trans hv.symm) (J.loopless e)
  have hEne : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  have hVne : Nonempty Q := ⟨q₀⟩
  have hconn : J.Connected := by
    intro x y
    obtain ⟨e₀⟩ := hEne
    have hadj : (J.toSimpleGraph Finset.univ).Adj q₀ q₁ :=
      ⟨e₀, mem_univ e₀, hedge_ends e₀⟩
    rcases hQ_cases x with rfl | rfl <;> rcases hQ_cases y with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  have hcard : (J.coset ∅).card = 2 ^ (Fintype.card E - 1) := by
    have h := J.card_coset_mul_pow hconn
    rw [hQ2] at h
    have hexp : Fintype.card E = (Fintype.card E - 1) + 1 := by omega
    rw [hexp, pow_succ] at h
    norm_num at h; omega
  have hkappa_ne : ∀ B : Finset E, B.Nonempty → J.kappa B = 1 := by
    intro B ⟨e₀, he₀⟩
    have hadj : (J.toSimpleGraph B).Adj q₀ q₁ := ⟨e₀, he₀, hedge_ends e₀⟩
    have hpre : (J.toSimpleGraph B).Preconnected := fun x y => by
      rcases hQ_cases x with rfl | rfl <;> rcases hQ_cases y with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact hadj.reachable
      · exact hadj.symm.reachable
      · exact SimpleGraph.Reachable.refl _
    unfold kappa
    exact Fintype.card_eq_one_iff.mpr
      ⟨(J.toSimpleGraph B).connectedComponentMk q₀, fun c => by
        obtain ⟨x, rfl⟩ := c.exists_rep
        exact SimpleGraph.ConnectedComponent.eq.mpr (hpre x q₀)⟩
  have hsum_eq : (∑ B ∈ J.coset ∅, ((J.kappa B - 1 : ℕ) : ℚ)) = 1 := by
    have h0mem : (∅ : Finset E) ∈ J.coset ∅ := by simp [coset, boundary_empty]
    rw [Finset.sum_eq_single ∅]
    · rw [J.kappa_empty, hQ2]; norm_num
    · intro B _ hBne
      rw [hkappa_ne B (Finset.nonempty_iff_ne_empty.mpr hBne)]; norm_num
    · intro h; exact absurd h0mem h
  rw [hsum_eq, hcard]
  have hpow8 : (8 : ℚ) ≤ (2 ^ (Fintype.card E - 1) : ℕ) := by
    have hnat : 8 ≤ 2 ^ (Fintype.card E - 1) :=
      le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast hnat
  have hpos8 : (0 : ℚ) < (2 ^ (Fintype.card E - 1) : ℕ) := by linarith
  have hle18 : (1 : ℚ) / (2 ^ (Fintype.card E - 1) : ℕ) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ hpos8 (by norm_num : (0 : ℚ) < 8)]; linarith
  have hnQ : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn5
  have hmQ : (4 : ℚ) ≤ (Fintype.card E : ℚ) := by exact_mod_cast hm4
  have hbeta : (1 / 16 : ℚ) ≤ 3 / 32 - 5 / (32 * (n : ℚ)) := by
    have hn_pos : (0 : ℚ) < 32 * (n : ℚ) := by linarith
    have h1 : 5 / (32 * (n : ℚ)) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℚ) < 32)]; linarith
    linarith
  have h416 : (1 / 8 : ℚ) ≤ (1 / 16 : ℚ) * (Fintype.card E : ℚ) := by linarith
  have hmul : (1 / 16 : ℚ) * (Fintype.card E : ℚ) ≤
      (3 / 32 - 5 / (32 * (n : ℚ))) * (Fintype.card E : ℚ) :=
    mul_le_mul_of_nonneg_right hbeta (by linarith)
  linarith

/-- **Main Uniform Partition Bound for Simple Quartic Atoms (Theorem 1.2 Core):**
For every finite simple quartic atom `H` of order `n ≥ 5` and every connected-parts partition
`π : V → Q` with `2 ≤ |Q|`, letting `m_π = |Crossing π|` be the number of crossing edges,
the uniform even-subgraph distribution `U` on `H.coset ∅` satisfies
`E_U[κ(H / π, proj π A) - 1] ≤ (3 / 32 - 5 / (32 * n)) * m_π`. -/
theorem quartic_atom_uniform_partition_bound {H : Multigraph V E} (hH : H.IsQuarticAtom)
    {π : V → Q} (hπ : H.ConnectedPartition π) (hQ2 : 2 ≤ Fintype.card Q) :
    let m : ℕ := Fintype.card (H.Crossing π)
    (∑ A ∈ H.coset ∅, (((H.quotient π).kappa (H.proj π A) - 1 : ℕ) : ℚ)) /
        ((H.coset ∅).card : ℚ) ≤
      (3 / 32 - 5 / (32 * (Fintype.card V : ℚ))) * (m : ℚ) := by
  intro m
  let J := H.quotient π
  rw [H.expect_proj_eq hπ (fun B => ((J.kappa B - 1 : ℕ) : ℚ))]
  have hQne : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  have hJ_four_ec : ∀ S : Finset Q, S.Nonempty → S ≠ Finset.univ → 4 ≤ (J.edgesCut S).card := by
    intro S hSne hSuniv
    rw [H.card_edgesCut_quotient π S]
    let L := Finset.univ.filter fun v => π v ∈ S
    obtain ⟨q₀, hq₀⟩ := hSne; obtain ⟨v₀, rfl⟩ := hπ.surj q₀
    have hLne : L.Nonempty := ⟨v₀, mem_filter.mpr ⟨mem_univ _, hq₀⟩⟩
    have hLuniv : L ≠ Finset.univ := fun h => hSuniv (by
      ext q; simp only [mem_univ, iff_true]
      obtain ⟨v, rfl⟩ := hπ.surj q
      have hvL : v ∈ L := by rw [h]; exact mem_univ v
      exact (mem_filter.mp hvL).2)
    exact hH.four_ec L hLne hLuniv
  have hm_ge4 : 4 ≤ m := by
    obtain ⟨q₀⟩ := hQne
    have hcut4 := hJ_four_ec {q₀} (singleton_nonempty q₀) (fun h => by
      have : ({q₀} : Finset Q).card = Fintype.card Q := by rw [h, card_univ]
      rw [card_singleton] at this; omega)
    exact hcut4.trans (Finset.card_le_univ _)
  by_cases h2 : Fintype.card Q = 2
  · exact two_part_quotient_bound J h2 hm_ge4 hH.card_ge_five
  · have h3 : 3 ≤ Fintype.card Q := by omega
    have hJsfc : J.HasSingletonFourCuts := hH.quotient_hasSingletonFourCuts hπ h3
    have hC_bound := quartic_quotient_C_bound hH hπ h3
    have hcard_pos : 0 < (J.coset ∅).card :=
      Finset.card_pos.mpr ⟨∅, by simp [coset, boundary_empty]⟩
    have hcard_posQ : (0 : ℚ) < ((J.coset ∅).card : ℚ) := Nat.cast_pos.mpr hcard_pos
    -- Split `κ(B) - 1 = c_+(B) + isolatedCount(B) - 1` (valid since `1 ≤ κ(B)`!).
    have hkappa_ge1 : ∀ B : Finset (H.Crossing π), 1 ≤ J.kappa B := fun B => by
      unfold kappa; obtain ⟨q₀⟩ := hQne
      exact Fintype.card_pos_iff.mpr ⟨(J.toSimpleGraph B).connectedComponentMk q₀⟩
    have hsplit_sum :
        (∑ B ∈ J.coset ∅, ((J.kappa B - 1 : ℕ) : ℚ)) / ((J.coset ∅).card : ℚ) =
        (∑ B ∈ J.coset ∅, (J.cPlus B : ℚ)) / ((J.coset ∅).card : ℚ) +
        (∑ B ∈ J.coset ∅, (J.isolatedCount B : ℚ)) / ((J.coset ∅).card : ℚ) - 1 := by
      have h1 : ∀ B ∈ J.coset ∅, ((J.kappa B - 1 : ℕ) : ℚ) =
          (J.cPlus B : ℚ) + (J.isolatedCount B : ℚ) - 1 := by
        intro B _
        have hka := J.kappa_eq_card_nonemptyComps_add_isolatedCount B
        have hcp := J.cPlus_eq_card_nonemptyComps B
        have hk1 := hkappa_ge1 B
        have hnat : (J.kappa B - 1) + 1 = J.cPlus B + J.isolatedCount B := by omega
        have hq : (((J.kappa B - 1) + 1 : ℕ) : ℚ) = ((J.cPlus B + J.isolatedCount B : ℕ) : ℚ) :=
          congrArg Nat.cast hnat
        push_cast at hq; linarith
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, mul_one, sub_div, add_div, div_self hcard_posQ.ne']
    -- Express `∑ B, isolatedCount B` as `∑ q : Q, #{B ∈ J.coset ∅ : deg B q = 0}`!
    have hiso_swap : (∑ B ∈ J.coset ∅, (J.isolatedCount B : ℚ)) =
        ∑ q : Q, (((J.coset ∅).filter fun B => J.deg B q = 0).card : ℚ) := by
      have hnat : ∑ B ∈ J.coset ∅, J.isolatedCount B =
          ∑ q : Q, ((J.coset ∅).filter fun B => J.deg B q = 0).card := by
        unfold isolatedCount isolatedVerts
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      exact_mod_cast hnat
    -- Per-vertex bound: `expandOrder_term(q)/16 + iso_prob(q) ≤ (3 / 64) * deg_J(q)`!
    have hper_vert :
        (J.expandOrder : ℚ) / 16 +
        (∑ B ∈ J.coset ∅, (J.isolatedCount B : ℚ)) / ((J.coset ∅).card : ℚ) ≤
        (3 / 64 : ℚ) * (∑ q : Q, (J.deg Finset.univ q : ℚ)) := by
      rw [hiso_swap, Finset.sum_div]
      unfold expandOrder
      rw [Nat.cast_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      rcases hJsfc.deg_eq_four_or_ge_six q with hd4 | hd6
      · have hiso := J.card_iso_bound_four_ec_deg4 hJ_four_ec hd4
        have hisoQ : ((((J.coset ∅).filter fun B => J.deg B q = 0).card : ℕ) : ℚ) /
            ((J.coset ∅).card : ℚ) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ hcard_posQ (by norm_num : (0 : ℚ) < 8)]
          have hq : ((8 * ((J.coset ∅).filter fun B => J.deg B q = 0).card : ℕ) : ℚ) ≤
              ((J.coset ∅).card : ℚ) := Nat.cast_le.mpr hiso
          push_cast at hq; linarith
        simp only [hd4, ↓reduceIte, Nat.cast_one]
        norm_num; linarith
      · have hiso := J.card_iso_bound_four_ec_deg_ge6 hJ_four_ec hd6
        have hisoQ : ((((J.coset ∅).filter fun B => J.deg B q = 0).card : ℕ) : ℚ) /
            ((J.coset ∅).card : ℚ) ≤ 1 / 32 := by
          rw [div_le_div_iff₀ hcard_posQ (by norm_num : (0 : ℚ) < 32)]
          have hq : ((32 * ((J.coset ∅).filter fun B => J.deg B q = 0).card : ℕ) : ℚ) ≤
              ((J.coset ∅).card : ℚ) := Nat.cast_le.mpr hiso
          push_cast at hq; linarith
        have hne4 : J.deg Finset.univ q ≠ 4 := by omega
        rw [if_neg hne4]
        have hdiv : (2 * (J.deg Finset.univ q / 2) : ℕ) = J.deg Finset.univ q := by
          rcases hJsfc.even_deg q with ⟨t, ht⟩; omega
        have hdivQ : ((J.deg Finset.univ q / 2 : ℕ) : ℚ) = (J.deg Finset.univ q : ℚ) / 2 := by
          have hq : ((2 * (J.deg Finset.univ q / 2) : ℕ) : ℚ) = (J.deg Finset.univ q : ℚ) :=
            congrArg Nat.cast hdiv
          push_cast at hq; linarith
        have hd6Q : (6 : ℚ) ≤ (J.deg Finset.univ q : ℚ) := by exact_mod_cast hd6
        rw [hdivQ]
        linarith
    -- Handshaking in `J`: `∑ q, deg_J(q) = 2 * m`, and `m ≤ |E(H)| = 2 * n`.
    have hhand : (∑ q : Q, (J.deg Finset.univ q : ℚ)) = 2 * (m : ℚ) := by
      have hh := J.handshake_all
      have hq : ((∑ q : Q, J.deg Finset.univ q : ℕ) : ℚ) = ((2 * m : ℕ) : ℚ) :=
        congrArg Nat.cast hh
      push_cast at hq; exact hq
    have hm_le_2n : (m : ℚ) ≤ 2 * (Fintype.card V : ℚ) := by
      have hle : m ≤ Fintype.card E := Fintype.card_subtype_le _
      have hE2n := hH.card_edges
      have hnat : m ≤ 2 * Fintype.card V := by omega
      exact_mod_cast hnat
    have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by
      have := hH.card_ge_five; exact_mod_cast (by omega : 0 < Fintype.card V)
    have h516 : (5 / (32 * (Fintype.card V : ℚ))) * (m : ℚ) ≤ 5 / 16 := by
      have h1 : (5 / (32 * (Fintype.card V : ℚ))) * (m : ℚ) ≤
          (5 / (32 * (Fintype.card V : ℚ))) * (2 * (Fintype.card V : ℚ)) :=
        mul_le_mul_of_nonneg_left hm_le_2n (by positivity)
      have h2 : (5 / (32 * (Fintype.card V : ℚ))) * (2 * (Fintype.card V : ℚ)) = 5 / 16 := by
        field_simp [hn_pos.ne']; ring
      linarith
    rw [hsplit_sum]
    rw [hhand] at hper_vert
    linarith

/-- **Tour-Cover Weight Form (Theorem 1.2):**
For every finite simple quartic atom `H` of order `n ≥ 5` and every connected-parts partition
`π : V → Q` with `2 ≤ |Q|`, letting `m_π = |Crossing π|` and `x(δπ) = m_π / 2` (for the
half-integral vector `x = (1 / 2) · 1_{E(H)}`),
`(1 / 2) * m_π + 2 * E_U[κ(H / π, proj π A) - 1] ≤ (11 / 8 - 5 / (8 * n)) * (m_π / 2)`. -/
theorem quartic_atom_tour_cover_weight_bound {H : Multigraph V E} (hH : H.IsQuarticAtom)
    {π : V → Q} (hπ : H.ConnectedPartition π) (hQ2 : 2 ≤ Fintype.card Q) :
    let m : ℕ := Fintype.card (H.Crossing π)
    (m : ℚ) / 2 +
      2 * ((∑ A ∈ H.coset ∅, (((H.quotient π).kappa (H.proj π A) - 1 : ℕ) : ℚ)) /
        ((H.coset ∅).card : ℚ)) ≤
      (11 / 8 - 5 / (8 * (Fintype.card V : ℚ))) * ((m : ℚ) / 2) := by
  intro m
  have h := quartic_atom_uniform_partition_bound hH hπ hQ2
  change (∑ A ∈ H.coset ∅, (((H.quotient π).kappa (H.proj π A) - 1 : ℕ) : ℚ)) /
      ((H.coset ∅).card : ℚ) ≤
    (3 / 32 - 5 / (32 * (Fintype.card V : ℚ))) * (m : ℚ) at h
  have hring : (m : ℚ) / 2 + 2 * ((3 / 32 - 5 / (32 * (Fintype.card V : ℚ))) * (m : ℚ)) =
      (11 / 8 - 5 / (8 * (Fintype.card V : ℚ))) * ((m : ℚ) / 2) := by ring
  linarith

end Theorem2

end Multigraph

end CubicTSP.Coset
