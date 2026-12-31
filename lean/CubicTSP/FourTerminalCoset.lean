module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Tactic

@[expose] public section

/-!
# Four-Terminal Coset Domination for Labelled Multigraphs (Target L1)

This module formalizes finite undirected loopless **labelled multigraphs** (preserving
parallel edges and digons via a finite edge-label type `E` with distinct endpoints
`u e ≠ v e`), parity cosets `J_T = {A ⊆ E : ∂A = T}`, and connected-component counts
`κ(V, A)` (including isolated vertices).

Main unconditional results proved (zero `sorry`, standard axioms only):
1. `coset_card_eq`: Equal coset cardinality `|J_T| = |J_∅|` for every connected
   multigraph and every even-cardinality terminal set `T ⊆ V`.
2. `sum_Nout_le`: Universal `T`-disjoint component domination
   `∑ A ∈ J_T, N_out(A) ≤ ∑ A ∈ J_∅, N_out(A)` for every multigraph and every `T`.
3. `two_block_peel`: Universal 2-block even-partition peeling inequality
   `#{A ∈ J_{B₁ ∪ B₂} : sep(B₁, B₂; A)} ≤ #{A ∈ J_∅ : sep(B₁, B₂; A)}`.
4. `two_terminal_coset_domination`: Exact `|T| = 2` coset domination
   `∑ A ∈ J_T, κ(V, A) ≤ ∑ A ∈ J_∅, κ(V, A)` (Section 5 path-transfer engine).
5. `four_terminal_coset_domination`: Exact `|T| = 4` coset domination
   `∑ A ∈ J_T, κ(V, A) ≤ ∑ A ∈ J_∅, κ(V, A)` (four-terminal parity-coset domination).
6. `coset_domination_le_four`: Unified Target L1 declaration for all even `|T| ≤ 4`,
   together with equal coset cardinality `|J_T| = |J_∅|`.
-/

open Finset

namespace CubicTSP.Coset

/-- Finite undirected loopless labelled multigraph: distinct edge labels `e₁ ≠ e₂ : E`
may share the same endpoint pair `{u e, v e}`, faithfully representing parallel edges and
digons. -/
structure Multigraph (V E : Type*) where
  u : E → V
  v : E → V
  loopless : ∀ e, u e ≠ v e

namespace Multigraph

section CoreDefs

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Underlying simple graph of a subset of edges `A ⊆ E`, used solely for reachability
and connected components (edge multiplicities remain faithfully tracked in `A : Finset E`). -/
def toSimpleGraph (G : Multigraph V E) (A : Finset E) : SimpleGraph V where
  Adj x y := ∃ e ∈ A, (G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x)
  symm := ⟨fun _ _ => by
    rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, he, Or.inr ⟨h1, h2⟩⟩
    · exact ⟨e, he, Or.inl ⟨h1, h2⟩⟩⟩
  loopless := ⟨fun _ => by
    rintro ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact G.loopless e (h1.trans h2.symm)
    · exact G.loopless e (h1.trans h2.symm)⟩

/-- A labelled multigraph is connected if every pair of vertices is reachable using `univ`. -/
def Connected (G : Multigraph V E) : Prop :=
  (G.toSimpleGraph Finset.univ).Preconnected

/-- Number of connected components `κ(V, A)` of `(V, A)`, including isolated vertices. -/
noncomputable def kappa (G : Multigraph V E) (A : Finset E) : ℕ :=
  Fintype.card (G.toSimpleGraph A).ConnectedComponent

/-- Degree of vertex `v` in the edge subset `A` (counting parallel edges with multiplicity). -/
def deg (G : Multigraph V E) (A : Finset E) (v : V) : ℕ :=
  (A.filter fun e => G.u e = v ∨ G.v e = v).card

/-- Parity boundary `∂A`: the set of vertices of odd degree in `A`. -/
def boundary (G : Multigraph V E) (A : Finset E) : Finset V :=
  Finset.univ.filter fun v => Odd (G.deg A v)

/-- Parity coset `J_T = {A ⊆ E : ∂A = T}`. -/
def coset (G : Multigraph V E) (T : Finset V) : Finset (Finset E) :=
  Finset.univ.filter fun A => G.boundary A = T

/-- Restricted parity coset `{A ⊆ S : ∂A = T}` using edges inside `S ⊆ E`. -/
def cosetIn (G : Multigraph V E) (S : Finset E) (T : Finset V) : Finset (Finset E) :=
  (G.coset T).filter fun A => A ⊆ S

/-- Edges with both endpoints inside `K`. -/
def edgesIn (G : Multigraph V E) (K : Finset V) : Finset E :=
  Finset.univ.filter fun e => G.u e ∈ K ∧ G.v e ∈ K

/-- Edges with exactly one endpoint inside `K`. -/
def edgesCut (G : Multigraph V E) (K : Finset V) : Finset E :=
  Finset.univ.filter fun e => (G.u e ∈ K ∧ G.v e ∉ K) ∨ (G.u e ∉ K ∧ G.v e ∈ K)

/-- Edges with both endpoints outside `K`. -/
def edgesOut (G : Multigraph V E) (K : Finset V) : Finset E :=
  Finset.univ.filter fun e => G.u e ∉ K ∧ G.v e ∉ K

/-- Nonvacuity witness with parallel edges (a 2-vertex digon): distinct labels `0, 1 : Fin 2`
share the same endpoints `{0, 1}`, and `|J_∅| = |J_{0,1}| = 2`. -/
def digon : Multigraph (Fin 2) (Fin 2) where
  u _ := 0
  v _ := 1
  loopless _ := by decide

theorem digon_connected : digon.Connected := by
  intro x y
  fin_cases x <;> fin_cases y
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨0, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
  · exact SimpleGraph.Adj.reachable ⟨0, Finset.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
  · exact SimpleGraph.Reachable.refl _

theorem digon_coset_cards :
    (digon.coset ∅).card = 2 ∧ (digon.coset Finset.univ).card = 2 := by
  constructor <;> decide

end CoreDefs

section Theory

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
@[simp]
lemma mem_boundary (G : Multigraph V E) (A : Finset E) (v : V) :
    v ∈ G.boundary A ↔ Odd (G.deg A v) := by
  simp [boundary]

/-! ### 1. Parity Boundary Algebra & Handshaking -/

lemma card_symmDiff_odd_iff {α : Type*} [DecidableEq α] (X Y : Finset α) :
    Odd (symmDiff X Y).card ↔ (Odd X.card ↔ ¬ Odd Y.card) := by
  have h1 : (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
    have hsd : symmDiff X Y = (X \ Y) ∪ (Y \ X) := by
      ext a; simp [symmDiff]
    have hdisj : Disjoint (X \ Y) (Y \ X) :=
      Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
    rw [hsd, Finset.card_union_of_disjoint hdisj]
    have hx : (X \ Y).card + (X ∩ Y).card = X.card := Finset.card_sdiff_add_card_inter X Y
    have hy : (Y \ X).card + (Y ∩ X).card = Y.card := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at hy
    omega
  have hmod : (symmDiff X Y).card % 2 = (X.card + Y.card) % 2 := by omega
  simp only [Nat.odd_iff]
  omega

omit [Fintype E] [DecidableEq E] in
lemma boundary_empty (G : Multigraph V E) : G.boundary ∅ = ∅ := by
  ext v; rw [mem_boundary]; simp [deg]

omit [Fintype E] [DecidableEq E] in
lemma boundary_singleton (G : Multigraph V E) (e : E) :
    G.boundary {e} = {G.u e, G.v e} := by
  ext x
  rw [mem_boundary]
  simp only [deg, mem_insert, mem_singleton]
  by_cases hx : G.u e = x ∨ G.v e = x
  · have hfilt : ({e} : Finset E).filter (fun e' => G.u e' = x ∨ G.v e' = x) = {e} := by
      ext e'; simp only [mem_filter, mem_singleton]; constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, hx⟩
    rw [hfilt, card_singleton]
    constructor
    · intro _; rcases hx with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
    · intro _; exact ⟨0, rfl⟩
  · have hfilt : ({e} : Finset E).filter (fun e' => G.u e' = x ∨ G.v e' = x) = ∅ := by
      ext e'; simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro rfl; exact hx
    rw [hfilt, card_empty]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro (rfl | rfl) <;> exact absurd (by tauto) hx

omit [Fintype E] in
lemma boundary_symmDiff (G : Multigraph V E) (A B : Finset E) :
    G.boundary (symmDiff A B) = symmDiff (G.boundary A) (G.boundary B) := by
  ext v
  rw [mem_symmDiff, mem_boundary, mem_boundary, mem_boundary]
  simp only [deg]
  have hfilt : (symmDiff A B).filter (fun e => G.u e = v ∨ G.v e = v) =
      symmDiff (A.filter fun e => G.u e = v ∨ G.v e = v)
               (B.filter fun e => G.u e = v ∨ G.v e = v) := by
    ext e; simp [mem_symmDiff, mem_filter]; tauto
  rw [hfilt, card_symmDiff_odd_iff]
  tauto

lemma even_card_symmDiff {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hX : Even X.card) (hY : Even Y.card) : Even (symmDiff X Y).card := by
  rw [← Nat.not_odd_iff_even] at hX hY ⊢
  rw [card_symmDiff_odd_iff]
  tauto

omit [Fintype E] in
lemma boundary_even_card (G : Multigraph V E) (A : Finset E) :
    Even (G.boundary A).card := by
  induction A using Finset.induction_on with
  | empty => simp [boundary_empty]
  | insert e A he ih =>
    have hins : insert e A = symmDiff {e} A := by
      ext x; by_cases hx : x = e <;> simp [mem_symmDiff, hx, he]
    rw [hins, boundary_symmDiff, boundary_singleton]
    apply even_card_symmDiff _ ih
    rw [card_pair (G.loopless e)]
    exact ⟨1, rfl⟩

omit [DecidableEq E] in
lemma boundary_subset_of_subset_edgesIn (G : Multigraph V E) {K : Finset V} {F : Finset E}
    (hF : F ⊆ G.edgesIn K) : G.boundary F ⊆ K := by
  intro v hv
  rw [mem_boundary] at hv
  simp only [deg] at hv
  have hpos : 0 < (F.filter fun e => G.u e = v ∨ G.v e = v).card := by
    rcases hv with ⟨k, hk⟩; omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  rw [mem_filter] at he
  have hin := hF he.1
  simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
  rcases he.2 with rfl | rfl <;> [exact hin.1; exact hin.2]

omit [DecidableEq E] in
lemma boundary_disjoint_of_subset_edgesOut (G : Multigraph V E) {K : Finset V} {R : Finset E}
    (hR : R ⊆ G.edgesOut K) : Disjoint (G.boundary R) K := by
  rw [Finset.disjoint_left]
  intro v hv hvK
  rw [mem_boundary] at hv
  simp only [deg] at hv
  have hpos : 0 < (R.filter fun e => G.u e = v ∨ G.v e = v).card := by
    rcases hv with ⟨k, hk⟩; omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  rw [mem_filter] at he
  have hout := hR he.1
  simp only [edgesOut, mem_filter, mem_univ, true_and] at hout
  rcases he.2 with rfl | rfl <;> [exact hout.1 hvK; exact hout.2 hvK]

/-- If no edge of `A` crosses the cut of `S`, then `∂(A ∩ edgesIn S) = ∂A ∩ S`. -/
lemma boundary_inter_edgesIn_of_no_cut (G : Multigraph V E) (A : Finset E) (S : Finset V)
    (hcut : Disjoint A (G.edgesCut S)) :
    G.boundary (A ∩ G.edgesIn S) = G.boundary A ∩ S := by
  ext v
  rw [mem_inter, mem_boundary, mem_boundary]
  by_cases hv : v ∈ S
  · simp only [hv, and_true, deg]
    have hfilt : (A ∩ G.edgesIn S).filter (fun e => G.u e = v ∨ G.v e = v) =
        A.filter (fun e => G.u e = v ∨ G.v e = v) := by
      ext e
      simp only [edgesIn, mem_filter, mem_inter, mem_univ, true_and]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · rintro ⟨heA, huv⟩
        refine ⟨⟨heA, ?_⟩, huv⟩
        have hnc : e ∉ G.edgesCut S := Finset.disjoint_left.mp hcut heA
        simp only [edgesCut, mem_filter, mem_univ, true_and, not_or, not_and, not_not] at hnc
        rcases huv with rfl | rfl
        · exact ⟨hv, hnc.1 hv⟩
        · exact ⟨by by_contra hnu; exact absurd hv (hnc.2 hnu), hv⟩
    rw [hfilt]
  · simp only [hv, and_false, iff_false, deg]
    have hempty : (A ∩ G.edgesIn S).filter (fun e => G.u e = v ∨ G.v e = v) = ∅ := by
      ext e
      simp only [edgesIn, mem_filter, mem_inter, mem_univ, true_and, notMem_empty,
        iff_false, not_and]
      rintro ⟨_, hu, hv'⟩ (rfl | rfl)
      · exact hv hu
      · exact hv hv'
    rw [hempty, card_empty]
    decide

/-- If no edge of `A` crosses the cut of `S`, then `∂A ∩ S` has even cardinality
(Component Handshaking Lemma). -/
lemma even_card_boundary_inter_of_no_cut (G : Multigraph V E) (A : Finset E) (S : Finset V)
    (hcut : Disjoint A (G.edgesCut S)) : Even (G.boundary A ∩ S).card := by
  rw [← G.boundary_inter_edgesIn_of_no_cut A S hcut]
  exact G.boundary_even_card (A ∩ G.edgesIn S)

/-! ### 2. Equal Fibre / Coset Cardinality -/

lemma cosetIn_card_eq_of_mem (G : Multigraph V E) {S : Finset E} {T : Finset V} {A₀ : Finset E}
    (hA₀ : A₀ ∈ G.cosetIn S T) : (G.cosetIn S T).card = (G.cosetIn S ∅).card := by
  simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hA₀
  apply Finset.card_bij (fun A _ => symmDiff A₀ A)
  · intro A hA
    simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hA ⊢
    refine ⟨?_, fun e he => ?_⟩
    · rw [boundary_symmDiff, hA₀.1, hA.1, symmDiff_self, Finset.bot_eq_empty]
    · rw [mem_symmDiff] at he
      rcases he with ⟨h, _⟩ | ⟨h, _⟩
      · exact hA₀.2 h
      · exact hA.2 h
  · intro A₁ _ A₂ _ h
    have := congrArg (symmDiff A₀) h
    simpa [symmDiff_symmDiff_cancel_left] using this
  · intro B hB
    refine ⟨symmDiff A₀ B, ?_, by simp [symmDiff_symmDiff_cancel_left]⟩
    simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hB ⊢
    refine ⟨?_, fun e he => ?_⟩
    · rw [boundary_symmDiff, hA₀.1, hB.1, ← Finset.bot_eq_empty, symmDiff_bot]
    · rw [mem_symmDiff] at he
      rcases he with ⟨h, _⟩ | ⟨h, _⟩
      · exact hA₀.2 h
      · exact hB.2 h

/-- For ANY multigraph (even disconnected), ANY edge subset `S`, and ANY `T`:
`|J_T(S)| ≤ |J_∅(S)|`. -/
lemma cosetIn_card_le (G : Multigraph V E) (S : Finset E) (T : Finset V) :
    (G.cosetIn S T).card ≤ (G.cosetIn S ∅).card := by
  by_cases h : (G.cosetIn S T).Nonempty
  · obtain ⟨A₀, hA₀⟩ := h
    exact le_of_eq (G.cosetIn_card_eq_of_mem hA₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

lemma coset_eq_cosetIn_univ (G : Multigraph V E) (T : Finset V) :
    G.coset T = G.cosetIn Finset.univ T := by
  ext A; simp [cosetIn]

omit [Fintype E] in
lemma exists_boundary_symmDiff_pair (G : Multigraph V E) {S : Finset E} {x y : V}
    (h : (G.toSimpleGraph S).Reachable x y) :
    ∃ P : Finset E, P ⊆ S ∧ G.boundary P = symmDiff {x} {y} := by
  obtain ⟨w⟩ := h
  induction w with
  | nil =>
    exact ⟨∅, Finset.empty_subset _, by simp [boundary_empty]⟩
  | @cons a b c hadj p ih =>
    obtain ⟨P, hPS, hP⟩ := ih
    rcases hadj with ⟨e, heS, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨symmDiff {e} P, ?_, ?_⟩
      · intro e' he'
        rw [mem_symmDiff, mem_singleton] at he'
        rcases he' with ⟨rfl, _⟩ | ⟨hP', _⟩
        · exact heS
        · exact hPS hP'
      · rw [boundary_symmDiff, boundary_singleton, h1, h2, hP]
        have hab : ({a, b} : Finset V) = symmDiff {a} {b} := by
          ext z
          have hne : a ≠ b := h1 ▸ h2 ▸ G.loopless e
          simp only [mem_symmDiff, mem_insert, mem_singleton]
          by_cases hza : z = a <;> by_cases hzb : z = b <;> simp [hza, hzb]
          · exact absurd (hza.symm.trans hzb) hne
          · subst hza; exact hne
          · subst hzb; exact hne.symm
        rw [hab, symmDiff_assoc, symmDiff_symmDiff_cancel_left]
    · refine ⟨symmDiff {e} P, ?_, ?_⟩
      · intro e' he'
        rw [mem_symmDiff, mem_singleton] at he'
        rcases he' with ⟨rfl, _⟩ | ⟨hP', _⟩
        · exact heS
        · exact hPS hP'
      · rw [boundary_symmDiff, boundary_singleton, h1, h2, hP]
        have hab : ({b, a} : Finset V) = symmDiff {a} {b} := by
          ext z
          have hne : b ≠ a := h1 ▸ h2 ▸ G.loopless e
          simp only [mem_symmDiff, mem_insert, mem_singleton]
          by_cases hza : z = a <;> by_cases hzb : z = b <;> simp [hza, hzb]
          · exact absurd (hzb.symm.trans hza) hne
          · subst hza; exact hne.symm
          · subst hzb; exact hne
        rw [hab, symmDiff_assoc, symmDiff_symmDiff_cancel_left]

/-- Existence of a `T`-join inside `S` iff every connected component of `(V, S)` meets `T`
in an even number of vertices. -/
theorem exists_mem_cosetIn_iff (G : Multigraph V E) (S : Finset E) (T : Finset V) :
    (G.cosetIn S T).Nonempty ↔
      ∀ c : (G.toSimpleGraph S).ConnectedComponent,
        Even (T.filter fun v => (G.toSimpleGraph S).connectedComponentMk v = c).card := by
  constructor
  · rintro ⟨A, hA⟩ c
    simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hA
    let Vc : Finset V := Finset.univ.filter fun v => (G.toSimpleGraph S).connectedComponentMk v = c
    have hcut : Disjoint A (G.edgesCut Vc) := by
      rw [Finset.disjoint_left]
      intro e heA hecut
      have heS : e ∈ S := hA.2 heA
      have hadj : (G.toSimpleGraph S).Adj (G.u e) (G.v e) := ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩
      have hmk : (G.toSimpleGraph S).connectedComponentMk (G.u e) =
          (G.toSimpleGraph S).connectedComponentMk (G.v e) :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      simp only [edgesCut, Vc, mem_filter, mem_univ, true_and] at hecut
      rcases hecut with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (hmk ▸ hu)
      · exact hu (hmk.symm ▸ hv)
    have hev := G.even_card_boundary_inter_of_no_cut A Vc hcut
    rw [hA.1] at hev
    have heq : T ∩ Vc = T.filter fun v => (G.toSimpleGraph S).connectedComponentMk v = c := by
      ext v; simp [Vc]
    rwa [heq] at hev
  · intro hcomp
    induction hcard : T.card using Nat.strong_induction_on generalizing T with
    | ind n ih =>
      by_cases hT : T = ∅
      · refine ⟨∅, ?_⟩
        simp [cosetIn, coset, boundary_empty, hT]
      · obtain ⟨x, hxT⟩ := Finset.ne_empty_iff_nonempty.mp hT
        let cx := (G.toSimpleGraph S).connectedComponentMk x
        have hevx := hcomp cx
        have hxmem : x ∈ T.filter fun v => (G.toSimpleGraph S).connectedComponentMk v = cx := by
          simp [hxT, cx]
        have hpos : 0 < (T.filter fun v => (G.toSimpleGraph S).connectedComponentMk v = cx).card :=
          Finset.card_pos.mpr ⟨x, hxmem⟩
        have hge2 : 2 ≤ (T.filter fun v => (G.toSimpleGraph S).connectedComponentMk v = cx).card := by
          rcases hevx with ⟨k, hk⟩; omega
        obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne
          (s := T.filter fun v => (G.toSimpleGraph S).connectedComponentMk v = cx) (by omega) x
        simp only [mem_filter] at hy
        have hreach : (G.toSimpleGraph S).Reachable x y :=
          SimpleGraph.ConnectedComponent.exact hy.2.symm
        obtain ⟨P, hPS, hP⟩ := G.exists_boundary_symmDiff_pair hreach
        let T' := (T.erase x).erase y
        have hcardT' : T'.card < n := by
          have hy' : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hxy, hy.1⟩
          rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hxT]
          have hTpos : 2 ≤ T.card := by
            have := Finset.card_le_card
              (Finset.filter_subset (fun v => (G.toSimpleGraph S).connectedComponentMk v = cx) T)
            omega
          omega
        have hcomp' : ∀ c : (G.toSimpleGraph S).ConnectedComponent,
            Even (T'.filter fun v => (G.toSimpleGraph S).connectedComponentMk v = c).card := by
          intro c
          by_cases hc : c = cx
          · subst hc
            have hsub : T'.filter (fun v => (G.toSimpleGraph S).connectedComponentMk v = cx) =
                ((T.filter fun v => (G.toSimpleGraph S).connectedComponentMk v = cx).erase x).erase y := by
              ext v; simp [T', mem_filter, mem_erase]; tauto
            rw [hsub]
            have hy_in : y ∈ (T.filter fun v => (G.toSimpleGraph S).connectedComponentMk v = cx).erase x := by
              simp [Finset.mem_erase, hxy, hy.1, hy.2]
            rw [Finset.card_erase_of_mem hy_in, Finset.card_erase_of_mem hxmem]
            rcases hevx with ⟨k, hk⟩
            exact ⟨k - 1, by omega⟩
          · have hsub : T'.filter (fun v => (G.toSimpleGraph S).connectedComponentMk v = c) =
                T.filter (fun v => (G.toSimpleGraph S).connectedComponentMk v = c) := by
              ext v
              simp only [T', mem_filter, mem_erase]
              constructor
              · exact fun h => ⟨h.1.2.2, h.2⟩
              · rintro ⟨hvT, hvc⟩
                refine ⟨⟨?_, ?_, hvT⟩, hvc⟩
                · rintro rfl; exact hc (hvc.symm.trans hy.2)
                · rintro rfl; exact hc hvc.symm
            rw [hsub]
            exact hcomp c
        obtain ⟨A', hA'⟩ := ih T'.card hcardT' T' hcomp' rfl
        simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hA'
        refine ⟨symmDiff P A', ?_⟩
        simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
        refine ⟨?_, fun e he => ?_⟩
        · rw [boundary_symmDiff, hP, hA'.1]
          ext v
          simp only [T', mem_symmDiff, mem_singleton, mem_erase]
          by_cases hvx : v = x <;> by_cases hvy : v = y
          · exact absurd (hvx.symm.trans hvy) hxy.symm
          · subst hvx; simp [hxT, hvy]
          · subst hvy; simp [hy.1, hvx]
          · simp [hvx, hvy]
        · rw [mem_symmDiff] at he
          rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hPS h1
          · exact hA'.2 h1

/-- Equal fibre / coset cardinality: for every connected multigraph `G` and every even-size
terminal set `T ⊆ V`, `|J_T| = |J_∅|`. -/
theorem coset_card_eq (G : Multigraph V E) (hconn : G.Connected) {T : Finset V}
    (hT : Even T.card) : (G.coset T).card = (G.coset ∅).card := by
  rw [coset_eq_cosetIn_univ, coset_eq_cosetIn_univ]
  have hne : (G.cosetIn Finset.univ T).Nonempty := by
    rw [exists_mem_cosetIn_iff]
    intro c
    have hall : T.filter (fun v => (G.toSimpleGraph Finset.univ).connectedComponentMk v = c) = T := by
      ext v
      simp only [mem_filter, and_iff_left_iff_imp]
      intro _
      obtain ⟨w, rfl⟩ := c.exists_rep
      exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v w)
    rw [hall]
    exact hT
  obtain ⟨A₀, hA₀⟩ := hne
  exact G.cosetIn_card_eq_of_mem hA₀

/-! ### 3. Universal Restriction–Extension Cardinality Inequality -/

/-- Extensions in `J_T` whose restriction to `K` equals `F` and which avoid the cut of `K`. -/
def extSet (G : Multigraph V E) (K : Finset V) (F : Finset E) (T : Finset V) :
    Finset (Finset E) :=
  (G.coset T).filter fun A => A ∩ G.edgesIn K = F ∧ Disjoint A (G.edgesCut K)

omit [Fintype V] [DecidableEq E] in
lemma edges_partition (G : Multigraph V E) (K : Finset V) (e : E) :
    e ∈ G.edgesIn K ∨ e ∈ G.edgesCut K ∨ e ∈ G.edgesOut K := by
  simp only [edgesIn, edgesCut, edgesOut, mem_filter, mem_univ, true_and]
  by_cases hu : G.u e ∈ K <;> by_cases hv : G.v e ∈ K <;> tauto

omit [Fintype V] [DecidableEq E] in
lemma disjoint_edgesIn_edgesOut (G : Multigraph V E) (K : Finset V) :
    Disjoint (G.edgesIn K) (G.edgesOut K) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [edgesIn, edgesOut, mem_filter, mem_univ, true_and] at h1 h2
  exact h2.1 h1.1

omit [Fintype V] [DecidableEq E] in
lemma disjoint_edgesIn_edgesCut (G : Multigraph V E) (K : Finset V) :
    Disjoint (G.edgesIn K) (G.edgesCut K) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [edgesIn, edgesCut, mem_filter, mem_univ, true_and] at h1 h2
  rcases h2 with ⟨_, hv⟩ | ⟨hu, _⟩
  · exact hv h1.2
  · exact hu h1.1

omit [Fintype V] [DecidableEq E] in
lemma disjoint_edgesOut_edgesCut (G : Multigraph V E) (K : Finset V) :
    Disjoint (G.edgesOut K) (G.edgesCut K) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [edgesOut, edgesCut, mem_filter, mem_univ, true_and] at h1 h2
  rcases h2 with ⟨hu, _⟩ | ⟨_, hv⟩
  · exact h1.1 hu
  · exact h1.2 hv

lemma union_eq_symmDiff_of_disjoint {α : Type*} [DecidableEq α] {X Y : Finset α}
    (h : Disjoint X Y) : X ∪ Y = symmDiff X Y := by
  ext a
  simp only [mem_union, mem_symmDiff]
  have h1 : a ∈ X → a ∉ Y := fun ha => Finset.disjoint_left.mp h ha
  tauto

lemma extSet_card_eq (G : Multigraph V E) {K : Finset V} {F : Finset E} {T₁ T₂ : Finset V}
    (hFsub : F ⊆ G.edgesIn K) (hFbd : G.boundary F = T₁) (hT₂ : Disjoint T₂ K) :
    (G.extSet K F (T₁ ∪ T₂)).card = (G.cosetIn (G.edgesOut K) T₂).card := by
  have hT₁K : T₁ ⊆ K := hFbd ▸ G.boundary_subset_of_subset_edgesIn hFsub
  have hdisj12 : Disjoint T₁ T₂ := hT₂.symm.mono_left hT₁K
  apply Finset.card_bij (fun A _ => A ∩ G.edgesOut K)
  · intro A hA
    simp only [extSet, cosetIn, coset, mem_filter, mem_univ, true_and] at hA ⊢
    rcases hA with ⟨hAbd, hAin, hAcut⟩
    refine ⟨?_, Finset.inter_subset_right⟩
    have hsplit : A = symmDiff F (A ∩ G.edgesOut K) := by
      ext e
      have hdisjF : Disjoint F (A ∩ G.edgesOut K) :=
        (G.disjoint_edgesIn_edgesOut K).mono hFsub Finset.inter_subset_right
      rw [mem_symmDiff]
      constructor
      · intro heA
        rcases G.edges_partition K e with hin | hcut | hout
        · left
          have heF : e ∈ F := hAin ▸ Finset.mem_inter.mpr ⟨heA, hin⟩
          exact ⟨heF, Finset.disjoint_left.mp hdisjF heF⟩
        · exact absurd hcut (Finset.disjoint_left.mp hAcut heA)
        · right
          have heOut : e ∈ A ∩ G.edgesOut K := Finset.mem_inter.mpr ⟨heA, hout⟩
          exact ⟨heOut, Finset.disjoint_right.mp hdisjF heOut⟩
      · rintro (⟨heF, _⟩ | ⟨heOut, _⟩)
        · have := hAin ▸ heF; exact (Finset.mem_inter.mp this).1
        · exact (Finset.mem_inter.mp heOut).1
    have hbd_eq : symmDiff T₁ (G.boundary (A ∩ G.edgesOut K)) = T₁ ∪ T₂ := by
      rw [← hFbd, ← boundary_symmDiff, ← hsplit, hAbd, hFbd]
    rw [union_eq_symmDiff_of_disjoint hdisj12] at hbd_eq
    have := congrArg (symmDiff T₁) hbd_eq
    simpa [symmDiff_symmDiff_cancel_left] using this
  · intro A₁ hA₁ A₂ hA₂ heq
    simp only [extSet, mem_filter] at hA₁ hA₂
    ext e
    rcases G.edges_partition K e with hin | hcut | hout
    · have h1 : e ∈ A₁ ↔ e ∈ F := by
        rw [← hA₁.2.1]; simp [hin]
      have h2 : e ∈ A₂ ↔ e ∈ F := by
        rw [← hA₂.2.1]; simp [hin]
      exact h1.trans h2.symm
    · have h1 : e ∉ A₁ := Finset.disjoint_right.mp hA₁.2.2 hcut
      have h2 : e ∉ A₂ := Finset.disjoint_right.mp hA₂.2.2 hcut
      simp [h1, h2]
    · have h1 : e ∈ A₁ ↔ e ∈ A₁ ∩ G.edgesOut K := by simp [hout]
      have h2 : e ∈ A₂ ↔ e ∈ A₂ ∩ G.edgesOut K := by simp [hout]
      rw [h1, h2, heq]
  · intro R hR
    simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hR
    have hdisjFR : Disjoint F R := (G.disjoint_edgesIn_edgesOut K).mono hFsub hR.2
    refine ⟨F ∪ R, ?_, ?_⟩
    · simp only [extSet, coset, mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · rw [union_eq_symmDiff_of_disjoint hdisjFR, boundary_symmDiff, hFbd, hR.1,
            ← union_eq_symmDiff_of_disjoint hdisj12]
      · ext e
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hF | hR', hin⟩
          · exact hF
          · exact absurd hin (Finset.disjoint_right.mp (G.disjoint_edgesIn_edgesOut K) (hR.2 hR'))
        · intro hF; exact ⟨Or.inl hF, hFsub hF⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨(G.disjoint_edgesIn_edgesCut K).mono_left hFsub,
           (G.disjoint_edgesOut_edgesCut K).mono_left hR.2⟩
    · ext e
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hF | hR', hout⟩
        · exact absurd (hFsub hF) (Finset.disjoint_right.mp (G.disjoint_edgesIn_edgesOut K) hout)
        · exact hR'
      · intro hR'; exact ⟨Or.inr hR', hR.2 hR'⟩

/-- Core Restriction–Extension Domination Lemma:
for any `K`, `F ⊆ edgesIn K` with `∂F = T₁`, and `T₂` disjoint from `K`,
`|extSet K F (T₁ ∪ T₂)| ≤ |extSet K F T₁|`. -/
lemma extSet_card_le (G : Multigraph V E) {K : Finset V} {F : Finset E} {T₁ T₂ : Finset V}
    (hFsub : F ⊆ G.edgesIn K) (hFbd : G.boundary F = T₁) (hT₂ : Disjoint T₂ K) :
    (G.extSet K F (T₁ ∪ T₂)).card ≤ (G.extSet K F T₁).card := by
  rw [G.extSet_card_eq hFsub hFbd hT₂]
  have h0 := G.extSet_card_eq (T₂ := ∅) hFsub hFbd (Finset.disjoint_empty_left K)
  rw [Finset.union_empty] at h0
  rw [h0]
  exact G.cosetIn_card_le (G.edgesOut K) T₂

/-! ### 4. Component Decomposition `κ(V, A) = N_out(A) + N_T(A)` & Reachability Helpers -/

/-- Number of connected components of `(V, A)` meeting `T`. -/
noncomputable def NT (G : Multigraph V E) (T : Finset V) (A : Finset E) : ℕ :=
  (T.image (G.toSimpleGraph A).connectedComponentMk).card

/-- Number of connected components of `(V, A)` disjoint from `T`. -/
noncomputable def Nout (G : Multigraph V E) (T : Finset V) (A : Finset E) : ℕ :=
  (Finset.univ.filter fun c : (G.toSimpleGraph A).ConnectedComponent =>
    c ∉ T.image (G.toSimpleGraph A).connectedComponentMk).card

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma kappa_eq_Nout_add_NT (G : Multigraph V E) (T : Finset V) (A : Finset E) :
    G.kappa A = G.Nout T A + G.NT T A := by
  unfold kappa Nout NT
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (G.toSimpleGraph A).ConnectedComponent))
    (p := fun c => c ∈ T.image (G.toSimpleGraph A).connectedComponentMk)
  have h1 : (Finset.univ.filter fun c => c ∈ T.image (G.toSimpleGraph A).connectedComponentMk) =
      T.image (G.toSimpleGraph A).connectedComponentMk := by
    ext c; simp
  rw [h1, Finset.card_univ] at h
  omega

omit [Fintype V] in
/-- If `A` has no edges crossing `K` and `A ∩ edgesIn K = F`, then reachability inside `K`
under `A` coincides with reachability under `F`, and no vertex of `K` reaches outside `K`. -/
lemma reachable_iff_of_no_cut (G : Multigraph V E) {K : Finset V} {A F : Finset E}
    (hAin : A ∩ G.edgesIn K = F) (hAcut : Disjoint A (G.edgesCut K)) :
    (∀ x ∈ K, ∀ y, (G.toSimpleGraph A).Reachable x y → y ∈ K) ∧
    (∀ x ∈ K, ∀ y ∈ K, (G.toSimpleGraph A).Reachable x y ↔ (G.toSimpleGraph F).Reachable x y) := by
  have hstep : ∀ a b, a ∈ K → (G.toSimpleGraph A).Adj a b → b ∈ K ∧ (G.toSimpleGraph F).Adj a b := by
    intro a b ha ⟨e, heA, huv⟩
    have hnc : e ∉ G.edgesCut K := Finset.disjoint_left.mp hAcut heA
    simp only [edgesCut, mem_filter, mem_univ, true_and, not_or, not_and, not_not] at hnc
    have hin : e ∈ G.edgesIn K := by
      simp only [edgesIn, mem_filter, mem_univ, true_and]
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, hnc.1 ha⟩
      · exact ⟨by by_contra hnu; exact absurd ha (hnc.2 hnu), ha⟩
    have heF : e ∈ F := hAin ▸ Finset.mem_inter.mpr ⟨heA, hin⟩
    have hb : b ∈ K := by
      simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hin.2; exact hin.1]
    exact ⟨hb, e, heF, huv⟩
  have hstay : ∀ x ∈ K, ∀ y, (G.toSimpleGraph A).Reachable x y →
      y ∈ K ∧ (G.toSimpleGraph F).Reachable x y := by
    intro x hx y ⟨w⟩
    induction w with
    | nil => exact ⟨hx, SimpleGraph.Reachable.refl _⟩
    | @cons a b c hadj p ih =>
      obtain ⟨hb, hadjF⟩ := hstep a b hx hadj
      obtain ⟨hc, hreachF⟩ := ih hb
      exact ⟨hc, hadjF.reachable.trans hreachF⟩
  refine ⟨fun x hx y hr => (hstay x hx y hr).1, fun x hx y hy => ⟨fun hr => (hstay x hx y hr).2, ?_⟩⟩
  intro ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadjF p ih =>
    rcases hadjF with ⟨e, heF, huv⟩
    have heA : e ∈ A := (Finset.mem_inter.mp (hAin ▸ heF)).1
    have hadjA : (G.toSimpleGraph A).Adj a b := ⟨e, heA, huv⟩
    exact hadjA.reachable.trans (ih (hstep a b hx hadjA).1 hy)

/-! ### 5. Lemma 1.1: Universal `T`-Disjoint Component Domination -/

/-- Valid `(K, F)` pairs encoding a single connected even component `K` disjoint from `T`. -/
noncomputable def validOutPairs (G : Multigraph V E) (T : Finset V) :
    Finset (Finset V × Finset E) :=
  Finset.univ.filter fun p =>
    p.1.Nonempty ∧ Disjoint p.1 T ∧ p.2 ⊆ G.edgesIn p.1 ∧ G.boundary p.2 = ∅ ∧
      ∀ x ∈ p.1, ∀ y ∈ p.1, (G.toSimpleGraph p.2).Reachable x y

lemma Nout_eq_card_validOutPairs (G : Multigraph V E) (T : Finset V) {T' : Finset V}
    (hT' : T' ⊆ T) {A : Finset E} (hA : A ∈ G.coset T') :
    G.Nout T A = ((G.validOutPairs T).filter fun p => A ∈ G.extSet p.1 p.2 T').card := by
  unfold Nout
  apply Finset.card_bij
    (fun c _ => (Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = c,
      A ∩ G.edgesIn (Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = c)))
  · intro c hc
    simp only [mem_filter, mem_univ, true_and, mem_image, not_exists, not_and] at hc
    set K : Finset V := Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = c
    set F : Finset E := A ∩ G.edgesIn K
    have hKne : K.Nonempty := by
      obtain ⟨v, rfl⟩ := c.exists_rep
      exact ⟨v, by simp only [K, mem_filter, mem_univ, true_and]; rfl⟩
    have hdisj : Disjoint K T := by
      rw [Finset.disjoint_left]
      intro v hvK hvT
      simp only [K, mem_filter, mem_univ, true_and] at hvK
      exact hc v hvT hvK
    have hcut : Disjoint A (G.edgesCut K) := by
      rw [Finset.disjoint_left]
      intro e heA hecut
      have hadj : (G.toSimpleGraph A).Adj (G.u e) (G.v e) := ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩
      have hmk : (G.toSimpleGraph A).connectedComponentMk (G.u e) =
          (G.toSimpleGraph A).connectedComponentMk (G.v e) :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      simp only [edgesCut, K, mem_filter, mem_univ, true_and] at hecut
      rcases hecut with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (hmk ▸ hu)
      · exact hu (hmk.symm ▸ hv)
    have hbdF : G.boundary F = ∅ := by
      rw [G.boundary_inter_edgesIn_of_no_cut A K hcut]
      simp only [coset, mem_filter, mem_univ, true_and] at hA
      rw [hA]
      exact Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hT')
    have hconnK : ∀ x ∈ K, ∀ y ∈ K, (G.toSimpleGraph F).Reachable x y := by
      have hiff := (G.reachable_iff_of_no_cut (K := K) (A := A) (F := F) rfl hcut).2
      intro x hx y hy
      rw [← hiff x hx y hy]
      simp only [K, mem_filter, mem_univ, true_and] at hx hy
      exact SimpleGraph.ConnectedComponent.exact (hx.trans hy.symm)
    simp only [validOutPairs, extSet, mem_filter, mem_univ, true_and]
    exact ⟨⟨hKne, hdisj, Finset.inter_subset_right, hbdF, hconnK⟩, hA, rfl, hcut⟩
  · intro c₁ _ c₂ _ heq
    have h1 : (Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = c₁) =
        (Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = c₂) :=
      congrArg Prod.fst heq
    obtain ⟨v, rfl⟩ := c₁.exists_rep
    have hv : v ∈ Finset.univ.filter fun w =>
        (G.toSimpleGraph A).connectedComponentMk w = Quot.mk (G.toSimpleGraph A).Reachable v := by
      simp only [mem_filter, mem_univ, true_and]; rfl
    rw [h1] at hv
    simp only [mem_filter, mem_univ, true_and] at hv
    exact hv
  · intro p hp
    simp only [validOutPairs, extSet, mem_filter, mem_univ, true_and] at hp
    rcases hp with ⟨⟨⟨v₀, hv₀⟩, hdisj, _, _, hconnK⟩, _, hAin, hcut⟩
    let c₀ := (G.toSimpleGraph A).connectedComponentMk v₀
    have hKeq : Finset.univ.filter (fun v => (G.toSimpleGraph A).connectedComponentMk v = c₀) = p.1 := by
      have hreach := G.reachable_iff_of_no_cut hAin hcut
      ext v
      simp only [mem_filter, mem_univ, true_and, c₀]
      constructor
      · intro hmk
        exact hreach.1 v₀ hv₀ v (SimpleGraph.ConnectedComponent.exact hmk.symm)
      · intro hv
        exact SimpleGraph.ConnectedComponent.eq.mpr
          ((hreach.2 v hv v₀ hv₀).mpr (hconnK v hv v₀ hv₀))
    refine ⟨c₀, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, mem_image, not_exists, not_and]
      intro t ht hmk
      have htK : t ∈ p.1 := by
        rw [← hKeq]; simp [hmk]
      exact Finset.disjoint_left.mp hdisj htK ht
    · exact Prod.ext hKeq (by rw [hKeq, hAin])

/-- Universal `T`-disjoint component domination: for every multigraph `G` and every `T ⊆ V`,
`∑_{A ∈ J_T} N_out(A) ≤ ∑_{A ∈ J_∅} N_out(A)`. -/
theorem sum_Nout_le (G : Multigraph V E) (T : Finset V) :
    ∑ A ∈ G.coset T, G.Nout T A ≤ ∑ A ∈ G.coset ∅, G.Nout T A := by
  have hL : ∑ A ∈ G.coset T, G.Nout T A =
      ∑ p ∈ G.validOutPairs T, (G.extSet p.1 p.2 T).card := by
    calc ∑ A ∈ G.coset T, G.Nout T A
        = ∑ A ∈ G.coset T, ((G.validOutPairs T).filter fun p => A ∈ G.extSet p.1 p.2 T).card := by
          apply Finset.sum_congr rfl
          intro A hA
          exact G.Nout_eq_card_validOutPairs T (Finset.Subset.refl T) hA
      _ = ∑ A ∈ G.coset T, ∑ p ∈ G.validOutPairs T, if A ∈ G.extSet p.1 p.2 T then 1 else 0 := by
          apply Finset.sum_congr rfl; intro A _; rw [Finset.card_filter]
      _ = ∑ p ∈ G.validOutPairs T, ∑ A ∈ G.coset T, if A ∈ G.extSet p.1 p.2 T then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ p ∈ G.validOutPairs T, (G.extSet p.1 p.2 T).card := by
          apply Finset.sum_congr rfl
          intro p _
          rw [← Finset.card_filter]
          congr 1; ext A; simp [extSet]
  have hR : ∑ A ∈ G.coset ∅, G.Nout T A =
      ∑ p ∈ G.validOutPairs T, (G.extSet p.1 p.2 ∅).card := by
    calc ∑ A ∈ G.coset ∅, G.Nout T A
        = ∑ A ∈ G.coset ∅, ((G.validOutPairs T).filter fun p => A ∈ G.extSet p.1 p.2 ∅).card := by
          apply Finset.sum_congr rfl
          intro A hA
          exact G.Nout_eq_card_validOutPairs T (Finset.empty_subset T) hA
      _ = ∑ A ∈ G.coset ∅, ∑ p ∈ G.validOutPairs T, if A ∈ G.extSet p.1 p.2 ∅ then 1 else 0 := by
          apply Finset.sum_congr rfl; intro A _; rw [Finset.card_filter]
      _ = ∑ p ∈ G.validOutPairs T, ∑ A ∈ G.coset ∅, if A ∈ G.extSet p.1 p.2 ∅ then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ p ∈ G.validOutPairs T, (G.extSet p.1 p.2 ∅).card := by
          apply Finset.sum_congr rfl
          intro p _
          rw [← Finset.card_filter]
          congr 1; ext A; simp [extSet]
  rw [hL, hR]
  apply Finset.sum_le_sum
  intro p hp
  simp only [validOutPairs, mem_filter, mem_univ, true_and] at hp
  rcases hp with ⟨_, hdisj, hFin, hbd, _⟩
  have hle := G.extSet_card_le (K := p.1) (F := p.2) (T₁ := ∅) (T₂ := T)
    hFin hbd hdisj.symm
  simpa using hle

/-! ### 6. Two-Terminal Coset Domination (`|T| = 2`) -/

lemma NT_eq_one_of_card_two (G : Multigraph V E) {T : Finset V} (hcard : T.card = 2)
    {A : Finset E} (hA : A ∈ G.coset T) : G.NT T A = 1 := by
  obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.mp hcard
  simp only [coset, mem_filter, mem_univ, true_and] at hA
  unfold NT
  let cs := (G.toSimpleGraph A).connectedComponentMk s
  let Vs : Finset V := Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = cs
  have hcut : Disjoint A (G.edgesCut Vs) := by
    rw [Finset.disjoint_left]
    intro e heA hecut
    have hadj : (G.toSimpleGraph A).Adj (G.u e) (G.v e) := ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩
    have hmk : (G.toSimpleGraph A).connectedComponentMk (G.u e) =
        (G.toSimpleGraph A).connectedComponentMk (G.v e) :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    simp only [edgesCut, Vs, mem_filter, mem_univ, true_and] at hecut
    rcases hecut with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hv (hmk ▸ hu)
    · exact hu (hmk.symm ▸ hv)
  have hev := G.even_card_boundary_inter_of_no_cut A Vs hcut
  rw [hA] at hev
  have htVs : t ∈ Vs := by
    by_contra hnt
    have hinter : ({s, t} : Finset V) ∩ Vs = {s} := by
      ext v
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hv⟩
        · rfl
        · exact absurd hv hnt
      · rintro rfl; exact ⟨Or.inl rfl, by simp [Vs, cs]⟩
    rw [hinter, card_singleton] at hev
    exact absurd hev (by decide)
  have hmk : (G.toSimpleGraph A).connectedComponentMk t = cs := by
    simp only [Vs, mem_filter, mem_univ, true_and] at htVs; exact htVs
  have himg : ({s, t} : Finset V).image (G.toSimpleGraph A).connectedComponentMk = {cs} := by
    ext c; simp [cs, hmk]
  rw [himg, card_singleton]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma one_le_NT_of_nonempty (G : Multigraph V E) {T : Finset V} (hT : T.Nonempty) (A : Finset E) :
    1 ≤ G.NT T A :=
  Finset.card_pos.mpr (hT.image (G.toSimpleGraph A).connectedComponentMk)

/-- Two-Terminal Coset Domination (Section 5 path-transfer engine):
for every connected multigraph `G` and every `T ⊆ V` with `|T| = 2`,
`∑_{A ∈ J_T} κ(V, A) ≤ ∑_{A ∈ J_∅} κ(V, A)`. -/
theorem two_terminal_coset_domination (G : Multigraph V E) (hconn : G.Connected)
    {T : Finset V} (hcard : T.card = 2) :
    ∑ A ∈ G.coset T, G.kappa A ≤ ∑ A ∈ G.coset ∅, G.kappa A := by
  have hNT : ∑ A ∈ G.coset T, G.NT T A ≤ ∑ A ∈ G.coset ∅, G.NT T A := by
    have hL : ∑ A ∈ G.coset T, G.NT T A = (G.coset T).card := by
      calc ∑ A ∈ G.coset T, G.NT T A
          = ∑ A ∈ G.coset T, 1 := Finset.sum_congr rfl fun A hA => G.NT_eq_one_of_card_two hcard hA
        _ = (G.coset T).card := by simp
    have hR : (G.coset ∅).card ≤ ∑ A ∈ G.coset ∅, G.NT T A := by
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      calc (G.coset ∅).card
          = ∑ _A ∈ G.coset ∅, 1 := by simp
        _ ≤ ∑ A ∈ G.coset ∅, G.NT T A := Finset.sum_le_sum fun A _ => G.one_le_NT_of_nonempty hne A
    have hceq : (G.coset T).card = (G.coset ∅).card :=
      G.coset_card_eq hconn (by rw [hcard]; exact ⟨1, rfl⟩)
    omega
  have hNout := G.sum_Nout_le T
  calc ∑ A ∈ G.coset T, G.kappa A
      = ∑ A ∈ G.coset T, (G.Nout T A + G.NT T A) :=
        Finset.sum_congr rfl fun A _ => G.kappa_eq_Nout_add_NT T A
    _ = ∑ A ∈ G.coset T, G.Nout T A + ∑ A ∈ G.coset T, G.NT T A := Finset.sum_add_distrib
    _ ≤ ∑ A ∈ G.coset ∅, G.Nout T A + ∑ A ∈ G.coset ∅, G.NT T A := Nat.add_le_add hNout hNT
    _ = ∑ A ∈ G.coset ∅, (G.Nout T A + G.NT T A) := Finset.sum_add_distrib.symm
    _ = ∑ A ∈ G.coset ∅, G.kappa A :=
        Finset.sum_congr rfl fun A _ => (G.kappa_eq_Nout_add_NT T A).symm

/-! ### 7. Two-Block Peeling Inequality & Four-Terminal Coset Domination (Target L1) -/

/-- Event that no connected component of `(V, A)` meets both `B₁` and `B₂`. -/
def sep (G : Multigraph V E) (B₁ B₂ : Finset V) (A : Finset E) : Prop :=
  ∀ x ∈ B₁, ∀ y ∈ B₂, ¬ (G.toSimpleGraph A).Reachable x y

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma sep_comm (G : Multigraph V E) (B₁ B₂ : Finset V) (A : Finset E) :
    G.sep B₁ B₂ A ↔ G.sep B₂ B₁ A := by
  constructor <;> intro h x hx y hy hr <;> exact h y hy x hx hr.symm

/-- Valid `(K, F)` pairs for one peeling step: `K` is the union of components meeting `B₁`
(disjoint from `B₂`), and `F ⊆ edgesIn K` has boundary `T₁` and connects every vertex of `K`
to `B₁`. -/
noncomputable def validPeelPairs (G : Multigraph V E) (B₁ B₂ T₁ : Finset V) :
    Finset (Finset V × Finset E) :=
  Finset.univ.filter fun p =>
    B₁ ⊆ p.1 ∧ Disjoint p.1 B₂ ∧ p.2 ⊆ G.edgesIn p.1 ∧ G.boundary p.2 = T₁ ∧
      ∀ v ∈ p.1, ∃ x ∈ B₁, (G.toSimpleGraph p.2).Reachable x v

/-- Single peeling step: for disjoint `B₁, B₂` and `T₁ ⊆ B₁`,
`#{A ∈ J_{T₁ ∪ B₂} : sep(B₁, B₂; A)} ≤ #{A ∈ J_{T₁} : sep(B₁, B₂; A)}`. -/
lemma peel_step (G : Multigraph V E) {B₁ B₂ T₁ : Finset V}
    (_hdisj : Disjoint B₁ B₂) (hT₁ : T₁ ⊆ B₁) :
    ((G.coset (T₁ ∪ B₂)).filter fun A => G.sep B₁ B₂ A).card ≤
      ((G.coset T₁).filter fun A => G.sep B₁ B₂ A).card := by
  have hdecomp : ∀ (T₂ : Finset V), T₂ ⊆ B₂ →
      ((G.coset (T₁ ∪ T₂)).filter fun A => G.sep B₁ B₂ A).card =
        ∑ p ∈ G.validPeelPairs B₁ B₂ T₁, (G.extSet p.1 p.2 (T₁ ∪ T₂)).card := by
    intro T₂ hT₂
    have hbij : ∀ A ∈ (G.coset (T₁ ∪ T₂)).filter (fun A => G.sep B₁ B₂ A),
        ∃! p ∈ G.validPeelPairs B₁ B₂ T₁, A ∈ G.extSet p.1 p.2 (T₁ ∪ T₂) := by
      intro A hA
      simp only [mem_filter] at hA
      rcases hA with ⟨hAcos, hAsep⟩
      let K : Finset V := Finset.univ.filter fun v => ∃ x ∈ B₁, (G.toSimpleGraph A).Reachable x v
      let F : Finset E := A ∩ G.edgesIn K
      have hB₁K : B₁ ⊆ K := fun x hx => by
        simp only [K, mem_filter, mem_univ, true_and]
        exact ⟨x, hx, SimpleGraph.Reachable.refl _⟩
      have hKB₂ : Disjoint K B₂ := by
        rw [Finset.disjoint_left]
        intro v hvK hvB₂
        simp only [K, mem_filter, mem_univ, true_and] at hvK
        obtain ⟨x, hx, hr⟩ := hvK
        exact hAsep x hx v hvB₂ hr
      have hcut : Disjoint A (G.edgesCut K) := by
        rw [Finset.disjoint_left]
        intro e heA hecut
        have hadj : (G.toSimpleGraph A).Adj (G.u e) (G.v e) := ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩
        simp only [edgesCut, K, mem_filter, mem_univ, true_and] at hecut
        rcases hecut with ⟨⟨x, hx, hr⟩, hnv⟩ | ⟨hnu, ⟨x, hx, hr⟩⟩
        · exact hnv ⟨x, hx, hr.trans hadj.reachable⟩
        · exact hnu ⟨x, hx, hr.trans hadj.symm.reachable⟩
      have hbdF : G.boundary F = T₁ := by
        rw [G.boundary_inter_edgesIn_of_no_cut A K hcut]
        simp only [coset, mem_filter, mem_univ, true_and] at hAcos
        rw [hAcos]
        ext v
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h1 | h2, hvK⟩
          · exact h1
          · exact absurd (hT₂ h2) (Finset.disjoint_left.mp hKB₂ hvK)
        · intro hv1; exact ⟨Or.inl hv1, hB₁K (hT₁ hv1)⟩
      have hreachF : ∀ v ∈ K, ∃ x ∈ B₁, (G.toSimpleGraph F).Reachable x v := by
        have hiff := (G.reachable_iff_of_no_cut (K := K) (A := A) (F := F) rfl hcut).2
        intro v hvK
        simp only [K, mem_filter, mem_univ, true_and] at hvK
        obtain ⟨x, hx, hr⟩ := hvK
        exact ⟨x, hx, (hiff x (hB₁K hx) v (by simp [K]; exact ⟨x, hx, hr⟩)).mp hr⟩
      refine ⟨(K, F), ⟨?_, ?_⟩, ?_⟩
      · simp only [validPeelPairs, mem_filter, mem_univ, true_and]
        exact ⟨hB₁K, hKB₂, Finset.inter_subset_right, hbdF, hreachF⟩
      · simp only [extSet, mem_filter]
        exact ⟨hAcos, rfl, hcut⟩
      · rintro ⟨K', F'⟩ ⟨hp', hext'⟩
        simp only [validPeelPairs, mem_filter, mem_univ, true_and] at hp'
        rcases hp' with ⟨hB₁K', _, _, _, hreachF'⟩
        simp only [extSet, mem_filter] at hext'
        have hreach' := G.reachable_iff_of_no_cut hext'.2.1 hext'.2.2
        have hKeq : K' = K := by
          ext v
          simp only [K, mem_filter, mem_univ, true_and]
          constructor
          · intro hv
            obtain ⟨x, hx, hrF'⟩ := hreachF' v hv
            exact ⟨x, hx, (hreach'.2 x (hB₁K' hx) v hv).mpr hrF'⟩
          · rintro ⟨x, hx, hrA⟩
            exact hreach'.1 x (hB₁K' hx) v hrA
        have hFeq : F' = F := by
          rw [← hext'.2.1, hKeq]
        exact Prod.ext hKeq hFeq
    have hsub : ∀ p ∈ G.validPeelPairs B₁ B₂ T₁, ∀ A ∈ G.extSet p.1 p.2 (T₁ ∪ T₂),
        A ∈ G.coset (T₁ ∪ T₂) ∧ G.sep B₁ B₂ A := by
      intro p hp A hA
      simp only [validPeelPairs, mem_filter, mem_univ, true_and] at hp
      simp only [extSet, mem_filter] at hA
      refine ⟨hA.1, ?_⟩
      intro x hx y hy hr
      have hyK := (G.reachable_iff_of_no_cut hA.2.1 hA.2.2).1 x (hp.1 hx) y hr
      exact Finset.disjoint_left.mp hp.2.1 hyK hy
    calc ((G.coset (T₁ ∪ T₂)).filter fun A => G.sep B₁ B₂ A).card
        = ∑ A ∈ (G.coset (T₁ ∪ T₂)).filter (fun A => G.sep B₁ B₂ A), 1 := by simp
      _ = ∑ A ∈ (G.coset (T₁ ∪ T₂)).filter (fun A => G.sep B₁ B₂ A),
            ∑ p ∈ G.validPeelPairs B₁ B₂ T₁, if A ∈ G.extSet p.1 p.2 (T₁ ∪ T₂) then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro A hA
          obtain ⟨p₀, ⟨hp₀, hA₀⟩, huniq⟩ := hbij A hA
          rw [Finset.sum_eq_single p₀]
          · simp [hA₀]
          · intro p hp hne
            have : A ∉ G.extSet p.1 p.2 (T₁ ∪ T₂) := fun h => hne (huniq p ⟨hp, h⟩)
            simp [this]
          · intro h; exact absurd hp₀ h
      _ = ∑ p ∈ G.validPeelPairs B₁ B₂ T₁,
            ∑ A ∈ (G.coset (T₁ ∪ T₂)).filter (fun A => G.sep B₁ B₂ A),
              if A ∈ G.extSet p.1 p.2 (T₁ ∪ T₂) then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ G.validPeelPairs B₁ B₂ T₁, (G.extSet p.1 p.2 (T₁ ∪ T₂)).card := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [← Finset.card_filter]
          congr 1; ext A
          simp only [mem_filter, and_iff_right_iff_imp]
          exact hsub p hp A
  rw [hdecomp B₂ (Finset.Subset.refl B₂)]
  have h0 := hdecomp ∅ (Finset.empty_subset B₂)
  rw [Finset.union_empty] at h0
  rw [h0]
  apply Finset.sum_le_sum
  intro p hp
  simp only [validPeelPairs, mem_filter, mem_univ, true_and] at hp
  rcases hp with ⟨_, hdisj, hFin, hbd, _⟩
  exact G.extSet_card_le hFin hbd hdisj.symm

/-- Universal Two-Block Peeling Domination:
for any disjoint `B₁, B₂ ⊆ V`,
`#{A ∈ J_{B₁ ∪ B₂} : sep(B₁, B₂; A)} ≤ #{A ∈ J_∅ : sep(B₁, B₂; A)}`. -/
theorem two_block_peel (G : Multigraph V E) {B₁ B₂ : Finset V} (hdisj : Disjoint B₁ B₂) :
    ((G.coset (B₁ ∪ B₂)).filter fun A => G.sep B₁ B₂ A).card ≤
      ((G.coset ∅).filter fun A => G.sep B₁ B₂ A).card := by
  have h1 := G.peel_step hdisj (Finset.Subset.refl B₁)
  have h2 := G.peel_step (T₁ := ∅) hdisj.symm (Finset.empty_subset B₂)
  rw [Finset.empty_union] at h2
  have hcomm1 : (G.coset B₁).filter (fun A => G.sep B₁ B₂ A) =
      (G.coset B₁).filter (fun A => G.sep B₂ B₁ A) := by
    ext A; simp [sep_comm]
  have hcomm2 : (G.coset ∅).filter (fun A => G.sep B₁ B₂ A) =
      (G.coset ∅).filter (fun A => G.sep B₂ B₁ A) := by
    ext A; simp [sep_comm]
  rw [hcomm1] at h1
  rw [hcomm2]
  exact h1.trans h2

/-! ### 8. Pure 4-Element Partition Combinatorics & Target L1 (`|T| = 4`) -/

/-- For any 4 labels `x₁, x₂, x₃, x₄`, the number of distinct labels minus 1 is always
at least the number of the 3 pair-partitions separating them. -/
lemma four_elem_partition_ge {α : Type*} [DecidableEq α] (x₁ x₂ x₃ x₄ : α) :
    1 + (if x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ then 1 else 0) +
        (if x₁ ≠ x₂ ∧ x₁ ≠ x₄ ∧ x₃ ≠ x₂ ∧ x₃ ≠ x₄ then 1 else 0) +
        (if x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₄ ≠ x₂ ∧ x₄ ≠ x₃ then 1 else 0) ≤
      ({x₁, x₂, x₃, x₄} : Finset α).card := by
  by_cases h12 : x₁ = x₂ <;> by_cases h13 : x₁ = x₃ <;> by_cases h14 : x₁ = x₄ <;>
    by_cases h23 : x₂ = x₃ <;> by_cases h24 : x₂ = x₄ <;> by_cases h34 : x₃ = x₄
  all_goals
    try subst h12
    try subst h13
    try subst h14
    try subst h23
    try subst h24
    try subst h34
    simp_all [Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals split_ifs <;> omega

/-- When every element of `{x₁, x₂, x₃, x₄}` has a twin among the other three (as forced by
component handshaking in `J_T`), the inequality is an exact equality. -/
lemma four_elem_partition_eq {α : Type*} [DecidableEq α] (x₁ x₂ x₃ x₄ : α)
    (h1 : x₁ = x₂ ∨ x₁ = x₃ ∨ x₁ = x₄)
    (h2 : x₂ = x₁ ∨ x₂ = x₃ ∨ x₂ = x₄)
    (h3 : x₃ = x₁ ∨ x₃ = x₂ ∨ x₃ = x₄)
    (h4 : x₄ = x₁ ∨ x₄ = x₂ ∨ x₄ = x₃) :
    ({x₁, x₂, x₃, x₄} : Finset α).card =
      1 + (if x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ then 1 else 0) +
          (if x₁ ≠ x₂ ∧ x₁ ≠ x₄ ∧ x₃ ≠ x₂ ∧ x₃ ≠ x₄ then 1 else 0) +
          (if x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₄ ≠ x₂ ∧ x₄ ≠ x₃ then 1 else 0) := by
  by_cases h12 : x₁ = x₂ <;> by_cases h13 : x₁ = x₃ <;> by_cases h14 : x₁ = x₄ <;>
    by_cases h23 : x₂ = x₃ <;> by_cases h24 : x₂ = x₄ <;> by_cases h34 : x₃ = x₄
  all_goals
    try subst h12
    try subst h13
    try subst h14
    try subst h23
    try subst h24
    try subst h34
    simp_all [Finset.card_insert_of_notMem, Finset.card_singleton]

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma sep_pair_iff (G : Multigraph V E) (a b c d : V) (A : Finset E) :
    G.sep {a, b} {c, d} A ↔
      let mk := (G.toSimpleGraph A).connectedComponentMk
      mk a ≠ mk c ∧ mk a ≠ mk d ∧ mk b ≠ mk c ∧ mk b ≠ mk d := by
  simp only [sep, mem_insert, mem_singleton, ne_eq, SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro h
    exact ⟨h a (Or.inl rfl) c (Or.inl rfl), h a (Or.inl rfl) d (Or.inr rfl),
           h b (Or.inr rfl) c (Or.inl rfl), h b (Or.inr rfl) d (Or.inr rfl)⟩
  · rintro ⟨h1, h2, h3, h4⟩ x (rfl | rfl) y (rfl | rfl)
    · exact h1
    · exact h2
    · exact h3
    · exact h4

lemma twin_in_four_terminal (G : Multigraph V E) {t₁ t₂ t₃ t₄ : V}
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h14 : t₁ ≠ t₄)
    {A : Finset E} (hA : A ∈ G.coset {t₁, t₂, t₃, t₄}) :
    (G.toSimpleGraph A).connectedComponentMk t₁ = (G.toSimpleGraph A).connectedComponentMk t₂ ∨
    (G.toSimpleGraph A).connectedComponentMk t₁ = (G.toSimpleGraph A).connectedComponentMk t₃ ∨
    (G.toSimpleGraph A).connectedComponentMk t₁ = (G.toSimpleGraph A).connectedComponentMk t₄ := by
  simp only [coset, mem_filter, mem_univ, true_and] at hA
  by_contra hnot
  push Not at hnot
  let c₁ := (G.toSimpleGraph A).connectedComponentMk t₁
  let V₁ : Finset V := Finset.univ.filter fun v => (G.toSimpleGraph A).connectedComponentMk v = c₁
  have hcut : Disjoint A (G.edgesCut V₁) := by
    rw [Finset.disjoint_left]
    intro e heA hecut
    have hadj : (G.toSimpleGraph A).Adj (G.u e) (G.v e) := ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩
    have hmk : (G.toSimpleGraph A).connectedComponentMk (G.u e) =
        (G.toSimpleGraph A).connectedComponentMk (G.v e) :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    simp only [edgesCut, V₁, mem_filter, mem_univ, true_and] at hecut
    rcases hecut with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hv (hmk ▸ hu)
    · exact hu (hmk.symm ▸ hv)
  have hev := G.even_card_boundary_inter_of_no_cut A V₁ hcut
  rw [hA] at hev
  have hinter : ({t₁, t₂, t₃, t₄} : Finset V) ∩ V₁ = {t₁} := by
    ext v
    simp only [V₁, c₁, mem_inter, mem_insert, mem_singleton, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
      · rfl
      · exact absurd hv.symm hnot.1
      · exact absurd hv.symm hnot.2.1
      · exact absurd hv.symm hnot.2.2
    · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
  rw [hinter, card_singleton] at hev
  exact absurd hev (by decide)

lemma four_terminal_coset_domination_explicit (G : Multigraph V E) (hconn : G.Connected)
    {t₁ t₂ t₃ t₄ : V} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h14 : t₁ ≠ t₄)
    (h23 : t₂ ≠ t₃) (h24 : t₂ ≠ t₄) (h34 : t₃ ≠ t₄) :
    ∑ A ∈ G.coset {t₁, t₂, t₃, t₄}, G.kappa A ≤ ∑ A ∈ G.coset ∅, G.kappa A := by
  let T : Finset V := {t₁, t₂, t₃, t₄}
  have hcard : T.card = 4 := by
    simp [T, Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
  have hdisj1 : Disjoint ({t₁, t₂} : Finset V) {t₃, t₄} := by
    simp [Finset.disjoint_left, h13, h14, h23, h24]
  have hdisj2 : Disjoint ({t₁, t₃} : Finset V) {t₂, t₄} := by
    simp [Finset.disjoint_left, h12, h14, h23.symm, h34]
  have hdisj3 : Disjoint ({t₁, t₄} : Finset V) {t₂, t₃} := by
    simp [Finset.disjoint_left, h12, h13, h24.symm, h34.symm]
  have hunion1 : ({t₁, t₂} : Finset V) ∪ {t₃, t₄} = T := by
    ext v; simp only [T, mem_union, mem_insert, mem_singleton]; grind
  have hunion2 : ({t₁, t₃} : Finset V) ∪ {t₂, t₄} = T := by
    ext v; simp only [T, mem_union, mem_insert, mem_singleton]; grind
  have hunion3 : ({t₁, t₄} : Finset V) ∪ {t₂, t₃} = T := by
    ext v; simp only [T, mem_union, mem_insert, mem_singleton]; grind
  have hp1 := G.two_block_peel hdisj1; rw [hunion1] at hp1
  have hp2 := G.two_block_peel hdisj2; rw [hunion2] at hp2
  have hp3 := G.two_block_peel hdisj3; rw [hunion3] at hp3
  have hNT_T : ∀ A ∈ G.coset T,
      G.NT T A =
        1 + (if G.sep {t₁, t₂} {t₃, t₄} A then 1 else 0) +
            (if G.sep {t₁, t₃} {t₂, t₄} A then 1 else 0) +
            (if G.sep {t₁, t₄} {t₂, t₃} A then 1 else 0) := by
    intro A hA
    have htw1 := G.twin_in_four_terminal h12 h13 h14 hA
    have hA2 : A ∈ G.coset {t₂, t₁, t₃, t₄} := by
      have : ({t₂, t₁, t₃, t₄} : Finset V) = T := by
        ext v; simp only [T, mem_insert, mem_singleton]; grind
      rwa [this]
    have htw2 := G.twin_in_four_terminal h12.symm h23 h24 hA2
    have hA3 : A ∈ G.coset {t₃, t₁, t₂, t₄} := by
      have : ({t₃, t₁, t₂, t₄} : Finset V) = T := by
        ext v; simp only [T, mem_insert, mem_singleton]; grind
      rwa [this]
    have htw3 := G.twin_in_four_terminal h13.symm h23.symm h34 hA3
    have hA4 : A ∈ G.coset {t₄, t₁, t₂, t₃} := by
      have : ({t₄, t₁, t₂, t₃} : Finset V) = T := by
        ext v; simp only [T, mem_insert, mem_singleton]; grind
      rwa [this]
    have htw4 := G.twin_in_four_terminal h14.symm h24.symm h34.symm hA4
    unfold NT
    have himg : T.image (G.toSimpleGraph A).connectedComponentMk =
        {(G.toSimpleGraph A).connectedComponentMk t₁, (G.toSimpleGraph A).connectedComponentMk t₂,
         (G.toSimpleGraph A).connectedComponentMk t₃, (G.toSimpleGraph A).connectedComponentMk t₄} := by
      simp [T, Finset.image_insert]
    rw [himg, sep_pair_iff, sep_pair_iff, sep_pair_iff]
    convert four_elem_partition_eq _ _ _ _ htw1 htw2 htw3 htw4
  have hNT_0 : ∀ A : Finset E,
      1 + (if G.sep {t₁, t₂} {t₃, t₄} A then 1 else 0) +
          (if G.sep {t₁, t₃} {t₂, t₄} A then 1 else 0) +
          (if G.sep {t₁, t₄} {t₂, t₃} A then 1 else 0) ≤
        G.NT T A := by
    intro A
    unfold NT
    have himg : T.image (G.toSimpleGraph A).connectedComponentMk =
        {(G.toSimpleGraph A).connectedComponentMk t₁, (G.toSimpleGraph A).connectedComponentMk t₂,
         (G.toSimpleGraph A).connectedComponentMk t₃, (G.toSimpleGraph A).connectedComponentMk t₄} := by
      simp [T, Finset.image_insert]
    rw [himg, sep_pair_iff, sep_pair_iff, sep_pair_iff]
    convert four_elem_partition_ge _ _ _ _
  have hNT : ∑ A ∈ G.coset T, G.NT T A ≤ ∑ A ∈ G.coset ∅, G.NT T A := by
    have hL : ∑ A ∈ G.coset T, G.NT T A =
        (G.coset T).card +
        ((G.coset T).filter fun A => G.sep {t₁, t₂} {t₃, t₄} A).card +
        ((G.coset T).filter fun A => G.sep {t₁, t₃} {t₂, t₄} A).card +
        ((G.coset T).filter fun A => G.sep {t₁, t₄} {t₂, t₃} A).card := by
      calc ∑ A ∈ G.coset T, G.NT T A
          = ∑ A ∈ G.coset T,
              (1 + (if G.sep {t₁, t₂} {t₃, t₄} A then 1 else 0) +
                   (if G.sep {t₁, t₃} {t₂, t₄} A then 1 else 0) +
                   (if G.sep {t₁, t₄} {t₂, t₃} A then 1 else 0)) :=
            Finset.sum_congr rfl hNT_T
        _ = (∑ _A ∈ G.coset T, 1) +
            (∑ A ∈ G.coset T, if G.sep {t₁, t₂} {t₃, t₄} A then 1 else 0) +
            (∑ A ∈ G.coset T, if G.sep {t₁, t₃} {t₂, t₄} A then 1 else 0) +
            (∑ A ∈ G.coset T, if G.sep {t₁, t₄} {t₂, t₃} A then 1 else 0) := by
            simp only [Finset.sum_add_distrib]
        _ = _ := by
            simp only [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
    have hR : (G.coset ∅).card +
        ((G.coset ∅).filter fun A => G.sep {t₁, t₂} {t₃, t₄} A).card +
        ((G.coset ∅).filter fun A => G.sep {t₁, t₃} {t₂, t₄} A).card +
        ((G.coset ∅).filter fun A => G.sep {t₁, t₄} {t₂, t₃} A).card ≤
        ∑ A ∈ G.coset ∅, G.NT T A := by
      calc (G.coset ∅).card +
            ((G.coset ∅).filter fun A => G.sep {t₁, t₂} {t₃, t₄} A).card +
            ((G.coset ∅).filter fun A => G.sep {t₁, t₃} {t₂, t₄} A).card +
            ((G.coset ∅).filter fun A => G.sep {t₁, t₄} {t₂, t₃} A).card
          = (∑ _A ∈ G.coset ∅, 1) +
            (∑ A ∈ G.coset ∅, if G.sep {t₁, t₂} {t₃, t₄} A then 1 else 0) +
            (∑ A ∈ G.coset ∅, if G.sep {t₁, t₃} {t₂, t₄} A then 1 else 0) +
            (∑ A ∈ G.coset ∅, if G.sep {t₁, t₄} {t₂, t₃} A then 1 else 0) := by
            simp only [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
        _ = ∑ A ∈ G.coset ∅,
              (1 + (if G.sep {t₁, t₂} {t₃, t₄} A then 1 else 0) +
                   (if G.sep {t₁, t₃} {t₂, t₄} A then 1 else 0) +
                   (if G.sep {t₁, t₄} {t₂, t₃} A then 1 else 0)) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ ∑ A ∈ G.coset ∅, G.NT T A :=
            Finset.sum_le_sum fun A _ => hNT_0 A
    have hceq : (G.coset T).card = (G.coset ∅).card :=
      G.coset_card_eq hconn (by rw [hcard]; exact ⟨2, rfl⟩)
    omega
  have hNout := G.sum_Nout_le T
  calc ∑ A ∈ G.coset T, G.kappa A
      = ∑ A ∈ G.coset T, (G.Nout T A + G.NT T A) :=
        Finset.sum_congr rfl fun A _ => G.kappa_eq_Nout_add_NT T A
    _ = ∑ A ∈ G.coset T, G.Nout T A + ∑ A ∈ G.coset T, G.NT T A := Finset.sum_add_distrib
    _ ≤ ∑ A ∈ G.coset ∅, G.Nout T A + ∑ A ∈ G.coset ∅, G.NT T A := Nat.add_le_add hNout hNT
    _ = ∑ A ∈ G.coset ∅, (G.Nout T A + G.NT T A) := Finset.sum_add_distrib.symm
    _ = ∑ A ∈ G.coset ∅, G.kappa A :=
        Finset.sum_congr rfl fun A _ => (G.kappa_eq_Nout_add_NT T A).symm

/-- Four-Terminal Coset Domination:
for every finite connected undirected loopless labelled multigraph `G` and every
`T ⊆ V` with `|T| = 4`,
`∑_{A ∈ J_T} κ(V, A) ≤ ∑_{A ∈ J_∅} κ(V, A)`. -/
theorem four_terminal_coset_domination (G : Multigraph V E) (hconn : G.Connected)
    {T : Finset V} (hcard : T.card = 4) :
    ∑ A ∈ G.coset T, G.kappa A ≤ ∑ A ∈ G.coset ∅, G.kappa A := by
  obtain ⟨t₁, ht₁, hcard3⟩ : ∃ t₁ ∈ T, (T.erase t₁).card = 3 := by
    obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    exact ⟨t₁, ht₁, by rw [Finset.card_erase_of_mem ht₁, hcard]⟩
  obtain ⟨t₂, ht₂, hcard2⟩ : ∃ t₂ ∈ T.erase t₁, ((T.erase t₁).erase t₂).card = 2 := by
    obtain ⟨t₂, ht₂⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase t₁).card)
    exact ⟨t₂, ht₂, by rw [Finset.card_erase_of_mem ht₂, hcard3]⟩
  obtain ⟨t₃, t₄, h34, hrem⟩ := Finset.card_eq_two.mp hcard2
  have h12 : t₁ ≠ t₂ := (Finset.mem_erase.mp ht₂).1.symm
  have ht₃_in : t₃ ∈ (T.erase t₁).erase t₂ := by rw [hrem]; simp
  have ht₄_in : t₄ ∈ (T.erase t₁).erase t₂ := by rw [hrem]; simp
  have h23 : t₂ ≠ t₃ := (Finset.mem_erase.mp ht₃_in).1.symm
  have h13 : t₁ ≠ t₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht₃_in).2).1.symm
  have h24 : t₂ ≠ t₄ := (Finset.mem_erase.mp ht₄_in).1.symm
  have h14 : t₁ ≠ t₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht₄_in).2).1.symm
  have hTeq : T = {t₁, t₂, t₃, t₄} := by
    have hstep1 : insert t₂ ((T.erase t₁).erase t₂) = T.erase t₁ := Finset.insert_erase ht₂
    have hstep2 : insert t₁ (T.erase t₁) = T := Finset.insert_erase ht₁
    rw [← hstep2, ← hstep1, hrem]
  rw [hTeq]
  exact G.four_terminal_coset_domination_explicit hconn h12 h13 h14 h23 h24 h34

/-- **Unified Target L1 Declaration (Palomar-ready):**
For every finite connected undirected loopless labelled multigraph `G = (V, E)` and every
even-cardinality terminal set `T ⊆ V` with `|T| ≤ 4`:
1. Equal coset cardinality: `|J_T| = |J_∅|`;
2. Component-sum domination: `∑_{A ∈ J_T} κ(V, A) ≤ ∑_{A ∈ J_∅} κ(V, A)`. -/
theorem coset_domination_le_four (G : Multigraph V E) (hconn : G.Connected)
    {T : Finset V} (heven : Even T.card) (hle : T.card ≤ 4) :
    (G.coset T).card = (G.coset ∅).card ∧
      ∑ A ∈ G.coset T, G.kappa A ≤ ∑ A ∈ G.coset ∅, G.kappa A := by
  refine ⟨G.coset_card_eq hconn heven, ?_⟩
  rcases heven with ⟨k, hk⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hT0]
  · exact G.two_terminal_coset_domination hconn (by omega)
  · exact G.four_terminal_coset_domination hconn (by omega)

/-! ### 9. Isolated-Vertex Sanity Check -/

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- Isolated vertices are faithfully counted: `κ(V, ∅) = |V|`. -/
theorem kappa_empty (G : Multigraph V E) : G.kappa ∅ = Fintype.card V := by
  unfold kappa
  symm
  apply Fintype.card_congr
  refine Equiv.ofBijective (fun v => (G.toSimpleGraph ∅).connectedComponentMk v) ⟨?_, ?_⟩
  · intro x y h
    have hr : (G.toSimpleGraph ∅).Reachable x y := SimpleGraph.ConnectedComponent.exact h
    obtain ⟨w⟩ := hr
    cases w with
    | nil => rfl
    | cons hadj _ => rcases hadj with ⟨_, he, _⟩; exact absurd he (Finset.notMem_empty _)
  · intro c
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨v, rfl⟩

end Theory

end Multigraph
end CubicTSP.Coset
