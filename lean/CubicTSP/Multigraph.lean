module
public import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Finset
open scoped BigOperators Classical

namespace CubicTSP

/-! # Finite Probability Laws and Labelled Loopless Multigraphs -/

/-- A finitely supported probability distribution on `α`. -/
structure Law (α : Type*) where
  support : Finset α
  w : α → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a ∈ support, w a = 1

namespace Law

variable {α β : Type*} (p : Law α)

def avg (f : α → ℝ) : ℝ := ∑ a ∈ p.support, p.w a * f a

@[simp] theorem avg_const (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, p.total, one_mul]

theorem avg_mono {f g : α → ℝ} (h : ∀ a ∈ p.support, f a ≤ g a) : p.avg f ≤ p.avg g :=
  sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (p.nn a)

theorem avg_add (f g : α → ℝ) :
    p.avg (fun a => f a + g a) = p.avg f + p.avg g := by
  simp [avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : α → ℝ) :
    p.avg (fun a => f a - g a) = p.avg f - p.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (c : ℝ) (f : α → ℝ) :
    p.avg (fun a => c * f a) = c * p.avg f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem avg_sum (s : Finset β) (f : α → β → ℝ) :
    p.avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, p.avg (fun a => f a i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem some_le (f : α → ℝ) : ∃ a ∈ p.support, f a ≤ p.avg f := by
  by_contra! h
  have hex : ∃ a ∈ p.support, 0 < p.w a := by
    by_contra! hn
    have := sum_nonpos hn
    linarith [p.total]
  obtain ⟨i, hi, hp⟩ := hex
  have hlt : p.avg (fun _ => p.avg f) < p.avg f :=
    sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left (h a ha).le (p.nn a))
      ⟨i, hi, mul_lt_mul_of_pos_left (h i hi) hp⟩
  rw [p.avg_const] at hlt
  exact lt_irrefl _ hlt

/-- Uniform probability law on a nonempty finite set. -/
def uniform (S : Finset α) (hS : S.Nonempty) : Law α where
  support := S
  w := fun _ => (S.card : ℝ)⁻¹
  nn := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    simp [hpos]

theorem uniform_avg (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    (uniform S hS).avg f = (∑ a ∈ S, f a) / (S.card : ℝ) := by
  simp [uniform, avg, ← mul_sum, div_eq_inv_mul]

/-- Pushforward of a finite law along a map `φ : α → β`. -/
def map [DecidableEq β] (φ : α → β) : Law β where
  support := p.support.image φ
  w := fun b => ∑ a ∈ p.support.filter (fun a => φ a = b), p.w a
  nn := fun _ => sum_nonneg fun a _ => p.nn a
  total := by
    rw [sum_fiberwise_of_maps_to (g := φ) (fun a ha => mem_image_of_mem φ ha)]
    exact p.total

theorem map_avg [DecidableEq β] (φ : α → β) (f : β → ℝ) :
    (p.map φ).avg f = p.avg (fun a => f (φ a)) := by
  unfold map avg
  simp only [sum_mul]
  rw [← sum_fiberwise_of_maps_to (g := φ) (fun a ha => mem_image_of_mem φ ha)]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a ha => ?_
  rw [(mem_filter.mp ha).2]

end Law

/-! ## Labelled Loopless Multigraphs -/

/-- A finite undirected loopless labelled multigraph. Parallel edges are distinct
elements of `E` with the same unordered pair of endpoints; orientation (`a`, `b`)
is purely bookkeeping. -/
structure Multigraph (V E : Type*) where
  a : E → V
  b : E → V
  loopless : ∀ e, a e ≠ b e

namespace Multigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E)

def Proper (S : Finset V) : Prop := S.Nonempty ∧ S ≠ Finset.univ

def cut (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => ¬(G.a e ∈ S ↔ G.b e ∈ S)

def inside (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => G.a e ∈ S ∧ G.b e ∈ S

def starAt (v : V) : Finset E := G.cut {v}

def deg (v : V) : ℕ := (G.starAt v).card

def wdeg (x : E → ℝ) (v : V) : ℝ := ∑ e ∈ G.starAt v, x e

def Cubic : Prop := ∀ v : V, G.deg v = 3

def Quartic : Prop := ∀ v : V, G.deg v = 4

def KEdgeConnected (k : ℕ) : Prop := ∀ S : Finset V, Proper S → k ≤ (G.cut S).card

def Simple : Prop :=
  ∀ e₁ e₂ : E, ({G.a e₁, G.b e₁} : Finset V) = {G.a e₂, G.b e₂} → e₁ = e₂

/-- Cut characterization of a connected spanning Eulerian multiset of edges. -/
def Tour (W : E → ℕ) : Prop :=
  ∀ S : Finset V, Proper S → 0 < ∑ e ∈ G.cut S, W e ∧ Even (∑ e ∈ G.cut S, W e)

/-- A tour with every edge multiplicity in `{0, 1, 2}`. -/
def TourBounded (W : E → ℕ) : Prop := G.Tour W ∧ ∀ e : E, W e ≤ 2

omit [Fintype V] [DecidableEq E] in
theorem mem_starAt (v : V) (e : E) : e ∈ G.starAt v ↔ G.a e = v ∨ G.b e = v := by
  simp only [starAt, cut, mem_filter, mem_univ, true_and, mem_singleton]
  have hl := G.loopless e
  grind

omit [DecidableEq E] in
theorem cut_compl (S : Finset V) : G.cut Sᶜ = G.cut S := by
  ext e
  simp only [cut, mem_filter, mem_univ, true_and, mem_compl]
  tauto

omit [Fintype V] [DecidableEq E] in
theorem cut_empty : G.cut ∅ = ∅ := by
  ext e; simp [cut]

omit [DecidableEq E] in
theorem cut_univ : G.cut Finset.univ = ∅ := by
  ext e; simp [cut]

omit [Fintype V] [DecidableEq E] in
theorem handshake_real (S : Finset V) (x : E → ℝ) :
    ∑ v ∈ S, G.wdeg x v = 2 * (∑ e ∈ G.inside S, x e) + ∑ e ∈ G.cut S, x e := by
  unfold wdeg starAt inside cut
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have hl := G.loopless e
  have hstep (v : V) :
      (if ¬(G.a e ∈ ({v} : Finset V) ↔ G.b e ∈ ({v} : Finset V)) then x e else 0) =
      (if G.a e = v then x e else 0) + (if G.b e = v then x e else 0) := by
    simp only [mem_singleton]
    split_ifs <;> grind
  simp_rw [hstep, sum_add_distrib, sum_ite_eq]
  split_ifs <;> grind

omit [Fintype V] [DecidableEq E] in
theorem handshake_nat (S : Finset V) (w : E → ℕ) :
    ∑ v ∈ S, ∑ e ∈ G.starAt v, w e =
      2 * (∑ e ∈ G.inside S, w e) + ∑ e ∈ G.cut S, w e := by
  have h := G.handshake_real S (fun e => (w e : ℝ))
  unfold wdeg at h
  have h' : ((∑ v ∈ S, ∑ e ∈ G.starAt v, w e : ℕ) : ℝ) =
      ((2 * (∑ e ∈ G.inside S, w e) + ∑ e ∈ G.cut S, w e : ℕ) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast h'

omit [Fintype V] in
theorem handshake_subset (S : Finset V) (A : Finset E) :
    ∑ v ∈ S, (G.starAt v ∩ A).card =
      2 * (G.inside S ∩ A).card + (G.cut S ∩ A).card := by
  have h := G.handshake_nat S (fun e => if e ∈ A then 1 else 0)
  have hcard (T : Finset E) : (∑ e ∈ T, if e ∈ A then 1 else 0) = (T ∩ A).card := by
    rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]
  simpa [hcard] using h

omit [DecidableEq E] in
theorem total_deg_nat : ∑ v : V, G.deg v = 2 * Fintype.card E := by
  have h := G.handshake_nat Finset.univ (fun _ => 1)
  have hins : G.inside Finset.univ = Finset.univ := by ext e; simp [inside]
  simp only [sum_const, smul_eq_mul, mul_one, hins, G.cut_univ, card_empty, add_zero,
    card_univ] at h
  simpa [deg] using h

omit [DecidableEq E] in
theorem cubic_edge_count (hC : G.Cubic) : 3 * Fintype.card V = 2 * Fintype.card E := by
  have h := G.total_deg_nat
  have hsum : ∑ v : V, G.deg v = 3 * Fintype.card V := by
    calc ∑ v : V, G.deg v = ∑ _v : V, 3 := sum_congr rfl fun v _ => hC v
      _ = 3 * Fintype.card V := by simp [mul_comm]
  omega

omit [DecidableEq E] in
theorem even_card_of_cubic (hC : G.Cubic) : Even (Fintype.card V) := by
  have h := G.cubic_edge_count hC
  exact ⟨Fintype.card E - Fintype.card V, by omega⟩

omit [DecidableEq E] in
theorem cubic_cut_count (hC : G.Cubic) (S : Finset V) :
    3 * S.card = 2 * (G.inside S).card + (G.cut S).card := by
  have h := G.handshake_nat S (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at h
  have hdeg : ∑ v ∈ S, (G.starAt v).card = 3 * S.card := by
    calc ∑ v ∈ S, (G.starAt v).card = ∑ _v ∈ S, 3 := sum_congr rfl fun v _ => hC v
    _ = 3 * S.card := by simp [mul_comm]
  omega

/-- Every loopless 3-edge-connected cubic multigraph on at least 4 vertices is simple. -/
theorem simple_of_cubic_3ec (hC : G.Cubic) (h3 : G.KEdgeConnected 3)
    (hV : 4 ≤ Fintype.card V) : G.Simple := by
  intro e₁ e₂ hpair
  by_contra hne
  let S : Finset V := {G.a e₁, G.b e₁}
  have hScard : S.card = 2 := card_pair (G.loopless e₁)
  have hSprop : Proper S := by
    refine ⟨⟨G.a e₁, by simp [S]⟩, fun h => ?_⟩
    have := congrArg Finset.card h
    rw [hScard, card_univ] at this
    omega
  have he1 : e₁ ∈ G.inside S := by simp [inside, S]
  have he2 : e₂ ∈ G.inside S := by
    have ha2 : G.a e₂ ∈ S := by
      have : G.a e₂ ∈ ({G.a e₂, G.b e₂} : Finset V) := by simp
      rwa [← hpair] at this
    have hb2 : G.b e₂ ∈ S := by
      have : G.b e₂ ∈ ({G.a e₂, G.b e₂} : Finset V) := by simp
      rwa [← hpair] at this
    simp [inside, ha2, hb2]
  have hins : 2 ≤ (G.inside S).card := by
    have hsub : ({e₁, e₂} : Finset E) ⊆ G.inside S := by
      intro e he
      rcases mem_insert.mp he with rfl | he
      · exact he1
      · rwa [mem_singleton.mp he]
    calc 2 = ({e₁, e₂} : Finset E).card := (card_pair hne).symm
    _ ≤ (G.inside S).card := card_le_card hsub
  have hcut := h3 S hSprop
  have hcnt := G.cubic_cut_count hC S
  omega

/-! ## Subgraphs, Connected Components, and Even Subgraphs -/

/-- Adjacency in the spanning subgraph `(V, A)`. -/
def adjIn (A : Finset E) (u v : V) : Prop :=
  ∃ e ∈ A, (G.a e = u ∧ G.b e = v) ∨ (G.a e = v ∧ G.b e = u)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem adjIn_symm {A : Finset E} {u v : V} (h : G.adjIn A u v) : G.adjIn A v u := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem adjIn_mono {A B : Finset E} (hAB : A ⊆ B) {u v : V} (h : G.adjIn A u v) :
    G.adjIn B u v := by
  rcases h with ⟨e, he, hpair⟩
  exact ⟨e, hAB he, hpair⟩

/-- Reachability in `(V, A)` via reflexive transitive closure of `adjIn A`. -/
def reach (A : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (G.adjIn A)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem reach_refl (A : Finset E) (u : V) : G.reach A u u :=
  Relation.ReflTransGen.refl

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem reach_trans {A : Finset E} {u v w : V}
    (h1 : G.reach A u v) (h2 : G.reach A v w) : G.reach A u w :=
  Relation.ReflTransGen.trans h1 h2

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem reach_symm {A : Finset E} {u v : V} (h : G.reach A u v) : G.reach A v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact Relation.ReflTransGen.head (G.adjIn_symm hab) ih

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem reach_mono {A B : Finset E} (hAB : A ⊆ B) {u v : V} (h : G.reach A u v) :
    G.reach B u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.tail ih (G.adjIn_mono hAB hab)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem reach_equivalence (A : Finset E) : Equivalence (G.reach A) where
  refl := G.reach_refl A
  symm := fun h => G.reach_symm h
  trans := fun h1 h2 => G.reach_trans h1 h2

def compSetoid (A : Finset E) : Setoid V where
  r := G.reach A
  iseqv := G.reach_equivalence A

/-- The type of connected components of `(V, A)` (including isolated vertices). -/
abbrev Comp (A : Finset E) : Type _ := Quotient (G.compSetoid A)

/-- Number of connected components `κ(G, A)`, including isolated vertices. -/
def κ (A : Finset E) : ℕ := Fintype.card (G.Comp A)

/-- Spanning connectivity of `(V, A)`. -/
def ConnectedSubgraph (A : Finset E) : Prop := ∀ u v : V, G.reach A u v

/-- Connectivity of the ambient multigraph `G`. -/
def Connected : Prop := G.ConnectedSubgraph Finset.univ

/-- Vertices isolated in `(V, A)`. -/
def isoSet (A : Finset E) : Finset V :=
  Finset.univ.filter fun v => G.starAt v ∩ A = ∅

/-- Number of isolated vertices in `(V, A)`. -/
def isoCount (A : Finset E) : ℕ := (G.isoSet A).card

/-- Components of `(V, A)` containing at least one edge of `A`. -/
def nonemptyComps (A : Finset E) : Finset (G.Comp A) :=
  Finset.univ.filter fun c => ∃ e ∈ A, Quotient.mk (G.compSetoid A) (G.a e) = c

/-- Number of nonempty components `c_+(G, A)` (components with at least one edge). -/
def cPlus (A : Finset E) : ℕ := (G.nonemptyComps A).card

theorem reach_eq_of_mem_isoSet {A : Finset E} {v w : V}
    (hv : v ∈ G.isoSet A) (hr : G.reach A v w) : v = w := by
  have hiso : G.starAt v ∩ A = ∅ := (mem_filter.mp hv).2
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head x y hxy _ _ =>
    rcases hxy with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have : e ∈ G.starAt (G.a e) ∩ A := mem_inter.mpr ⟨(G.mem_starAt _ _).mpr (Or.inl rfl), he⟩
      rw [hiso] at this; exact absurd this (notMem_empty e)
    · have : e ∈ G.starAt (G.b e) ∩ A := mem_inter.mpr ⟨(G.mem_starAt _ _).mpr (Or.inr rfl), he⟩
      rw [hiso] at this; exact absurd this (notMem_empty e)

theorem κ_eq_cPlus_add_isoCount (A : Finset E) : G.κ A = G.cPlus A + G.isoCount A := by
  let isoComps : Finset (G.Comp A) := (G.isoSet A).image (Quotient.mk (G.compSetoid A))
  have hdisj : Disjoint (G.nonemptyComps A) isoComps := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases (mem_filter.mp hc1).2 with ⟨e, he, rfl⟩
    rcases mem_image.mp hc2 with ⟨v, hv, hveq⟩
    have hr : G.reach A v (G.a e) := Quotient.exact hveq
    have hve : v = G.a e := G.reach_eq_of_mem_isoSet hv hr
    subst hve
    have hmem : e ∈ G.starAt (G.a e) ∩ A :=
      mem_inter.mpr ⟨(G.mem_starAt _ _).mpr (Or.inl rfl), he⟩
    rw [(mem_filter.mp hv).2] at hmem
    exact notMem_empty e hmem
  have hunion : G.nonemptyComps A ∪ isoComps = Finset.univ := by
    ext c
    simp only [mem_union, mem_univ, iff_true]
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    by_cases hv : G.starAt v ∩ A = ∅
    · exact Or.inr (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩, rfl⟩)
    · obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hv
      obtain ⟨hstar, heA⟩ := mem_inter.mp he
      left
      refine mem_filter.mpr ⟨mem_univ _, e, heA, Quotient.sound ?_⟩
      rcases (G.mem_starAt v e).mp hstar with h1 | h2
      · rw [h1]
      · exact Relation.ReflTransGen.single ⟨e, heA, Or.inl ⟨rfl, h2⟩⟩
  have hinj : Set.InjOn (Quotient.mk (G.compSetoid A)) (G.isoSet A : Set V) := by
    intro u hu v hv huv
    exact G.reach_eq_of_mem_isoSet hu (Quotient.exact huv)
  have hiso_card : isoComps.card = G.isoCount A := card_image_of_injOn hinj
  calc G.κ A = (Finset.univ : Finset (G.Comp A)).card := rfl
    _ = (G.nonemptyComps A ∪ isoComps).card := by rw [hunion]
    _ = (G.nonemptyComps A).card + isoComps.card := card_union_of_disjoint hdisj
    _ = G.cPlus A + G.isoCount A := by rw [cPlus, hiso_card]

theorem isoCount_le_κ (A : Finset E) : G.isoCount A ≤ G.κ A := by
  linarith [G.κ_eq_cPlus_add_isoCount A]

/-- Component of a vertex `v` in `(V, A)`. -/
def reachSet (A : Finset E) (v : V) : Finset V :=
  Finset.univ.filter fun w => G.reach A v w

theorem cut_reachSet_inter_empty (A : Finset E) (v : V) :
    G.cut (G.reachSet A v) ∩ A = ∅ := by
  ext e
  simp only [mem_inter, cut, reachSet, mem_filter, mem_univ, true_and, notMem_empty, iff_false,
    not_and]
  intro hcut heA
  apply hcut
  constructor
  · intro ha
    exact G.reach_trans ha (Relation.ReflTransGen.single ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩)
  · intro hb
    exact G.reach_trans hb (Relation.ReflTransGen.single ⟨e, heA, Or.inr ⟨rfl, rfl⟩⟩)

theorem connectedSubgraph_iff_cut_nonempty (A : Finset E) :
    G.ConnectedSubgraph A ↔ ∀ S : Finset V, Proper S → (G.cut S ∩ A).Nonempty := by
  constructor
  · intro hconn S ⟨⟨u, hu⟩, hne⟩
    have hex : ∃ v : V, v ∉ S := by
      by_contra! hall
      exact hne (eq_univ_iff_forall.mpr hall)
    obtain ⟨v, hv⟩ := hex
    have hr := hconn u v
    suffices h : ∀ {x y : V}, G.reach A x y → x ∈ S → y ∉ S → (G.cut S ∩ A).Nonempty from
      h hr hu hv
    intro x y hxy
    induction hxy with
    | refl => intro hx hnx; exact absurd hx hnx
    | @tail y z _ hyz ih =>
      intro hx hnz
      by_cases hy : y ∈ S
      · rcases hyz with ⟨e, heA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨e, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by tauto⟩, heA⟩⟩
        · exact ⟨e, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by tauto⟩, heA⟩⟩
      · exact ih hx hy
  · intro hcut u v
    by_contra hnr
    let S := G.reachSet A u
    have hSprop : Proper S := by
      refine ⟨⟨u, mem_filter.mpr ⟨mem_univ _, G.reach_refl A u⟩⟩, fun h => ?_⟩
      have : v ∈ S := h ▸ mem_univ v
      exact hnr (mem_filter.mp this).2
    obtain ⟨e, he⟩ := hcut S hSprop
    rw [G.cut_reachSet_inter_empty A u] at he
    exact notMem_empty e he

theorem connected_of_kEdgeConnected {k : ℕ} (hk : 1 ≤ k) (hconn : G.KEdgeConnected k) :
    G.Connected := by
  rw [Connected, G.connectedSubgraph_iff_cut_nonempty]
  intro S hS
  have hc := hconn S hS
  rw [inter_univ]
  exact card_pos.mp (by omega)

theorem κ_eq_one_iff [Nonempty V] (A : Finset E) :
    G.κ A = 1 ↔ G.ConnectedSubgraph A := by
  constructor
  · intro h1 u v
    have hsub : Subsingleton (G.Comp A) := Fintype.card_le_one_iff_subsingleton.mp h1.le
    exact Quotient.exact (Subsingleton.elim (Quotient.mk (G.compSetoid A) u)
      (Quotient.mk (G.compSetoid A) v))
  · intro hconn
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Fintype.card_eq_one_iff.mpr ⟨Quotient.mk (G.compSetoid A) v₀, fun x => by
      obtain ⟨u, rfl⟩ := Quotient.exists_rep x
      exact Quotient.sound (hconn u v₀)⟩

theorem one_le_κ [Nonempty V] (A : Finset E) : 1 ≤ G.κ A := by
  haveI : Nonempty (G.Comp A) := Nonempty.map (Quotient.mk (G.compSetoid A)) ‹Nonempty V›
  exact Fintype.card_pos

theorem cPlus_empty : G.cPlus ∅ = 0 := by
  unfold cPlus nonemptyComps
  simp

theorem κ_empty : G.κ ∅ = Fintype.card V := by
  have hiso : G.isoSet ∅ = Finset.univ := by ext v; simp [isoSet]
  have h := G.κ_eq_cPlus_add_isoCount ∅
  rw [G.cPlus_empty, zero_add, isoCount, hiso, card_univ] at h
  exact h

/-! ## Even Subgraphs and T-Joins -/

/-- An even subgraph (element of the binary cycle space): every vertex has even degree in `A`. -/
def EvenSubgraph (A : Finset E) : Prop :=
  ∀ v : V, Even (G.starAt v ∩ A).card

/-- A `T`-join: vertices in `T` have odd degree in `A`, and vertices outside `T` have even degree. -/
def TJoin (T : Finset V) (A : Finset E) : Prop :=
  ∀ v : V, (G.starAt v ∩ A).card % 2 = if v ∈ T then 1 else 0

/-- The binary cycle space `C(G)` as a `Finset (Finset E)`. -/
def cycleSpace : Finset (Finset E) :=
  Finset.univ.filter G.EvenSubgraph

/-- The set `J_T(G)` of all `T`-joins as a `Finset (Finset E)`. -/
def joinSet (T : Finset V) : Finset (Finset E) :=
  Finset.univ.filter (G.TJoin T)

theorem empty_evenSubgraph : G.EvenSubgraph ∅ := by
  intro v; simp

theorem empty_mem_cycleSpace : (∅ : Finset E) ∈ G.cycleSpace :=
  mem_filter.mpr ⟨mem_univ _, G.empty_evenSubgraph⟩

theorem cycleSpace_nonempty : G.cycleSpace.Nonempty :=
  ⟨∅, G.empty_mem_cycleSpace⟩

theorem TJoin_empty_iff (A : Finset E) : G.TJoin ∅ A ↔ G.EvenSubgraph A := by
  simp only [TJoin, EvenSubgraph, notMem_empty, ↓reduceIte, Nat.even_iff]

theorem joinSet_empty : G.joinSet ∅ = G.cycleSpace := by
  ext A; simp [joinSet, cycleSpace, G.TJoin_empty_iff]

/-- Cardinality of intersection with symmetric difference modulo 2. -/
lemma card_inter_symmDiff_mod_two (S A B : Finset E) :
    (S ∩ (symmDiff A B)).card % 2 = ((S ∩ A).card + (S ∩ B).card) % 2 := by
  have h1 : S ∩ symmDiff A B = symmDiff (S ∩ A) (S ∩ B) := by
    ext e; simp [mem_symmDiff]; tauto
  rw [h1, symmDiff_def]
  have hdisj : Disjoint ((S ∩ A) \ (S ∩ B)) ((S ∩ B) \ (S ∩ A)) :=
    disjoint_sdiff_sdiff
  rw [card_union_of_disjoint hdisj]
  have ha : (S ∩ A).card = ((S ∩ A) \ (S ∩ B)).card + ((S ∩ A) ∩ (S ∩ B)).card :=
    (card_sdiff_add_card_inter (S ∩ A) (S ∩ B)).symm
  have hb : (S ∩ B).card = ((S ∩ B) \ (S ∩ A)).card + ((S ∩ B) ∩ (S ∩ A)).card :=
    (card_sdiff_add_card_inter (S ∩ B) (S ∩ A)).symm
  rw [inter_comm (S ∩ B) (S ∩ A)] at hb
  omega

theorem symmDiff_evenSubgraph {A B : Finset E}
    (hA : G.EvenSubgraph A) (hB : G.EvenSubgraph B) : G.EvenSubgraph (symmDiff A B) := by
  intro v
  rw [Nat.even_iff, card_inter_symmDiff_mod_two]
  have ha := Nat.even_iff.mp (hA v)
  have hb := Nat.even_iff.mp (hB v)
  omega

theorem symmDiff_TJoin {T₁ T₂ : Finset V} {A B : Finset E}
    (hA : G.TJoin T₁ A) (hB : G.TJoin T₂ B) :
    G.TJoin (symmDiff T₁ T₂) (symmDiff A B) := by
  intro v
  rw [card_inter_symmDiff_mod_two]
  have ha := hA v
  have hb := hB v
  by_cases h1 : v ∈ T₁ <;> by_cases h2 : v ∈ T₂ <;>
    simp [mem_symmDiff, h1, h2] at ha hb ⊢ <;> omega

theorem symmDiff_TJoin_even {T : Finset V} {A B : Finset E}
    (hA : G.TJoin T A) (hB : G.EvenSubgraph B) : G.TJoin T (symmDiff A B) := by
  have h := G.symmDiff_TJoin hA ((G.TJoin_empty_iff B).mpr hB)
  have hT : symmDiff T ∅ = T := by ext x; simp [mem_symmDiff]
  rwa [hT] at h

theorem even_cut_of_evenSubgraph {A : Finset E} (hA : G.EvenSubgraph A) (S : Finset V) :
    Even (G.cut S ∩ A).card := by
  have hsum : Even (∑ v ∈ S, (G.starAt v ∩ A).card) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      rw [sum_insert hv]
      exact (hA v).add ih
  have hh := G.handshake_subset S A
  rw [hh] at hsum
  exact (Nat.even_add.mp hsum).mp (even_two_mul _)

theorem even_card_of_TJoin {T : Finset V} {A : Finset E} (hA : G.TJoin T A) :
    Even T.card := by
  have hh := G.handshake_subset Finset.univ A
  have hcut : G.cut Finset.univ ∩ A = ∅ := by rw [G.cut_univ, empty_inter]
  rw [hcut, card_empty, add_zero] at hh
  have hmod : (∑ v : V, (G.starAt v ∩ A).card) % 2 = 0 := by rw [hh]; omega
  have hsum_mod : (∑ v : V, (G.starAt v ∩ A).card) % 2 = T.card % 2 := by
    have h1 : (∑ v : V, (G.starAt v ∩ A).card) % 2 =
        (∑ v : V, (G.starAt v ∩ A).card % 2) % 2 := by
      rw [Finset.sum_nat_mod]
    rw [h1]
    have h2 : ∑ v : V, (G.starAt v ∩ A).card % 2 = T.card := by
      calc ∑ v : V, (G.starAt v ∩ A).card % 2
          = ∑ v : V, (if v ∈ T then 1 else 0) := sum_congr rfl fun v _ => hA v
        _ = T.card := by simp
    rw [h2]
  exact Nat.even_iff.mpr (hsum_mod.symm.trans hmod)

/-- Completing an even subgraph `A` with a disjoint edge set `T` that connects `(V, A)`
yields a bounded tour `W_e = 1_A(e) + 2 * 1_T(e) ∈ {0, 1, 2}`. -/
theorem tourBounded_of_even_and_completion {A T : Finset E}
    (hA : G.EvenSubgraph A) (hdisj : Disjoint A T) (hconn : G.ConnectedSubgraph (A ∪ T)) :
    G.TourBounded (fun e => (if e ∈ A then 1 else 0) + 2 * (if e ∈ T then 1 else 0)) := by
  refine ⟨?_, ?_⟩
  · intro S hS
    have hpos : (G.cut S ∩ (A ∪ T)).Nonempty :=
      (G.connectedSubgraph_iff_cut_nonempty (A ∪ T)).mp hconn S hS
    constructor
    · obtain ⟨e, he⟩ := hpos
      obtain ⟨hcut, heAT⟩ := mem_inter.mp he
      have hterm : 0 < (if e ∈ A then 1 else 0) + 2 * (if e ∈ T then 1 else 0) := by
        rcases mem_union.mp heAT with h1 | h1 <;> simp [h1]
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun e => (if e ∈ A then 1 else 0) + 2 * (if e ∈ T then 1 else 0))
          (fun _ _ => Nat.zero_le _) hcut)
    · rw [Finset.sum_add_distrib]
      have h1 : (∑ e ∈ G.cut S, if e ∈ A then 1 else 0) = (G.cut S ∩ A).card := by
        rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]
      have h2 : Even (∑ e ∈ G.cut S, 2 * if e ∈ T then 1 else 0) := by
        rw [← Finset.mul_sum]; exact even_two_mul _
      rw [h1]
      exact (G.even_cut_of_evenSubgraph hA S).add h2
  · intro e
    by_cases h1 : e ∈ A
    · have h2 : e ∉ T := Finset.disjoint_left.mp hdisj h1
      simp [h1, h2]
    · by_cases h2 : e ∈ T <;> simp [h1, h2]

/-! ## Partitions and Contraction (Quotient Multigraph) -/

section Quotient

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Edges crossing a vertex map `π : V → Q` (non-loops in the quotient). -/
abbrev Crossing (π : V → Q) : Type _ := {e : E // π (G.a e) ≠ π (G.b e)}

/-- The loopless quotient multigraph obtained by contracting the fibers of `π`,
discarding loops and retaining all parallel edge labels. -/
def quotient (π : V → Q) : Multigraph Q (G.Crossing π) where
  a e := π (G.a e.1)
  b e := π (G.b e.1)
  loopless e := e.2

/-- Projection of an edge subset `A` to the quotient multigraph `G.quotient π`. -/
def proj (π : V → Q) (A : Finset E) : Finset (G.Crossing π) :=
  Finset.univ.filter fun e => e.1 ∈ A

/-- The fiber of a quotient vertex `q : Q`. -/
def fiber (_G : Multigraph V E) (π : V → Q) (q : Q) : Finset V :=
  Finset.univ.filter fun v => π v = q

/-- `π : V → Q` is a partition of `V` into nonempty connected parts. -/
structure ConnectedParts (π : V → Q) : Prop where
  surj : Function.Surjective π
  conn : ∀ q : Q, ∀ u ∈ G.fiber π q, ∀ v ∈ G.fiber π q,
    G.reach (G.inside (G.fiber π q)) u v

theorem cut_quotient_card (π : V → Q) (S : Finset Q) :
    ((G.quotient π).cut S).card = (G.cut (Finset.univ.filter fun v => π v ∈ S)).card := by
  let S' : Finset V := Finset.univ.filter fun v => π v ∈ S
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    have he' : ¬(π (G.a e.1) ∈ S ↔ π (G.b e.1) ∈ S) := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, by simpa [S'] using he'⟩
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    have he' : ¬(π (G.a e) ∈ S ↔ π (G.b e) ∈ S) := by
      simpa [S'] using (mem_filter.mp he).2
    have hne : π (G.a e) ≠ π (G.b e) := by
      intro heq; apply he'; rw [heq]
    exact ⟨⟨e, hne⟩, mem_filter.mpr ⟨mem_univ _, he'⟩, rfl⟩

theorem quotient_kEdgeConnected {π : V → Q} (hsurj : Function.Surjective π) {k : ℕ}
    (hk : G.KEdgeConnected k) : (G.quotient π).KEdgeConnected k := by
  intro S ⟨⟨q, hq⟩, hne⟩
  rw [G.cut_quotient_card π S]
  let S' : Finset V := Finset.univ.filter fun v => π v ∈ S
  apply hk S'
  refine ⟨?_, ?_⟩
  · obtain ⟨v, rfl⟩ := hsurj q
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hq⟩⟩
  · intro hall
    apply hne
    ext q'
    simp only [mem_univ, iff_true]
    obtain ⟨v, rfl⟩ := hsurj q'
    have : v ∈ S' := hall ▸ mem_univ v
    exact (mem_filter.mp this).2

theorem proj_cut_card (π : V → Q) (S : Finset Q) (A : Finset E) :
    ((G.quotient π).cut S ∩ G.proj π A).card =
      (G.cut (Finset.univ.filter fun v => π v ∈ S) ∩ A).card := by
  let S' : Finset V := Finset.univ.filter fun v => π v ∈ S
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    obtain ⟨hcut, hproj⟩ := mem_inter.mp he
    have hc' : ¬(π (G.a e.1) ∈ S ↔ π (G.b e.1) ∈ S) := (mem_filter.mp hcut).2
    have ha' : e.1 ∈ A := (mem_filter.mp hproj).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simpa [S'] using hc'⟩, ha'⟩
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    obtain ⟨hcut, ha'⟩ := mem_inter.mp he
    have hc' : ¬(π (G.a e) ∈ S ↔ π (G.b e) ∈ S) := by
      simpa [S'] using (mem_filter.mp hcut).2
    have hne : π (G.a e) ≠ π (G.b e) := by
      intro heq; apply hc'; rw [heq]
    exact ⟨⟨e, hne⟩, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc'⟩,
      mem_filter.mpr ⟨mem_univ _, ha'⟩⟩, rfl⟩

theorem proj_starAt_card (π : V → Q) (q : Q) (A : Finset E) :
    ((G.quotient π).starAt q ∩ G.proj π A).card =
      (G.cut (G.fiber π q) ∩ A).card := by
  simpa [starAt, fiber] using G.proj_cut_card π {q} A

theorem proj_evenSubgraph (π : V → Q) {A : Finset E} (hA : G.EvenSubgraph A) :
    (G.quotient π).EvenSubgraph (G.proj π A) := by
  intro q
  rw [G.proj_starAt_card π q A]
  exact G.even_cut_of_evenSubgraph hA (G.fiber π q)

theorem proj_reach (π : V → Q) {A : Finset E} {u v : V} (h : G.reach A u v) :
    (G.quotient π).reach (G.proj π A) (π u) (π v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hyz ih =>
    refine Relation.ReflTransGen.trans ih ?_
    by_cases heq : π y = π z
    · rw [heq]
    · rcases hyz with ⟨e, heA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single
          ⟨⟨e, heq⟩, mem_filter.mpr ⟨mem_univ _, heA⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single
          ⟨⟨e, Ne.symm heq⟩, mem_filter.mpr ⟨mem_univ _, heA⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Projection map on connected components. -/
def mapComp (π : V → Q) (A : Finset E) :
    G.Comp A → (G.quotient π).Comp (G.proj π A) :=
  Quotient.lift (fun v => Quotient.mk ((G.quotient π).compSetoid (G.proj π A)) (π v))
    (fun _ _ h => Quotient.sound (G.proj_reach π h))

/-- Contracting a graph cannot increase the number of nonempty components `c_+`. -/
theorem cPlus_proj_le (π : V → Q) (A : Finset E) :
    (G.quotient π).cPlus (G.proj π A) ≤ G.cPlus A := by
  have hsub : (G.quotient π).nonemptyComps (G.proj π A) ⊆
      (G.nonemptyComps A).image (G.mapComp π A) := by
    intro c' hc'
    rcases (mem_filter.mp hc').2 with ⟨e', he', rfl⟩
    have heA : e'.1 ∈ A := (mem_filter.mp he').2
    refine mem_image.mpr ⟨Quotient.mk (G.compSetoid A) (G.a e'.1), ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, e'.1, heA, rfl⟩
  exact (card_le_card hsub).trans card_image_le

/-- The partition cost functional `ℓ_π(A) = |A ∩ δπ| + 2 (κ(G/π, A/π) - 1)`. -/
def partCost (π : V → Q) (A : Finset E) : ℕ :=
  (G.proj π A).card + 2 * ((G.quotient π).κ (G.proj π A) - 1)

end Quotient

end Multigraph

end CubicTSP
