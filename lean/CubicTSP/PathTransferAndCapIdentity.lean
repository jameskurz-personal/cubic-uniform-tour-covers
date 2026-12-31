module
public import CubicTSP.SubcubicAllT

@[expose] public section

/-!
# Structural Identities: Blackboard Cap Identity (Lemma 7.1) & Merged-Root Path Transfer (Lemma 5.1)

This module proves two core structural engines (zero `sorry`, standard axioms only):

## Part I — The Blackboard Cap Identity (Lemma 7.1)
For any finite loopless multigraph `B` with a cap vertex `u` of degree at most 3, any
partition `P` of `B - u` (extended by singleton `{u}` to `P⁺`), and any even subgraph
`A ∈ B.coset ∅`:
1. `cap_identity_quotient`: quotient-level exact samplewise identity
   `ℓ_in(A) + 2 = ℓ_{P⁺}(A)`.
2. `cap_identity_exact`: full partition-level exact samplewise identity on any multigraph `B`.
3. `cap_identity_budget_equiv`: when `deg_B(u) = 3`, exact rational equivalence
   `E[ℓ_in(A)] ≤ w |δ_{B-u} P| ↔ w |δ_B P⁺| - E[ℓ_{P⁺}(A)] ≥ 3w - 2`.

## Part II — Merged-Root Domination & Path Transfer (Lemma 5.1, used in Theorem 1.3)
For any connected loopless multigraph `J` with distinct vertices `a ≠ b` and merged graph
`J* = J / {a, b}` (dropping the `m_{ab}` edges between `a` and `b`):
1. `merged_root_kappa_domination` (`lem:merge`): division-free exact component domination
   `|J*_∅| * ∑_{A ∈ J_{a,b}} κ(J, A) ≤ |J_{a,b}| * ∑_{U ∈ J*_∅} κ(J*, U)`.
2. `merged_root_cost_transfer`: for any connected bridgeless `J`,
   `2 |J*_∅| ∑_{A ∈ J_{a,b}} ℓ(J, A) ≤ 2 |J_{a,b}| ∑_{U ∈ J*_∅} ℓ(J*, U) + m_{ab} |J_{a,b}| |J*_∅|`,
   and over `ℚ`: `L_{A_{a,b}}(J) ≤ L_{U*}(J*) + m_{ab} / 2`.
3. `quotient_projection_uniform` (`lem:contraction`): projecting any parity coset `Q_T` onto
   a connected-parts quotient `Q / P` has constant fiber size `|Q.cosetIn E_int ∅|`.
4. `path_merged_root_transfer` & `path_merged_root_transfer_rat`: full partition-level
   transfer for any connected bridgeless multigraph `Q` with `s ≠ t` and any connected
   partition `P` separating `s` and `t` (`π s ≠ π t`), plus the `w ≥ 1/2` budget implication.
-/

open Finset

namespace CubicTSP.Coset

namespace Multigraph

open scoped Classical

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
  [DecidableEq V] [DecidableEq E] [DecidableEq I]

/-! ## Section 1: Quotients, Cut-Boundary Parity, and Edge Projections -/

/-- Crossing edge subtype for a vertex partition map `π : V → I`. -/
abbrev crossEdge (G : Multigraph V E) (π : V → I) : Type _ :=
  {e : E // π (G.u e) ≠ π (G.v e)}

/-- Quotient multigraph `G / π` on part labels `I`, keeping all crossing edge labels
(with parallel edges faithfully preserved) and discarding internal edges. -/
def quotientGraph (G : Multigraph V E) (π : V → I) : Multigraph I (G.crossEdge π) where
  u e := π (G.u e.1)
  v e := π (G.v e.1)
  loopless e := e.2

/-- Projection of an edge subset `A ⊆ E` onto the crossing edges of `π`. -/
noncomputable def projEdges (G : Multigraph V E) (π : V → I) (A : Finset E) :
    Finset (G.crossEdge π) :=
  Finset.univ.filter fun e => e.1 ∈ A

/-- Internal edges of a partition `π` (both endpoints in the same part). -/
def internalEdges (G : Multigraph V E) (π : V → I) : Finset E :=
  Finset.univ.filter fun e => π (G.u e) = π (G.v e)

/-- Crossing edges of a partition `π` as a finset in `E`. -/
def crossingEdges (G : Multigraph V E) (π : V → I) : Finset E :=
  Finset.univ.filter fun e => π (G.u e) ≠ π (G.v e)

/-- Pushforward parity boundary: parts `i : I` containing an odd number of vertices of `T`. -/
def pushBoundary (π : V → I) (T : Finset V) : Finset I :=
  Finset.univ.filter fun i => Odd (T.filter fun v => π v = i).card

/-- Standard partition cost functional `ℓ(G, A) = |A| + 2 * (κ(V, A) - 1)`. -/
noncomputable def ell (G : Multigraph V E) (A : Finset E) : ℕ :=
  A.card + 2 * (G.kappa A - 1)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Handshaking identity on any vertex subset `K ⊆ V`:
`∑_{v ∈ K} deg_A(v) = 2 |A ∩ edgesIn K| + |A ∩ edgesCut K|`. -/
lemma sum_deg_eq_two_mul_in_add_cut (G : Multigraph V E) (A : Finset E) (K : Finset V) :
    ∑ v ∈ K, G.deg A v = 2 * (A.filter fun e => G.u e ∈ K ∧ G.v e ∈ K).card +
      (A.filter fun e => (G.u e ∈ K ∧ G.v e ∉ K) ∨ (G.u e ∉ K ∧ G.v e ∈ K)).card := by
  have h1 : ∑ v ∈ K, G.deg A v =
      ∑ e ∈ A, (K.filter fun v => G.u e = v ∨ G.v e = v).card := by
    calc ∑ v ∈ K, G.deg A v
        = ∑ v ∈ K, ∑ e ∈ A, if G.u e = v ∨ G.v e = v then 1 else 0 := by
          apply Finset.sum_congr rfl; intro v _; unfold deg; rw [Finset.card_filter]
      _ = ∑ e ∈ A, ∑ v ∈ K, if G.u e = v ∨ G.v e = v then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ A, (K.filter fun v => G.u e = v ∨ G.v e = v).card := by
          apply Finset.sum_congr rfl; intro e _; rw [Finset.card_filter]
  rw [h1]
  have hterm : ∀ e ∈ A, (K.filter fun v => G.u e = v ∨ G.v e = v).card =
      (if G.u e ∈ K ∧ G.v e ∈ K then 2 else 0) +
      (if (G.u e ∈ K ∧ G.v e ∉ K) ∨ (G.u e ∉ K ∧ G.v e ∈ K) then 1 else 0) := by
    intro e _
    by_cases hu : G.u e ∈ K <;> by_cases hv : G.v e ∈ K
    · simp only [hu, hv, and_self, ↓reduceIte, not_true_eq_false, and_false, false_and, or_self,
        add_zero]
      have hset : K.filter (fun v => G.u e = v ∨ G.v e = v) = {G.u e, G.v e} := by
        ext v; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩ <;> [left; right] <;> rfl
        · rintro (rfl | rfl) <;> [exact ⟨hu, Or.inl rfl⟩; exact ⟨hv, Or.inr rfl⟩]
      rw [hset, Finset.card_pair (G.loopless e)]
    · simp only [hu, hv, and_false, ↓reduceIte, not_false_eq_true, and_self, true_or, zero_add]
      have hset : K.filter (fun v => G.u e = v ∨ G.v e = v) = {G.u e} := by
        ext v; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hvK, rfl | rfl⟩
          · rfl
          · exact absurd hvK hv
        · rintro rfl; exact ⟨hu, Or.inl rfl⟩
      rw [hset, Finset.card_singleton]
    · simp only [hu, hv, false_and, ↓reduceIte, not_false_eq_true, and_self, or_true, zero_add]
      have hset : K.filter (fun v => G.u e = v ∨ G.v e = v) = {G.v e} := by
        ext v; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hvK, rfl | rfl⟩
          · exact absurd hvK hu
          · rfl
        · rintro rfl; exact ⟨hv, Or.inr rfl⟩
      rw [hset, Finset.card_singleton]
    · simp only [hu, hv, and_false, false_and, ↓reduceIte, or_self, add_zero]
      have hset : K.filter (fun v => G.u e = v ∨ G.v e = v) = ∅ := by
        ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
        rintro hvK (rfl | rfl)
        · exact hu hvK
        · exact hv hvK
      rw [hset, card_empty]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  · rw [← Finset.card_filter]

/-- Cut-boundary parity identity: for every edge subset `A ⊆ E` and every vertex subset `K ⊆ V`,
`|A ∩ edgesCut K|` is odd iff `|∂A ∩ K|` is odd. -/
lemma odd_card_inter_edgesCut_iff (G : Multigraph V E) (A : Finset E) (K : Finset V) :
    Odd (A ∩ G.edgesCut K).card ↔ Odd (G.boundary A ∩ K).card := by
  have hodd_sum : Odd (∑ v ∈ K, G.deg A v) ↔ Odd (G.boundary A ∩ K).card := by
    induction K using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      rw [Finset.sum_insert hv]
      by_cases hdv : Odd (G.deg A v)
      · have hins : G.boundary A ∩ insert v s = insert v (G.boundary A ∩ s) := by
          ext x; simp only [mem_inter, mem_insert, mem_boundary]
          constructor
          · rintro ⟨hx, rfl | hxs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxs⟩
          · rintro (rfl | ⟨hx, hxs⟩)
            · exact ⟨hdv, Or.inl rfl⟩
            · exact ⟨hx, Or.inr hxs⟩
        have hnv : v ∉ G.boundary A ∩ s := fun h => hv (Finset.mem_inter.mp h).2
        rw [hins, Finset.card_insert_of_notMem hnv]
        simp only [Nat.odd_iff] at hdv ih ⊢
        omega
      · have hins : G.boundary A ∩ insert v s = G.boundary A ∩ s := by
          ext x; simp only [mem_inter, mem_insert, mem_boundary]
          constructor
          · rintro ⟨hx, rfl | hxs⟩
            · exact absurd hx hdv
            · exact ⟨hx, hxs⟩
          · rintro ⟨hx, hxs⟩; exact ⟨hx, Or.inr hxs⟩
        rw [hins]
        simp only [Nat.odd_iff] at hdv ih ⊢
        omega
  have hsum := G.sum_deg_eq_two_mul_in_add_cut A K
  have hcut_eq : (A.filter fun e => (G.u e ∈ K ∧ G.v e ∉ K) ∨ (G.u e ∉ K ∧ G.v e ∈ K)) =
      A ∩ G.edgesCut K := by
    ext e; simp [edgesCut]
  rw [hcut_eq] at hsum
  rw [← hodd_sum, hsum]
  simp only [Nat.odd_iff]
  omega

omit [Fintype I] in
/-- Degree of part `i` in `projEdges π A` equals `|A ∩ edgesCut (π⁻¹(i))|`. -/
lemma deg_projEdges_eq_card_inter_edgesCut (G : Multigraph V E) (π : V → I)
    (A : Finset E) (i : I) :
    (G.quotientGraph π).deg (G.projEdges π A) i =
      (A ∩ G.edgesCut (Finset.univ.filter fun v => π v = i)).card := by
  unfold deg projEdges quotientGraph
  apply Finset.card_bij (fun e _ => e.1)
  · intro e he
    simp only [mem_filter, mem_univ, true_and, mem_inter, edgesCut] at he ⊢
    refine ⟨he.1, ?_⟩
    rcases he.2 with hu | hv
    · left; exact ⟨hu, fun h => e.2 (hu.trans h.symm)⟩
    · right; exact ⟨fun h => e.2 (h.trans hv.symm), hv⟩
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    simp only [mem_inter, edgesCut, mem_filter, mem_univ, true_and] at he
    have hne : π (G.u e) ≠ π (G.v e) := by
      rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · intro h; exact hv (h ▸ hu)
      · intro h; exact hu (h.symm ▸ hv)
    refine ⟨⟨e, hne⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨he.1, ?_⟩
    rcases he.2 with ⟨hu, _⟩ | ⟨_, hv⟩
    · exact Or.inl hu
    · exact Or.inr hv

/-- Exact boundary pushforward formula:
`∂_{G/π}(projEdges π A) = pushBoundary π (∂_G A)`. -/
theorem boundary_projEdges (G : Multigraph V E) (π : V → I) (A : Finset E) :
    (G.quotientGraph π).boundary (G.projEdges π A) = pushBoundary π (G.boundary A) := by
  ext i
  rw [mem_boundary, G.deg_projEdges_eq_card_inter_edgesCut π A i,
      G.odd_card_inter_edgesCut_iff A (Finset.univ.filter fun v => π v = i)]
  simp only [pushBoundary, mem_filter, mem_univ, true_and]
  have heq : G.boundary A ∩ (Finset.univ.filter fun v => π v = i) =
      (G.boundary A).filter fun v => π v = i := by
    ext v; simp
  rw [heq]

/-- Projecting an even subgraph `A ∈ G.coset ∅` yields an even subgraph of `G / π`. -/
lemma projEdges_mem_coset_empty (G : Multigraph V E) (π : V → I) {A : Finset E}
    (hA : A ∈ G.coset ∅) : G.projEdges π A ∈ (G.quotientGraph π).coset ∅ := by
  simp only [coset, mem_filter, mem_univ, true_and] at hA ⊢
  rw [G.boundary_projEdges, hA]
  ext i; simp [pushBoundary]

/-! ## Section 2: Vertex Deletion & The Blackboard Cap Identity (Lemma 7.1) -/

/-- Remaining vertices after deleting vertex `u₀`. -/
abbrev delVert (u₀ : I) : Type _ := {i : I // i ≠ u₀}

/-- Remaining edges after deleting vertex `u₀`. -/
abbrev delEdge (G : Multigraph I E) (u₀ : I) : Type _ :=
  {e : E // G.u e ≠ u₀ ∧ G.v e ≠ u₀}

/-- Vertex-deleted multigraph `G - u₀`. -/
def deleteVertex (G : Multigraph I E) (u₀ : I) : Multigraph (delVert u₀) (G.delEdge u₀) where
  u e := ⟨G.u e.1, e.2.1⟩
  v e := ⟨G.v e.1, e.2.2⟩
  loopless e h := G.loopless e.1 (congrArg Subtype.val h)

/-- Restriction of an edge subset `A ⊆ E` to `G - u₀`. -/
noncomputable def restrictDel (G : Multigraph I E) (u₀ : I) (A : Finset E) :
    Finset (G.delEdge u₀) :=
  Finset.univ.filter fun e => e.1 ∈ A

omit [Fintype I] in
/-- Exact edge-count split at vertex `u₀`: `|A| = |A_in| + deg_A(u₀)`. -/
lemma card_eq_card_restrictDel_add_deg (G : Multigraph I E) (u₀ : I) (A : Finset E) :
    A.card = (G.restrictDel u₀ A).card + G.deg A u₀ := by
  have h1 : (G.restrictDel u₀ A).card = (A.filter fun e => G.u e ≠ u₀ ∧ G.v e ≠ u₀).card := by
    unfold restrictDel
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he; simp only [mem_filter, mem_univ, true_and] at he ⊢; exact ⟨he, e.2⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he; simp only [mem_filter] at he; exact ⟨⟨e, he.2⟩, by simp [he.1], rfl⟩
  rw [h1]
  unfold deg
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun e => G.u e = u₀ ∨ G.v e = u₀)
  have hneg : (A.filter fun e => ¬ (G.u e = u₀ ∨ G.v e = u₀)) =
      A.filter fun e => G.u e ≠ u₀ ∧ G.v e ≠ u₀ := by
    ext e; simp [not_or]
  rw [hneg] at hsplit
  omega

omit [Fintype E] [DecidableEq I] [DecidableEq E] in
lemma one_le_kappa_of_nonempty (G : Multigraph I E) (A : Finset E) [Nonempty I] :
    1 ≤ G.kappa A := by
  unfold kappa
  obtain ⟨x⟩ := ‹Nonempty I›
  exact Fintype.card_pos_iff.mpr ⟨(G.toSimpleGraph A).connectedComponentMk x⟩

/-- **Quotient-Level Blackboard Cap Identity (Lemma 7.1):**
For any finite loopless multigraph `G` with a vertex `u₀` of degree at most 3 (and at least
one other vertex) and any even subgraph `A ∈ G.coset ∅`:
`ℓ(G - u₀, A_in) + 2 = ℓ(G, A)`. -/
theorem cap_identity_quotient (G : Multigraph I E) (u₀ : I) (hother : ∃ i : I, i ≠ u₀)
    (hdeg3 : G.deg Finset.univ u₀ ≤ 3) {A : Finset E} (hA : A ∈ G.coset ∅) :
    (G.deleteVertex u₀).ell (G.restrictDel u₀ A) + 2 = G.ell A := by
  obtain ⟨i₀, hi₀⟩ := hother
  have : Nonempty (delVert u₀) := ⟨⟨i₀, hi₀⟩⟩
  have : Nonempty I := ⟨u₀⟩
  have hk_in : 1 ≤ (G.deleteVertex u₀).kappa (G.restrictDel u₀ A) :=
    (G.deleteVertex u₀).one_le_kappa_of_nonempty _
  have hk_G : 1 ≤ G.kappa A := G.one_le_kappa_of_nonempty A
  have hAbd : G.boundary A = ∅ := (Finset.mem_filter.mp hA).2
  have hEven : Even (G.deg A u₀) := by
    rw [← Nat.not_odd_iff_even, ← G.mem_boundary A u₀, hAbd]; simp
  have hle3 : G.deg A u₀ ≤ 3 := (G.deg_mono (Finset.subset_univ A) u₀).trans hdeg3
  have hcases : G.deg A u₀ = 0 ∨ G.deg A u₀ = 2 := by
    rcases hEven with ⟨k, hk⟩; omega
  have hcard_split := G.card_eq_card_restrictDel_add_deg u₀ A
  -- Helper: reachability in G - u₀ implies reachability in G
  have hlift : ∀ {x y : delVert u₀},
      ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).Reachable x y →
      (G.toSimpleGraph A).Reachable x.1 y.1 := by
    intro x y ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj p ih =>
      rcases hadj with ⟨e, he, hab⟩
      simp only [restrictDel, mem_filter, mem_univ, true_and] at he
      have hadjG : (G.toSimpleGraph A).Adj a.1 b.1 := by
        refine ⟨e.1, he, ?_⟩
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      exact hadjG.reachable.trans ih
  rcases hcases with hdeg0 | hdeg2
  · -- Case 1: u₀ is isolated in A (deg_A(u₀) = 0)
    have hno_inc : ∀ e ∈ A, G.u e ≠ u₀ ∧ G.v e ≠ u₀ := by
      intro e heA
      have hemp : A.filter (fun e => G.u e = u₀ ∨ G.v e = u₀) = ∅ :=
        Finset.card_eq_zero.mp hdeg0
      have hnot : e ∉ A.filter (fun e => G.u e = u₀ ∨ G.v e = u₀) := by rw [hemp]; simp
      simp only [mem_filter, heA, true_and, not_or] at hnot
      exact hnot
    have hreach_del : ∀ {x y : I}, (G.toSimpleGraph A).Reachable x y →
        (x = u₀ ∧ y = u₀) ∨
        ∃ (hx : x ≠ u₀) (hy : y ≠ u₀),
          ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y ⟨w⟩
      induction w with
      | @nil z =>
        by_cases hz : z = u₀
        · exact Or.inl ⟨hz, hz⟩
        · exact Or.inr ⟨hz, hz, SimpleGraph.Reachable.refl _⟩
      | @cons a b c hadj p ih =>
        rcases hadj with ⟨e, heA, hab⟩
        have hne := hno_inc e heA
        have ha : a ≠ u₀ := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne.1; exact hne.2]
        have hb : b ≠ u₀ := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne.2; exact hne.1]
        rcases ih with ⟨hb0, _⟩ | ⟨_, hc, hbc⟩
        · exact absurd hb0 hb
        · refine Or.inr ⟨ha, hc, ?_⟩
          have hadj_in : ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).Adj
              ⟨a, ha⟩ ⟨b, hb⟩ := by
            refine ⟨⟨e, hne⟩, ?_, ?_⟩
            · simp [restrictDel, heA]
            · rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
          exact hadj_in.reachable.trans hbc
    have hkappa_eq : G.kappa A = (G.deleteVertex u₀).kappa (G.restrictDel u₀ A) + 1 := by
      unfold kappa
      rw [← Fintype.card_option]
      apply Fintype.card_congr
      refine
        { toFun := Quot.lift
            (fun x => if h : x = u₀ then none
              else some (((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).connectedComponentMk ⟨x, h⟩))
            (fun x y hr => by
              rcases hreach_del hr with ⟨rfl, rfl⟩ | ⟨hx, hy, hxy⟩
              · simp
              · simp only [hx, hy, ↓reduceDIte]
                exact congrArg some (SimpleGraph.ConnectedComponent.eq.mpr hxy))
          invFun := fun o => match o with
            | none => (G.toSimpleGraph A).connectedComponentMk u₀
            | some c => Quot.lift (fun x : delVert u₀ => (G.toSimpleGraph A).connectedComponentMk x.1)
                (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr (hlift hr)) c
          left_inv := fun c => by
            obtain ⟨x, rfl⟩ := c.exists_rep
            change (match (if h : x = u₀ then none else some (((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).connectedComponentMk ⟨x, h⟩)) with
              | none => (G.toSimpleGraph A).connectedComponentMk u₀
              | some c => Quot.lift (fun x : delVert u₀ => (G.toSimpleGraph A).connectedComponentMk x.1)
                  (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr (hlift hr)) c) =
              (G.toSimpleGraph A).connectedComponentMk x
            by_cases hx : x = u₀
            · subst hx; simp
            · simp only [hx, ↓reduceDIte]; rfl
          right_inv := fun o => by
            cases o with
            | none =>
              change (if h : u₀ = u₀ then none else _) = none
              simp
            | some c =>
              obtain ⟨⟨x, hx⟩, rfl⟩ := c.exists_rep
              change (if h : x = u₀ then none else some (((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).connectedComponentMk ⟨x, h⟩)) =
                some (((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).connectedComponentMk ⟨x, hx⟩)
              simp [hx] }
    unfold ell
    omega
  · -- Case 2: u₀ has degree 2 in A
    have hinc_card : (A.filter fun e => G.u e = u₀ ∨ G.v e = u₀).card = 2 := hdeg2
    obtain ⟨e₁, e₂, he12, hinc_eq⟩ := Finset.card_eq_two.mp hinc_card
    have he₁_mem : e₁ ∈ A.filter (fun e => G.u e = u₀ ∨ G.v e = u₀) := by rw [hinc_eq]; simp
    have he₂_mem : e₂ ∈ A.filter (fun e => G.u e = u₀ ∨ G.v e = u₀) := by rw [hinc_eq]; simp
    have he₁A : e₁ ∈ A := (mem_filter.mp he₁_mem).1
    have he₂A : e₂ ∈ A := (mem_filter.mp he₂_mem).1
    have he₁_u : G.u e₁ = u₀ ∨ G.v e₁ = u₀ := (mem_filter.mp he₁_mem).2
    have he₂_u : G.u e₂ = u₀ ∨ G.v e₂ = u₀ := (mem_filter.mp he₂_mem).2
    let a : I := if G.u e₁ = u₀ then G.v e₁ else G.u e₁
    let b : I := if G.u e₂ = u₀ then G.v e₂ else G.u e₂
    have ha : a ≠ u₀ := by
      dsimp only [a]; split_ifs with h
      · exact h ▸ (G.loopless e₁).symm
      · exact h
    have hb : b ≠ u₀ := by
      dsimp only [b]; split_ifs with h
      · exact h ▸ (G.loopless e₂).symm
      · exact h
    have hpair1 : ({G.u e₁, G.v e₁} : Finset I) = {u₀, a} := by
      dsimp only [a]; rcases he₁_u with h | h
      · simp [h]
      · have hne : G.u e₁ ≠ u₀ := h ▸ G.loopless e₁
        simp only [hne, ↓reduceIte, h]
        ext x; simp [or_comm]
    have hpair2 : ({G.u e₂, G.v e₂} : Finset I) = {u₀, b} := by
      dsimp only [b]; rcases he₂_u with h | h
      · simp [h]
      · have hne : G.u e₂ ≠ u₀ := h ▸ G.loopless e₂
        simp only [hne, ↓reduceIte, h]
        ext x; simp [or_comm]
    -- Show a and b are already reachable in (G - u₀, A_in) via Component Handshaking!
    have hab_reach :
        ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      by_cases hab : a = b
      · have hsub : (⟨a, ha⟩ : delVert u₀) = ⟨b, hb⟩ := Subtype.ext hab
        rw [hsub]
      · let A' : Finset E := A \ {e₁, e₂}
        have hA'_no : ∀ e ∈ A', G.u e ≠ u₀ ∧ G.v e ≠ u₀ := by
          intro e he
          rcases mem_sdiff.mp he with ⟨heA, he12'⟩
          have hnot : e ∉ A.filter (fun e => G.u e = u₀ ∨ G.v e = u₀) := by
            rw [hinc_eq]; exact he12'
          simp only [mem_filter, heA, true_and, not_or] at hnot
          exact hnot
        have hA'_bd : G.boundary A' = {a, b} := by
          have hsd : A' = symmDiff A {e₁, e₂} := by
            ext e; simp only [A', mem_sdiff, mem_symmDiff, mem_insert, mem_singleton]
            constructor
            · exact fun h => Or.inl h
            · rintro (h | ⟨rfl | rfl, hna⟩)
              · exact h
              · exact absurd he₁A hna
              · exact absurd he₂A hna
          have hpair_sd : ({e₁, e₂} : Finset E) = symmDiff {e₁} {e₂} := by
            ext e; simp only [mem_insert, mem_singleton, mem_symmDiff]
            by_cases h1 : e = e₁ <;> by_cases h2 : e = e₂ <;> simp [h1, h2]
            · exact absurd (h1.symm.trans h2) he12
            · subst h1; exact he12
            · subst h2; exact he12.symm
          rw [hsd, G.boundary_symmDiff, hAbd, ← Finset.bot_eq_empty, bot_symmDiff,
              hpair_sd, G.boundary_symmDiff, G.boundary_singleton, G.boundary_singleton,
              hpair1, hpair2]
          ext x
          simp only [mem_symmDiff, mem_insert, mem_singleton]
          by_cases hxu : x = u₀
          · subst hxu; simp [ha.symm, hb.symm]
          · by_cases hxa : x = a
            · subst hxa; simp [ha, hab]
            · by_cases hxb : x = b
              · subst hxb; simp [hb, Ne.symm hab]
              · simp [hxu, hxa, hxb]
        have hA'_coset : A' ∈ G.coset {a, b} := by
          simp only [coset, mem_filter, mem_univ, true_and]; exact hA'_bd
        have hNT := G.NT_eq_one_of_card_two (Finset.card_pair hab) hA'_coset
        unfold NT at hNT
        have himg_eq : ({a, b} : Finset I).image (G.toSimpleGraph A').connectedComponentMk =
            {(G.toSimpleGraph A').connectedComponentMk a,
             (G.toSimpleGraph A').connectedComponentMk b} := by
          ext c; simp
        rw [himg_eq] at hNT
        have hmk_eq : (G.toSimpleGraph A').connectedComponentMk a =
            (G.toSimpleGraph A').connectedComponentMk b := by
          by_contra hne
          rw [Finset.card_pair hne] at hNT
          omega
        have hreachA' : (G.toSimpleGraph A').Reachable a b :=
          SimpleGraph.ConnectedComponent.exact hmk_eq
        -- Lift walk in A' (which never touches u₀) directly into (G - u₀, A_in)
        obtain ⟨w⟩ := hreachA'
        have hwalk : ∀ {x y : I} (hx : x ≠ u₀) (hy : y ≠ u₀),
            (G.toSimpleGraph A').Walk x y →
            ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y hx hy w'
          induction w' with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons p q r hadj rest ih =>
            rcases hadj with ⟨e, heA', hpq⟩
            have hne := hA'_no e heA'
            have hq : q ≠ u₀ := by
              rcases hpq with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hne.2; exact hne.1]
            have hadj_in : ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).Adj
                ⟨p, hx⟩ ⟨q, hq⟩ := by
              refine ⟨⟨e, hne⟩, ?_, ?_⟩
              · simp [restrictDel, (mem_sdiff.mp heA').1]
              · rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
                · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
            exact hadj_in.reachable.trans (ih hq hy)
        exact hwalk ha hb w
    -- Now the f-map bijection gives κ(G, A) = κ(G - u₀, A_in)!
    let f : I → delVert u₀ := fun x => if h : x = u₀ then ⟨a, ha⟩ else ⟨x, h⟩
    have hf_reach : ∀ {x y : I}, (G.toSimpleGraph A).Reachable x y →
        ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).Reachable (f x) (f y) := by
      intro x y ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q r hadj rest ih =>
        have hstep : ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).Reachable (f p) (f q) := by
          rcases hadj with ⟨e, heA, hpq⟩
          by_cases hinc : G.u e = u₀ ∨ G.v e = u₀
          · have he_in : e ∈ ({e₁, e₂} : Finset E) := by
              rw [← hinc_eq]; exact mem_filter.mpr ⟨heA, hinc⟩
            have hboth : ∀ z, z = G.u e ∨ z = G.v e →
                ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).Reachable ⟨a, ha⟩ (f z) := by
              intro z hz
              rcases mem_insert.mp he_in with rfl | h2
              · have hz' : z ∈ ({u₀, a} : Finset I) := by
                  rw [← hpair1]; simp only [mem_insert, mem_singleton]; exact hz
                rcases mem_insert.mp hz' with rfl | hza
                · simp [f]
                · rw [mem_singleton.mp hza]; simp [f, ha]
              · rw [mem_singleton.mp h2] at hz
                have hz' : z ∈ ({u₀, b} : Finset I) := by
                  rw [← hpair2]; simp only [mem_insert, mem_singleton]; exact hz
                rcases mem_insert.mp hz' with rfl | hzb
                · simp [f]
                · rw [mem_singleton.mp hzb]; simp only [f, hb, ↓reduceDIte]; exact hab_reach
            have hp_r : ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).Reachable ⟨a, ha⟩ (f p) :=
              hboth p (by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
            have hq_r : ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).Reachable ⟨a, ha⟩ (f q) :=
              hboth q (by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
            exact hp_r.symm.trans hq_r
          · rw [not_or] at hinc
            have hp : p ≠ u₀ := by
              rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hinc.1; exact hinc.2]
            have hq : q ≠ u₀ := by
              rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hinc.2; exact hinc.1]
            simp only [f, hp, hq, ↓reduceDIte]
            have hadj_in : ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).Adj
                ⟨p, hp⟩ ⟨q, hq⟩ := by
              refine ⟨⟨e, hinc⟩, ?_, ?_⟩
              · simp [restrictDel, heA]
              · rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
                · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
            exact hadj_in.reachable
        exact hstep.trans ih
    have hu₀_a : (G.toSimpleGraph A).Reachable u₀ a := by
      have hadj : (G.toSimpleGraph A).Adj u₀ a := by
        refine ⟨e₁, he₁A, ?_⟩
        dsimp only [a]
        rcases he₁_u with h | h
        · simp [h]
        · have hne : G.u e₁ ≠ u₀ := h ▸ G.loopless e₁
          simp [hne, h]
      exact hadj.reachable
    have hkappa_eq : G.kappa A = (G.deleteVertex u₀).kappa (G.restrictDel u₀ A) := by
      unfold kappa
      apply Fintype.card_congr
      refine
        { toFun := Quot.lift
            (fun x => ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).connectedComponentMk (f x))
            (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr (hf_reach hr))
          invFun := Quot.lift (fun x : delVert u₀ => (G.toSimpleGraph A).connectedComponentMk x.1)
            (fun _ _ hr => SimpleGraph.ConnectedComponent.eq.mpr (hlift hr))
          left_inv := fun c => by
            obtain ⟨x, rfl⟩ := c.exists_rep
            change (G.toSimpleGraph A).connectedComponentMk (f x).1 = (G.toSimpleGraph A).connectedComponentMk x
            by_cases hx : x = u₀
            · subst hx; simp only [f, ↓reduceDIte]
              exact SimpleGraph.ConnectedComponent.eq.mpr hu₀_a.symm
            · simp [f, hx]
          right_inv := fun c => by
            obtain ⟨⟨x, hx⟩, rfl⟩ := c.exists_rep
            change ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).connectedComponentMk (f x) =
              ((G.deleteVertex u₀).toSimpleGraph (G.restrictDel u₀ A)).connectedComponentMk ⟨x, hx⟩
            simp [f, hx] }
    unfold ell
    omega

/-- **Full Partition-Level Blackboard Cap Identity (Lemma 7.1):**
For any finite loopless multigraph `B` with a cap vertex `u` (`deg_B(u) ≤ 3`, and at least
one other vertex), any partition `π : V → I` keeping `{u}` as a singleton part
(`∀ x, π x = π u ↔ x = u`), and any even subgraph `A ∈ B.coset ∅`:
`ℓ_in(P, A) + 2 = ℓ_{P⁺}(A)`. -/
theorem cap_identity_exact (B : Multigraph V E) (u : V) (hother : ∃ x : V, x ≠ u)
    (hdeg3 : B.deg Finset.univ u ≤ 3) (π : V → I) (hcap : ∀ x : V, π x = π u ↔ x = u)
    {A : Finset E} (hA : A ∈ B.coset ∅) :
    ((B.quotientGraph π).deleteVertex (π u)).ell
        ((B.quotientGraph π).restrictDel (π u) (B.projEdges π A)) + 2 =
      (B.quotientGraph π).ell (B.projEdges π A) := by
  obtain ⟨x, hx⟩ := hother
  have hotherI : ∃ i : I, i ≠ π u := ⟨π x, fun h => hx ((hcap x).mp h)⟩
  have hdeg_eq : (B.quotientGraph π).deg Finset.univ (π u) = B.deg Finset.univ u := by
    have h1 := B.deg_projEdges_eq_card_inter_edgesCut π Finset.univ (π u)
    have hproj : B.projEdges π Finset.univ = Finset.univ := by ext e; simp [projEdges]
    rw [hproj] at h1
    rw [h1]
    have hfilt : (Finset.univ.filter fun v => π v = π u) = {u} := by
      ext v; simp [hcap]
    rw [hfilt, Finset.univ_inter]
    unfold edgesCut deg
    congr 1; ext e
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    have hne := B.loopless e
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact Or.inl h; exact Or.inr h]
    · rintro (h | h)
      · left; exact ⟨h, fun h' => hne (h.trans h'.symm)⟩
      · right; exact ⟨fun h' => hne (h'.trans h.symm), h⟩
  exact (B.quotientGraph π).cap_identity_quotient (π u) hotherI
    (hdeg_eq.le.trans hdeg3) (B.projEdges_mem_coset_empty π hA)

omit [Fintype I] in
/-- Exact crossing-edge count split for a degree-3 cap vertex:
`|δ_B P⁺| = |δ_{B-u} P| + 3`. -/
lemma card_crossEdge_eq_delEdge_add_three (B : Multigraph V E) (u : V)
    (hdeg3 : B.deg Finset.univ u = 3) (π : V → I) (hcap : ∀ x : V, π x = π u ↔ x = u) :
    Fintype.card (B.crossEdge π) =
      Fintype.card ((B.quotientGraph π).delEdge (π u)) + 3 := by
  have hsplit := (B.quotientGraph π).card_eq_card_restrictDel_add_deg (π u) Finset.univ
  have hres : (B.quotientGraph π).restrictDel (π u) Finset.univ = Finset.univ := by
    ext e; simp [restrictDel]
  have hdeg_eq : (B.quotientGraph π).deg Finset.univ (π u) = B.deg Finset.univ u := by
    have h1 := B.deg_projEdges_eq_card_inter_edgesCut π Finset.univ (π u)
    have hproj : B.projEdges π Finset.univ = Finset.univ := by ext e; simp [projEdges]
    rw [hproj] at h1
    rw [h1]
    have hfilt : (Finset.univ.filter fun v => π v = π u) = {u} := by
      ext v; simp [hcap]
    rw [hfilt, Finset.univ_inter]
    unfold edgesCut deg
    congr 1; ext e
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    have hne := B.loopless e
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact Or.inl h; exact Or.inr h]
    · rintro (h | h)
      · left; exact ⟨h, fun h' => hne (h.trans h'.symm)⟩
      · right; exact ⟨fun h' => hne (h'.trans h.symm), h⟩
  rw [Finset.card_univ, hres, Finset.card_univ, hdeg_eq, hdeg3] at hsplit
  exact hsplit

/-- **Blackboard Cap Budget Equivalence (Lemma 7.1):**
For any degree-3 cap vertex `u`, any probability weights `μ` on `B.coset ∅` (`∑ μ A = 1`),
and any edgewise target `w : ℚ`,
`∑ μ A * ℓ_in(P, A) ≤ w |δ_{B-u} P| ↔ 3w - 2 ≤ w |δ_B P⁺| - ∑ μ A * ℓ_{P⁺}(A)`. -/
theorem cap_identity_budget_equiv (B : Multigraph V E) (u : V) (hother : ∃ x : V, x ≠ u)
    (hdeg3 : B.deg Finset.univ u = 3) (π : V → I) (hcap : ∀ x : V, π x = π u ↔ x = u)
    (μ : Finset E → ℚ) (hsum1 : ∑ A ∈ B.coset ∅, μ A = 1) (w : ℚ) :
    (∑ A ∈ B.coset ∅, μ A *
        (((B.quotientGraph π).deleteVertex (π u)).ell
          ((B.quotientGraph π).restrictDel (π u) (B.projEdges π A)) : ℚ)) ≤
      w * (Fintype.card ((B.quotientGraph π).delEdge (π u)) : ℚ) ↔
    3 * w - 2 ≤
      w * (Fintype.card (B.crossEdge π) : ℚ) -
      ∑ A ∈ B.coset ∅, μ A * (((B.quotientGraph π).ell (B.projEdges π A) : ℚ)) := by
  set s_in : ℚ := ∑ A ∈ B.coset ∅, μ A *
    (((B.quotientGraph π).deleteVertex (π u)).ell
      ((B.quotientGraph π).restrictDel (π u) (B.projEdges π A)) : ℚ)
  set s_plus : ℚ := ∑ A ∈ B.coset ∅, μ A * (((B.quotientGraph π).ell (B.projEdges π A) : ℚ))
  set m_in : ℚ := (Fintype.card ((B.quotientGraph π).delEdge (π u)) : ℚ)
  set m_plus : ℚ := (Fintype.card (B.crossEdge π) : ℚ)
  have hcards : m_plus = m_in + 3 := by
    dsimp only [m_plus, m_in]
    exact_mod_cast B.card_crossEdge_eq_delEdge_add_three u hdeg3 π hcap
  have hsum_eq : s_in + 2 = s_plus := by
    calc s_in + 2
        = s_in + (∑ A ∈ B.coset ∅, μ A * 2) := by
          rw [← Finset.sum_mul, hsum1, one_mul]
      _ = ∑ A ∈ B.coset ∅, μ A *
            ((((B.quotientGraph π).deleteVertex (π u)).ell
              ((B.quotientGraph π).restrictDel (π u) (B.projEdges π A)) : ℚ) + 2) := by
          dsimp only [s_in]; rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro A _; ring
      _ = s_plus := by
          apply Finset.sum_congr rfl
          intro A hA
          congr 1
          exact_mod_cast B.cap_identity_exact u hother hdeg3.le π hcap hA
  change s_in ≤ w * m_in ↔ 3 * w - 2 ≤ w * m_plus - s_plus
  rw [hcards]
  constructor <;> intro h <;> linarith

/-! ## Section 3: Vertex Merging & Merged-Root Domination (`lem:merge`) -/

/-- Vertex type after identifying `a` and `b` (`b` is absorbed into `a`). -/
abbrev mergeVert (b : V) : Type _ := {v : V // v ≠ b}

/-- Vertex identification map sending `b ↦ a` and fixing all other vertices. -/
def mergeMap (a b : V) (hab : a ≠ b) (v : V) : mergeVert b :=
  if h : v = b then ⟨a, hab⟩ else ⟨v, h⟩

/-- Edges between `a` and `b` (which become loops upon identifying `a` and `b` and are dropped). -/
def betweenEdges (J : Multigraph V E) (a b : V) : Finset E :=
  Finset.univ.filter fun e => (J.u e = a ∧ J.v e = b) ∨ (J.u e = b ∧ J.v e = a)

/-- Surviving edge subtype after identifying `a` and `b` and discarding parallel `a`-`b` edges. -/
abbrev mergeEdge (J : Multigraph V E) (a b : V) : Type _ :=
  {e : E // ¬ ((J.u e = a ∧ J.v e = b) ∨ (J.u e = b ∧ J.v e = a))}

/-- Merged multigraph `J* = J / {a, b}` (loopless, preserving all other parallel edges). -/
def mergeGraph (J : Multigraph V E) (a b : V) (hab : a ≠ b) :
    Multigraph (mergeVert b) (J.mergeEdge a b) where
  u e := mergeMap a b hab (J.u e.1)
  v e := mergeMap a b hab (J.v e.1)
  loopless e h := by
    have hval := congrArg Subtype.val h
    simp only [mergeMap] at hval
    split_ifs at hval with hu hv hv
    · exact J.loopless e.1 (hu.trans hv.symm)
    · exact e.2 (Or.inr ⟨hu, hval.symm⟩)
    · exact e.2 (Or.inl ⟨hval, hv⟩)
    · exact J.loopless e.1 hval

lemma card_mergeVert_add_one (b : V) : Fintype.card (mergeVert b) + 1 = Fintype.card V := by
  have h1 : Fintype.card (mergeVert b) = (Finset.univ.erase b).card := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun x _ => x.1)
    · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro x hx; exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩
  rw [h1, Finset.card_erase_add_one (Finset.mem_univ b), Finset.card_univ]

omit [Fintype V] [DecidableEq E] in
lemma card_mergeEdge_add_between (J : Multigraph V E) (a b : V) :
    Fintype.card (J.mergeEdge a b) + (J.betweenEdges a b).card = Fintype.card E := by
  have h1 : Fintype.card (J.mergeEdge a b) =
      (Finset.univ.filter fun e => ¬ ((J.u e = a ∧ J.v e = b) ∨ (J.u e = b ∧ J.v e = a))).card := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun e _ => e.1)
    · intro e _; simp only [mem_filter, mem_univ, true_and]; exact e.2
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he; simp only [mem_filter, mem_univ, true_and] at he; exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
  rw [h1, betweenEdges, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

omit [Fintype V] [DecidableEq E] in
lemma connected_mergeGraph (J : Multigraph V E) (hconn : J.Connected) (a b : V) (hab : a ≠ b) :
    (J.mergeGraph a b hab).Connected := by
  intro x y
  obtain ⟨w⟩ := hconn x.1 y.1
  have hwalk : ∀ {p q : V}, (J.toSimpleGraph Finset.univ).Walk p q →
      ((J.mergeGraph a b hab).toSimpleGraph Finset.univ).Reachable
        (mergeMap a b hab p) (mergeMap a b hab q) := by
    intro p q w'
    induction w' with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u₁ u₂ u₃ hadj rest ih =>
      rcases hadj with ⟨e, _, huv⟩
      by_cases hbet : (J.u e = a ∧ J.v e = b) ∨ (J.u e = b ∧ J.v e = a)
      · have heq : mergeMap a b hab u₁ = mergeMap a b hab u₂ := by
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp [mergeMap, h1, h2, hab]
        rwa [heq]
      · have hadj' : ((J.mergeGraph a b hab).toSimpleGraph Finset.univ).Adj
            (mergeMap a b hab u₁) (mergeMap a b hab u₂) := by
          refine ⟨⟨e, hbet⟩, Finset.mem_univ _, ?_⟩
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        exact hadj'.reachable.trans ih
  have hr := hwalk w
  simp only [mergeMap, x.2, y.2, ↓reduceDIte] at hr
  exact hr

/-- Bridgelessness (every edge lies in some even subgraph) is preserved by `mergeGraph`. -/
lemma even_cover_mergeGraph (J : Multigraph V E) (a b : V) (hab : a ≠ b)
    (hcov : ∀ e : E, ∃ C ∈ J.coset ∅, e ∈ C) :
    ∀ e : J.mergeEdge a b, ∃ C ∈ (J.mergeGraph a b hab).coset ∅, e ∈ C := by
  intro e
  obtain ⟨C, hC, heC⟩ := hcov e.1
  let C' : Finset (J.mergeEdge a b) := Finset.univ.filter fun e' => e'.1 ∈ C
  refine ⟨C', ?_, by simp [C', heC]⟩
  have hbd_q := J.projEdges_mem_coset_empty (mergeMap a b hab) hC
  simp only [coset, mem_filter, mem_univ, true_and] at hbd_q ⊢
  -- C' is literally the quotient projection of C under mergeMap!
  have hdeg : ∀ x : mergeVert b,
      (J.mergeGraph a b hab).deg C' x = (J.quotientGraph (mergeMap a b hab)).deg (J.projEdges (mergeMap a b hab) C) x := by
    intro x
    unfold deg C' projEdges quotientGraph mergeGraph
    apply Finset.card_bij (fun e' _ => ⟨e'.1, (J.mergeGraph a b hab).loopless e'⟩)
    · intro e' he'
      simp only [mem_filter, mem_univ, true_and] at he' ⊢
      exact he'
    · intro e₁ _ e₂ _ h; exact Subtype.ext (congrArg (fun z : J.crossEdge (mergeMap a b hab) => z.1) h)
    · intro e' he'
      simp only [mem_filter, mem_univ, true_and] at he'
      have hbet : ¬ ((J.u e'.1 = a ∧ J.v e'.1 = b) ∨ (J.u e'.1 = b ∧ J.v e'.1 = a)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact e'.2 (by simp [mergeMap, h1, h2, hab])
        · exact e'.2 (by simp [mergeMap, h1, h2, hab])
      exact ⟨⟨e'.1, hbet⟩, by simp only [mem_filter, mem_univ, true_and]; exact he', Subtype.ext rfl⟩
  ext x
  rw [mem_boundary, hdeg x, ← (J.quotientGraph (mergeMap a b hab)).mem_boundary, hbd_q]

/-- **Lemma `lem:merge` (Merged-Root Component Domination, division-free integer form):**
For ANY finite connected loopless multigraph `J` and ANY distinct vertices `a ≠ b`:
`|J*_∅| * ∑_{A ∈ J_{a,b}} κ(J, A) ≤ |J_{a,b}| * ∑_{U ∈ J*_∅} κ(J*, U)`. -/
theorem merged_root_kappa_domination (J : Multigraph V E) (hconn : J.Connected)
    (a b : V) (hab : a ≠ b) :
    ((J.mergeGraph a b hab).coset ∅).card * (∑ A ∈ J.coset {a, b}, J.kappa A) ≤
      (J.coset {a, b}).card *
        (∑ U ∈ (J.mergeGraph a b hab).coset ∅, (J.mergeGraph a b hab).kappa U) := by
  let J' := J.mergeGraph a b hab
  let r : mergeVert b := ⟨a, hab⟩
  have : Nonempty V := ⟨a⟩
  have : Nonempty (mergeVert b) := ⟨r⟩
  have hconn' : J'.Connected := J.connected_mergeGraph hconn a b hab
  -- Step 1: reduce κ to 1 + Nout on both sides
  have hsumL : ∑ A ∈ J.coset {a, b}, J.kappa A =
      (J.coset {a, b}).card + ∑ A ∈ J.coset {a, b}, J.Nout {a, b} A := by
    calc ∑ A ∈ J.coset {a, b}, J.kappa A
        = ∑ A ∈ J.coset {a, b}, (J.Nout {a, b} A + 1) := by
          apply Finset.sum_congr rfl; intro A hA
          rw [J.kappa_eq_Nout_add_NT {a, b} A, J.NT_eq_one_of_card_two (Finset.card_pair hab) hA]
      _ = (∑ A ∈ J.coset {a, b}, J.Nout {a, b} A) + (J.coset {a, b}).card := by
          rw [Finset.sum_add_distrib]; simp
      _ = (J.coset {a, b}).card + ∑ A ∈ J.coset {a, b}, J.Nout {a, b} A := add_comm _ _
  have hsumR : ∑ U ∈ J'.coset ∅, J'.kappa U =
      (J'.coset ∅).card + ∑ U ∈ J'.coset ∅, J'.Nout {r} U := by
    calc ∑ U ∈ J'.coset ∅, J'.kappa U
        = ∑ U ∈ J'.coset ∅, (J'.Nout {r} U + 1) := by
          apply Finset.sum_congr rfl; intro U _
          rw [J'.kappa_eq_Nout_add_NT {r} U]
          unfold NT; simp
      _ = (∑ U ∈ J'.coset ∅, J'.Nout {r} U) + (J'.coset ∅).card := by
          rw [Finset.sum_add_distrib]; simp
      _ = (J'.coset ∅).card + ∑ U ∈ J'.coset ∅, J'.Nout {r} U := add_comm _ _
  -- Step 2: double-count Nout via validOutPairs
  have hNoutL : ∑ A ∈ J.coset {a, b}, J.Nout {a, b} A =
      ∑ p ∈ J.validOutPairs {a, b}, (J.extSet p.1 p.2 {a, b}).card := by
    calc ∑ A ∈ J.coset {a, b}, J.Nout {a, b} A
        = ∑ A ∈ J.coset {a, b}, ((J.validOutPairs {a, b}).filter fun p => A ∈ J.extSet p.1 p.2 {a, b}).card :=
          Finset.sum_congr rfl fun A hA => J.Nout_eq_card_validOutPairs {a, b} (Finset.Subset.refl _) hA
      _ = ∑ A ∈ J.coset {a, b}, ∑ p ∈ J.validOutPairs {a, b}, if A ∈ J.extSet p.1 p.2 {a, b} then 1 else 0 :=
          Finset.sum_congr rfl fun A _ => Finset.card_filter _ _
      _ = ∑ p ∈ J.validOutPairs {a, b}, ∑ A ∈ J.coset {a, b}, if A ∈ J.extSet p.1 p.2 {a, b} then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ p ∈ J.validOutPairs {a, b}, (J.extSet p.1 p.2 {a, b}).card := by
          apply Finset.sum_congr rfl; intro p _
          rw [← Finset.card_filter]; congr 1; ext A; simp [extSet]
  have hNoutR : ∑ U ∈ J'.coset ∅, J'.Nout {r} U =
      ∑ q ∈ J'.validOutPairs {r}, (J'.extSet q.1 q.2 ∅).card := by
    calc ∑ U ∈ J'.coset ∅, J'.Nout {r} U
        = ∑ U ∈ J'.coset ∅, ((J'.validOutPairs {r}).filter fun q => U ∈ J'.extSet q.1 q.2 ∅).card :=
          Finset.sum_congr rfl fun U hU => J'.Nout_eq_card_validOutPairs {r} (Finset.empty_subset _) hU
      _ = ∑ U ∈ J'.coset ∅, ∑ q ∈ J'.validOutPairs {r}, if U ∈ J'.extSet q.1 q.2 ∅ then 1 else 0 :=
          Finset.sum_congr rfl fun U _ => Finset.card_filter _ _
      _ = ∑ q ∈ J'.validOutPairs {r}, ∑ U ∈ J'.coset ∅, if U ∈ J'.extSet q.1 q.2 ∅ then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ q ∈ J'.validOutPairs {r}, (J'.extSet q.1 q.2 ∅).card := by
          apply Finset.sum_congr rfl; intro q _
          rw [← Finset.card_filter]; congr 1; ext U; simp [extSet]
  -- Step 3: bijection from J.validOutPairs {a, b} to J'.validOutPairs {r}
  let mapK : Finset V → Finset (mergeVert b) := fun K => Finset.univ.filter fun v => v.1 ∈ K
  let mapF : Finset E → Finset (J.mergeEdge a b) := fun F => Finset.univ.filter fun e => e.1 ∈ F
  have hpair_bij : ∑ q ∈ J'.validOutPairs {r}, (J'.extSet q.1 q.2 ∅).card =
      ∑ p ∈ J.validOutPairs {a, b}, (J'.extSet (mapK p.1) (mapF p.2) ∅).card := by
    symm
    apply Finset.sum_bij (fun p _ => (mapK p.1, mapF p.2))
    · intro p hp
      simp only [validOutPairs, mem_filter, mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨v₀, hv₀⟩, hdisj, hFsub, hFbd, hconnK⟩
      have hna : a ∉ p.1 := fun h => Finset.disjoint_left.mp hdisj h (by simp)
      have hnb : b ∉ p.1 := fun h => Finset.disjoint_left.mp hdisj h (by simp)
      have hv₀_ne : v₀ ≠ b := fun h => hnb (h ▸ hv₀)
      refine ⟨⟨⟨v₀, hv₀_ne⟩, by simp [mapK, hv₀]⟩, ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_singleton_right]; simp [mapK, r, hna]
      · intro e he
        simp only [mapF, edgesIn, mapK, mem_filter, mem_univ, true_and] at he ⊢
        have hin := hFsub he
        simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
        have hu_ne : J.u e.1 ≠ b := fun h => hnb (h ▸ hin.1)
        have hv_ne : J.v e.1 ≠ b := fun h => hnb (h ▸ hin.2)
        simp [J', mergeGraph, mergeMap, hu_ne, hv_ne, hin]
      · ext x
        rw [mem_boundary]
        simp only [notMem_empty, iff_false]
        have hdeg_eq : J'.deg (mapF p.2) x = J.deg p.2 x.1 := by
          unfold deg mapF
          apply Finset.card_bij (fun e _ => e.1)
          · intro e he
            simp only [mem_filter, mem_univ, true_and] at he ⊢
            refine ⟨he.1, ?_⟩
            have hin := hFsub he.1
            simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
            have hu_ne : J.u e.1 ≠ b := fun h => hnb (h ▸ hin.1)
            have hv_ne : J.v e.1 ≠ b := fun h => hnb (h ▸ hin.2)
            rcases he.2 with h1 | h2
            · left; have := congrArg Subtype.val h1; simpa [J', mergeGraph, mergeMap, hu_ne] using this
            · right; have := congrArg Subtype.val h2; simpa [J', mergeGraph, mergeMap, hv_ne] using this
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro e he
            simp only [mem_filter] at he
            have hin := hFsub he.1
            simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
            have hu_ne : J.u e ≠ b := fun h => hnb (h ▸ hin.1)
            have hv_ne : J.v e ≠ b := fun h => hnb (h ▸ hin.2)
            have hbet : ¬ ((J.u e = a ∧ J.v e = b) ∨ (J.u e = b ∧ J.v e = a)) := by
              rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> [exact hv_ne h2; exact hu_ne h1]
            refine ⟨⟨e, hbet⟩, ?_, rfl⟩
            simp only [mem_filter, mem_univ, true_and]
            refine ⟨he.1, ?_⟩
            rcases he.2 with h1 | h2
            · left; exact Subtype.ext (by simp only [J', mergeGraph, mergeMap, hu_ne, ↓reduceDIte]; exact h1)
            · right; exact Subtype.ext (by simp only [J', mergeGraph, mergeMap, hv_ne, ↓reduceDIte]; exact h2)
        rw [hdeg_eq, ← J.mem_boundary, hFbd]; simp
      · intro x hx y hy
        simp only [mapK, mem_filter, mem_univ, true_and] at hx hy
        obtain ⟨w⟩ := hconnK x.1 hx y.1 hy
        have hwalk : ∀ {u₁ u₂ : V} (hu₁ : u₁ ≠ b) (hu₂ : u₂ ≠ b),
            (J.toSimpleGraph p.2).Walk u₁ u₂ →
            (J'.toSimpleGraph (mapF p.2)).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := by
          intro u₁ u₂ hu₁ hu₂ w'
          induction w' with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons s₁ s₂ s₃ hadj rest ih =>
            rcases hadj with ⟨e, heF, hs⟩
            have hin := hFsub heF
            simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
            have hne_u : J.u e ≠ b := fun h => hnb (h ▸ hin.1)
            have hne_v : J.v e ≠ b := fun h => hnb (h ▸ hin.2)
            have hs₂ : s₂ ≠ b := by rcases hs with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hne_v; exact hne_u]
            have hbet : ¬ ((J.u e = a ∧ J.v e = b) ∨ (J.u e = b ∧ J.v e = a)) := by
              rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> [exact hne_v h2; exact hne_u h1]
            have hadj' : (J'.toSimpleGraph (mapF p.2)).Adj ⟨s₁, hu₁⟩ ⟨s₂, hs₂⟩ := by
              refine ⟨⟨e, hbet⟩, by simp [mapF, heF], ?_⟩
              rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨Subtype.ext (by simp only [J', mergeGraph, mergeMap, hne_u, ↓reduceDIte]; exact h1),
                             Subtype.ext (by simp only [J', mergeGraph, mergeMap, hne_v, ↓reduceDIte]; exact h2)⟩
              · right; exact ⟨Subtype.ext (by simp only [J', mergeGraph, mergeMap, hne_u, ↓reduceDIte]; exact h1),
                              Subtype.ext (by simp only [J', mergeGraph, mergeMap, hne_v, ↓reduceDIte]; exact h2)⟩
            exact hadj'.reachable.trans (ih hs₂ hu₂)
        exact hwalk x.2 y.2 w
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [validOutPairs, mem_filter, mem_univ, true_and] at hp₁ hp₂
      have hKeq : mapK p₁.1 = mapK p₂.1 := congrArg Prod.fst heq
      have hFeq : mapF p₁.2 = mapF p₂.2 := congrArg Prod.snd heq
      have hnb₁ : b ∉ p₁.1 := fun h => Finset.disjoint_left.mp hp₁.2.1 h (by simp)
      have hnb₂ : b ∉ p₂.1 := fun h => Finset.disjoint_left.mp hp₂.2.1 h (by simp)
      have hp1_eq : p₁.1 = p₂.1 := by
        ext v
        by_cases hvb : v = b
        · subst hvb; simp [hnb₁, hnb₂]
        · have hmem := Finset.ext_iff.mp hKeq ⟨v, hvb⟩
          simpa [mapK] using hmem
      have hp2_eq : p₁.2 = p₂.2 := by
        ext e
        by_cases hbet : (J.u e = a ∧ J.v e = b) ∨ (J.u e = b ∧ J.v e = a)
        · have h1 : e ∉ p₁.2 := by
            intro h; have hin := hp₁.2.2.1 h
            simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
            rcases hbet with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hnb₁ (h2 ▸ hin.2); exact hnb₁ (h1 ▸ hin.1)]
          have h2 : e ∉ p₂.2 := by
            intro h; have hin := hp₂.2.2.1 h
            simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
            rcases hbet with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hnb₂ (h2 ▸ hin.2); exact hnb₂ (h1 ▸ hin.1)]
          simp [h1, h2]
        · have hmem := Finset.ext_iff.mp hFeq ⟨e, hbet⟩
          simpa [mapF] using hmem
      exact Prod.ext hp1_eq hp2_eq
    · intro q hq
      simp only [validOutPairs, mem_filter, mem_univ, true_and] at hq
      rcases hq with ⟨⟨x₀, hx₀⟩, hdisj, hFsub, hFbd, hconnK⟩
      let K : Finset V := q.1.image Subtype.val
      let F : Finset E := q.2.image Subtype.val
      have hr_not : r ∉ q.1 := fun h => Finset.disjoint_left.mp hdisj h (by simp)
      have hna : a ∉ K := by
        simp only [K, mem_image, not_exists, not_and]
        intro x hx hxa
        have hxr : x = r := Subtype.ext hxa
        exact hr_not (hxr ▸ hx)
      have hnb : b ∉ K := by
        simp only [K, mem_image, not_exists, not_and]
        intro x _ hxb; exact x.2 hxb
      have hmapK : mapK K = q.1 := by
        ext x
        simp only [mapK, K, mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun ⟨y, hy, h⟩ => Subtype.ext h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      have hmapF : mapF F = q.2 := by
        ext e
        simp only [mapF, F, mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun ⟨e', he', h⟩ => Subtype.ext h ▸ he', fun he => ⟨e, he, rfl⟩⟩
      refine ⟨(K, F), ?_, Prod.ext hmapK hmapF⟩
      simp only [validOutPairs, mem_filter, mem_univ, true_and]
      refine ⟨⟨x₀.1, Finset.mem_image_of_mem _ hx₀⟩, ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_right]; intro v hv
        rcases mem_insert.mp hv with rfl | hvb
        · exact hna
        · rw [mem_singleton.mp hvb]; exact hnb
      · intro e he
        rcases mem_image.mp he with ⟨e', he', rfl⟩
        have hin := hFsub he'
        simp only [edgesIn, mem_filter, mem_univ, true_and] at hin ⊢
        have hu_ne : J.u e'.1 ≠ b := by
          intro h; apply hr_not
          have h1 : mergeMap a b hab (J.u e'.1) = r := by simp [mergeMap, h, r]
          exact h1 ▸ hin.1
        have hv_ne : J.v e'.1 ≠ b := by
          intro h; apply hr_not
          have h1 : mergeMap a b hab (J.v e'.1) = r := by simp [mergeMap, h, r]
          exact h1 ▸ hin.2
        have hu_mem : ⟨J.u e'.1, hu_ne⟩ ∈ q.1 := by simpa [J', mergeGraph, mergeMap, hu_ne] using hin.1
        have hv_mem : ⟨J.v e'.1, hv_ne⟩ ∈ q.1 := by simpa [J', mergeGraph, mergeMap, hv_ne] using hin.2
        exact ⟨Finset.mem_image.mpr ⟨_, hu_mem, rfl⟩, Finset.mem_image.mpr ⟨_, hv_mem, rfl⟩⟩
      · ext v
        rw [mem_boundary]; simp only [notMem_empty, iff_false]
        by_cases hvb : v = b
        · rw [hvb]
          have h0 : J.deg F b = 0 := by
            unfold deg; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e heF
            rcases mem_image.mp heF with ⟨e', he', rfl⟩
            have hin := hFsub he'
            simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
            rintro (hu | hv)
            · exact hr_not (by simpa [J', mergeGraph, mergeMap, hu, r] using hin.1)
            · exact hr_not (by simpa [J', mergeGraph, mergeMap, hv, r] using hin.2)
          rw [h0]; decide
        · have hdeg_eq : J.deg F v = J'.deg q.2 ⟨v, hvb⟩ := by
            unfold deg F
            symm
            apply Finset.card_bij (fun e' _ => e'.1)
            · intro e' he'
              simp only [mem_filter] at he' ⊢
              have hin := hFsub he'.1
              simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
              have hu_ne : J.u e'.1 ≠ b := fun h => hr_not (by simpa [J', mergeGraph, mergeMap, h, r] using hin.1)
              have hv_ne : J.v e'.1 ≠ b := fun h => hr_not (by simpa [J', mergeGraph, mergeMap, h, r] using hin.2)
              refine ⟨Finset.mem_image_of_mem _ he'.1, ?_⟩
              rcases he'.2 with h1 | h2
              · left; have := congrArg Subtype.val h1; simpa [J', mergeGraph, mergeMap, hu_ne] using this
              · right; have := congrArg Subtype.val h2; simpa [J', mergeGraph, mergeMap, hv_ne] using this
            · intro e₁ _ e₂ _ h; exact Subtype.ext h
            · intro e he
              simp only [mem_filter] at he
              rcases mem_image.mp he.1 with ⟨e', he', rfl⟩
              have hin := hFsub he'
              simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
              have hu_ne : J.u e'.1 ≠ b := fun h => hr_not (by simpa [J', mergeGraph, mergeMap, h, r] using hin.1)
              have hv_ne : J.v e'.1 ≠ b := fun h => hr_not (by simpa [J', mergeGraph, mergeMap, h, r] using hin.2)
              refine ⟨e', ?_, rfl⟩
              simp only [mem_filter]
              refine ⟨he', ?_⟩
              rcases he.2 with h1 | h2
              · left; exact Subtype.ext (by simp only [J', mergeGraph, mergeMap, hu_ne, ↓reduceDIte]; exact h1)
              · right; exact Subtype.ext (by simp only [J', mergeGraph, mergeMap, hv_ne, ↓reduceDIte]; exact h2)
          rw [hdeg_eq, ← J'.mem_boundary, hFbd]; simp
      · intro u₁ hu₁ u₂ hu₂
        rcases mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
        rcases mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
        obtain ⟨w⟩ := hconnK x₁ hx₁ x₂ hx₂
        have hwalk : ∀ {z₁ z₂ : mergeVert b}, (J'.toSimpleGraph q.2).Walk z₁ z₂ →
            (J.toSimpleGraph F).Reachable z₁.1 z₂.1 := by
          intro z₁ z₂ w'
          induction w' with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons s₁ s₂ s₃ hadj rest ih =>
            rcases hadj with ⟨e', he', hs⟩
            have hin := hFsub he'
            simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
            have hu_ne : J.u e'.1 ≠ b := fun h => hr_not (by simpa [J', mergeGraph, mergeMap, h, r] using hin.1)
            have hv_ne : J.v e'.1 ≠ b := fun h => hr_not (by simpa [J', mergeGraph, mergeMap, h, r] using hin.2)
            have hadjJ : (J.toSimpleGraph F).Adj s₁.1 s₂.1 := by
              refine ⟨e'.1, Finset.mem_image_of_mem _ he', ?_⟩
              rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left
                exact ⟨by have := congrArg Subtype.val h1; simpa [J', mergeGraph, mergeMap, hu_ne] using this,
                       by have := congrArg Subtype.val h2; simpa [J', mergeGraph, mergeMap, hv_ne] using this⟩
              · right
                exact ⟨by have := congrArg Subtype.val h1; simpa [J', mergeGraph, mergeMap, hu_ne] using this,
                       by have := congrArg Subtype.val h2; simpa [J', mergeGraph, mergeMap, hv_ne] using this⟩
            exact hadjJ.reachable.trans ih
        exact hwalk w
    · intro _ _; rfl
  -- Step 4: term-by-term inequality via exact cycle-space nullity
  have hterm : ∀ p ∈ J.validOutPairs {a, b},
      (J'.coset ∅).card * (J.extSet p.1 p.2 {a, b}).card ≤
        (J.coset {a, b}).card * (J'.extSet (mapK p.1) (mapF p.2) ∅).card := by
    intro p hp
    simp only [validOutPairs, mem_filter, mem_univ, true_and] at hp
    rcases hp with ⟨_, hdisj, hFsub, hFbd, _⟩
    have hna : a ∉ p.1 := fun h => Finset.disjoint_left.mp hdisj h (by simp)
    have hnb : b ∉ p.1 := fun h => Finset.disjoint_left.mp hdisj h (by simp)
    have hExtL : (J.extSet p.1 p.2 {a, b}).card = (J.cosetIn (J.edgesOut p.1) {a, b}).card := by
      have h := J.extSet_card_eq (K := p.1) (F := p.2) (T₁ := ∅) (T₂ := {a, b})
        hFsub hFbd hdisj.symm
      simpa using h
    have hExtR : (J'.extSet (mapK p.1) (mapF p.2) ∅).card =
        (J'.cosetIn (J'.edgesOut (mapK p.1)) ∅).card := by
      have hF'sub : mapF p.2 ⊆ J'.edgesIn (mapK p.1) := by
        intro e he
        simp only [mapF, edgesIn, mapK, mem_filter, mem_univ, true_and] at he ⊢
        have hin := hFsub he
        simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
        have hu_ne : J.u e.1 ≠ b := fun h => hnb (h ▸ hin.1)
        have hv_ne : J.v e.1 ≠ b := fun h => hnb (h ▸ hin.2)
        simp [J', mergeGraph, mergeMap, hu_ne, hv_ne, hin]
      have hF'bd : J'.boundary (mapF p.2) = ∅ := by
        ext x; rw [mem_boundary]; simp only [notMem_empty, iff_false]
        have hdeg_eq : J'.deg (mapF p.2) x = J.deg p.2 x.1 := by
          unfold deg mapF
          apply Finset.card_bij (fun e _ => e.1)
          · intro e he
            simp only [mem_filter, mem_univ, true_and] at he ⊢
            have hin := hFsub he.1
            simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
            have hu_ne : J.u e.1 ≠ b := fun h => hnb (h ▸ hin.1)
            have hv_ne : J.v e.1 ≠ b := fun h => hnb (h ▸ hin.2)
            refine ⟨he.1, ?_⟩
            rcases he.2 with h1 | h2
            · left; have := congrArg Subtype.val h1; simpa [J', mergeGraph, mergeMap, hu_ne] using this
            · right; have := congrArg Subtype.val h2; simpa [J', mergeGraph, mergeMap, hv_ne] using this
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro e he
            simp only [mem_filter] at he
            have hin := hFsub he.1
            simp only [edgesIn, mem_filter, mem_univ, true_and] at hin
            have hu_ne : J.u e ≠ b := fun h => hnb (h ▸ hin.1)
            have hv_ne : J.v e ≠ b := fun h => hnb (h ▸ hin.2)
            have hbet : ¬ ((J.u e = a ∧ J.v e = b) ∨ (J.u e = b ∧ J.v e = a)) := by
              rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> [exact hv_ne h2; exact hu_ne h1]
            refine ⟨⟨e, hbet⟩, ?_, rfl⟩
            simp only [mem_filter, mem_univ, true_and]
            refine ⟨he.1, ?_⟩
            rcases he.2 with h1 | h2
            · left; exact Subtype.ext (by simp only [J', mergeGraph, mergeMap, hu_ne, ↓reduceDIte]; exact h1)
            · right; exact Subtype.ext (by simp only [J', mergeGraph, mergeMap, hv_ne, ↓reduceDIte]; exact h2)
        rw [hdeg_eq, ← J.mem_boundary, hFbd]; simp
      have h := J'.extSet_card_eq (K := mapK p.1) (F := mapF p.2) (T₁ := ∅) (T₂ := ∅)
        hF'sub hF'bd (Finset.disjoint_empty_left _)
      simpa using h
    rw [hExtL, hExtR]
    by_cases hreach : (J.toSimpleGraph (J.edgesOut p.1)).Reachable a b
    · -- a and b lie in the same component of edgesOut(p.1): exact equality!
      have hcos_out_ne : (J.cosetIn (J.edgesOut p.1) {a, b}).Nonempty := by
        obtain ⟨P, hPsub, hPbd⟩ := J.exists_boundary_symmDiff_pair hreach
        refine ⟨P, ?_⟩
        simp only [cosetIn, coset, mem_filter, mem_univ, true_and]
        refine ⟨?_, hPsub⟩
        rw [hPbd]
        ext x; simp only [mem_symmDiff, mem_singleton, mem_insert]
        by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [hxa, hxb]
        · exact absurd (hxa.symm.trans hxb) hab
        · subst hxa; exact hab
        · subst hxb; exact hab.symm
      obtain ⟨A₀, hA₀⟩ := hcos_out_ne
      rw [J.cosetIn_card_eq_of_mem hA₀, J.cosetIn_empty_card_eq_two_pow_nullity,
          J'.cosetIn_empty_card_eq_two_pow_nullity]
      have hJ_card : (J.coset {a, b}).card = 2 ^ J.nullity Finset.univ := by
        rw [J.coset_card_eq hconn (by rw [Finset.card_pair hab]; exact ⟨1, rfl⟩),
            J.coset_eq_cosetIn_univ, J.cosetIn_empty_card_eq_two_pow_nullity]
      have hJ'_card : (J'.coset ∅).card = 2 ^ J'.nullity Finset.univ := by
        rw [J'.coset_eq_cosetIn_univ, J'.cosetIn_empty_card_eq_two_pow_nullity]
      rw [hJ_card, hJ'_card, ← pow_add, ← pow_add]
      -- Show the two exponents are equal!
      have hkappa_out : J'.kappa (J'.edgesOut (mapK p.1)) = J.kappa (J.edgesOut p.1) := by
        have hiff : ∀ x y : V,
            (J'.toSimpleGraph (J'.edgesOut (mapK p.1))).Reachable
              (mergeMap a b hab x) (mergeMap a b hab y) ↔
            (J.toSimpleGraph (J.edgesOut p.1)).Reachable x y := by
          intro x y
          constructor
          · intro ⟨w⟩
            have hstep : ∀ {z₁ z₂ : mergeVert b},
                (J'.toSimpleGraph (J'.edgesOut (mapK p.1))).Walk z₁ z₂ →
                (J.toSimpleGraph (J.edgesOut p.1)).Reachable z₁.1 z₂.1 := by
              intro z₁ z₂ w'
              induction w' with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons s₁ s₂ s₃ hadj rest ih =>
                rcases hadj with ⟨e, heOut, hs⟩
                have heJ : e.1 ∈ J.edgesOut p.1 := by
                  simp only [edgesOut, mapK, mem_filter, mem_univ, true_and] at heOut ⊢
                  have hu : J.u e.1 ∉ p.1 := by
                    by_cases h : J.u e.1 = b
                    · rw [h]; exact hnb
                    · simpa [J', mergeGraph, mergeMap, h] using heOut.1
                  have hv : J.v e.1 ∉ p.1 := by
                    by_cases h : J.v e.1 = b
                    · rw [h]; exact hnb
                    · simpa [J', mergeGraph, mergeMap, h] using heOut.2
                  exact ⟨hu, hv⟩
                have hreach_m : ∀ v : V, (J.toSimpleGraph (J.edgesOut p.1)).Reachable (mergeMap a b hab v).1 v := by
                  intro v; by_cases hv : v = b
                  · subst hv; simp [mergeMap]; exact hreach
                  · simp [mergeMap, hv]
                have hadjJ : (J.toSimpleGraph (J.edgesOut p.1)).Adj (J.u e.1) (J.v e.1) :=
                  ⟨e.1, heJ, Or.inl ⟨rfl, rfl⟩⟩
                have hs12 : (J.toSimpleGraph (J.edgesOut p.1)).Reachable s₁.1 s₂.1 := by
                  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [← h1, ← h2]
                    exact (hreach_m (J.u e.1)).trans (hadjJ.reachable.trans (hreach_m (J.v e.1)).symm)
                  · rw [← h1, ← h2]
                    exact (hreach_m (J.v e.1)).trans (hadjJ.symm.reachable.trans (hreach_m (J.u e.1)).symm)
                exact hs12.trans ih
            have hm := hstep w
            have hx : (J.toSimpleGraph (J.edgesOut p.1)).Reachable x (mergeMap a b hab x).1 := by
              by_cases h : x = b
              · subst h; simp [mergeMap]; exact hreach.symm
              · simp [mergeMap, h]
            have hy : (J.toSimpleGraph (J.edgesOut p.1)).Reachable (mergeMap a b hab y).1 y := by
              by_cases h : y = b
              · subst h; simp [mergeMap]; exact hreach
              · simp [mergeMap, h]
            exact hx.trans (hm.trans hy)
          · intro ⟨w⟩
            induction w with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons s₁ s₂ s₃ hadj rest ih =>
              rcases hadj with ⟨e, heOut, hs⟩
              by_cases hbet : (J.u e = a ∧ J.v e = b) ∨ (J.u e = b ∧ J.v e = a)
              · have heq : mergeMap a b hab s₁ = mergeMap a b hab s₂ := by
                  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                    simp [mergeMap, h1, h2, hab]
                rwa [heq]
              · have heOut' : ⟨e, hbet⟩ ∈ J'.edgesOut (mapK p.1) := by
                  simp only [edgesOut, mapK, mem_filter, mem_univ, true_and] at heOut ⊢
                  constructor
                  · by_cases h : J.u e = b <;> simp [J', mergeGraph, mergeMap, h, hna, heOut.1]
                  · by_cases h : J.v e = b <;> simp [J', mergeGraph, mergeMap, h, hna, heOut.2]
                have hadj' : (J'.toSimpleGraph (J'.edgesOut (mapK p.1))).Adj
                    (mergeMap a b hab s₁) (mergeMap a b hab s₂) := by
                  refine ⟨⟨e, hbet⟩, heOut', ?_⟩
                  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
                exact hadj'.reachable.trans ih
        unfold kappa
        apply Fintype.card_congr
        refine
          { toFun := Quot.lift
              (fun x : mergeVert b => (J.toSimpleGraph (J.edgesOut p.1)).connectedComponentMk x.1)
              (fun x y hr => SimpleGraph.ConnectedComponent.eq.mpr ((hiff x.1 y.1).mp (by
                simpa [mergeMap, x.2, y.2] using hr)))
            invFun := Quot.lift
              (fun x : V => (J'.toSimpleGraph (J'.edgesOut (mapK p.1))).connectedComponentMk
                (mergeMap a b hab x))
              (fun x y hr => SimpleGraph.ConnectedComponent.eq.mpr ((hiff x y).mpr hr))
            left_inv := fun c => by
              obtain ⟨x, rfl⟩ := c.exists_rep
              change (J'.toSimpleGraph (J'.edgesOut (mapK p.1))).connectedComponentMk (mergeMap a b hab x.1) =
                (J'.toSimpleGraph (J'.edgesOut (mapK p.1))).connectedComponentMk x
              simp [mergeMap, x.2]
            right_inv := fun c => by
              obtain ⟨x, rfl⟩ := c.exists_rep
              apply SimpleGraph.ConnectedComponent.eq.mpr
              by_cases hx : x = b
              · subst hx; simp [mergeMap]; exact hreach
              · simp [mergeMap, hx] }
      have hedges_out : (J'.edgesOut (mapK p.1)).card + (J.betweenEdges a b).card =
          (J.edgesOut p.1).card := by
        have h1 : (J'.edgesOut (mapK p.1)).card =
            ((J.edgesOut p.1).filter fun e => ¬ ((J.u e = a ∧ J.v e = b) ∨ (J.u e = b ∧ J.v e = a))).card := by
          apply Finset.card_bij (fun e _ => e.1)
          · intro e he
            simp only [edgesOut, mapK, mem_filter, mem_univ, true_and] at he ⊢
            refine ⟨⟨?_, ?_⟩, e.2⟩
            · by_cases h : J.u e.1 = b
              · rw [h]; exact hnb
              · simpa [J', mergeGraph, mergeMap, h] using he.1
            · by_cases h : J.v e.1 = b
              · rw [h]; exact hnb
              · simpa [J', mergeGraph, mergeMap, h] using he.2
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro e he
            simp only [edgesOut, mem_filter, mem_univ, true_and] at he
            refine ⟨⟨e, he.2⟩, ?_, rfl⟩
            simp only [edgesOut, mapK, mem_filter, mem_univ, true_and]
            constructor
            · by_cases h : J.u e = b <;> simp [J', mergeGraph, mergeMap, h, hna, he.1.1]
            · by_cases h : J.v e = b <;> simp [J', mergeGraph, mergeMap, h, hna, he.1.2]
        have hbet_sub : (J.edgesOut p.1).filter (fun e => (J.u e = a ∧ J.v e = b) ∨ (J.u e = b ∧ J.v e = a)) =
            J.betweenEdges a b := by
          ext e
          simp only [edgesOut, betweenEdges, mem_filter, mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h; refine ⟨?_, h⟩
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact ⟨h1 ▸ hna, h2 ▸ hnb⟩; exact ⟨h1 ▸ hnb, h2 ▸ hna⟩]
        rw [h1, ← hbet_sub, add_comm, Finset.card_filter_add_card_filter_not]
      have hexp_eq : J'.nullity Finset.univ + J.nullity (J.edgesOut p.1) =
          J.nullity Finset.univ + J'.nullity (J'.edgesOut (mapK p.1)) := by
        have h1 := J.kappa_add_card_eq_card_add_nullity Finset.univ
        have h2 := J'.kappa_add_card_eq_card_add_nullity Finset.univ
        have h3 := J.kappa_add_card_eq_card_add_nullity (J.edgesOut p.1)
        have h4 := J'.kappa_add_card_eq_card_add_nullity (J'.edgesOut (mapK p.1))
        rw [J.kappa_univ_eq_one_of_connected hconn, Finset.card_univ] at h1
        rw [J'.kappa_univ_eq_one_of_connected hconn', Finset.card_univ] at h2
        have hv_card := card_mergeVert_add_one b
        have he_card := J.card_mergeEdge_add_between a b
        omega
      exact le_of_eq (congrArg (2 ^ ·) hexp_eq)
    · -- a and b are in different components of edgesOut(p.1): 0 solutions on LHS!
      have hemp : ¬ (J.cosetIn (J.edgesOut p.1) {a, b}).Nonempty := by
        rw [J.exists_mem_cosetIn_iff]
        push Not
        refine ⟨(J.toSimpleGraph (J.edgesOut p.1)).connectedComponentMk a, ?_⟩
        have hfilt : ({a, b} : Finset V).filter
            (fun v => (J.toSimpleGraph (J.edgesOut p.1)).connectedComponentMk v =
              (J.toSimpleGraph (J.edgesOut p.1)).connectedComponentMk a) = {a} := by
          ext v; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hmk⟩
            · rfl
            · exact absurd (SimpleGraph.ConnectedComponent.exact hmk).symm hreach
          · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
        rw [hfilt, card_singleton]
        decide
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, card_empty, mul_zero]
      exact Nat.zero_le _
  -- Step 5: assemble the full inequality
  rw [hsumL, hsumR, mul_add, mul_add, mul_comm (J'.coset ∅).card (J.coset {a, b}).card]
  apply Nat.add_le_add_left
  rw [hNoutL, hNoutR, hpair_bij, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum hterm

/-- In any bridgeless multigraph (`∀ e, ∃ C ∈ G.coset ∅, e ∈ C`), the average edge count
of every coset `G.coset T` is `|E| / 2`, i.e., `2 * ∑ A ∈ G.coset T, |A| = |E| * |G.coset T|`. -/
lemma two_mul_sum_card_of_even_cover (G : Multigraph V E)
    (hcov : ∀ e : E, ∃ C ∈ G.coset ∅, e ∈ C) (T : Finset V) :
    2 * (∑ A ∈ G.coset T, A.card) = Fintype.card E * (G.coset T).card := by
  have hswap : ∑ A ∈ G.coset T, A.card =
      ∑ e : E, ((G.coset T).filter fun A => e ∈ A).card := by
    calc ∑ A ∈ G.coset T, A.card
        = ∑ A ∈ G.coset T, ∑ e : E, if e ∈ A then 1 else 0 := by
          apply Finset.sum_congr rfl; intro A _
          rw [← Finset.card_filter]; congr 1; ext e; simp
      _ = ∑ e : E, ∑ A ∈ G.coset T, if e ∈ A then 1 else 0 := Finset.sum_comm
      _ = ∑ e : E, ((G.coset T).filter fun A => e ∈ A).card := by
          apply Finset.sum_congr rfl; intro e _; rw [← Finset.card_filter]
  rw [hswap, Finset.mul_sum]
  calc ∑ e : E, 2 * ((G.coset T).filter fun A => e ∈ A).card
      = ∑ _e : E, (G.coset T).card :=
        Finset.sum_congr rfl fun e _ => G.edge_marginal_half_of_even_cover (hcov e) T
    _ = Fintype.card E * (G.coset T).card := by simp

/-- **Quotient-Level Merged-Root Cost Transfer (division-free integer form):**
For any connected bridgeless multigraph `J` (`∀ e, ∃ C ∈ J.coset ∅, e ∈ C`) and `a ≠ b`:
`2 * |J*_∅| * ∑_{A ∈ J_{a,b}} ℓ(J, A) ≤ 2 * |J_{a,b}| * ∑_{U ∈ J*_∅} ℓ(J*, U) + m_{ab} * |J_{a,b}| * |J*_∅|`. -/
theorem merged_root_cost_transfer (J : Multigraph V E) (hconn : J.Connected)
    (hbridgeless : ∀ e : E, ∃ C ∈ J.coset ∅, e ∈ C) (a b : V) (hab : a ≠ b) :
    2 * ((J.mergeGraph a b hab).coset ∅).card * (∑ A ∈ J.coset {a, b}, J.ell A) ≤
      2 * (J.coset {a, b}).card *
          (∑ U ∈ (J.mergeGraph a b hab).coset ∅, (J.mergeGraph a b hab).ell U) +
        (J.betweenEdges a b).card * (J.coset {a, b}).card *
          ((J.mergeGraph a b hab).coset ∅).card := by
  let J' := J.mergeGraph a b hab
  have : Nonempty V := ⟨a⟩
  have : Nonempty (mergeVert b) := ⟨⟨a, hab⟩⟩
  have hcov' := J.even_cover_mergeGraph a b hab hbridgeless
  have hszJ : 2 * ∑ A ∈ J.coset {a, b}, A.card = Fintype.card E * (J.coset {a, b}).card :=
    J.two_mul_sum_card_of_even_cover hbridgeless {a, b}
  have hszJ' : 2 * ∑ U ∈ J'.coset ∅, U.card = Fintype.card (J.mergeEdge a b) * (J'.coset ∅).card :=
    J'.two_mul_sum_card_of_even_cover hcov' ∅
  have hellJ : ∑ A ∈ J.coset {a, b}, J.ell A + 2 * (J.coset {a, b}).card =
      (∑ A ∈ J.coset {a, b}, A.card) + 2 * (∑ A ∈ J.coset {a, b}, J.kappa A) := by
    have h1 : ∀ A ∈ J.coset {a, b}, J.ell A + 2 = A.card + 2 * J.kappa A := by
      intro A _
      have hk := J.one_le_kappa_of_nonempty A
      unfold ell; omega
    calc (∑ A ∈ J.coset {a, b}, J.ell A) + 2 * (J.coset {a, b}).card
        = ∑ A ∈ J.coset {a, b}, (J.ell A + 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ A ∈ J.coset {a, b}, (A.card + 2 * J.kappa A) := Finset.sum_congr rfl h1
      _ = (∑ A ∈ J.coset {a, b}, A.card) + 2 * (∑ A ∈ J.coset {a, b}, J.kappa A) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hellJ' : ∑ U ∈ J'.coset ∅, J'.ell U + 2 * (J'.coset ∅).card =
      (∑ U ∈ J'.coset ∅, U.card) + 2 * (∑ U ∈ J'.coset ∅, J'.kappa U) := by
    have h1 : ∀ U ∈ J'.coset ∅, J'.ell U + 2 = U.card + 2 * J'.kappa U := by
      intro U _
      have hk := J'.one_le_kappa_of_nonempty U
      unfold ell; omega
    calc (∑ U ∈ J'.coset ∅, J'.ell U) + 2 * (J'.coset ∅).card
        = ∑ U ∈ J'.coset ∅, (J'.ell U + 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ U ∈ J'.coset ∅, (U.card + 2 * J'.kappa U) := Finset.sum_congr rfl h1
      _ = (∑ U ∈ J'.coset ∅, U.card) + 2 * (∑ U ∈ J'.coset ∅, J'.kappa U) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hdom := J.merged_root_kappa_domination hconn a b hab
  have hedge := J.card_mergeEdge_add_between a b
  -- Combine via linear arithmetic after multiplying out
  have hL : 2 * (J'.coset ∅).card * (∑ A ∈ J.coset {a, b}, J.ell A) +
      4 * (J'.coset ∅).card * (J.coset {a, b}).card =
      Fintype.card E * (J.coset {a, b}).card * (J'.coset ∅).card +
      4 * ((J'.coset ∅).card * ∑ A ∈ J.coset {a, b}, J.kappa A) := by
    calc 2 * (J'.coset ∅).card * (∑ A ∈ J.coset {a, b}, J.ell A) +
          4 * (J'.coset ∅).card * (J.coset {a, b}).card
        = 2 * (J'.coset ∅).card * ((∑ A ∈ J.coset {a, b}, J.ell A) + 2 * (J.coset {a, b}).card) := by ring
      _ = 2 * (J'.coset ∅).card * ((∑ A ∈ J.coset {a, b}, A.card) + 2 * (∑ A ∈ J.coset {a, b}, J.kappa A)) := by
          rw [hellJ]
      _ = (2 * ∑ A ∈ J.coset {a, b}, A.card) * (J'.coset ∅).card +
          4 * ((J'.coset ∅).card * ∑ A ∈ J.coset {a, b}, J.kappa A) := by ring
      _ = Fintype.card E * (J.coset {a, b}).card * (J'.coset ∅).card +
          4 * ((J'.coset ∅).card * ∑ A ∈ J.coset {a, b}, J.kappa A) := by rw [hszJ]
  have hR : 2 * (J.coset {a, b}).card * (∑ U ∈ J'.coset ∅, J'.ell U) +
      4 * (J'.coset ∅).card * (J.coset {a, b}).card =
      Fintype.card (J.mergeEdge a b) * (J.coset {a, b}).card * (J'.coset ∅).card +
      4 * ((J.coset {a, b}).card * ∑ U ∈ J'.coset ∅, J'.kappa U) := by
    calc 2 * (J.coset {a, b}).card * (∑ U ∈ J'.coset ∅, J'.ell U) +
          4 * (J'.coset ∅).card * (J.coset {a, b}).card
        = 2 * (J.coset {a, b}).card * ((∑ U ∈ J'.coset ∅, J'.ell U) + 2 * (J'.coset ∅).card) := by ring
      _ = 2 * (J.coset {a, b}).card * ((∑ U ∈ J'.coset ∅, U.card) + 2 * (∑ U ∈ J'.coset ∅, J'.kappa U)) := by
          rw [hellJ']
      _ = (2 * ∑ U ∈ J'.coset ∅, U.card) * (J.coset {a, b}).card +
          4 * ((J.coset {a, b}).card * ∑ U ∈ J'.coset ∅, J'.kappa U) := by ring
      _ = Fintype.card (J.mergeEdge a b) * (J.coset {a, b}).card * (J'.coset ∅).card +
          4 * ((J.coset {a, b}).card * ∑ U ∈ J'.coset ∅, J'.kappa U) := by rw [hszJ']; ring
  have hEsplit : Fintype.card E * (J.coset {a, b}).card * (J'.coset ∅).card =
      Fintype.card (J.mergeEdge a b) * (J.coset {a, b}).card * (J'.coset ∅).card +
      (J.betweenEdges a b).card * (J.coset {a, b}).card * (J'.coset ∅).card := by
    rw [← hedge]; ring
  nlinarith

/-! ## Section 4: Quotient Projection Uniformity & Partition-Level Path Transfer -/

/-- A partition `π : V → I` has connected parts in `Q` if any two vertices in the same part
are connected using only internal edges of `π`. -/
def ConnectedParts (Q : Multigraph V E) (π : V → I) : Prop :=
  ∀ x y : V, π x = π y → (Q.toSimpleGraph (Q.internalEdges π)).Reachable x y

/-- **Quotient Projection Uniformity (Lemma 2.2):**
When `π : V → I` has connected parts in `Q`, EVERY `B ∈ (Q / π).coset (pushBoundary π T)`
has the EXACT same number of preimages in `Q.coset T`, namely `|Q.cosetIn (internalEdges π) ∅|`. -/
theorem quotient_projection_uniform (Q : Multigraph V E) (π : V → I)
    (hparts : Q.ConnectedParts π) (T : Finset V)
    {B : Finset (Q.crossEdge π)} (hB : B ∈ (Q.quotientGraph π).coset (pushBoundary π T)) :
    ((Q.coset T).filter fun A => Q.projEdges π A = B).card =
      (Q.cosetIn (Q.internalEdges π) ∅).card := by
  let B_E : Finset E := B.image Subtype.val
  have hB_disj : Disjoint B_E (Q.internalEdges π) := by
    rw [Finset.disjoint_left]
    intro e heB heInt
    rcases mem_image.mp heB with ⟨e', _, rfl⟩
    simp only [internalEdges, mem_filter, mem_univ, true_and] at heInt
    exact e'.2 heInt
  have hproj_BE : Q.projEdges π B_E = B := by
    ext e
    simp only [projEdges, B_E, mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun ⟨e', he', h⟩ => Subtype.ext h ▸ he', fun he => ⟨e, he, rfl⟩⟩
  have hbij : ((Q.coset T).filter fun A => Q.projEdges π A = B).card =
      (Q.cosetIn (Q.internalEdges π) (symmDiff (Q.boundary B_E) T)).card := by
    apply Finset.card_bij (fun A _ => A ∩ Q.internalEdges π)
    · intro A hA
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hA ⊢
      refine ⟨?_, Finset.inter_subset_right⟩
      have hsplit : A = symmDiff B_E (A ∩ Q.internalEdges π) := by
        rw [← union_eq_symmDiff_of_disjoint (hB_disj.mono_right Finset.inter_subset_right)]
        ext e
        simp only [mem_union, mem_inter, internalEdges, mem_filter, mem_univ, true_and]
        by_cases hcr : π (Q.u e) = π (Q.v e)
        · have hnotB : e ∉ B_E := fun h => Finset.disjoint_left.mp hB_disj h (by simp [internalEdges, hcr])
          simp [hcr, hnotB]
        · have hBiff : e ∈ B_E ↔ e ∈ A := by
            have h1 := Finset.ext_iff.mp hA.2 ⟨e, hcr⟩
            simp only [projEdges, mem_filter, mem_univ, true_and] at h1
            simp only [B_E, mem_image]
            exact ⟨fun ⟨e', he', h⟩ => h1.mpr (by
                      have heq : e' = ⟨e, hcr⟩ := Subtype.ext h
                      exact heq ▸ he'),
                   fun heA => ⟨⟨e, hcr⟩, h1.mp heA, rfl⟩⟩
          simp [hcr, hBiff]
      have hbd : symmDiff (Q.boundary B_E) (Q.boundary (A ∩ Q.internalEdges π)) = T := by
        rw [← Q.boundary_symmDiff, ← hsplit, hA.1]
      have := congrArg (symmDiff (Q.boundary B_E)) hbd
      simpa [symmDiff_symmDiff_cancel_left] using this
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [mem_filter] at hA₁ hA₂
      ext e
      by_cases hcr : π (Q.u e) = π (Q.v e)
      · have h1 := Finset.ext_iff.mp heq e
        simpa [internalEdges, hcr] using h1
      · have h1 := Finset.ext_iff.mp (hA₁.2.trans hA₂.2.symm) ⟨e, hcr⟩
        simpa [projEdges] using h1
    · intro R hR
      simp only [cosetIn, coset, mem_filter, mem_univ, true_and] at hR
      have hdisj : Disjoint B_E R := hB_disj.mono_right hR.2
      refine ⟨B_E ∪ R, ?_, ?_⟩
      · simp only [coset, mem_filter, mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rw [union_eq_symmDiff_of_disjoint hdisj, Q.boundary_symmDiff, hR.1,
              symmDiff_symmDiff_cancel_left]
        · ext e
          have henotR : e.1 ∉ R := by
            intro h; have h1 := hR.2 h
            simp only [internalEdges, mem_filter, mem_univ, true_and] at h1
            exact e.2 h1
          simp only [projEdges, B_E, mem_filter, mem_univ, true_and, mem_union, mem_image,
            henotR, or_false]
          exact ⟨fun ⟨e', he', h⟩ => Subtype.ext h ▸ he', fun he => ⟨e, he, rfl⟩⟩
      · ext e
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h1 | h2, hInt⟩
          · exact absurd hInt (Finset.disjoint_left.mp hB_disj h1)
          · exact h2
        · intro h2; exact ⟨Or.inr h2, hR.2 h2⟩
  rw [hbij]
  have hne : (Q.cosetIn (Q.internalEdges π) (symmDiff (Q.boundary B_E) T)).Nonempty := by
    rw [Q.exists_mem_cosetIn_iff]
    intro c
    obtain ⟨v₀, rfl⟩ := c.exists_rep
    have hcomp_eq : ∀ v : V,
        (Q.toSimpleGraph (Q.internalEdges π)).connectedComponentMk v =
        Quot.mk (Q.toSimpleGraph (Q.internalEdges π)).Reachable v₀ ↔ π v = π v₀ := by
      intro v
      constructor
      · intro hmk
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hmk
        have hwalk : ∀ {a b : V}, (Q.toSimpleGraph (Q.internalEdges π)).Walk a b → π a = π b := by
          intro a b w'
          induction w' with
          | nil => rfl
          | @cons x y z hadj rest ih =>
            rcases hadj with ⟨e, heInt, hxy⟩
            simp only [internalEdges, mem_filter, mem_univ, true_and] at heInt
            have hpxy : π x = π y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact heInt; exact heInt.symm]
            exact hpxy.trans ih
        exact hwalk w
      · intro hpi; exact SimpleGraph.ConnectedComponent.eq.mpr (hparts v v₀ hpi)
    have hfilt_sd : (symmDiff (Q.boundary B_E) T).filter
        (fun v => (Q.toSimpleGraph (Q.internalEdges π)).connectedComponentMk v =
          Quot.mk (Q.toSimpleGraph (Q.internalEdges π)).Reachable v₀) =
        symmDiff ((Q.boundary B_E).filter fun v => π v = π v₀)
                 (T.filter fun v => π v = π v₀) := by
      ext v; simp only [mem_filter, mem_symmDiff, hcomp_eq v]; tauto
    rw [hfilt_sd, ← Nat.not_odd_iff_even, card_symmDiff_odd_iff]
    -- Compare parities using hB!
    simp only [coset, mem_filter, mem_univ, true_and] at hB
    have hB_eq : pushBoundary π (Q.boundary B_E) = pushBoundary π T := by
      rw [← Q.boundary_projEdges, hproj_BE, hB]
    have hB_pi := Finset.ext_iff.mp hB_eq (π v₀)
    simp only [pushBoundary, mem_filter, mem_univ, true_and] at hB_pi
    tauto
  obtain ⟨R₀, hR₀⟩ := hne
  exact Q.cosetIn_card_eq_of_mem hR₀

/-- Sum pushforward under a connected-parts quotient projection. -/
lemma sum_projEdges_eq (Q : Multigraph V E) (π : V → I) (hparts : Q.ConnectedParts π)
    (T : Finset V) (f : Finset (Q.crossEdge π) → ℕ) :
    ∑ A ∈ Q.coset T, f (Q.projEdges π A) =
      (Q.cosetIn (Q.internalEdges π) ∅).card *
        ∑ B ∈ (Q.quotientGraph π).coset (pushBoundary π T), f B := by
  have hmaps : ∀ A ∈ Q.coset T, Q.projEdges π A ∈ (Q.quotientGraph π).coset (pushBoundary π T) := by
    intro A hA
    simp only [coset, mem_filter, mem_univ, true_and] at hA ⊢
    rw [Q.boundary_projEdges, hA]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  calc ∑ A ∈ (Q.coset T).filter (fun A => Q.projEdges π A = B), f (Q.projEdges π A)
      = ∑ _A ∈ (Q.coset T).filter (fun A => Q.projEdges π A = B), f B :=
        Finset.sum_congr rfl fun A hA => congrArg f (Finset.mem_filter.mp hA).2
    _ = ((Q.coset T).filter (fun A => Q.projEdges π A = B)).card * f B := by simp
    _ = (Q.cosetIn (Q.internalEdges π) ∅).card * f B := by
        rw [Q.quotient_projection_uniform π hparts T hB]

lemma card_coset_eq_internal_mul_quotient (Q : Multigraph V E) (π : V → I)
    (hparts : Q.ConnectedParts π) (T : Finset V) :
    (Q.coset T).card =
      (Q.cosetIn (Q.internalEdges π) ∅).card *
        ((Q.quotientGraph π).coset (pushBoundary π T)).card := by
  have h := Q.sum_projEdges_eq π hparts T (fun _ => 1)
  simpa using h

/-- Merged partition `π* : mergeVert t → mergeVert (π t)` on `Q* = Q / {s, t}` induced by a
partition `π : V → I` separating `s` and `t` (`π s ≠ π t`). -/
def mergedPartition {s t : V} (π : V → I) (hπst : π s ≠ π t) :
    mergeVert t → mergeVert (π t) :=
  fun v => mergeMap (π s) (π t) hπst (π v.1)

/-- Edges of `Q` crossing between the parts `P_s = π⁻¹(π s)` and `P_t = π⁻¹(π t)`. -/
def partBetweenEdges (Q : Multigraph V E) (π : V → I) (s t : V) : Finset E :=
  Finset.univ.filter fun e =>
    (π (Q.u e) = π s ∧ π (Q.v e) = π t) ∨ (π (Q.u e) = π t ∧ π (Q.v e) = π s)

/-- **Full Partition-Level Merged-Root Path Transfer (Lemma 5.1, used in Theorem 1.3):**
For ANY finite connected bridgeless multigraph `Q`, ANY distinct `s ≠ t : V`, and ANY
connected-parts partition `π : V → I` separating `s` and `t` (`π s ≠ π t`):
let `Q* = Q / {s, t}` and `π*` be the merged partition (combining parts `P_s` and `P_t`).
Then in division-free integer form:
`2 * |Q*_∅| * ∑_{A ∈ Q_{s,t}} ℓ(Q/P, A ∩ δP) ≤ 2 * |Q_{s,t}| * ∑_{U ∈ Q*_∅} ℓ(Q*/P*, U ∩ δP*) + m_{P_s, P_t} * |Q_{s,t}| * |Q*_∅|`. -/
theorem path_merged_root_transfer (Q : Multigraph V E) (hconn : Q.Connected)
    (hbridgeless : ∀ e : E, ∃ C ∈ Q.coset ∅, e ∈ C)
    (s t : V) (hst : s ≠ t) (π : V → I) (hsurj : Function.Surjective π)
    (hparts : Q.ConnectedParts π) (hπst : π s ≠ π t) :
    let Q' := Q.mergeGraph s t hst
    let π' := mergedPartition (s := s) (t := t) π hπst
    2 * (Q'.coset ∅).card *
        (∑ A ∈ Q.coset {s, t}, (Q.quotientGraph π).ell (Q.projEdges π A)) ≤
      2 * (Q.coset {s, t}).card *
        (∑ U ∈ Q'.coset ∅, (Q'.quotientGraph π').ell (Q'.projEdges π' U)) +
      (Q.partBetweenEdges π s t).card * (Q.coset {s, t}).card * (Q'.coset ∅).card := by
  intro Q' π'
  let J := Q.quotientGraph π
  let J' := J.mergeGraph (π s) (π t) hπst
  -- 1. Connectedness and bridgelessness of J = Q / π
  have hJ_conn : J.Connected := by
    intro i j
    obtain ⟨x, rfl⟩ := hsurj i
    obtain ⟨y, rfl⟩ := hsurj j
    obtain ⟨w⟩ := hconn x y
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj rest ih =>
      rcases hadj with ⟨e, _, hab⟩
      by_cases hpi : π a = π b
      · rwa [hpi]
      · have hne : π (Q.u e) ≠ π (Q.v e) := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hpi; exact fun h => hpi h.symm]
        have hadjJ : (J.toSimpleGraph Finset.univ).Adj (π a) (π b) := by
          refine ⟨⟨e, hne⟩, Finset.mem_univ _, ?_⟩
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
        exact hadjJ.reachable.trans ih
  have hJ_bridgeless : ∀ e : Q.crossEdge π, ∃ C ∈ J.coset ∅, e ∈ C := by
    intro e
    obtain ⟨C, hC, heC⟩ := hbridgeless e.1
    exact ⟨Q.projEdges π C, Q.projEdges_mem_coset_empty π hC, by simp [projEdges, heC]⟩
  -- 2. Connected parts of π' in Q'
  have hparts' : Q'.ConnectedParts π' := by
    intro x y hpi
    have hlift_part : ∀ {u₁ u₂ : V} (hu₁ : u₁ ≠ t) (hu₂ : u₂ ≠ t),
        π u₁ = π u₂ → (Q'.toSimpleGraph (Q'.internalEdges π')).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := by
      intro u₁ u₂ hu₁ hu₂ hpu
      obtain ⟨w⟩ := hparts u₁ u₂ hpu
      -- Note: all vertices along w have the same π-value as u₁; none can be t if π u₁ ≠ π t!
      -- Even if π u₁ = π t, u₁ ≠ t and u₂ ≠ t, wait: could w pass through t?
      -- If w passes through t, t maps to r = ⟨s, hst⟩ in Q', which STILL has π' r = mergeMap (π s) (π t) (π s) = ⟨π s, hπst⟩ = π' ⟨t⟩!
      have hwalk : ∀ {a b : V}, (Q.toSimpleGraph (Q.internalEdges π)).Walk a b →
          (Q'.toSimpleGraph (Q'.internalEdges π')).Reachable
            (mergeMap s t hst a) (mergeMap s t hst b) := by
        intro a b w'
        induction w' with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q r hadj rest ih =>
          rcases hadj with ⟨e, heInt, hpq⟩
          simp only [internalEdges, mem_filter, mem_univ, true_and] at heInt
          have hbet : ¬ ((Q.u e = s ∧ Q.v e = t) ∨ (Q.u e = t ∧ Q.v e = s)) := by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hπst (h1 ▸ h2 ▸ heInt)
            · exact hπst (h1 ▸ h2 ▸ heInt.symm)
          have heInt' : ⟨e, hbet⟩ ∈ Q'.internalEdges π' := by
            simp only [internalEdges, mem_filter, mem_univ, true_and, Q', mergeGraph, π', mergedPartition]
            have hmp : ∀ v : V, mergeMap (π s) (π t) hπst (π (mergeMap s t hst v).1) =
                mergeMap (π s) (π t) hπst (π v) := by
              intro v; by_cases hv : v = t
              · subst hv; simp [mergeMap, hπst]
              · simp [mergeMap, hv]
            rw [hmp, hmp, heInt]
          have hadj' : (Q'.toSimpleGraph (Q'.internalEdges π')).Adj
              (mergeMap s t hst p) (mergeMap s t hst q) := by
            refine ⟨⟨e, hbet⟩, heInt', ?_⟩
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
          exact hadj'.reachable.trans ih
      have hr := hwalk w
      simpa [mergeMap, hu₁, hu₂] using hr
    -- Check the two cases for π' x = π' y
    simp only [π', mergedPartition, mergeMap] at hpi
    by_cases hx : π x.1 = π t <;> by_cases hy : π y.1 = π t
    · exact hlift_part x.2 y.2 (hx.trans hy.symm)
    · -- π x.1 = π t and π y.1 = π s: connect x to t (= r = s in Q') and s to y!
      have hy_s : π y.1 = π s := by
        have hv := congrArg Subtype.val hpi
        simpa [hx, hy] using hv.symm
      have hwalk_t : ∀ {a b : V}, (Q.toSimpleGraph (Q.internalEdges π)).Walk a b →
          (Q'.toSimpleGraph (Q'.internalEdges π')).Reachable
            (mergeMap s t hst a) (mergeMap s t hst b) := by
        intro a b w'
        induction w' with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q r hadj rest ih =>
          rcases hadj with ⟨e, heInt, hpq⟩
          simp only [internalEdges, mem_filter, mem_univ, true_and] at heInt
          have hbet : ¬ ((Q.u e = s ∧ Q.v e = t) ∨ (Q.u e = t ∧ Q.v e = s)) := by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact hπst (h1 ▸ h2 ▸ heInt); exact hπst (h1 ▸ h2 ▸ heInt.symm)]
          have heInt' : ⟨e, hbet⟩ ∈ Q'.internalEdges π' := by
            simp only [internalEdges, mem_filter, mem_univ, true_and, Q', mergeGraph, π', mergedPartition]
            have hmp : ∀ v : V, mergeMap (π s) (π t) hπst (π (mergeMap s t hst v).1) =
                mergeMap (π s) (π t) hπst (π v) := by
              intro v; by_cases hv : v = t <;> simp [mergeMap, hv, hπst]
            rw [hmp, hmp, heInt]
          have hadj' : (Q'.toSimpleGraph (Q'.internalEdges π')).Adj
              (mergeMap s t hst p) (mergeMap s t hst q) := by
            refine ⟨⟨e, hbet⟩, heInt', ?_⟩
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
          exact hadj'.reachable.trans ih
      obtain ⟨w1⟩ := hparts x.1 t hx
      have hr1 := hwalk_t w1
      simp only [mergeMap, x.2, ↓reduceDIte] at hr1
      have hr2 := hlift_part hst y.2 hy_s.symm
      exact hr1.trans hr2
    · -- π y.1 = π t and π x.1 = π s: symmetric!
      have hx_s : π x.1 = π s := by
        have hv := congrArg Subtype.val hpi
        simpa [hx, hy] using hv
      have hwalk_t : ∀ {a b : V}, (Q.toSimpleGraph (Q.internalEdges π)).Walk a b →
          (Q'.toSimpleGraph (Q'.internalEdges π')).Reachable
            (mergeMap s t hst a) (mergeMap s t hst b) := by
        intro a b w'
        induction w' with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q r hadj rest ih =>
          rcases hadj with ⟨e, heInt, hpq⟩
          simp only [internalEdges, mem_filter, mem_univ, true_and] at heInt
          have hbet : ¬ ((Q.u e = s ∧ Q.v e = t) ∨ (Q.u e = t ∧ Q.v e = s)) := by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact hπst (h1 ▸ h2 ▸ heInt); exact hπst (h1 ▸ h2 ▸ heInt.symm)]
          have heInt' : ⟨e, hbet⟩ ∈ Q'.internalEdges π' := by
            simp only [internalEdges, mem_filter, mem_univ, true_and, Q', mergeGraph, π', mergedPartition]
            have hmp : ∀ v : V, mergeMap (π s) (π t) hπst (π (mergeMap s t hst v).1) =
                mergeMap (π s) (π t) hπst (π v) := by
              intro v; by_cases hv : v = t <;> simp [mergeMap, hv, hπst]
            rw [hmp, hmp, heInt]
          have hadj' : (Q'.toSimpleGraph (Q'.internalEdges π')).Adj
              (mergeMap s t hst p) (mergeMap s t hst q) := by
            refine ⟨⟨e, hbet⟩, heInt', ?_⟩
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
          exact hadj'.reachable.trans ih
      obtain ⟨w1⟩ := hparts y.1 t hy
      have hr1 := hwalk_t w1
      simp only [mergeMap, y.2, ↓reduceDIte] at hr1
      have hr2 := hlift_part x.2 hst hx_s
      exact hr2.trans hr1.symm
    · have hpxy : π x.1 = π y.1 := by
        have hv := congrArg Subtype.val hpi
        simpa [hx, hy] using hv
      exact hlift_part x.2 y.2 hpxy
  -- 3. Pushforward boundary of {s, t} under π is {π s, π t}
  have hpush_st : pushBoundary π {s, t} = {π s, π t} := by
    ext i
    simp only [pushBoundary, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    by_cases his : i = π s
    · subst his
      have hf : ({s, t} : Finset V).filter (fun v => π v = π s) = {s} := by
        ext v; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1 | h2, h⟩
          · exact h1
          · exact absurd (h2 ▸ h).symm hπst
        · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
      rw [hf, card_singleton]; simp
    · by_cases hit : i = π t
      · subst hit
        have hf : ({s, t} : Finset V).filter (fun v => π v = π t) = {t} := by
          ext v; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h1 | h2, h⟩
            · exact absurd (h1 ▸ h) hπst
            · exact h2
          · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
        rw [hf, card_singleton]; simp
      · have hf : ({s, t} : Finset V).filter (fun v => π v = i) = ∅ := by
          ext v; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) h <;> [exact his h.symm; exact hit h.symm]
        rw [hf, card_empty]; simp [his, hit]
  have hpush_0 : pushBoundary π' ∅ = ∅ := by ext i; simp [pushBoundary]
  -- 4. Canonical edge bijection between Q' / π' and J' = (Q / π) / {π s, π t}
  have hmp : ∀ v : V, mergeMap (π s) (π t) hπst (π (mergeMap s t hst v).1) =
      mergeMap (π s) (π t) hπst (π v) := by
    intro v; by_cases hv : v = t <;> simp [mergeMap, hv, hπst]
  let eIso : Q'.crossEdge π' ≃ J.mergeEdge (π s) (π t) :=
    { toFun := fun e =>
        ⟨⟨e.1.1, fun h => e.2 (by
            simp only [π', mergedPartition, Q', mergeGraph]
            rw [hmp, hmp, h])⟩,
         by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact e.2 (by simp only [π', mergedPartition, Q', mergeGraph]; rw [hmp, hmp]; simp [J, quotientGraph] at h1 h2; simp [mergeMap, h1, h2, hπst])
          · exact e.2 (by simp only [π', mergedPartition, Q', mergeGraph]; rw [hmp, hmp]; simp [J, quotientGraph] at h1 h2; simp [mergeMap, h1, h2, hπst])⟩
      invFun := fun e =>
        ⟨⟨e.1.1, by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact e.2 (Or.inl ⟨by simp [J, quotientGraph, h1], by simp [J, quotientGraph, h2]⟩)
          · exact e.2 (Or.inr ⟨by simp [J, quotientGraph, h1], by simp [J, quotientGraph, h2]⟩)⟩,
         by
          simp only [π', mergedPartition, Q', mergeGraph]
          rw [hmp, hmp]
          intro h
          have hval := congrArg Subtype.val h
          simp only [mergeMap] at hval
          split_ifs at hval with h1 h2 h2
          · exact e.1.2 (h1.trans h2.symm)
          · exact e.2 (Or.inr ⟨h1, hval.symm⟩)
          · exact e.2 (Or.inl ⟨hval, h2⟩)
          · exact e.1.2 hval⟩
      left_inv := fun e => Subtype.ext (Subtype.ext rfl)
      right_inv := fun e => Subtype.ext (Subtype.ext rfl) }
  have heIso_u : ∀ e : Q'.crossEdge π', (Q'.quotientGraph π').u e = J'.u (eIso e) := by
    intro e
    dsimp only [quotientGraph, π', mergedPartition, Q', mergeGraph, J', eIso, J]
    exact hmp (Q.u e.1.1)
  have heIso_v : ∀ e : Q'.crossEdge π', (Q'.quotientGraph π').v e = J'.v (eIso e) := by
    intro e
    dsimp only [quotientGraph, π', mergedPartition, Q', mergeGraph, J', eIso, J]
    exact hmp (Q.v e.1.1)
  -- Transfer coset ∅ and ell across eIso
  have hdeg_iso : ∀ (U : Finset (Q'.crossEdge π')) (x : mergeVert (π t)),
      (Q'.quotientGraph π').deg U x = J'.deg (U.image eIso) x := by
    intro U x
    unfold deg
    apply Finset.card_bij (fun e _ => eIso e)
    · intro e he
      simp only [mem_filter] at he ⊢
      exact ⟨Finset.mem_image_of_mem _ he.1, by rw [← heIso_u, ← heIso_v]; exact he.2⟩
    · intro e₁ _ e₂ _ h; exact eIso.injective h
    · intro e' he'
      simp only [mem_filter] at he'
      rcases mem_image.mp he'.1 with ⟨e, heU, rfl⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨heU, by rw [heIso_u, heIso_v]; exact he'.2⟩, rfl⟩
  have hkappa_iso : ∀ U : Finset (Q'.crossEdge π'),
      (Q'.quotientGraph π').kappa U = J'.kappa (U.image eIso) := by
    intro U
    have hsg : (Q'.quotientGraph π').toSimpleGraph U = J'.toSimpleGraph (U.image eIso) := by
      ext x y
      simp only [toSimpleGraph, mem_image]
      constructor
      · rintro ⟨e, he, huv⟩
        exact ⟨eIso e, ⟨e, he, rfl⟩, by rwa [← heIso_u, ← heIso_v]⟩
      · rintro ⟨_, ⟨e, he, rfl⟩, huv⟩
        exact ⟨e, he, by rwa [heIso_u, heIso_v]⟩
    unfold kappa; rw [hsg]
  have hell_iso : ∀ U : Finset (Q'.crossEdge π'),
      (Q'.quotientGraph π').ell U = J'.ell (U.image eIso) := by
    intro U
    unfold ell
    rw [Finset.card_image_of_injective U eIso.injective, hkappa_iso U]
  have hcos_card_iso : ((Q'.quotientGraph π').coset ∅).card = (J'.coset ∅).card := by
    apply Finset.card_bij (fun U _ => U.image eIso)
    · intro U hU
      simp only [coset, mem_filter, mem_univ, true_and] at hU ⊢
      ext x; rw [mem_boundary, ← hdeg_iso U x, ← (Q'.quotientGraph π').mem_boundary, hU]
    · intro U₁ _ U₂ _ h
      ext e
      have h1 := Finset.ext_iff.mp h (eIso e)
      simpa [eIso.injective.eq_iff] using h1
    · intro V' hV'
      simp only [coset, mem_filter, mem_univ, true_and] at hV'
      let U := V'.image eIso.symm
      have hUimg : U.image eIso = V' := by
        ext e'; simp only [U, mem_image]
        constructor
        · rintro ⟨_, ⟨e'', he'', rfl⟩, rfl⟩; simpa using he''
        · intro he'; exact ⟨eIso.symm e', ⟨e', he', rfl⟩, eIso.apply_symm_apply e'⟩
      refine ⟨U, ?_, hUimg⟩
      simp only [coset, mem_filter, mem_univ, true_and]
      ext x; rw [mem_boundary, hdeg_iso U x, hUimg, ← J'.mem_boundary, hV']
  have hcos_sum_iso :
      ∑ U ∈ (Q'.quotientGraph π').coset ∅, (Q'.quotientGraph π').ell U =
      ∑ V' ∈ J'.coset ∅, J'.ell V' := by
    apply Finset.sum_bij (fun U _ => U.image eIso)
    · intro U hU
      simp only [coset, mem_filter, mem_univ, true_and] at hU ⊢
      ext x; rw [mem_boundary, ← hdeg_iso U x, ← (Q'.quotientGraph π').mem_boundary, hU]
    · intro U₁ _ U₂ _ h
      ext e
      have h1 := Finset.ext_iff.mp h (eIso e)
      simpa [eIso.injective.eq_iff] using h1
    · intro V' hV'
      simp only [coset, mem_filter, mem_univ, true_and] at hV'
      let U := V'.image eIso.symm
      have hUimg : U.image eIso = V' := by
        ext e'; simp only [U, mem_image]
        constructor
        · rintro ⟨_, ⟨e'', he'', rfl⟩, rfl⟩; simpa using he''
        · intro he'; exact ⟨eIso.symm e', ⟨e', he', rfl⟩, eIso.apply_symm_apply e'⟩
      refine ⟨U, ?_, hUimg⟩
      simp only [coset, mem_filter, mem_univ, true_and]
      ext x; rw [mem_boundary, hdeg_iso U x, hUimg, ← J'.mem_boundary, hV']
    · intro U _; exact hell_iso U
  -- 5. Matching between-edge counts: J.betweenEdges (π s) (π t) ↔ Q.partBetweenEdges π s t
  have hbet_eq : (J.betweenEdges (π s) (π t)).card = (Q.partBetweenEdges π s t).card := by
    unfold betweenEdges partBetweenEdges
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he; simp only [mem_filter, mem_univ, true_and] at he ⊢; exact he
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he
      have hne : π (Q.u e) ≠ π (Q.v e) := by
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h1 ▸ h2 ▸ hπst; exact h1 ▸ h2 ▸ hπst.symm]
      exact ⟨⟨e, hne⟩, by simp [J, quotientGraph, he], rfl⟩
  -- 6. Push forward sums and cardinalities via quotient_projection_uniform and apply merged_root_cost_transfer!
  have hsumQ := Q.sum_projEdges_eq π hparts {s, t} (fun B => J.ell B)
  have hcardQ := Q.card_coset_eq_internal_mul_quotient π hparts {s, t}
  rw [hpush_st] at hsumQ hcardQ
  have hsumQ' := Q'.sum_projEdges_eq π' hparts' ∅ (fun B => (Q'.quotientGraph π').ell B)
  have hcardQ' := Q'.card_coset_eq_internal_mul_quotient π' hparts' ∅
  rw [hpush_0, hcos_sum_iso] at hsumQ'
  rw [hpush_0, hcos_card_iso] at hcardQ'
  have hcore := J.merged_root_cost_transfer hJ_conn hJ_bridgeless (π s) (π t) hπst
  rw [hbet_eq] at hcore
  let c₁ := (Q.cosetIn (Q.internalEdges π) ∅).card
  let c₂ := (Q'.cosetIn (Q'.internalEdges π') ∅).card
  have hscaled := Nat.mul_le_mul_left (c₁ * c₂) hcore
  rw [hsumQ, hcardQ, hsumQ', hcardQ']
  have hL_eq : 2 * (c₂ * (J'.coset ∅).card) * (c₁ * ∑ B ∈ J.coset {π s, π t}, J.ell B) =
      c₁ * c₂ * (2 * (J'.coset ∅).card * ∑ B ∈ J.coset {π s, π t}, J.ell B) := by ring
  have hR_eq : 2 * (c₁ * (J.coset {π s, π t}).card) * (c₂ * ∑ V' ∈ J'.coset ∅, J'.ell V') +
      (Q.partBetweenEdges π s t).card * (c₁ * (J.coset {π s, π t}).card) * (c₂ * (J'.coset ∅).card) =
      c₁ * c₂ * (2 * (J.coset {π s, π t}).card * ∑ V' ∈ J'.coset ∅, J'.ell V' +
        (Q.partBetweenEdges π s t).card * (J.coset {π s, π t}).card * (J'.coset ∅).card) := by ring
  rw [hL_eq, hR_eq]
  exact hscaled

/-- **Rational Expectation Form & Path-Transfer Budget Implication (Lemma 5.1, used in Theorem 1.3):**
Under the hypotheses of `path_merged_root_transfer`:
1. `L_{A_{s,t}}(P) ≤ L_{U*}(P*) + m_{P_s, P_t} / 2`, and
2. For any `w : ℚ` with `1 / 2 ≤ w`, if `L_{U*}(P*) ≤ w * |δ_{Q*} P*|`,
   then `L_{A_{s,t}}(P) ≤ w * |δ_Q P|`. -/
theorem path_merged_root_transfer_rat (Q : Multigraph V E) (hconn : Q.Connected)
    (hbridgeless : ∀ e : E, ∃ C ∈ Q.coset ∅, e ∈ C)
    (s t : V) (hst : s ≠ t) (π : V → I) (hsurj : Function.Surjective π)
    (hparts : Q.ConnectedParts π) (hπst : π s ≠ π t) :
    let Q' := Q.mergeGraph s t hst
    let π' := mergedPartition (s := s) (t := t) π hπst
    let LA : ℚ := (∑ A ∈ Q.coset {s, t}, ((Q.quotientGraph π).ell (Q.projEdges π A) : ℚ)) /
      ((Q.coset {s, t}).card : ℚ)
    let LU : ℚ := (∑ U ∈ Q'.coset ∅, ((Q'.quotientGraph π').ell (Q'.projEdges π' U) : ℚ)) /
      ((Q'.coset ∅).card : ℚ)
    LA ≤ LU + ((Q.partBetweenEdges π s t).card : ℚ) / 2 ∧
    ∀ w : ℚ, 1 / 2 ≤ w →
      LU ≤ w * (Fintype.card (Q'.crossEdge π') : ℚ) →
      LA ≤ w * (Fintype.card (Q.crossEdge π) : ℚ) := by
  intro Q' π' LA LU
  have hQ_pos : (0 : ℚ) < ((Q.coset {s, t}).card : ℚ) := by
    have h1 : (Q.coset {s, t}).card = (Q.coset ∅).card :=
      Q.coset_card_eq hconn (by rw [Finset.card_pair hst]; exact ⟨1, rfl⟩)
    have h2 : 0 < (Q.coset ∅).card := Finset.card_pos.mpr ⟨∅, by simp [coset, Q.boundary_empty]⟩
    exact_mod_cast (h1.symm ▸ h2)
  have hQ'_pos : (0 : ℚ) < ((Q'.coset ∅).card : ℚ) := by
    have h2 : 0 < (Q'.coset ∅).card := Finset.card_pos.mpr ⟨∅, by simp [coset, Q'.boundary_empty]⟩
    exact_mod_cast h2
  have hint := Q.path_merged_root_transfer hconn hbridgeless s t hst π hsurj hparts hπst
  have hrat :
      2 * ((Q'.coset ∅).card : ℚ) *
        (∑ A ∈ Q.coset {s, t}, ((Q.quotientGraph π).ell (Q.projEdges π A) : ℚ)) ≤
      2 * ((Q.coset {s, t}).card : ℚ) *
        (∑ U ∈ Q'.coset ∅, ((Q'.quotientGraph π').ell (Q'.projEdges π' U) : ℚ)) +
      ((Q.partBetweenEdges π s t).card : ℚ) * ((Q.coset {s, t}).card : ℚ) *
        ((Q'.coset ∅).card : ℚ) := by
    exact_mod_cast hint
  have hmain : LA ≤ LU + ((Q.partBetweenEdges π s t).card : ℚ) / 2 := by
    have hden : (0 : ℚ) < 2 * ((Q.coset {s, t}).card : ℚ) * ((Q'.coset ∅).card : ℚ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hrat hden.le
    have hL : (2 * ((Q'.coset ∅).card : ℚ) *
        (∑ A ∈ Q.coset {s, t}, ((Q.quotientGraph π).ell (Q.projEdges π A) : ℚ))) /
        (2 * ((Q.coset {s, t}).card : ℚ) * ((Q'.coset ∅).card : ℚ)) = LA := by
      dsimp only [LA]; field_simp [hQ_pos.ne', hQ'_pos.ne']
    have hR : (2 * ((Q.coset {s, t}).card : ℚ) *
        (∑ U ∈ Q'.coset ∅, ((Q'.quotientGraph π').ell (Q'.projEdges π' U) : ℚ)) +
        ((Q.partBetweenEdges π s t).card : ℚ) * ((Q.coset {s, t}).card : ℚ) *
          ((Q'.coset ∅).card : ℚ)) /
        (2 * ((Q.coset {s, t}).card : ℚ) * ((Q'.coset ∅).card : ℚ)) =
        LU + ((Q.partBetweenEdges π s t).card : ℚ) / 2 := by
      dsimp only [LU]; field_simp [hQ_pos.ne', hQ'_pos.ne']
    linarith
  refine ⟨hmain, fun w hw hLU => ?_⟩
  -- Crossing-edge count identity: |δ_Q P| = |δ_{Q*} P*| + m_{P_s, P_t}
  have hedge_nat : Fintype.card (Q'.crossEdge π') + (Q.partBetweenEdges π s t).card =
      Fintype.card (Q.crossEdge π) := by
    have hmp : ∀ v : V, mergeMap (π s) (π t) hπst (π (mergeMap s t hst v).1) =
        mergeMap (π s) (π t) hπst (π v) := by
      intro v; by_cases hv : v = t <;> simp [mergeMap, hv, hπst]
    have h1 : Fintype.card (Q'.crossEdge π') = Fintype.card ((Q.quotientGraph π).mergeEdge (π s) (π t)) := by
      apply Fintype.card_congr
      refine
        { toFun := fun e =>
            ⟨⟨e.1.1, fun h => e.2 (by simp only [π', mergedPartition, Q', mergeGraph]; rw [hmp, hmp, h])⟩,
             by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact e.2 (by simp only [π', mergedPartition, Q', mergeGraph]; rw [hmp, hmp]; simp [quotientGraph] at h1 h2; simp [mergeMap, h1, h2, hπst])
              · exact e.2 (by simp only [π', mergedPartition, Q', mergeGraph]; rw [hmp, hmp]; simp [quotientGraph] at h1 h2; simp [mergeMap, h1, h2, hπst])⟩
          invFun := fun e =>
            ⟨⟨e.1.1, by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact e.2 (Or.inl ⟨by simp [quotientGraph, h1], by simp [quotientGraph, h2]⟩)
              · exact e.2 (Or.inr ⟨by simp [quotientGraph, h1], by simp [quotientGraph, h2]⟩)⟩,
             by
              simp only [π', mergedPartition, Q', mergeGraph]; rw [hmp, hmp]
              intro h; have hval := congrArg Subtype.val h; simp only [mergeMap] at hval
              split_ifs at hval with h1 h2 h2
              · exact e.1.2 (h1.trans h2.symm)
              · exact e.2 (Or.inr ⟨h1, hval.symm⟩)
              · exact e.2 (Or.inl ⟨hval, h2⟩)
              · exact e.1.2 hval⟩
          left_inv := fun e => Subtype.ext (Subtype.ext rfl)
          right_inv := fun e => Subtype.ext (Subtype.ext rfl) }
    have h2 : ((Q.quotientGraph π).betweenEdges (π s) (π t)).card = (Q.partBetweenEdges π s t).card := by
      unfold betweenEdges partBetweenEdges
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he; simp only [mem_filter, mem_univ, true_and] at he ⊢; exact he
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        simp only [mem_filter, mem_univ, true_and] at he
        have hne : π (Q.u e) ≠ π (Q.v e) := by
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h1 ▸ h2 ▸ hπst; exact h1 ▸ h2 ▸ hπst.symm]
        exact ⟨⟨e, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    rw [h1, ← h2]
    exact (Q.quotientGraph π).card_mergeEdge_add_between (π s) (π t)
  have hedge_q : (Fintype.card (Q'.crossEdge π') : ℚ) + ((Q.partBetweenEdges π s t).card : ℚ) =
      (Fintype.card (Q.crossEdge π) : ℚ) := by exact_mod_cast hedge_nat
  have hm0_nn : (0 : ℚ) ≤ ((Q.partBetweenEdges π s t).card : ℚ) := Nat.cast_nonneg _
  nlinarith

end Multigraph

end CubicTSP.Coset
