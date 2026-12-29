module

public import Impossible.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Perfect matching covers of cubic graphs and multigraphs

This file formalises:
1. **L3 (#98 ⇒ #99)**: In any indexed family of six perfect matchings covering every edge of a
   finite simple graph exactly twice (repeats allowed), any three distinct indices have empty
   intersection and therefore form a Fan–Raspaud cover.
2. **L4 (four-perfect-matching covers, #57)**: In a finite cubic simple graph with an indexed family
   of four perfect matchings covering every edge at least once (repeats allowed):
   - (i) any three distinct indices have empty intersection (hence give a Fan–Raspaud cover);
   - (ii) the four edge sets `E_r = {e | (1 + #{l ≠ r | e ∈ M l}) is odd}` are even subgraphs
     (every vertex has degree `0` or `2`), cover each edge once or twice (matching its cover
     multiplicity), and satisfy `∑ r, |E_r| = 2 |V|` and `3 ∑ r, |E_r| = 4 |E|`;
   - (iii) every 3-edge-colourable cubic graph has a four-perfect-matching cover.
3. **L7 (unconditional girth ≥ 5 for a smallest #99 counterexample)**: For finite cubic
   multigraphs (allowing parallel edges and self-loops, with a loop contributing 2 to degree), a
   smallest nonempty connected bridgeless cubic multigraph with no Fan–Raspaud cover is simple,
   triangle-free, and 4-cycle-free (girth ≥ 5), proved via digon, triangle, and 4-cycle reductions.
-/

@[expose] public section

namespace Impossible

open Finset

/-! ## Simple graphs: perfect matching covers (L3 and L4) -/

section SimpleGraphCovers

variable {V : Type*} (G : SimpleGraph V)

/-- A perfect matching of a finite simple graph: a matching meeting every vertex. -/
def IsPerfectMatching [Fintype V] (M : Finset (Sym2 V)) : Prop :=
  IsMatchingSet G M ∧ ∀ v : V, ∃ e ∈ M, v ∈ e

/-- A cubic graph: every vertex has degree 3. -/
def IsCubic [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v = 3

/-- A Berge–Fulkerson cover (#98): an indexed family of six perfect matchings (repeats allowed)
covering every edge exactly twice. -/
def IsBergeFulkersonCover [Fintype V] [DecidableEq V] (M : Fin 6 → Finset (Sym2 V)) : Prop :=
  (∀ i, IsPerfectMatching G (M i)) ∧
    ∀ e ∈ G.edgeSet, (univ.filter fun i : Fin 6 => e ∈ M i).card = 2

/-- A Fan–Raspaud cover (#99): an indexed family of three perfect matchings (repeats allowed)
with empty triple intersection. -/
def IsFanRaspaudCover [Fintype V] (M : Fin 3 → Finset (Sym2 V)) : Prop :=
  (∀ i, IsPerfectMatching G (M i)) ∧
    ∀ e : Sym2 V, ¬ (e ∈ M 0 ∧ e ∈ M 1 ∧ e ∈ M 2)

/-- A four-perfect-matching cover (#57): an indexed family of four perfect matchings (repeats
allowed) covering every edge at least once. -/
def IsFourPMCover [Fintype V] (M : Fin 4 → Finset (Sym2 V)) : Prop :=
  (∀ i, IsPerfectMatching G (M i)) ∧
    ∀ e ∈ G.edgeSet, ∃ i : Fin 4, e ∈ M i

/-- A proper 3-edge-colouring of a simple graph. -/
def IsThreeEdgeColorable : Prop :=
  ∃ c : G.edgeSet → Fin 3,
    ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ → (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) → c e₁ ≠ c e₂

/-- Cover multiplicity of an edge under a four-perfect-matching family. -/
def fourPMCoverCount [DecidableEq V] (M : Fin 4 → Finset (Sym2 V)) (e : Sym2 V) : ℕ :=
  (univ.filter fun i : Fin 4 => e ∈ M i).card

/-- The even subgraph `E_r` associated with index `r` of a four-perfect-matching family:
the edges `e` for which `1 + #{l ≠ r | e ∈ M l}` is odd (equivalently `#{l ≠ r | e ∈ M l}` is
even). -/
def fourPMEvenPart [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (M : Fin 4 → Finset (Sym2 V)) (r : Fin 4) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => Even ((univ.erase r).filter fun l : Fin 4 => e ∈ M l).card

variable {G}

/-! ### L3: #98 implies #99 -/

/-- In a Berge–Fulkerson cover (with repeats allowed), any three distinct indices have empty
intersection. -/
theorem bergeFulkerson_triple_inter_empty [Fintype V] [DecidableEq V]
    {M : Fin 6 → Finset (Sym2 V)} (hM : IsBergeFulkersonCover G M)
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    M i ∩ M j ∩ M k = ∅ := by
  ext e
  simp only [mem_inter, notMem_empty, iff_false]
  rintro ⟨⟨hi, hj⟩, hk⟩
  have heG : e ∈ G.edgeSet := (hM.1 i).1.1 hi
  have hsub : ({i, j, k} : Finset (Fin 6)) ⊆ univ.filter fun l : Fin 6 => e ∈ M l := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hl with rfl | rfl | rfl <;> assumption
  have hcard3 : ({i, j, k} : Finset (Fin 6)).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hjk]
    · simp [hij, hik]
  have hle := card_le_card hsub
  rw [hcard3, hM.2 e heG] at hle
  omega

def mk3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

def mk4 {α : Type*} (a b c d : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- Any three distinct indices from a Berge–Fulkerson cover form a Fan–Raspaud cover. -/
theorem bergeFulkerson_implies_fanRaspaud [Fintype V] [DecidableEq V]
    {M : Fin 6 → Finset (Sym2 V)} (hM : IsBergeFulkersonCover G M)
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsFanRaspaudCover G (mk3 (M i) (M j) (M k)) := by
  refine ⟨?_, ?_⟩
  · intro t
    fin_cases t <;> exact hM.1 _
  · intro e ⟨h0, h1, h2⟩
    have hempty := bergeFulkerson_triple_inter_empty hM hij hik hjk
    have hmem : e ∈ M i ∩ M j ∩ M k := mem_inter.2 ⟨mem_inter.2 ⟨h0, h1⟩, h2⟩
    rw [hempty] at hmem
    exact notMem_empty _ hmem

/-- Existence of a Berge–Fulkerson cover implies existence of a Fan–Raspaud cover (#98 ⇒ #99). -/
theorem hasFanRaspaud_of_hasBergeFulkerson [Fintype V] [DecidableEq V]
    (h : ∃ M : Fin 6 → Finset (Sym2 V), IsBergeFulkersonCover G M) :
    ∃ M : Fin 3 → Finset (Sym2 V), IsFanRaspaudCover G M := by
  obtain ⟨M, hM⟩ := h
  exact ⟨mk3 (M 0) (M 1) (M 2),
    bergeFulkerson_implies_fanRaspaud hM (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)⟩

/-! ### L4: Four-perfect-matching covers of cubic graphs -/

private lemma IsPerfectMatching.existsUnique_incidence [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) (v : V) :
    ((G.incidenceFinset v).filter fun e => e ∈ M).card = 1 := by
  obtain ⟨e, heM, hve⟩ := hM.2 v
  have heInc : e ∈ G.incidenceFinset v :=
    SimpleGraph.mem_incidenceFinset.2 ⟨hM.1.1 heM, hve⟩
  have hEq : (G.incidenceFinset v).filter (fun f => f ∈ M) = {e} := by
    ext f
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hfInc, hfM⟩
      by_contra hne
      have hf := SimpleGraph.mem_incidenceFinset.1 hfInc
      exact hM.1.2 f hfM e heM hne v hf.2 hve
    · rintro rfl
      exact ⟨heInc, heM⟩
  rw [hEq, card_singleton]

/-- At each vertex of a graph, the sum of four-cover multiplicities over incident edges is 4. -/
theorem fourPMCoverCount_sum_incidence [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {M : Fin 4 → Finset (Sym2 V)} (hM : IsFourPMCover G M) (v : V) :
    ∑ e ∈ G.incidenceFinset v, fourPMCoverCount M e = 4 := by
  have h1 : ∀ e, fourPMCoverCount M e = ∑ i : Fin 4, if e ∈ M i then 1 else 0 := by
    intro e
    rw [fourPMCoverCount, card_filter]
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ i : Fin 4, ∑ e ∈ G.incidenceFinset v, (if e ∈ M i then 1 else 0) = 1 := by
    intro i
    rw [← card_filter]
    exact (hM.1 i).existsUnique_incidence v
  simp [h2]

/-- In a four-perfect-matching cover of a cubic graph, every edge is covered once or twice. -/
theorem fourPMCoverCount_eq_one_or_two [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsCubic G) {M : Fin 4 → Finset (Sym2 V)} (hM : IsFourPMCover G M)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    fourPMCoverCount M e = 1 ∨ fourPMCoverCount M e = 2 := by
  have hex : ∃ v : V, v ∈ e := by
    induction e with
    | _ a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
  obtain ⟨v, hve⟩ := hex
  have heInc : e ∈ G.incidenceFinset v :=
    SimpleGraph.mem_incidenceFinset.2 ⟨he, hve⟩
  have hpos : ∀ f ∈ G.incidenceFinset v, 1 ≤ fourPMCoverCount M f := by
    intro f hf
    have hf' := SimpleGraph.mem_incidenceFinset.1 hf
    obtain ⟨i, hi⟩ := hM.2 f hf'.1
    exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  have hsum := fourPMCoverCount_sum_incidence hM v
  have hsplit := add_sum_erase (G.incidenceFinset v) (fourPMCoverCount M) heInc
  have hrest : 2 ≤ ∑ f ∈ (G.incidenceFinset v).erase e, fourPMCoverCount M f := by
    have hcard : ((G.incidenceFinset v).erase e).card = 2 := by
      rw [card_erase_of_mem heInc, SimpleGraph.card_incidenceFinset_eq_degree, hG v]
    calc 2 = ((G.incidenceFinset v).erase e).card := hcard.symm
      _ = ∑ _ ∈ (G.incidenceFinset v).erase e, 1 := by simp
      _ ≤ ∑ f ∈ (G.incidenceFinset v).erase e, fourPMCoverCount M f :=
        sum_le_sum fun f hf => hpos f (mem_of_mem_erase hf)
  have hge := hpos e heInc
  omega

/-- At each vertex of a cubic graph with a four-perfect-matching cover, exactly one incident edge
has cover multiplicity 2. -/
theorem fourPMCoverCount_unique_two [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsCubic G) {M : Fin 4 → Finset (Sym2 V)} (hM : IsFourPMCover G M) (v : V) :
    ((G.incidenceFinset v).filter fun e => fourPMCoverCount M e = 2).card = 1 := by
  have hval : ∀ e ∈ G.incidenceFinset v,
      fourPMCoverCount M e = 1 + if fourPMCoverCount M e = 2 then 1 else 0 := by
    intro e he
    have he' := SimpleGraph.mem_incidenceFinset.1 he
    rcases fourPMCoverCount_eq_one_or_two hG hM he'.1 with h1 | h2
    · simp [h1]
    · simp [h2]
  have hsum := fourPMCoverCount_sum_incidence hM v
  have hrewrite :
      ∑ e ∈ G.incidenceFinset v, fourPMCoverCount M e =
        (G.incidenceFinset v).card +
          ((G.incidenceFinset v).filter fun e => fourPMCoverCount M e = 2).card := by
    calc ∑ e ∈ G.incidenceFinset v, fourPMCoverCount M e
        = ∑ e ∈ G.incidenceFinset v, (1 + if fourPMCoverCount M e = 2 then 1 else 0) :=
          sum_congr rfl hval
      _ = ∑ _ ∈ G.incidenceFinset v, 1 +
            ∑ e ∈ G.incidenceFinset v, (if fourPMCoverCount M e = 2 then 1 else 0) :=
          sum_add_distrib
      _ = (G.incidenceFinset v).card +
            ((G.incidenceFinset v).filter fun e => fourPMCoverCount M e = 2).card := by
          rw [sum_const, smul_eq_mul, mul_one, ← card_filter]
  rw [hrewrite, SimpleGraph.card_incidenceFinset_eq_degree, hG v] at hsum
  omega

/-- L4(i): In a four-perfect-matching cover of a cubic graph, any three distinct indices have empty
intersection. -/
theorem fourPMCover_triple_inter_empty [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsCubic G) {M : Fin 4 → Finset (Sym2 V)} (hM : IsFourPMCover G M)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    M i ∩ M j ∩ M k = ∅ := by
  ext e
  simp only [mem_inter, notMem_empty, iff_false]
  rintro ⟨⟨hi, hj⟩, hk⟩
  have heG : e ∈ G.edgeSet := (hM.1 i).1.1 hi
  have hsub : ({i, j, k} : Finset (Fin 4)) ⊆ univ.filter fun l : Fin 4 => e ∈ M l := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hl with rfl | rfl | rfl <;> assumption
  have hcard3 : ({i, j, k} : Finset (Fin 4)).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hjk]
    · simp [hij, hik]
  have hle : 3 ≤ fourPMCoverCount M e := by
    rw [← hcard3]
    exact card_le_card hsub
  rcases fourPMCoverCount_eq_one_or_two hG hM heG with h1 | h2 <;> omega

/-- L4(i): Any three distinct indices from a four-perfect-matching cover of a cubic graph form a
Fan–Raspaud cover. -/
theorem fourPMCover_implies_fanRaspaud [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsCubic G) {M : Fin 4 → Finset (Sym2 V)} (hM : IsFourPMCover G M)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsFanRaspaudCover G (mk3 (M i) (M j) (M k)) := by
  refine ⟨?_, ?_⟩
  · intro t
    fin_cases t <;> exact hM.1 _
  · intro e ⟨h0, h1, h2⟩
    have hempty := fourPMCover_triple_inter_empty hG hM hij hik hjk
    have hmem : e ∈ M i ∩ M j ∩ M k := mem_inter.2 ⟨mem_inter.2 ⟨h0, h1⟩, h2⟩
    rw [hempty] at hmem
    exact notMem_empty _ hmem

/-- Characterization of membership in `fourPMEvenPart` via `1 + ∑_{l ≠ r} 1_{e ∈ M l} ≡ 1 (mod 2)`. -/
theorem mem_fourPMEvenPart_iff_mod_two [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (M : Fin 4 → Finset (Sym2 V)) (r : Fin 4) (e : Sym2 V) :
    e ∈ fourPMEvenPart G M r ↔
      e ∈ G.edgeSet ∧ (1 + ((univ.erase r).filter fun l : Fin 4 => e ∈ M l).card) % 2 = 1 := by
  simp only [fourPMEvenPart, mem_filter, SimpleGraph.mem_edgeFinset, Nat.even_iff]
  constructor
  · rintro ⟨he, hmod⟩; exact ⟨he, by omega⟩
  · rintro ⟨he, hmod⟩; exact ⟨he, by omega⟩

private lemma card_erase_filter_eq [DecidableEq V] (M : Fin 4 → Finset (Sym2 V))
    (r : Fin 4) (e : Sym2 V) :
    ((univ.erase r).filter fun l : Fin 4 => e ∈ M l).card =
      fourPMCoverCount M e - if e ∈ M r then 1 else 0 := by
  have hEq :
      (univ.erase r).filter (fun l : Fin 4 => e ∈ M l) =
        (univ.filter fun l : Fin 4 => e ∈ M l).erase r := by
    ext l; simp [and_comm]
  rw [hEq]
  by_cases hr : e ∈ M r
  · rw [ite_eq_left hr, fourPMCoverCount, card_erase_of_mem (mem_filter.2 ⟨mem_univ r, hr⟩)]
  · rw [ite_eq_right hr, Nat.sub_zero, fourPMCoverCount, erase_eq_of_notMem (by simp [hr])]

/-- Membership in `fourPMEvenPart` in terms of cover multiplicity and membership in `M r`. -/
theorem mem_fourPMEvenPart_iff_coverCount [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsCubic G) {M : Fin 4 → Finset (Sym2 V)} (hM : IsFourPMCover G M)
    (r : Fin 4) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e ∈ fourPMEvenPart G M r ↔
      (fourPMCoverCount M e = 1 ∧ e ∈ M r) ∨ (fourPMCoverCount M e = 2 ∧ e ∉ M r) := by
  simp only [fourPMEvenPart, mem_filter, SimpleGraph.mem_edgeFinset, he, true_and,
    card_erase_filter_eq, Nat.even_iff]
  rcases fourPMCoverCount_eq_one_or_two hG hM he with h1 | h2
  · by_cases hr : e ∈ M r <;> simp [h1, hr]
  · by_cases hr : e ∈ M r <;> simp [h2, hr]

/-- L4(ii): Every `fourPMEvenPart G M r` is an even subgraph with maximum degree ≤ 2: every vertex
has degree either 0 or 2. -/
theorem fourPMEvenPart_deg_zero_or_two [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsCubic G) {M : Fin 4 → Finset (Sym2 V)} (hM : IsFourPMCover G M)
    (r : Fin 4) (v : V) :
    ((fourPMEvenPart G M r).filter fun e => v ∈ e).card = 0 ∨
      ((fourPMEvenPart G M r).filter fun e => v ∈ e).card = 2 := by
  have hSub :
      (fourPMEvenPart G M r).filter (fun e => v ∈ e) =
        (G.incidenceFinset v).filter fun e => e ∈ fourPMEvenPart G M r := by
    ext e
    simp only [mem_filter, fourPMEvenPart, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_incidenceFinset]
    change (e ∈ G.edgeSet ∧ Even _) ∧ v ∈ e ↔ (e ∈ G.edgeSet ∧ v ∈ e) ∧ (e ∈ G.edgeSet ∧ Even _)
    tauto
  rw [hSub]
  obtain ⟨e₂, he₂⟩ := card_eq_one.1 (fourPMCoverCount_unique_two hG hM v)
  have he₂mem : e₂ ∈ (G.incidenceFinset v).filter fun e => fourPMCoverCount M e = 2 := by
    rw [he₂]; exact mem_singleton_self _
  have he₂Inc : e₂ ∈ G.incidenceFinset v := (mem_filter.1 he₂mem).1
  have he₂c : fourPMCoverCount M e₂ = 2 := (mem_filter.1 he₂mem).2
  have hOther : ∀ e ∈ (G.incidenceFinset v).erase e₂, fourPMCoverCount M e = 1 := by
    intro e he
    have hne : e ≠ e₂ := (mem_erase.1 he).1
    have hInc : e ∈ G.incidenceFinset v := mem_of_mem_erase he
    have heG : e ∈ G.edgeSet := (SimpleGraph.mem_incidenceFinset.1 hInc).1
    rcases fourPMCoverCount_eq_one_or_two hG hM heG with h1 | h2
    · exact h1
    · have : e ∈ ({e₂} : Finset (Sym2 V)) := by
        rw [← he₂]; exact mem_filter.2 ⟨hInc, h2⟩
      exact absurd (mem_singleton.1 this) hne
  obtain ⟨eᵣ, heᵣ⟩ := card_eq_one.1 ((hM.1 r).existsUnique_incidence v)
  have heᵣmem : eᵣ ∈ (G.incidenceFinset v).filter fun e => e ∈ M r := by
    rw [heᵣ]; exact mem_singleton_self _
  have heᵣInc : eᵣ ∈ G.incidenceFinset v := (mem_filter.1 heᵣmem).1
  have heᵣM : eᵣ ∈ M r := (mem_filter.1 heᵣmem).2
  have hMiff : ∀ e ∈ G.incidenceFinset v, e ∈ M r ↔ e = eᵣ := by
    intro e heInc
    constructor
    · intro h
      have : e ∈ ({eᵣ} : Finset (Sym2 V)) := by
        rw [← heᵣ]; exact mem_filter.2 ⟨heInc, h⟩
      exact mem_singleton.1 this
    · rintro rfl; exact heᵣM
  by_cases hcase : eᵣ = e₂
  · left
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e heInc
    have heG : e ∈ G.edgeSet := (SimpleGraph.mem_incidenceFinset.1 heInc).1
    rw [mem_fourPMEvenPart_iff_coverCount hG hM r heG]
    by_cases heq : e = e₂
    · rw [heq, he₂c]; simp [hMiff e₂ he₂Inc, hcase]
    · have h1 := hOther e (mem_erase.2 ⟨heq, heInc⟩)
      simp [h1, hMiff e heInc, hcase, heq]
  · right
    have hEq :
        (G.incidenceFinset v).filter (fun e => e ∈ fourPMEvenPart G M r) = {e₂, eᵣ} := by
      ext e
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨heInc, heP⟩
        have heG : e ∈ G.edgeSet := (SimpleGraph.mem_incidenceFinset.1 heInc).1
        rw [mem_fourPMEvenPart_iff_coverCount hG hM r heG] at heP
        by_cases heq : e = e₂
        · exact Or.inl heq
        · right
          have h1 := hOther e (mem_erase.2 ⟨heq, heInc⟩)
          rcases heP with ⟨_, hmem⟩ | ⟨h2, _⟩
          · exact (hMiff e heInc).1 hmem
          · omega
      · intro hmem
        rcases hmem with heq | heq
        · rw [heq]
          refine ⟨he₂Inc, ?_⟩
          have heG : e₂ ∈ G.edgeSet := (SimpleGraph.mem_incidenceFinset.1 he₂Inc).1
          rw [mem_fourPMEvenPart_iff_coverCount hG hM r heG]
          exact Or.inr ⟨he₂c, by simp [hMiff e₂ he₂Inc, Ne.symm hcase]⟩
        · rw [heq]
          refine ⟨heᵣInc, ?_⟩
          have heG : eᵣ ∈ G.edgeSet := (SimpleGraph.mem_incidenceFinset.1 heᵣInc).1
          rw [mem_fourPMEvenPart_iff_coverCount hG hM r heG]
          exact Or.inl ⟨hOther eᵣ (mem_erase.2 ⟨hcase, heᵣInc⟩), heᵣM⟩
    rw [hEq, card_pair (Ne.symm hcase)]

/-- L4(ii): Each edge `e ∈ G.edgeSet` appears in `fourPMCoverCount M e` (i.e., 1 or 2) of the
four even subgraphs `fourPMEvenPart G M r`. -/
theorem fourPMEvenPart_cover_card [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsCubic G) {M : Fin 4 → Finset (Sym2 V)} (hM : IsFourPMCover G M)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (univ.filter fun r : Fin 4 => e ∈ fourPMEvenPart G M r).card = fourPMCoverCount M e := by
  rcases fourPMCoverCount_eq_one_or_two hG hM he with h1 | h2
  · have hEq :
        (univ.filter fun r : Fin 4 => e ∈ fourPMEvenPart G M r) =
          univ.filter fun r : Fin 4 => e ∈ M r := by
      ext r
      simp [mem_fourPMEvenPart_iff_coverCount hG hM r he, h1]
    rw [hEq, fourPMCoverCount]
  · have hEq :
        (univ.filter fun r : Fin 4 => e ∈ fourPMEvenPart G M r) =
          (univ.filter fun r : Fin 4 => e ∈ M r)ᶜ := by
      ext r
      simp [mem_fourPMEvenPart_iff_coverCount hG hM r he, h2]
    rw [hEq, card_compl, Fintype.card_fin]
    change 4 - fourPMCoverCount M e = fourPMCoverCount M e
    omega

/-- Every edge of a cubic graph with a four-perfect-matching cover lies in at least one
`fourPMEvenPart G M r`. -/
theorem fourPMEvenPart_covers_edges [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsCubic G) {M : Fin 4 → Finset (Sym2 V)} (hM : IsFourPMCover G M)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ r : Fin 4, e ∈ fourPMEvenPart G M r := by
  have hc := fourPMEvenPart_cover_card hG hM he
  have hpos : 0 < (univ.filter fun r : Fin 4 => e ∈ fourPMEvenPart G M r).card := by
    rw [hc]
    rcases fourPMCoverCount_eq_one_or_two hG hM he with h1 | h2 <;> omega
  obtain ⟨r, hr⟩ := card_pos.1 hpos
  exact ⟨r, (mem_filter.1 hr).2⟩

/-- L4(ii): The sum of the sizes of the four even subgraphs is `2 * |V|`. -/
theorem fourPMEvenPart_sum_card_eq_two_mul_card_verts
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsCubic G) {M : Fin 4 → Finset (Sym2 V)} (hM : IsFourPMCover G M) :
    ∑ r : Fin 4, (fourPMEvenPart G M r).card = 2 * Fintype.card V := by
  have hsumE :
      ∑ r : Fin 4, (fourPMEvenPart G M r).card =
        ∑ e ∈ G.edgeFinset, fourPMCoverCount M e := by
    calc ∑ r : Fin 4, (fourPMEvenPart G M r).card
        = ∑ r : Fin 4, ∑ e ∈ G.edgeFinset, (if e ∈ fourPMEvenPart G M r then 1 else 0) := by
          refine sum_congr rfl fun r _ => ?_
          rw [← card_filter]
          congr 1
          ext e
          simp [fourPMEvenPart]
      _ = ∑ e ∈ G.edgeFinset, ∑ r : Fin 4, (if e ∈ fourPMEvenPart G M r then 1 else 0) :=
          sum_comm
      _ = ∑ e ∈ G.edgeFinset, fourPMCoverCount M e := by
          refine sum_congr rfl fun e he => ?_
          rw [← card_filter]
          exact fourPMEvenPart_cover_card hG hM (SimpleGraph.mem_edgeFinset.1 he)
  have hdouble :
      2 * ∑ e ∈ G.edgeFinset, fourPMCoverCount M e =
        ∑ v : V, ∑ e ∈ G.incidenceFinset v, fourPMCoverCount M e := by
    have h1 :
        ∑ v : V, ∑ e ∈ G.incidenceFinset v, fourPMCoverCount M e =
          ∑ e ∈ G.edgeFinset, ∑ v : V, (if v ∈ e then fourPMCoverCount M e else 0) := by
      calc ∑ v : V, ∑ e ∈ G.incidenceFinset v, fourPMCoverCount M e
          = ∑ v : V, ∑ e ∈ G.edgeFinset, (if v ∈ e then fourPMCoverCount M e else 0) := by
            refine sum_congr rfl fun v _ => ?_
            rw [← sum_filter]
            congr 1
            ext e
            simp only [SimpleGraph.mem_incidenceFinset, mem_filter, SimpleGraph.mem_edgeFinset]
            rfl
        _ = ∑ e ∈ G.edgeFinset, ∑ v : V, (if v ∈ e then fourPMCoverCount M e else 0) :=
            sum_comm
    rw [h1, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hne : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he)
    induction e with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hne
      have hcard : (univ.filter fun v : V => v ∈ s(a, b)).card = 2 := by
        have : (univ.filter fun v : V => v ∈ s(a, b)) = {a, b} := by
          ext v; simp [Sym2.mem_iff]
        rw [this, card_pair hab]
      rw [← sum_filter, sum_const, hcard, smul_eq_mul]
  rw [hsumE]
  have h4 : ∑ v : V, ∑ e ∈ G.incidenceFinset v, fourPMCoverCount M e = 4 * Fintype.card V := by
    calc ∑ v : V, ∑ e ∈ G.incidenceFinset v, fourPMCoverCount M e
        = ∑ _ : V, 4 := sum_congr rfl fun v _ => fourPMCoverCount_sum_incidence hM v
      _ = 4 * Fintype.card V := by simp [mul_comm]
  omega

/-- L4(ii): In a cubic graph with `m` edges, `3 * ∑ r, |E_r| = 4 * m`. -/
theorem fourPMEvenPart_three_mul_sum_card [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsCubic G) {M : Fin 4 → Finset (Sym2 V)} (hM : IsFourPMCover G M) :
    3 * ∑ r : Fin 4, (fourPMEvenPart G M r).card = 4 * G.edgeFinset.card := by
  have hsum := fourPMEvenPart_sum_card_eq_two_mul_card_verts hG hM
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    calc ∑ v : V, G.degree v = ∑ _ : V, 3 := sum_congr rfl fun v _ => hG v
      _ = 3 * Fintype.card V := by simp [mul_comm]
  omega

/-- L4(iii): Every 3-edge-colourable cubic finite simple graph has a four-perfect-matching cover
(take the three colour classes and repeat the first). -/
theorem threeEdgeColorable_hasFourPMCover [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsCubic G) (hcol : IsThreeEdgeColorable G) :
    ∃ M : Fin 4 → Finset (Sym2 V), IsFourPMCover G M := by
  obtain ⟨c, hc⟩ := hcol
  let col : Fin 3 → Finset (Sym2 V) := fun k =>
    G.edgeFinset.filter fun e => ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = k
  have hPM : ∀ k : Fin 3, IsPerfectMatching G (col k) := by
    intro k
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      exact SimpleGraph.mem_edgeFinset.1 (mem_filter.1 (mem_coe.1 he)).1
    · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      obtain ⟨h₁, hc₁⟩ := (mem_filter.1 he₁).2
      obtain ⟨h₂, hc₂⟩ := (mem_filter.1 he₂).2
      have hne' : (⟨e₁, h₁⟩ : G.edgeSet) ≠ ⟨e₂, h₂⟩ := fun h => hne (congrArg Subtype.val h)
      exact hc _ _ hne' ⟨v, hv₁, hv₂⟩ (hc₁.trans hc₂.symm)
    · intro v
      let f : G.incidenceFinset v → Fin 3 := fun e =>
        c ⟨e.1, (SimpleGraph.mem_incidenceFinset.1 e.2).1⟩
      have hfinj : Function.Injective f := by
        intro e₁ e₂ heq
        by_contra hne
        have he₁ := SimpleGraph.mem_incidenceFinset.1 e₁.2
        have he₂ := SimpleGraph.mem_incidenceFinset.1 e₂.2
        have hne' : (⟨e₁.1, he₁.1⟩ : G.edgeSet) ≠ ⟨e₂.1, he₂.1⟩ := fun h =>
          hne (Subtype.ext (by simpa using congrArg Subtype.val h))
        exact hc _ _ hne' ⟨v, he₁.2, he₂.2⟩ heq
      have hcard : Fintype.card (G.incidenceFinset v) = Fintype.card (Fin 3) := by
        simp [hG v]
      have hsurj : Function.Surjective f :=
        (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, hcard⟩ |>.2
      obtain ⟨⟨e, heInc⟩, hfe⟩ := hsurj k
      have heG := SimpleGraph.mem_incidenceFinset.1 heInc
      exact ⟨e, mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 heG.1, heG.1, hfe⟩, heG.2⟩
  refine ⟨mk4 (col 0) (col 1) (col 2) (col 0), ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hPM 0
    · exact hPM 1
    · exact hPM 2
    · exact hPM 0
  · intro e he
    have hmem : e ∈ col (c ⟨e, he⟩) := mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 he, he, rfl⟩
    match hc' : c ⟨e, he⟩ with
    | ⟨0, _⟩ => exact ⟨0, by rw [mk4]; rwa [hc'] at hmem⟩
    | ⟨1, _⟩ => exact ⟨1, by rw [mk4]; rwa [hc'] at hmem⟩
    | ⟨2, _⟩ => exact ⟨2, by rw [mk4]; rwa [hc'] at hmem⟩

end SimpleGraphCovers

/-! ## Cubic multigraphs and L7: smallest #99 counterexample has girth ≥ 5 -/

/-- A finite cubic multigraph: parallel edges and self-loops are allowed, and every vertex has
exactly three incident half-edges (so a loop contributes 2 to its vertex's degree). -/
structure CubicMultigraph (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    where
  fst : E → V
  snd : E → V
  cubic : ∀ v : V,
    (univ.filter fun h : E × Bool => (if h.2 then snd h.1 else fst h.1) = v).card = 3

namespace CubicMultigraph

section Defs

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : CubicMultigraph V E)

/-- The vertex incident to a half-edge `(e, b)`. -/
def endPt (h : E × Bool) : V :=
  if h.2 then G.snd h.1 else G.fst h.1

/-- The set of half-edges incident to vertex `v`. -/
def incHalf (v : V) : Finset (E × Bool) :=
  univ.filter fun h : E × Bool => G.endPt h = v

theorem card_incHalf (v : V) : (G.incHalf v).card = 3 :=
  G.cubic v

/-- Adjacency in a multigraph (true if some edge joins `u` and `v`). -/
def Adj (u v : V) : Prop :=
  ∃ e : E, (G.fst e = u ∧ G.snd e = v) ∨ (G.fst e = v ∧ G.snd e = u)

/-- Adjacency in `G \ {e₀}`. -/
def AdjWithout (e₀ : E) (u v : V) : Prop :=
  ∃ e : E, e ≠ e₀ ∧ ((G.fst e = u ∧ G.snd e = v) ∨ (G.fst e = v ∧ G.snd e = u))

theorem Adj.symm {G : CubicMultigraph V E} {u v : V} (h : G.Adj u v) : G.Adj v u := by
  obtain ⟨e, he | he⟩ := h
  · exact ⟨e, Or.inr he⟩
  · exact ⟨e, Or.inl he⟩

theorem AdjWithout.symm {G : CubicMultigraph V E} {e₀ : E} {u v : V}
    (h : G.AdjWithout e₀ u v) : G.AdjWithout e₀ v u := by
  obtain ⟨e, hne, he | he⟩ := h
  · exact ⟨e, hne, Or.inr he⟩
  · exact ⟨e, hne, Or.inl he⟩

/-- Connectedness of a cubic multigraph. -/
def IsConnected : Prop :=
  ∀ u v : V, Relation.ReflTransGen G.Adj u v

/-- Bridgelessness of a cubic multigraph: deleting any single edge leaves the graph connected. -/
def IsBridgeless : Prop :=
  ∀ e₀ : E, ∀ u v : V, Relation.ReflTransGen (G.AdjWithout e₀) u v

/-- Looplessness: no edge has both endpoints equal. -/
def IsLoopless : Prop :=
  ∀ e : E, G.fst e ≠ G.snd e

/-- Simplicity: no self-loops and no parallel edges. -/
def IsSimple : Prop :=
  G.IsLoopless ∧ ∀ e₁ e₂ : E, s(G.fst e₁, G.snd e₁) = s(G.fst e₂, G.snd e₂) → e₁ = e₂

/-- Triangle-freeness (for loopless graphs, `Adj` already forces distinct endpoints). -/
def IsTriangleFree : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj w u

/-- 4-cycle-freeness. -/
def IsFourCycleFree : Prop :=
  ∀ u0 u1 u2 u3 : V, u0 ≠ u1 → u0 ≠ u2 → u0 ≠ u3 → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
    G.Adj u0 u1 → G.Adj u1 u2 → G.Adj u2 u3 → ¬ G.Adj u3 u0

/-- Girth at least 5: simple, triangle-free, and 4-cycle-free. -/
def GirthAtLeast5 : Prop :=
  G.IsSimple ∧ G.IsTriangleFree ∧ G.IsFourCycleFree

/-- A perfect matching of a cubic multigraph: an edge set contributing exactly one incident
half-edge to every vertex. -/
def IsPerfectMatching (M : Finset E) : Prop :=
  ∀ v : V, (univ.filter fun h : E × Bool => h.1 ∈ M ∧ G.endPt h = v).card = 1

/-- A Fan–Raspaud cover (#99) of a cubic multigraph (repeats allowed). -/
def IsFanRaspaudCover (M : Fin 3 → Finset E) : Prop :=
  (∀ i, G.IsPerfectMatching (M i)) ∧ ∀ e : E, ¬ (e ∈ M 0 ∧ e ∈ M 1 ∧ e ∈ M 2)

/-- Existence of a Fan–Raspaud cover of a cubic multigraph. -/
def HasFanRaspaud : Prop :=
  ∃ M : Fin 3 → Finset E, G.IsFanRaspaudCover M

/-- A nonempty connected bridgeless cubic multigraph with no Fan–Raspaud cover. -/
def IsFanRaspaudCounterexample : Prop :=
  Nonempty V ∧ G.IsConnected ∧ G.IsBridgeless ∧ ¬ G.HasFanRaspaud

/-- Equivalent edge-labelling formulation of a Fan–Raspaud cover. -/
def IsFanRaspaudLabel (L : E → Finset (Fin 3)) : Prop :=
  (∀ e : E, L e ≠ univ) ∧
    ∀ v : V, ∀ i : Fin 3,
      (univ.filter fun h : E × Bool => i ∈ L h.1 ∧ G.endPt h = v).card = 1

theorem hasFanRaspaud_iff_label :
    G.HasFanRaspaud ↔ ∃ L : E → Finset (Fin 3), G.IsFanRaspaudLabel L := by
  constructor
  · rintro ⟨M, hPM, hNo⟩
    refine ⟨fun e => univ.filter fun i : Fin 3 => e ∈ M i, ?_, ?_⟩
    · intro e he
      apply hNo e
      have hmem : ∀ i : Fin 3, e ∈ M i := fun i => by
        have hi : i ∈ univ.filter fun j : Fin 3 => e ∈ M j := by
          change i ∈ (fun e => univ.filter fun j : Fin 3 => e ∈ M j) e
          rw [he]; exact mem_univ i
        exact (mem_filter.1 hi).2
      exact ⟨hmem 0, hmem 1, hmem 2⟩
    · intro v i
      simpa using hPM i v
  · rintro ⟨L, hNe, hCov⟩
    refine ⟨fun i => univ.filter fun e : E => i ∈ L e, ?_, ?_⟩
    · intro i v
      simpa using hCov v i
    · intro e ⟨h0, h1, h2⟩
      apply hNe e
      ext i
      simp only [mem_univ, iff_true]
      fin_cases i
      · exact (mem_filter.1 h0).2
      · exact (mem_filter.1 h1).2
      · exact (mem_filter.1 h2).2

/-- Handshaking lemma for cubic multigraphs: `2 |E| = 3 |V|`. -/
theorem two_mul_card_edges_eq_three_mul_card_verts (G : CubicMultigraph V E) :
    2 * Fintype.card E = 3 * Fintype.card V := by
  have h1 : ∑ v : V, (G.incHalf v).card = 3 * Fintype.card V := by
    calc ∑ v : V, (G.incHalf v).card = ∑ _ : V, 3 := sum_congr rfl fun v _ => G.card_incHalf v
      _ = 3 * Fintype.card V := by simp [mul_comm]
  have h2 : ∑ v : V, (G.incHalf v).card = Fintype.card (E × Bool) := by
    simp_rw [incHalf, card_filter]
    rw [sum_comm]
    simp
  rw [h2, Fintype.card_prod, Fintype.card_bool, mul_comm] at h1
  exact h1

/-- Every nonempty cubic multigraph has at least 2 vertices. -/
theorem two_le_card_verts (G : CubicMultigraph V E) (hV : Nonempty V) : 2 ≤ Fintype.card V := by
  have hhand := G.two_mul_card_edges_eq_three_mul_card_verts
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 hV
  omega

/-- Every half-edge at a vertex `v` is the unique other half-edge when the remaining two are
given. -/
private lemma exists_third_incHalf (v : V) {h₁ h₂ : E × Bool}
    (hh₁ : G.endPt h₁ = v) (hh₂ : G.endPt h₂ = v) (hne : h₁ ≠ h₂) :
    ∃ h₃ : E × Bool, G.endPt h₃ = v ∧ h₃ ≠ h₁ ∧ h₃ ≠ h₂ ∧
      G.incHalf v = {h₁, h₂, h₃} := by
  have hsub : ({h₁, h₂} : Finset (E × Bool)) ⊆ G.incHalf v := by
    intro h hh
    simp only [mem_insert, mem_singleton] at hh
    rw [incHalf, mem_filter]
    rcases hh with rfl | rfl <;> exact ⟨mem_univ _, by assumption⟩
  have hcard1 : (G.incHalf v \ {h₁, h₂}).card = 1 := by
    rw [card_sdiff, inter_eq_left.2 hsub, G.card_incHalf, card_pair hne]
  obtain ⟨h₃, hh₃⟩ := card_eq_one.1 hcard1
  have hmem : h₃ ∈ G.incHalf v \ {h₁, h₂} := hh₃.symm ▸ mem_singleton_self _
  rw [mem_sdiff, incHalf, mem_filter, mem_insert, mem_singleton, not_or] at hmem
  refine ⟨h₃, hmem.1.2, hmem.2.1, hmem.2.2, ?_⟩
  ext h
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hh
    by_cases h1 : h = h₁
    · exact Or.inl h1
    · by_cases h2 : h = h₂
      · exact Or.inr (Or.inl h2)
      · right; right
        have : h ∈ G.incHalf v \ {h₁, h₂} := mem_sdiff.2 ⟨hh, by simp [h1, h2]⟩
        rw [hh₃] at this
        exact mem_singleton.1 this
  · rintro (rfl | rfl | rfl)
    · exact mem_filter.2 ⟨mem_univ _, hh₁⟩
    · exact mem_filter.2 ⟨mem_univ _, hh₂⟩
    · exact mem_filter.2 ⟨mem_univ _, hmem.1.2⟩

private lemma exists_other_incHalf (v : V) {h₁ : E × Bool} (hh₁ : G.endPt h₁ = v) :
    ∃ h₂ h₃ : E × Bool, G.endPt h₂ = v ∧ G.endPt h₃ = v ∧
      h₁ ≠ h₂ ∧ h₁ ≠ h₃ ∧ h₂ ≠ h₃ ∧ G.incHalf v = {h₁, h₂, h₃} := by
  have hsub : ({h₁} : Finset (E × Bool)) ⊆ G.incHalf v :=
    singleton_subset_iff.2 (mem_filter.2 ⟨mem_univ _, hh₁⟩)
  have hcard2 : (G.incHalf v \ {h₁}).card = 2 := by
    rw [card_sdiff, inter_eq_left.2 hsub, G.card_incHalf, card_singleton]
  obtain ⟨h₂, h₃, h23, hEq⟩ := card_eq_two.1 hcard2
  have hm2 : h₂ ∈ G.incHalf v \ {h₁} := hEq.symm ▸ mem_insert_self _ _
  have hm3 : h₃ ∈ G.incHalf v \ {h₁} := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  rw [mem_sdiff, incHalf, mem_filter, mem_singleton] at hm2 hm3
  refine ⟨h₂, h₃, hm2.1.2, hm3.1.2, Ne.symm hm2.2, Ne.symm hm3.2, h23, ?_⟩
  ext h
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hh
    by_cases h1 : h = h₁
    · exact Or.inl h1
    · have : h ∈ G.incHalf v \ {h₁} := mem_sdiff.2 ⟨hh, by simp [h1]⟩
      rw [hEq, mem_insert, mem_singleton] at this
      exact Or.inr this
  · rintro (rfl | rfl | rfl)
    · exact mem_filter.2 ⟨mem_univ _, hh₁⟩
    · exact mem_filter.2 ⟨mem_univ _, hm2.1.2⟩
    · exact mem_filter.2 ⟨mem_univ _, hm3.1.2⟩

private lemma label_card_eq_sum_three (L : E → Finset (Fin 3)) (v : V)
    {h₁ h₂ h₃ : E × Bool} (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃)
    (hinc : G.incHalf v = {h₁, h₂, h₃}) (i : Fin 3) :
    (univ.filter fun h : E × Bool => i ∈ L h.1 ∧ G.endPt h = v).card =
      (if i ∈ L h₁.1 then 1 else 0) +
      (if i ∈ L h₂.1 then 1 else 0) +
      (if i ∈ L h₃.1 then 1 else 0) := by
  have hEq :
      (univ.filter fun h : E × Bool => i ∈ L h.1 ∧ G.endPt h = v) =
        (G.incHalf v).filter fun h : E × Bool => i ∈ L h.1 := by
    ext h; simp [incHalf, and_comm]
  rw [hEq, hinc, card_filter, sum_insert, sum_insert, sum_singleton]
  · omega
  · simp [h23]
  · simp [h12, h13]

private lemma card_filter_eq_of_bij {A B : Type*} [Fintype A] [Fintype B]
    (p : A → Prop) (q : B → Prop) [DecidablePred p] [DecidablePred q]
    (f : A → B) (hf : ∀ a, p a → q (f a))
    (hinj : ∀ a₁ a₂, p a₁ → p a₂ → f a₁ = f a₂ → a₁ = a₂)
    (hsurj : ∀ b, q b → ∃ a, p a ∧ f a = b) :
    (univ.filter p).card = (univ.filter q).card := by
  refine card_bij (fun a _ => f a) ?_ ?_ ?_
  · intro a ha; exact mem_filter.2 ⟨mem_univ _, hf a (mem_filter.1 ha).2⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    exact hinj a₁ a₂ (mem_filter.1 ha₁).2 (mem_filter.1 ha₂).2 heq
  · intro b hb
    obtain ⟨a, ha, hfa⟩ := hsurj b (mem_filter.1 hb).2
    exact ⟨a, mem_filter.2 ⟨mem_univ _, ha⟩, hfa⟩

private lemma rtg_symm {α : Type*} {r : α → α → Prop}
    (hr : ∀ a b, r a b → r b a) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head (hr _ _ hstep) ih

private lemma rtg_mono {α : Type*} {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hrs _ _ hstep)

private lemma not_eq_of_ne_bool {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

private lemma isLoopless_endPt_inj (hloop : G.IsLoopless)
    {e : E} {b₁ b₂ : Bool} (h : G.endPt (e, b₁) = G.endPt (e, b₂)) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [endPt] at h ⊢
  · exact absurd h (hloop e)
  · exact absurd h.symm (hloop e)

private lemma mem_of_endPt_sym2 {e : E} {a b x : V}
    (hs : s(G.fst e, G.snd e) = s(a, b)) (bb : Bool) (h : G.endPt (e, bb) = x) :
    x = a ∨ x = b := by
  rcases Sym2.eq_iff.1 hs with ⟨hf, hs'⟩ | ⟨hf, hs'⟩ <;> cases bb <;> simp [endPt] at h
  · exact Or.inl (h.symm.trans hf)
  · exact Or.inr (h.symm.trans hs')
  · exact Or.inr (h.symm.trans hf)
  · exact Or.inl (h.symm.trans hs')

private lemma sym2_mem_iff {e : E} {a b : V}
    (hs : s(G.fst e, G.snd e) = s(a, b)) :
    (G.fst e = a ∨ G.fst e = b) ∧ (G.snd e = a ∨ G.snd e = b) :=
  ⟨G.mem_of_endPt_sym2 hs false rfl, G.mem_of_endPt_sym2 hs true rfl⟩

/-- A helper for showing a vertex `v` is unreachable from outside a closed set `S` in `G \ {e₀}`
when `e₀` is the unique edge crossing between `S` and `Sᶜ`. -/
private lemma not_reflTransGen_adjWithout_of_cut {e₀ : E} {S : V → Prop}
    (hcut : ∀ e : E, e ≠ e₀ → (S (G.fst e) ↔ S (G.snd e)))
    {u v : V} (hu : S u) (hv : ¬ S v) :
    ¬ Relation.ReflTransGen (G.AdjWithout e₀) u v := by
  intro h
  have hpres : ∀ x y, Relation.ReflTransGen (G.AdjWithout e₀) x y → S x → S y := by
    intro x y hxy
    induction hxy with
    | refl => exact id
    | tail _ hstep ih =>
      intro hx
      have hy := ih hx
      obtain ⟨e, hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hstep
      · have h' := (hcut e hne).1 (by rwa [h1])
        rwa [h2] at h'
      · have h' := (hcut e hne).2 (by rwa [h2])
        rwa [h1] at h'
  exact hv (hpres u v h hu)

/-- A helper to extract the first edge leaving a set `S` along a walk in `G \ {e₀}`. -/
private lemma exists_exit_edge {e₀ : E} {S : V → Prop}
    {u v : V} (hu : S u) (hv : ¬ S v)
    (h : Relation.ReflTransGen (G.AdjWithout e₀) u v) :
    ∃ x y : V, ∃ e : E, e ≠ e₀ ∧ S x ∧ ¬ S y ∧
      Relation.ReflTransGen (fun a b => ∃ e' : E, e' ≠ e₀ ∧ S a ∧ S b ∧
        ((G.fst e' = a ∧ G.snd e' = b) ∨ (G.fst e' = b ∧ G.snd e' = a))) u x ∧
      ((G.fst e = x ∧ G.snd e = y) ∨ (G.fst e = y ∧ G.snd e = x)) := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hu hv
  | @head a b hstep _ ih =>
    by_cases hb : S b
    · obtain ⟨x, y, e, hne, hx, hy, hpath, he⟩ := ih hb
      obtain ⟨e₁, hne₁, h1⟩ := hstep
      exact ⟨x, y, e, hne, hx, hy, .head ⟨e₁, hne₁, hu, hb, h1⟩ hpath, he⟩
    · obtain ⟨e₁, hne₁, h1⟩ := hstep
      exact ⟨a, b, e₁, hne₁, hu, hb, .refl, h1⟩

/-! ### Step 0: Bridgeless cubic multigraphs are loopless -/

/-- Every nonempty bridgeless cubic multigraph is loopless. -/
theorem loopless_of_bridgeless (hV : Nonempty V) (hB : G.IsBridgeless) : G.IsLoopless := by
  intro e₀ heq
  set v := G.fst e₀
  have hf : G.endPt (e₀, false) = v := rfl
  have ht : G.endPt (e₀, true) = v := by simp [endPt, v, heq]
  have hne : (e₀, false) ≠ (e₀, true) := by simp
  obtain ⟨⟨e₁, b₁⟩, h1v, h1ne0, h1ne1, hinc⟩ := G.exists_third_incHalf v hf ht hne
  have he₁ne : e₁ ≠ e₀ := fun h => by
    subst h
    cases b₁
    · exact h1ne0 rfl
    · exact h1ne1 rfl
  have h2 : 2 ≤ Fintype.card V := G.two_le_card_verts hV
  have hex : ∃ w : V, w ≠ v := by
    have : 1 < (univ : Finset V).card := by simp; omega
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.1 this
    by_cases ha : a = v
    · exact ⟨b, ha ▸ hab.symm⟩
    · exact ⟨a, ha⟩
  obtain ⟨w, hw⟩ := hex
  have hcut : ∀ e : E, e ≠ e₁ → (G.fst e = v ↔ G.snd e = v) := by
    intro e hne'
    have hmem : ∀ b : Bool, G.endPt (e, b) = v → e = e₀ := by
      intro b hb
      have : (e, b) ∈ G.incHalf v := mem_filter.2 ⟨mem_univ _, hb⟩
      rw [hinc] at this
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
      rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · rfl
      · exact absurd rfl hne'
    constructor
    · intro hfv
      have he0 : e = e₀ := hmem false hfv
      subst he0; exact heq.symm
    · intro hsv
      have he0 : e = e₀ := hmem true hsv
      subst he0; rfl
  exact G.not_reflTransGen_adjWithout_of_cut (e₀ := e₁) (S := fun z => z = v) hcut rfl hw
    (hB e₁ v w)

/-! ### Step 1: Digon reduction -/

private lemma digon_label_lift (S : Finset (Fin 3)) (hS : S ≠ univ) :
    let D₁ : Finset (Fin 3) := ({0, 2} : Finset (Fin 3)) \ S
    let D₂ : Finset (Fin 3) := ({1} : Finset (Fin 3)) \ S
    D₁ ≠ univ ∧ D₂ ≠ univ ∧
      ∀ i : Fin 3,
        (if i ∈ S then 1 else 0) + (if i ∈ D₁ then 1 else 0) + (if i ∈ D₂ then 1 else 0) = 1 := by
  revert S hS
  decide

/-- Digon reduction: if a nonempty connected bridgeless cubic multigraph has no Fan–Raspaud cover
and contains parallel edges between two vertices, then there is a strictly smaller nonempty
connected bridgeless cubic multigraph (with `|V'| = |V| - 2`) with no Fan–Raspaud cover. -/
theorem digon_reduction.{u} {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultigraph V E) (hG : G.IsFanRaspaudCounterexample)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) (he : s(G.fst e₁, G.snd e₁) = s(G.fst e₂, G.snd e₂)) :
    ∃ (V' E' : Type u) (_ : Fintype V') (_ : Fintype E')
      (_ : DecidableEq V') (_ : DecidableEq E') (G' : CubicMultigraph V' E'),
      G'.IsFanRaspaudCounterexample ∧ Fintype.card V' < Fintype.card V := by
  obtain ⟨hV, hConn, hB, hNoFR⟩ := hG
  have hloop := G.loopless_of_bridgeless hV hB
  set u := G.fst e₁
  set v := G.snd e₁
  have huv : u ≠ v := hloop e₁
  -- Orient e₁ and e₂ via half-edge booleans hitting u and v.
  obtain ⟨bu1, bu2, bv1, bv2, hu1, hu2, hv1, hv2, hbu12, hbv12⟩ :
      ∃ bu1 bu2 bv1 bv2 : Bool,
        G.endPt (e₁, bu1) = u ∧ G.endPt (e₂, bu2) = u ∧
        G.endPt (e₁, bv1) = v ∧ G.endPt (e₂, bv2) = v ∧
        bu1 ≠ bv1 ∧ bu2 ≠ bv2 := by
    rcases Sym2.eq_iff.1 he with ⟨hf, hs⟩ | ⟨hf, hs⟩
    · exact ⟨false, false, true, true, rfl, hf.symm, rfl, hs.symm, by decide, by decide⟩
    · exact ⟨false, true, true, false, rfl, hf.symm, rfl, hs.symm, by decide, by decide⟩
  obtain ⟨hfu, hfue, hfu1, hfu2, hincU⟩ :=
    G.exists_third_incHalf u hu1 hu2 (fun h => hne (congrArg Prod.fst h))
  obtain ⟨hfv, hfve, hfv1, hfv2, hincV⟩ :=
    G.exists_third_incHalf v hv1 hv2 (fun h => hne (congrArg Prod.fst h))
  set f₁ := hfu.1
  set bf₁ := hfu.2
  set f₂ := hfv.1
  set bf₂ := hfv.2
  have hf₁_ne_e₁ : f₁ ≠ e₁ := fun h => hfu1 (Prod.ext h (G.isLoopless_endPt_inj hloop
    ((congrArg (fun x => G.endPt (x, bf₁)) h.symm).trans (hfue.trans hu1.symm))))
  have hf₁_ne_e₂ : f₁ ≠ e₂ := fun h => hfu2 (Prod.ext h (G.isLoopless_endPt_inj hloop
    ((congrArg (fun x => G.endPt (x, bf₁)) h.symm).trans (hfue.trans hu2.symm))))
  have hf₂_ne_e₁ : f₂ ≠ e₁ := fun h => hfv1 (Prod.ext h (G.isLoopless_endPt_inj hloop
    ((congrArg (fun x => G.endPt (x, bf₂)) h.symm).trans (hfve.trans hv1.symm))))
  have hf₂_ne_e₂ : f₂ ≠ e₂ := fun h => hfv2 (Prod.ext h (G.isLoopless_endPt_inj hloop
    ((congrArg (fun x => G.endPt (x, bf₂)) h.symm).trans (hfve.trans hv2.symm))))
  -- Subcase 1a: f₁ = f₂ (triple edge between u and v, so G = K₂³ which is Fan–Raspaud).
  by_cases hf12 : f₁ = f₂
  · exfalso; apply hNoFR
    let Ltri : E → Finset (Fin 3) := fun e =>
      if e = e₁ then {0} else if e = e₂ then {1} else {2}
    refine (G.hasFanRaspaud_iff_label).2 ⟨Ltri, ?_, ?_⟩
    · intro e
      dsimp only [Ltri]
      split_ifs
      · intro h; have : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := h ▸ mem_univ 1; revert this; decide
      · intro h; have : (0 : Fin 3) ∈ ({1} : Finset (Fin 3)) := h ▸ mem_univ 0; revert this; decide
      · intro h; have : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := h ▸ mem_univ 0; revert this; decide
    · intro w i
      have hmemUV : w = u ∨ w = v := by
        have hcut : ∀ e : E, (G.fst e = u ∨ G.fst e = v) ↔ (G.snd e = u ∨ G.snd e = v) := by
          intro e
          have hmem' : ∀ b : Bool, (G.endPt (e, b) = u ∨ G.endPt (e, b) = v) →
              e = e₁ ∨ e = e₂ ∨ e = f₁ := by
            intro b hb
            rcases hb with hb | hb
            · have : (e, b) ∈ G.incHalf u := mem_filter.2 ⟨mem_univ _, hb⟩
              rw [hincU] at this
              simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
              rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
            · have : (e, b) ∈ G.incHalf v := mem_filter.2 ⟨mem_univ _, hb⟩
              rw [hincV] at this
              simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
              rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (by tauto))
          constructor
          · intro h
            rcases hmem' false h with rfl | rfl | rfl
            · exact Or.inr rfl
            · rcases Sym2.eq_iff.1 he with ⟨_, hs⟩ | ⟨hf, _⟩
              · exact Or.inr hs.symm
              · exact Or.inl hf.symm
            · have hbf : bf₁ ≠ bf₂ := by
                intro hbeq
                have : G.endPt (f₁, bf₁) = G.endPt (f₂, bf₂) := by
                  simp [hf12, hbeq]
                rw [hfue, hfve] at this; exact huv this
              have hf1e : G.endPt (f₁, !bf₁) = v := by
                have hpair : (f₁, !bf₁) = (f₂, bf₂) := by
                  refine Prod.ext ?_ ?_
                  · exact hf12
                  · exact not_eq_of_ne_bool hbf
                exact (congrArg G.endPt hpair).trans hfve
              cases hb1 : bf₁
              · exact Or.inr (by simpa [endPt, hb1] using hf1e)
              · exact Or.inl (by
                  have : G.endPt (f₁, true) = u := by
                    have heq' : (f₁, true) = hfu := Prod.ext rfl hb1.symm
                    exact (congrArg G.endPt heq').trans hfue
                  simpa [endPt] using this)
          · intro h
            rcases hmem' true h with rfl | rfl | rfl
            · exact Or.inl rfl
            · rcases Sym2.eq_iff.1 he with ⟨hf, _⟩ | ⟨_, hs⟩
              · exact Or.inl hf.symm
              · exact Or.inr hs.symm
            · have hbf : bf₁ ≠ bf₂ := by
                intro hbeq
                have : G.endPt (f₁, bf₁) = G.endPt (f₂, bf₂) := by
                  simp [hf12, hbeq]
                rw [hfue, hfve] at this; exact huv this
              have hf1e : G.endPt (f₁, !bf₁) = v := by
                have hpair : (f₁, !bf₁) = (f₂, bf₂) := by
                  refine Prod.ext ?_ ?_
                  · exact hf12
                  · exact not_eq_of_ne_bool hbf
                exact (congrArg G.endPt hpair).trans hfve
              cases hb1 : bf₁
              · exact Or.inl (by
                  have : G.endPt (f₁, false) = u := by
                    have heq' : (f₁, false) = hfu := Prod.ext rfl hb1.symm
                    exact (congrArg G.endPt heq').trans hfue
                  simpa [endPt] using this)
              · exact Or.inr (by simpa [endPt, hb1] using hf1e)
        have hpres : ∀ x y, Relation.ReflTransGen G.Adj x y →
            (x = u ∨ x = v) → (y = u ∨ y = v) := by
          intro x y hxy
          induction hxy with
          | refl => exact id
          | tail _ hstep ih =>
            intro hx
            have hy := ih hx
            obtain ⟨e, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hstep
            · have h' := (hcut e).1 (by rwa [ha]); rwa [hb] at h'
            · have h' := (hcut e).2 (by rwa [hb]); rwa [ha] at h'
        exact hpres u w (hConn u w) (Or.inl rfl)
      rcases hmemUV with rfl | rfl
      · rw [G.label_card_eq_sum_three Ltri u (fun h => hne (congrArg Prod.fst h))
          (Ne.symm hfu1) (Ne.symm hfu2) hincU i]
        change (if i ∈ Ltri e₁ then 1 else 0) + (if i ∈ Ltri e₂ then 1 else 0) +
          (if i ∈ Ltri f₁ then 1 else 0) = 1
        dsimp only [Ltri]
        fin_cases i <;> simp [Ne.symm hne, hf₁_ne_e₁, hf₁_ne_e₂]
      · rw [G.label_card_eq_sum_three Ltri v (fun h => hne (congrArg Prod.fst h))
          (Ne.symm hfv1) (Ne.symm hfv2) hincV i]
        change (if i ∈ Ltri e₁ then 1 else 0) + (if i ∈ Ltri e₂ then 1 else 0) +
          (if i ∈ Ltri f₂ then 1 else 0) = 1
        dsimp only [Ltri]
        fin_cases i <;> simp [Ne.symm hne, hf₂_ne_e₁, hf₂_ne_e₂]
  -- Subcase 1b: f₁ ≠ f₂. Let x and y be the other endpoints of f₁ and f₂.
  set x := G.endPt (f₁, !bf₁)
  set y := G.endPt (f₂, !bf₂)
  have hx_ne_u : x ≠ u := fun h => by
    have hbb : (!hfu.2) = hfu.2 :=
      G.isLoopless_endPt_inj (e := hfu.1) (b₁ := !hfu.2) (b₂ := hfu.2) hloop (h.trans hfue.symm)
    cases hbf : hfu.2 <;> rw [hbf] at hbb <;> cases hbb
  have hy_ne_v : y ≠ v := by
    intro h
    have : G.endPt (f₂, !bf₂) = G.endPt (f₂, bf₂) := h.trans hfve.symm
    cases hb : bf₂ <;> simp [endPt, hb] at this
    · exact hloop f₂ this.symm
    · exact hloop f₂ this
  have hx_ne_v : x ≠ v := by
    intro h
    have : (f₁, !bf₁) ∈ G.incHalf v := mem_filter.2 ⟨mem_univ _, h⟩
    rw [hincV] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with heq | heq | heq
    · exact hf₁_ne_e₁ (congrArg Prod.fst heq)
    · exact hf₁_ne_e₂ (congrArg Prod.fst heq)
    · rw [Prod.ext_iff] at heq; exact hf12 heq.1
  have hy_ne_u : y ≠ u := by
    intro h
    have : (f₂, !bf₂) ∈ G.incHalf u := mem_filter.2 ⟨mem_univ _, h⟩
    rw [hincU] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with heq | heq | heq
    · exact hf₂_ne_e₁ (congrArg Prod.fst heq)
    · exact hf₂_ne_e₂ (congrArg Prod.fst heq)
    · rw [Prod.ext_iff] at heq; exact hf12 heq.1.symm
  -- No edge outside {e₁, e₂, f₁, f₂} hits u or v.
  have houtside : ∀ e : E, e ≠ e₁ → e ≠ e₂ → e ≠ f₁ → e ≠ f₂ →
      G.fst e ≠ u ∧ G.fst e ≠ v ∧ G.snd e ≠ u ∧ G.snd e ≠ v := by
    intro e h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hf
      have : (e, false) ∈ G.incHalf u := mem_filter.2 ⟨mem_univ _, hf⟩
      rw [hincU] at this; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
      rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    · intro hf
      have : (e, false) ∈ G.incHalf v := mem_filter.2 ⟨mem_univ _, hf⟩
      rw [hincV] at this; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
      rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    · intro hs
      have : (e, true) ∈ G.incHalf u := mem_filter.2 ⟨mem_univ _, hs⟩
      rw [hincU] at this; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
      rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    · intro hs
      have : (e, true) ∈ G.incHalf v := mem_filter.2 ⟨mem_univ _, hs⟩
      rw [hincV] at this; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
      rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  -- x ≠ y: otherwise the third edge at x is a bridge separating {u, v, x} from the rest.
  have hxy : x ≠ y := by
    intro hxeq
    have hfx : G.endPt (f₁, !bf₁) = x := rfl
    have hfy : G.endPt (f₂, !bf₂) = x := hxeq.symm
    obtain ⟨h3, h3x, h31, h32, hincX⟩ :=
      G.exists_third_incHalf x hfx hfy (fun h => hf12 (by simpa using congrArg Prod.fst h))
    set f₃ := h3.1
    set z := G.endPt (f₃, !h3.2)
    have hz_ne_x : z ≠ x := by
      intro h
      have : G.endPt (f₃, !h3.2) = G.endPt (f₃, h3.2) := h.trans h3x.symm
      cases hb : h3.2 <;> simp [endPt, hb] at this
      · exact hloop f₃ this.symm
      · exact hloop f₃ this
    have hf3_ne_e1 : f₃ ≠ e₁ := fun h => by
      have : G.endPt (e₁, h3.2) = x := h ▸ h3x
      cases hb : h3.2 <;> simp [endPt, hb] at this
      · exact hx_ne_u this.symm
      · exact hx_ne_v this.symm
    have hf3_ne_e2 : f₃ ≠ e₂ := fun h => by
      have : G.endPt (e₂, h3.2) = x := h ▸ h3x
      rcases Sym2.eq_iff.1 he with ⟨hf, hs⟩ | ⟨hf, hs⟩ <;>
        cases hb : h3.2 <;> simp [endPt, hb] at this
      · exact hx_ne_u (this.symm.trans hf.symm)
      · exact hx_ne_v (this.symm.trans hs.symm)
      · exact hx_ne_v (this.symm.trans hs.symm)
      · exact hx_ne_u (this.symm.trans hf.symm)
    have hf3_ne_f1 : f₃ ≠ f₁ := fun h => by
      have : G.endPt (f₁, h3.2) = x := h ▸ h3x
      have hne_b : h3.2 ≠ !bf₁ := fun hb => h31 (Prod.ext h hb)
      have hb_eq : h3.2 = bf₁ := by cases h1 : h3.2 <;> cases h2 : bf₁ <;> simp_all
      rw [hb_eq, hfue] at this
      exact hx_ne_u this.symm
    have hf3_ne_f2 : f₃ ≠ f₂ := fun h => by
      have : G.endPt (f₂, h3.2) = x := h ▸ h3x
      have hne_b : h3.2 ≠ !bf₂ := fun hb => h32 (Prod.ext h hb)
      have hb_eq : h3.2 = bf₂ := by cases h1 : h3.2 <;> cases h2 : bf₂ <;> simp_all
      rw [hb_eq, hfve] at this
      exact hx_ne_v this.symm
    have hz_ne_u : z ≠ u := by
      have ho := houtside f₃ hf3_ne_e1 hf3_ne_e2 hf3_ne_f1 hf3_ne_f2
      cases hb : h3.2 <;> simp [z, endPt, hb, ho.1, ho.2.2.1]
    have hz_ne_v : z ≠ v := by
      have ho := houtside f₃ hf3_ne_e1 hf3_ne_e2 hf3_ne_f1 hf3_ne_f2
      cases hb : h3.2 <;> simp [z, endPt, hb, ho.2.1, ho.2.2.2]
    let S : V → Prop := fun w => w = u ∨ w = v ∨ w = x
    have hcut : ∀ e : E, e ≠ f₃ → (S (G.fst e) ↔ S (G.snd e)) := by
      intro e hnef
      have hend : ∀ b : Bool, S (G.endPt (e, b)) → e = e₁ ∨ e = e₂ ∨ e = f₁ ∨ e = f₂ := by
        intro b hb
        rcases hb with hb | hb | hb
        · have : (e, b) ∈ G.incHalf u := mem_filter.2 ⟨mem_univ _, hb⟩
          rw [hincU] at this; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
          rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
        · have : (e, b) ∈ G.incHalf v := mem_filter.2 ⟨mem_univ _, hb⟩
          rw [hincV] at this; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
          rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
        · have : (e, b) ∈ G.incHalf x := mem_filter.2 ⟨mem_univ _, hb⟩
          rw [hincX] at this; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
          rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact absurd rfl hnef
      have hboth : ∀ e' : E, e' = e₁ ∨ e' = e₂ ∨ e' = f₁ ∨ e' = f₂ →
          S (G.fst e') ∧ S (G.snd e') := by
        rintro e' (rfl | rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · rcases Sym2.eq_iff.1 he with ⟨hf, hs⟩ | ⟨hf, hs⟩
          · exact ⟨Or.inl hf.symm, Or.inr (Or.inl hs.symm)⟩
          · exact ⟨Or.inr (Or.inl hs.symm), Or.inl hf.symm⟩
        · have hf1_b : ∀ b : Bool, b = bf₁ → G.endPt (f₁, b) = u := fun b hb => by
            have hp : (f₁, b) = hfu := by cases hfu; dsimp [f₁, bf₁] at hb ⊢; rw [hb]
            exact (congrArg G.endPt hp).trans hfue
          have hf1_o : ∀ b : Bool, b = !bf₁ → G.endPt (f₁, b) = x := fun b hb =>
            congrArg (fun b' => G.endPt (f₁, b')) hb
          cases hb : bf₁
          · exact ⟨Or.inl (hf1_b false hb.symm),
                   Or.inr (Or.inr (hf1_o true (by rw [hb]; rfl)))⟩
          · exact ⟨Or.inr (Or.inr (hf1_o false (by rw [hb]; rfl))),
                   Or.inl (hf1_b true hb.symm)⟩
        · have hf2_b : ∀ b : Bool, b = bf₂ → G.endPt (f₂, b) = v := fun b hb => by
            have hp : (f₂, b) = hfv := by cases hfv; dsimp [f₂, bf₂] at hb ⊢; rw [hb]
            exact (congrArg G.endPt hp).trans hfve
          have hf2_o : ∀ b : Bool, b = !bf₂ → G.endPt (f₂, b) = x := fun b hb =>
            (congrArg (fun b' => G.endPt (f₂, b')) hb).trans hxeq.symm
          cases hb : bf₂
          · exact ⟨Or.inr (Or.inl (hf2_b false hb.symm)),
                   Or.inr (Or.inr (hf2_o true (by rw [hb]; rfl)))⟩
          · exact ⟨Or.inr (Or.inr (hf2_o false (by rw [hb]; rfl))),
                   Or.inr (Or.inl (hf2_b true hb.symm))⟩
      constructor
      · intro h; exact (hboth e (hend false h)).2
      · intro h; exact (hboth e (hend true h)).1
    exact G.not_reflTransGen_adjWithout_of_cut hcut (Or.inl rfl)
      (by simp [S, hz_ne_u, hz_ne_v, hz_ne_x]) (hB f₃ u z)
  -- Construct G' on V' = {w // w ≠ u ∧ w ≠ v} and E' = {e // e ∉ {e₁, e₂, f₁, f₂}} ⊕ PUnit.
  let V' := {w : V // w ≠ u ∧ w ≠ v}
  let E' := {e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ f₁ ∧ e ≠ f₂} ⊕ PUnit.{u + 1}
  let x' : V' := ⟨x, hx_ne_u, hx_ne_v⟩
  let y' : V' := ⟨y, hy_ne_u, hy_ne_v⟩
  let fst' : E' → V'
    | Sum.inl e => ⟨G.fst e.1, (houtside e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2).1,
                               (houtside e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2).2.1⟩
    | Sum.inr _ => x'
  let snd' : E' → V'
    | Sum.inl e => ⟨G.snd e.1, (houtside e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2).2.2.1,
                               (houtside e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2).2.2.2⟩
    | Sum.inr _ => y'
  -- Bijection between half-edges at w' in G' and half-edges at w'.1 in G.
  let mapHalf : E' × Bool → E × Bool
    | (Sum.inl e, b) => (e.1, b)
    | (Sum.inr _, false) => (f₁, !bf₁)
    | (Sum.inr _, true) => (f₂, !bf₂)
  have hmapEnd : ∀ h : E' × Bool,
      (if h.2 then snd' h.1 else fst' h.1).1 = G.endPt (mapHalf h) := by
    rintro ⟨e, b⟩; cases e <;> cases b <;> rfl
  have hmapInj : Function.Injective mapHalf := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    cases a₁ with
    | inl e₁' =>
      cases a₂ with
      | inl e₂' =>
        simp only [mapHalf, Prod.mk.injEq] at heq
        exact Prod.ext (congrArg Sum.inl (Subtype.ext heq.1)) heq.2
      | inr _ =>
        cases b₂ <;> simp only [mapHalf, Prod.mk.injEq] at heq
        · exact absurd heq.1 e₁'.2.2.2.1
        · exact absurd heq.1 e₁'.2.2.2.2
    | inr _ =>
      cases a₂ with
      | inl e₂' =>
        cases b₁ <;> simp only [mapHalf, Prod.mk.injEq] at heq
        · exact absurd heq.1.symm e₂'.2.2.2.1
        · exact absurd heq.1.symm e₂'.2.2.2.2
      | inr _ =>
        cases b₁ <;> cases b₂ <;> simp only [mapHalf, Prod.mk.injEq] at heq
        · rfl
        · exact absurd heq.1 hf12
        · exact absurd heq.1 (Ne.symm hf12)
        · rfl
  have hmapSurj : ∀ h : E × Bool, G.endPt h ≠ u → G.endPt h ≠ v →
      ∃ h' : E' × Bool, mapHalf h' = h := by
    rintro ⟨e, b⟩ hu' hv'
    by_cases h1 : e = e₁
    · subst h1
      cases b
      · exact absurd rfl hu'
      · exact absurd rfl hv'
    · by_cases h2 : e = e₂
      · subst h2
        rcases Sym2.eq_iff.1 he with ⟨hf, hs⟩ | ⟨hf, hs⟩ <;> cases b
        · exact absurd hf.symm hu'
        · exact absurd hs.symm hv'
        · exact absurd hs.symm hv'
        · exact absurd hf.symm hu'
      · by_cases h3 : e = f₁
        · subst h3
          have hb : b = !bf₁ := by
            by_contra hc
            have hbb : b = bf₁ := by cases hb1 : b <;> cases hb2 : bf₁ <;> simp_all
            exact hu' (hbb ▸ hfue)
          exact ⟨(Sum.inr PUnit.unit, false), by simp [mapHalf, hb]⟩
        · by_cases h4 : e = f₂
          · subst h4
            have hb : b = !bf₂ := by
              by_contra hc
              have hbb : b = bf₂ := by cases hb1 : b <;> cases hb2 : bf₂ <;> simp_all
              exact hv' (hbb ▸ hfve)
            exact ⟨(Sum.inr PUnit.unit, true), by simp [mapHalf, hb]⟩
          · exact ⟨(Sum.inl ⟨e, h1, h2, h3, h4⟩, b), rfl⟩
  let G' : CubicMultigraph V' E' :=
    { fst := fst'
      snd := snd'
      cubic := fun w' => by
        rw [← G.card_incHalf w'.1, incHalf]
        refine card_filter_eq_of_bij _ _ mapHalf ?_ ?_ ?_
        · intro h hh
          have h' : (if h.2 then snd' h.1 else fst' h.1).1 = w'.1 := congrArg Subtype.val hh
          rw [← hmapEnd h]; exact h'
        · intro h₁ h₂ _ _ heq; exact hmapInj heq
        · intro h hh
          obtain ⟨h', hh'⟩ := hmapSurj h (hh ▸ w'.2.1) (hh ▸ w'.2.2)
          exact ⟨h', Subtype.ext (by rw [hmapEnd h', hh', hh]), hh'⟩ }
  have hV' : Nonempty V' := ⟨x'⟩
  -- Prove G'.IsBridgeless directly.
  have hB' : G'.IsBridgeless := by
    let S : V → Prop := fun z => z ≠ u ∧ z ≠ v
    have hexit : ∀ (e₀ : E) (p : V), S p →
        ∃ (e : E) (w : V), e ≠ e₀ ∧ ((e = f₁ ∧ w = x) ∨ (e = f₂ ∧ w = y)) ∧
          Relation.ReflTransGen (fun a b => ∃ e' : E, e' ≠ e₀ ∧ S a ∧ S b ∧
            ((G.fst e' = a ∧ G.snd e' = b) ∨ (G.fst e' = b ∧ G.snd e' = a))) p w := by
      intro e₀ p hp
      obtain ⟨px, py, e, hne0, hpx, hpy, hpath, hend⟩ :=
        G.exists_exit_edge (e₀ := e₀) (S := S) hp (by simp [S]) (hB e₀ p u)
      have hpy_uv : py = u ∨ py = v := by
        by_contra hc; push Not at hc; exact hpy hc
      have hcase : (e = f₁ ∧ px = x) ∨ (e = f₂ ∧ px = y) := by
        have check_end : ∀ b : Bool, G.endPt (e, b) = py → G.endPt (e, !b) = px →
            (e = f₁ ∧ px = x) ∨ (e = f₂ ∧ px = y) := by
          intro b hby hbx
          have hnot_e1 : e ≠ e₁ := fun h => by
            subst h; cases b <;> simp [endPt] at hbx
            · exact hpx.2 hbx.symm
            · exact hpx.1 hbx.symm
          have hnot_e2 : e ≠ e₂ := fun h => by
            subst h
            rcases Sym2.eq_iff.1 he with ⟨hf, hs⟩ | ⟨hf, hs⟩ <;>
              cases b <;> simp [endPt] at hbx
            · exact hpx.2 (hbx.symm.trans hs.symm)
            · exact hpx.1 (hbx.symm.trans hf.symm)
            · exact hpx.1 (hbx.symm.trans hf.symm)
            · exact hpx.2 (hbx.symm.trans hs.symm)
          rcases hpy_uv with hpyu | hpyv
          · have hm : (e, b) ∈ G.incHalf u := mem_filter.2 ⟨mem_univ _, hby.trans hpyu⟩
            rw [hincU] at hm; simp only [mem_insert, mem_singleton] at hm
            rcases hm with heq | heq | heq
            · exact absurd (congrArg Prod.fst heq) hnot_e1
            · exact absurd (congrArg Prod.fst heq) hnot_e2
            · have h1 : e = f₁ := congrArg Prod.fst heq
              have h2 : b = bf₁ := congrArg Prod.snd heq
              exact Or.inl ⟨h1, by rw [← hbx, h1, h2]⟩
          · have hm : (e, b) ∈ G.incHalf v := mem_filter.2 ⟨mem_univ _, hby.trans hpyv⟩
            rw [hincV] at hm; simp only [mem_insert, mem_singleton] at hm
            rcases hm with heq | heq | heq
            · exact absurd (congrArg Prod.fst heq) hnot_e1
            · exact absurd (congrArg Prod.fst heq) hnot_e2
            · have h1 : e = f₂ := congrArg Prod.fst heq
              have h2 : b = bf₂ := congrArg Prod.snd heq
              exact Or.inr ⟨h1, by rw [← hbx, h1, h2]⟩
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact check_end true h2 h1
        · exact check_end false h1 h2
      exact ⟨e, px, hne0, hcase, hpath⟩
    have hliftS : ∀ (e₀ : E) (e₀' : E'),
        (∀ (e : E) (h1 : e ≠ e₁) (h2 : e ≠ e₂) (h3 : e ≠ f₁) (h4 : e ≠ f₂),
          e ≠ e₀ → Sum.inl ⟨e, h1, h2, h3, h4⟩ ≠ e₀') →
        ∀ p q : V,
          Relation.ReflTransGen (fun a b => ∃ e' : E, e' ≠ e₀ ∧ S a ∧ S b ∧
            ((G.fst e' = a ∧ G.snd e' = b) ∨ (G.fst e' = b ∧ G.snd e' = a))) p q →
          ∀ (hp : S p) (hq : S q),
            Relation.ReflTransGen (G'.AdjWithout e₀') ⟨p, hp⟩ ⟨q, hq⟩ := by
      intro e₀ e₀' hok p q hpath
      induction hpath with
      | refl => intro hp hq; exact .refl
      | @tail m n _ hstep ih =>
        intro hp hn
        obtain ⟨e, hne0, hm, _, hend⟩ := hstep
        have h1 : e ≠ e₁ := fun h => by
          subst h; rcases hend with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact hm.1 ha.symm
          · exact hm.2 hb.symm
        have h2 : e ≠ e₂ := fun h => by
          subst h
          have ⟨hfm, hsm⟩ := G.sym2_mem_iff he.symm
          rcases hend with ⟨ha, _⟩ | ⟨_, hb⟩
          · rcases hfm with h' | h'
            · exact hm.1 (ha.symm.trans h')
            · exact hm.2 (ha.symm.trans h')
          · rcases hsm with h' | h'
            · exact hm.1 (hb.symm.trans h')
            · exact hm.2 (hb.symm.trans h')
        have h3 : e ≠ f₁ := fun h => by
          subst h
          have hu_end : G.fst f₁ = u ∨ G.snd f₁ = u := by
            cases hbf : bf₁
            · left; exact (congrArg (fun b => G.endPt (f₁, b)) hbf.symm).trans hfue
            · right; exact (congrArg (fun b => G.endPt (f₁, b)) hbf.symm).trans hfue
          rcases hu_end with hf | hs
          · rcases hend with ⟨ha, _⟩ | ⟨hb, _⟩
            · exact hm.1 (ha.symm.trans hf)
            · exact hn.1 (hb.symm.trans hf)
          · rcases hend with ⟨_, hb⟩ | ⟨_, ha⟩
            · exact hn.1 (hb.symm.trans hs)
            · exact hm.1 (ha.symm.trans hs)
        have h4 : e ≠ f₂ := fun h => by
          subst h
          have hv_end : G.fst f₂ = v ∨ G.snd f₂ = v := by
            cases hbf : bf₂
            · left; exact (congrArg (fun b => G.endPt (f₂, b)) hbf.symm).trans hfve
            · right; exact (congrArg (fun b => G.endPt (f₂, b)) hbf.symm).trans hfve
          rcases hv_end with hf | hs
          · rcases hend with ⟨ha, _⟩ | ⟨hb, _⟩
            · exact hm.2 (ha.symm.trans hf)
            · exact hn.2 (hb.symm.trans hf)
          · rcases hend with ⟨_, hb⟩ | ⟨_, ha⟩
            · exact hn.2 (hb.symm.trans hs)
            · exact hm.2 (ha.symm.trans hs)
        refine (ih hp hm).trans (.single ⟨Sum.inl ⟨e, h1, h2, h3, h4⟩, hok e h1 h2 h3 h4 hne0, ?_⟩)
        rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩
        · exact Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩
    intro e₀' a b
    cases e₀' with
    | inr _ =>
      have htoY : ∀ p : V', Relation.ReflTransGen (G'.AdjWithout (Sum.inr PUnit.unit)) p y' := by
        intro p
        obtain ⟨e, w, hne0, hcase, hpath⟩ := hexit f₁ p.1 p.2
        rcases hcase with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hne0
        · exact hliftS f₁ (Sum.inr PUnit.unit) (fun _ _ _ _ _ _ h => nomatch h) p.1 y hpath p.2 y'.2
      exact (htoY a).trans (rtg_symm (fun _ _ h => h.symm) (htoY b))
    | inl e₀ =>
      have hstar : G'.AdjWithout (Sum.inl e₀) x' y' :=
        ⟨Sum.inr PUnit.unit, by simp, Or.inl ⟨rfl, rfl⟩⟩
      have htoX : ∀ p : V', Relation.ReflTransGen (G'.AdjWithout (Sum.inl e₀)) p x' := by
        intro p
        obtain ⟨e, w, _, hcase, hpath⟩ := hexit e₀.1 p.1 p.2
        have hmid := hliftS e₀.1 (Sum.inl e₀)
          (fun _ _ _ _ _ hne heq => hne (congrArg Subtype.val (Sum.inl.inj heq)))
          p.1 w hpath p.2
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmid x'.2
        · exact (hmid y'.2).trans (.single hstar.symm)
      exact (htoX a).trans (rtg_symm (fun _ _ h => h.symm) (htoX b))
  have hConn' : G'.IsConnected := by
    intro a b
    exact rtg_mono (fun _ _ ⟨e, _, he'⟩ => ⟨e, he'⟩) (hB' (Sum.inr PUnit.unit) a b)
  -- Lift any Fan–Raspaud cover of G' back to G.
  have hNoFR' : ¬ G'.HasFanRaspaud := by
    intro hFR'
    apply hNoFR
    obtain ⟨L', hNe', hCov'⟩ := (G'.hasFanRaspaud_iff_label).1 hFR'
    set S : Finset (Fin 3) := L' (Sum.inr PUnit.unit)
    have hS : S ≠ univ := hNe' (Sum.inr PUnit.unit)
    have ⟨hD1, hD2, hpart⟩ := digon_label_lift S hS
    set D₁ : Finset (Fin 3) := ({0, 2} : Finset (Fin 3)) \ S
    set D₂ : Finset (Fin 3) := ({1} : Finset (Fin 3)) \ S
    let L : E → Finset (Fin 3) := fun e =>
      if h1 : e = e₁ then D₁
      else if h2 : e = e₂ then D₂
      else if h3 : e = f₁ then S
      else if h4 : e = f₂ then S
      else L' (Sum.inl ⟨e, h1, h2, h3, h4⟩)
    have hL_map : ∀ h : E' × Bool, L (mapHalf h).1 = L' h.1 := by
      rintro ⟨e, b⟩
      cases e with
      | inl e => simp [mapHalf, L, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2]
      | inr _ => cases b <;> simp [mapHalf, L, hf₁_ne_e₁, hf₁_ne_e₂, hf₂_ne_e₁, hf₂_ne_e₂, Ne.symm hf12, S]
    refine (G.hasFanRaspaud_iff_label).2 ⟨L, ?_, ?_⟩
    · intro e
      by_cases h1 : e = e₁
      · dsimp only [L]; rw [dite_eq_left h1]; exact hD1
      · by_cases h2 : e = e₂
        · dsimp only [L]; rw [dite_eq_right h1, dite_eq_left h2]; exact hD2
        · by_cases h3 : e = f₁
          · dsimp only [L]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]; exact hS
          · by_cases h4 : e = f₂
            · dsimp only [L]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]; exact hS
            · dsimp only [L]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]; exact hNe' _
    · intro w i
      by_cases hwu : w = u
      · subst hwu
        rw [G.label_card_eq_sum_three L u (fun h => hne (congrArg Prod.fst h))
          (Ne.symm hfu1) (Ne.symm hfu2) hincU i]
        have hLe1 : L e₁ = D₁ := by dsimp only [L]; rw [dite_eq_left rfl]
        have hLe2 : L e₂ = D₂ := by dsimp only [L]; rw [dite_eq_right hne.symm, dite_eq_left rfl]
        have hLf1 : L f₁ = S := by dsimp only [L]; rw [dite_eq_right hf₁_ne_e₁, dite_eq_right hf₁_ne_e₂, dite_eq_left rfl]
        rw [hLe1, hLe2, hLf1]
        have hp := hpart i; omega
      · by_cases hwv : w = v
        · subst hwv
          rw [G.label_card_eq_sum_three L v (fun h => hne (congrArg Prod.fst h))
            (Ne.symm hfv1) (Ne.symm hfv2) hincV i]
          have hLe1 : L e₁ = D₁ := by dsimp only [L]; rw [dite_eq_left rfl]
          have hLe2 : L e₂ = D₂ := by dsimp only [L]; rw [dite_eq_right hne.symm, dite_eq_left rfl]
          have hLf2 : L f₂ = S := by
            dsimp only [L]; rw [dite_eq_right hf₂_ne_e₁, dite_eq_right hf₂_ne_e₂, dite_eq_right (Ne.symm hf12), dite_eq_left rfl]
          rw [hLe1, hLe2, hLf2]
          have hp := hpart i; omega
        · let w' : V' := ⟨w, hwu, hwv⟩
          rw [← hCov' w' i]
          symm
          refine card_filter_eq_of_bij _ _ mapHalf ?_ ?_ ?_
          · intro h ⟨hi, hend⟩
            have h' : (if h.2 then snd' h.1 else fst' h.1).1 = w := congrArg Subtype.val hend
            exact ⟨by rwa [hL_map h], (hmapEnd h).symm.trans h'⟩
          · intro h₁ h₂ _ _ heq; exact hmapInj heq
          · intro h ⟨hi, hend⟩
            obtain ⟨h', hh'⟩ := hmapSurj h (hend ▸ hwu) (hend ▸ hwv)
            exact ⟨h', ⟨by rwa [← hL_map h', hh'],
              Subtype.ext ((hmapEnd h').trans ((congrArg G.endPt hh').trans hend))⟩, hh'⟩
  have hcard : Fintype.card V' < Fintype.card V := by
    have : Fintype.card V' ≤ Fintype.card {w : V // w ≠ u} :=
      Fintype.card_le_of_injective (fun w : V' => (⟨w.1, w.2.1⟩ : {w : V // w ≠ u}))
        (fun a b h => Subtype.ext (congrArg (fun p : {w : V // w ≠ u} => p.1) h))
    have : Fintype.card {w : V // w ≠ u} < Fintype.card V :=
      Fintype.card_subtype_lt (p := fun w : V => w ≠ u) (x := u) (by simp)
    omega
  exact ⟨V', E', inferInstance, inferInstance, inferInstance, inferInstance, G',
    ⟨hV', hConn', hB', hNoFR'⟩, hcard⟩

/-! ### Step 2: Triangle reduction -/

/-- Triangle reduction: if a simple connected bridgeless cubic multigraph contains a triangle,
then there is a strictly smaller nonempty connected bridgeless cubic multigraph (`|V'| = |V| - 2`)
whose Fan–Raspaud cover lifts to the original graph. -/
theorem triangle_reduction.{u} {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultigraph V E) (hSimp : G.IsSimple) (_hConn : G.IsConnected) (hB : G.IsBridgeless)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    ∃ (V' E' : Type u) (_ : Fintype V') (_ : Fintype E')
      (_ : DecidableEq V') (_ : DecidableEq E') (G' : CubicMultigraph V' E'),
      Nonempty V' ∧ G'.IsConnected ∧ G'.IsBridgeless ∧
      (G'.HasFanRaspaud → G.HasFanRaspaud) ∧ Fintype.card V' < Fintype.card V := by
  have huv_ne : u ≠ v := by obtain ⟨e, ⟨a, b⟩ | ⟨a, b⟩⟩ := huv <;> [exact a ▸ b ▸ hSimp.1 e; exact a ▸ b ▸ (hSimp.1 e).symm]
  have hvw_ne : v ≠ w := by obtain ⟨e, ⟨a, b⟩ | ⟨a, b⟩⟩ := hvw <;> [exact a ▸ b ▸ hSimp.1 e; exact a ▸ b ▸ (hSimp.1 e).symm]
  have hwu_ne : w ≠ u := by obtain ⟨e, ⟨a, b⟩ | ⟨a, b⟩⟩ := hwu <;> [exact a ▸ b ▸ hSimp.1 e; exact a ▸ b ▸ (hSimp.1 e).symm]
  obtain ⟨e1, he1⟩ := huv
  obtain ⟨e2, he2⟩ := hvw
  obtain ⟨e3, he3⟩ := hwu
  have hsym : ∀ {e a b}, (G.fst e = a ∧ G.snd e = b) ∨ (G.fst e = b ∧ G.snd e = a) →
      s(G.fst e, G.snd e) = s(a, b) := by
    rintro e a b (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
  have he1s : s(G.fst e1, G.snd e1) = s(u, v) := hsym he1
  have he2s : s(G.fst e2, G.snd e2) = s(v, w) := hsym he2
  have he3s : s(G.fst e3, G.snd e3) = s(w, u) := hsym he3
  have he12 : e1 ≠ e2 := fun h => by
    have : s(u, v) = s(v, w) := he1s.symm.trans ((h ▸ he2s))
    rcases Sym2.eq_iff.1 this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv_ne h1
    · exact hwu_ne h1.symm
  have he23 : e2 ≠ e3 := fun h => by
    have : s(v, w) = s(w, u) := he2s.symm.trans ((h ▸ he3s))
    rcases Sym2.eq_iff.1 this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hvw_ne h1
    · exact huv_ne h1.symm
  have he13 : e1 ≠ e3 := fun h => by
    have : s(u, v) = s(w, u) := he1s.symm.trans ((h ▸ he3s))
    rcases Sym2.eq_iff.1 this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hwu_ne h1.symm
    · exact hvw_ne h2
  have pickEnd : ∀ {e a b}, s(G.fst e, G.snd e) = s(a, b) →
      ∃ ba bb : Bool, G.endPt (e, ba) = a ∧ G.endPt (e, bb) = b := by
    intro e a b hs
    rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, true, h1, h2⟩
    · exact ⟨true, false, h2, h1⟩
  obtain ⟨b1u, b1v, hb1u, hb1v⟩ := pickEnd he1s
  obtain ⟨b2v, b2w, hb2v, hb2w⟩ := pickEnd he2s
  obtain ⟨b3w, b3u, hb3w, hb3u⟩ := pickEnd he3s
  obtain ⟨hu3, hfu_end, hfu_1, hfu_3, hincU⟩ :=
    G.exists_third_incHalf u hb1u hb3u (fun h => he13 (congrArg Prod.fst h))
  obtain ⟨hv3, hfv_end, hfv_1, hfv_2, hincV⟩ :=
    G.exists_third_incHalf v hb1v hb2v (fun h => he12 (congrArg Prod.fst h))
  obtain ⟨hw3, hfw_end, hfw_2, hfw_3, hincW⟩ :=
    G.exists_third_incHalf w hb2w hb3w (fun h => he23 (congrArg Prod.fst h))
  set fu := hu3.1; set bfu := hu3.2
  set fv := hv3.1; set bfv := hv3.2
  set fw := hw3.1; set bfw := hw3.2
  -- Verify fu, fv, fw are distinct from e1, e2, e3 and from each other, and exit T = {u, v, w}.
  let inT (z : V) : Prop := z = u ∨ z = v ∨ z = w
  have notInT_other : ∀ {e a} {b : Bool}, G.endPt (e, b) = a → inT a →
      e ≠ e1 → e ≠ e2 → e ≠ e3 → ¬ inT (G.endPt (e, !b)) := by
    intro e a b ha haT hne1 hne2 hne3 hother
    have hna : G.endPt (e, !b) ≠ a := by
      cases b <;> simp [endPt] at ha ⊢
      · exact ha ▸ (hSimp.1 e).symm
      · exact ha ▸ hSimp.1 e
    have hs : ∀ x y, G.endPt (e, b) = x → G.endPt (e, !b) = y → s(G.fst e, G.snd e) = s(x, y) := by
      intro x y hx hy
      cases b <;> simp [endPt] at hx hy
      · rw [hx, hy]
      · rw [hx, hy, Sym2.eq_swap]
    rcases haT with rfl | rfl | rfl <;> rcases hother with h | h | h
    · exact hna h
    · exact hne1 (hSimp.2 e e1 ((hs _ _ ha h).trans he1s.symm))
    · exact hne3 (hSimp.2 e e3 ((hs _ _ ha h).trans (by rw [he3s, Sym2.eq_swap])))
    · exact hne1 (hSimp.2 e e1 ((hs _ _ ha h).trans (by rw [he1s, Sym2.eq_swap])))
    · exact hna h
    · exact hne2 (hSimp.2 e e2 ((hs _ _ ha h).trans he2s.symm))
    · exact hne3 (hSimp.2 e e3 ((hs _ _ ha h).trans he3s.symm))
    · exact hne2 (hSimp.2 e e2 ((hs _ _ ha h).trans (by rw [he2s, Sym2.eq_swap])))
    · exact hna h
  have hfu_ne : fu ≠ e1 ∧ fu ≠ e2 ∧ fu ≠ e3 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 : G.endPt (e1, bfu) = G.endPt (e1, b1u) :=
        ((congrArg (fun e => G.endPt (e, bfu)) h.symm).trans hfu_end).trans hb1u.symm
      exact hfu_1 (Prod.ext h (G.isLoopless_endPt_inj hSimp.1 h1))
    · intro h
      rcases G.mem_of_endPt_sym2 he2s bfu ((congrArg (fun e => G.endPt (e, bfu)) h.symm).trans hfu_end) with h1 | h1
      · exact huv_ne h1
      · exact hwu_ne h1.symm
    · intro h
      have h1 : G.endPt (e3, bfu) = G.endPt (e3, b3u) :=
        ((congrArg (fun e => G.endPt (e, bfu)) h.symm).trans hfu_end).trans hb3u.symm
      exact hfu_3 (Prod.ext h (G.isLoopless_endPt_inj hSimp.1 h1))
  have hfv_ne : fv ≠ e1 ∧ fv ≠ e2 ∧ fv ≠ e3 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 : G.endPt (e1, bfv) = G.endPt (e1, b1v) :=
        ((congrArg (fun e => G.endPt (e, bfv)) h.symm).trans hfv_end).trans hb1v.symm
      exact hfv_1 (Prod.ext h (G.isLoopless_endPt_inj hSimp.1 h1))
    · intro h
      have h1 : G.endPt (e2, bfv) = G.endPt (e2, b2v) :=
        ((congrArg (fun e => G.endPt (e, bfv)) h.symm).trans hfv_end).trans hb2v.symm
      exact hfv_2 (Prod.ext h (G.isLoopless_endPt_inj hSimp.1 h1))
    · intro h
      rcases G.mem_of_endPt_sym2 he3s bfv ((congrArg (fun e => G.endPt (e, bfv)) h.symm).trans hfv_end) with h1 | h1
      · exact hvw_ne h1
      · exact huv_ne h1.symm
  have hfw_ne : fw ≠ e1 ∧ fw ≠ e2 ∧ fw ≠ e3 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rcases G.mem_of_endPt_sym2 he1s bfw ((congrArg (fun e => G.endPt (e, bfw)) h.symm).trans hfw_end) with h1 | h1
      · exact hwu_ne h1
      · exact hvw_ne h1.symm
    · intro h
      have h1 : G.endPt (e2, bfw) = G.endPt (e2, b2w) :=
        ((congrArg (fun e => G.endPt (e, bfw)) h.symm).trans hfw_end).trans hb2w.symm
      exact hfw_2 (Prod.ext h (G.isLoopless_endPt_inj hSimp.1 h1))
    · intro h
      have h1 : G.endPt (e3, bfw) = G.endPt (e3, b3w) :=
        ((congrArg (fun e => G.endPt (e, bfw)) h.symm).trans hfw_end).trans hb3w.symm
      exact hfw_3 (Prod.ext h (G.isLoopless_endPt_inj hSimp.1 h1))
  have hfu_out : ¬ inT (G.endPt (fu, !bfu)) :=
    notInT_other hfu_end (Or.inl rfl) hfu_ne.1 hfu_ne.2.1 hfu_ne.2.2
  have hfv_out : ¬ inT (G.endPt (fv, !bfv)) :=
    notInT_other hfv_end (Or.inr (Or.inl rfl)) hfv_ne.1 hfv_ne.2.1 hfv_ne.2.2
  have hfw_out : ¬ inT (G.endPt (fw, !bfw)) :=
    notInT_other hfw_end (Or.inr (Or.inr rfl)) hfw_ne.1 hfw_ne.2.1 hfw_ne.2.2
  have hf_uv : fu ≠ fv := fun h => by
    have : bfv = bfu ∨ bfv = !bfu := by cases bfv <;> cases bfu <;> simp
    rcases this with hb | hb
    · exact huv_ne (hfu_end.symm.trans (by
        have h1 : (fv, bfv) = (fu, bfu) := Prod.ext h.symm hb
        exact (congrArg G.endPt h1).symm.trans hfv_end))
    · exact hfu_out (by
        have h1 : (fv, bfv) = (fu, !bfu) := Prod.ext h.symm hb
        rw [← h1, hfv_end]; exact Or.inr (Or.inl rfl))
  have hf_vw : fv ≠ fw := fun h => by
    have : bfw = bfv ∨ bfw = !bfv := by cases bfw <;> cases bfv <;> simp
    rcases this with hb | hb
    · exact hvw_ne (hfv_end.symm.trans (by
        have h1 : (fw, bfw) = (fv, bfv) := Prod.ext h.symm hb
        exact (congrArg G.endPt h1).symm.trans hfw_end))
    · exact hfv_out (by
        have h1 : (fw, bfw) = (fv, !bfv) := Prod.ext h.symm hb
        rw [← h1, hfw_end]; exact Or.inr (Or.inr rfl))
  have hf_uw : fu ≠ fw := fun h => by
    have : bfw = bfu ∨ bfw = !bfu := by cases bfw <;> cases bfu <;> simp
    rcases this with hb | hb
    · exact hwu_ne (hfw_end.symm.trans (by
        have h1 : (fw, bfw) = (fu, bfu) := Prod.ext h.symm hb
        exact (congrArg G.endPt h1).trans hfu_end))
    · exact hfu_out (by
        have h1 : (fw, bfw) = (fu, !bfu) := Prod.ext h.symm hb
        rw [← h1, hfw_end]; exact Or.inr (Or.inr rfl))
  -- Contract T = {u, v, w} to a single vertex t = Sum.inr PUnit.unit.
  let V' := {z : V // ¬ inT z} ⊕ PUnit.{u + 1}
  let E' := {e : E // e ≠ e1 ∧ e ≠ e2 ∧ e ≠ e3}
  let q : V → V' := fun z => if hz : inT z then Sum.inr PUnit.unit else Sum.inl ⟨z, hz⟩
  let G' : CubicMultigraph V' E' :=
    { fst := fun e => q (G.fst e.1)
      snd := fun e => q (G.snd e.1)
      cubic := fun v' => by
        cases v' with
        | inl z =>
          have hmem : ∀ h : E × Bool, G.endPt h = z.1 → h.1 ≠ e1 ∧ h.1 ≠ e2 ∧ h.1 ≠ e3 := by
            rintro ⟨e, b⟩ hend
            refine ⟨?_, ?_, ?_⟩
            · intro h; subst h
              rcases G.mem_of_endPt_sym2 he1s b hend with h1 | h1
              · exact z.2 (Or.inl h1)
              · exact z.2 (Or.inr (Or.inl h1))
            · intro h; subst h
              rcases G.mem_of_endPt_sym2 he2s b hend with h1 | h1
              · exact z.2 (Or.inr (Or.inl h1))
              · exact z.2 (Or.inr (Or.inr h1))
            · intro h; subst h
              rcases G.mem_of_endPt_sym2 he3s b hend with h1 | h1
              · exact z.2 (Or.inr (Or.inr h1))
              · exact z.2 (Or.inl h1)
          rw [← G.card_incHalf z.1, incHalf]
          refine card_filter_eq_of_bij _ _ (fun h => (h.1.1, h.2)) ?_ ?_ ?_
          · rintro ⟨e, b⟩ hh
            have hq_eq : q (G.endPt (e.1, b)) = Sum.inl z := by
              cases b <;> exact hh
            by_cases ht : inT (G.endPt (e.1, b))
            · simp [q, ht] at hq_eq
            · simp [q, ht] at hq_eq; exact congrArg Subtype.val (Sum.inl.inj hq_eq)
          · rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ _ _ heq
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext (Subtype.ext heq.1) heq.2
          · rintro ⟨e, b⟩ hend
            have hne := hmem (e, b) hend
            refine ⟨(⟨e, hne⟩, b), ?_, rfl⟩
            change (if b then q (G.snd e) else q (G.fst e)) = Sum.inl z
            have : (if b then q (G.snd e) else q (G.fst e)) = q (G.endPt (e, b)) := by
              cases b <;> rfl
            rw [this, hend]; exact dite_eq_right z.2
        | inr _ =>
          let h₁ : E' × Bool := (⟨fu, hfu_ne⟩, bfu)
          let h₂ : E' × Bool := (⟨fv, hfv_ne⟩, bfv)
          let h₃ : E' × Bool := (⟨fw, hfw_ne⟩, bfw)
          have hEq :
              (univ.filter fun h : E' × Bool => (if h.2 then q (G.snd h.1.1) else q (G.fst h.1.1)) =
                Sum.inr PUnit.unit) = {h₁, h₂, h₃} := by
            ext ⟨e, b⟩
            simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            constructor
            · intro hq'
              have hq_eq : q (G.endPt (e.1, b)) = Sum.inr PUnit.unit := by
                cases b <;> exact hq'
              have ht : inT (G.endPt (e.1, b)) := by
                by_contra hn; simp [q, hn] at hq_eq
              rcases ht with hu' | hv' | hw'
              · have hm : (e.1, b) ∈ G.incHalf u := mem_filter.2 ⟨mem_univ _, hu'⟩
                rw [hincU] at hm; simp only [mem_insert, mem_singleton] at hm
                rcases hm with heq | heq | heq
                · exact absurd (congrArg Prod.fst heq) e.2.1
                · exact absurd (congrArg Prod.fst heq) e.2.2.2
                · left; rw [Prod.ext_iff] at heq; exact Prod.ext (Subtype.ext heq.1) heq.2
              · have hm : (e.1, b) ∈ G.incHalf v := mem_filter.2 ⟨mem_univ _, hv'⟩
                rw [hincV] at hm; simp only [mem_insert, mem_singleton] at hm
                rcases hm with heq | heq | heq
                · exact absurd (congrArg Prod.fst heq) e.2.1
                · exact absurd (congrArg Prod.fst heq) e.2.2.1
                · right; left; rw [Prod.ext_iff] at heq; exact Prod.ext (Subtype.ext heq.1) heq.2
              · have hm : (e.1, b) ∈ G.incHalf w := mem_filter.2 ⟨mem_univ _, hw'⟩
                rw [hincW] at hm; simp only [mem_insert, mem_singleton] at hm
                rcases hm with heq | heq | heq
                · exact absurd (congrArg Prod.fst heq) e.2.2.1
                · exact absurd (congrArg Prod.fst heq) e.2.2.2
                · right; right; rw [Prod.ext_iff] at heq; exact Prod.ext (Subtype.ext heq.1) heq.2
            · rintro (heq | heq | heq)
              · have hp : (e, b) = h₁ := heq
                have : (if b then q (G.snd e.1) else q (G.fst e.1)) = q (G.endPt (e.1, b)) := by
                  cases b <;> rfl
                rw [this, congrArg (fun p : E' × Bool => q (G.endPt (p.1.1, p.2))) hp]
                dsimp [h₁]; rw [hfu_end]; simp [q, inT]
              · have hp : (e, b) = h₂ := heq
                have : (if b then q (G.snd e.1) else q (G.fst e.1)) = q (G.endPt (e.1, b)) := by
                  cases b <;> rfl
                rw [this, congrArg (fun p : E' × Bool => q (G.endPt (p.1.1, p.2))) hp]
                dsimp [h₂]; rw [hfv_end]; simp [q, inT]
              · have hp : (e, b) = h₃ := heq
                have : (if b then q (G.snd e.1) else q (G.fst e.1)) = q (G.endPt (e.1, b)) := by
                  cases b <;> rfl
                rw [this, congrArg (fun p : E' × Bool => q (G.endPt (p.1.1, p.2))) hp]
                dsimp [h₃]; rw [hfw_end]; simp [q, inT]
          rw [hEq, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp only [mem_singleton]; intro h; exact hf_vw (congrArg Subtype.val (congrArg Prod.fst h))
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => hf_uv (congrArg Subtype.val (congrArg Prod.fst h)),
                   fun h => hf_uw (congrArg Subtype.val (congrArg Prod.fst h))⟩ }
  have hB' : G'.IsBridgeless := by
    intro e₀' a b
    have hq_surj : ∀ v' : V', ∃ x : V, q x = v' := by
      rintro (z | ⟨⟩)
      · exact ⟨z.1, by simp [q, z.2]⟩
      · exact ⟨u, by simp [q, inT]⟩
    obtain ⟨x, rfl⟩ := hq_surj a
    obtain ⟨y, rfl⟩ := hq_surj b
    have hwalk := hB e₀'.1 x y
    induction hwalk with
    | refl => exact .refl
    | @tail m n _ hstep ih =>
      obtain ⟨e, hnee0, hends⟩ := hstep
      by_cases h1 : e = e1
      · subst h1
        have : q m = q n := by
          rcases Sym2.eq_iff.1 he1s with ⟨hf, hs⟩ | ⟨hf, hs⟩ <;>
            rcases hends with ⟨hm, hn⟩ | ⟨hm, hn⟩
          · simp [q, ← hm, ← hn, hf, hs, inT]
          · simp [q, ← hm, ← hn, hf, hs, inT]
          · simp [q, ← hm, ← hn, hf, hs, inT]
          · simp [q, ← hm, ← hn, hf, hs, inT]
        exact this ▸ ih
      · by_cases h2 : e = e2
        · subst h2
          have : q m = q n := by
            rcases Sym2.eq_iff.1 he2s with ⟨hf, hs⟩ | ⟨hf, hs⟩ <;>
              rcases hends with ⟨hm, hn⟩ | ⟨hm, hn⟩
            · simp [q, ← hm, ← hn, hf, hs, inT]
            · simp [q, ← hm, ← hn, hf, hs, inT]
            · simp [q, ← hm, ← hn, hf, hs, inT]
            · simp [q, ← hm, ← hn, hf, hs, inT]
          exact this ▸ ih
        · by_cases h3 : e = e3
          · subst h3
            have : q m = q n := by
              rcases Sym2.eq_iff.1 he3s with ⟨hf, hs⟩ | ⟨hf, hs⟩ <;>
                rcases hends with ⟨hm, hn⟩ | ⟨hm, hn⟩
              · simp [q, ← hm, ← hn, hf, hs, inT]
              · simp [q, ← hm, ← hn, hf, hs, inT]
              · simp [q, ← hm, ← hn, hf, hs, inT]
              · simp [q, ← hm, ← hn, hf, hs, inT]
            exact this ▸ ih
          · refine ih.trans (.single ⟨⟨e, h1, h2, h3⟩, fun h => hnee0 (congrArg Subtype.val h), ?_⟩)
            rcases hends with ⟨hm, hn⟩ | ⟨hm, hn⟩
            · exact Or.inl ⟨by simp [G', hm], by simp [G', hn]⟩
            · exact Or.inr ⟨by simp [G', hm], by simp [G', hn]⟩
  have hConn' : G'.IsConnected := by
    intro a b
    exact rtg_mono (fun _ _ ⟨e, _, he'⟩ => ⟨e, he'⟩) (hB' ⟨fu, hfu_ne⟩ a b)
  have hLift : G'.HasFanRaspaud → G.HasFanRaspaud := by
    intro hFR'
    obtain ⟨L', hNe', hCov'⟩ := (G'.hasFanRaspaud_iff_label).1 hFR'
    set A := L' ⟨fu, hfu_ne⟩
    set B := L' ⟨fv, hfv_ne⟩
    set C := L' ⟨fw, hfw_ne⟩
    have ht_inc : G'.incHalf (Sum.inr PUnit.unit) =
        {(⟨fu, hfu_ne⟩, bfu), (⟨fv, hfv_ne⟩, bfv), (⟨fw, hfw_ne⟩, bfw)} := by
      ext ⟨e, b⟩
      simp only [incHalf, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hend
        have hq_eq : q (G.endPt (e.1, b)) = Sum.inr PUnit.unit := by
          cases b <;> exact hend
        have ht : inT (G.endPt (e.1, b)) := by
          by_contra hn; simp [q, hn] at hq_eq
        rcases ht with hu' | hv' | hw'
        · have hm : (e.1, b) ∈ G.incHalf u := mem_filter.2 ⟨mem_univ _, hu'⟩
          rw [hincU] at hm; simp only [mem_insert, mem_singleton] at hm
          rcases hm with heq | heq | heq
          · exact absurd (congrArg Prod.fst heq) e.2.1
          · exact absurd (congrArg Prod.fst heq) e.2.2.2
          · left; rw [Prod.ext_iff] at heq; exact Prod.ext (Subtype.ext heq.1) heq.2
        · have hm : (e.1, b) ∈ G.incHalf v := mem_filter.2 ⟨mem_univ _, hv'⟩
          rw [hincV] at hm; simp only [mem_insert, mem_singleton] at hm
          rcases hm with heq | heq | heq
          · exact absurd (congrArg Prod.fst heq) e.2.1
          · exact absurd (congrArg Prod.fst heq) e.2.2.1
          · right; left; rw [Prod.ext_iff] at heq; exact Prod.ext (Subtype.ext heq.1) heq.2
        · have hm : (e.1, b) ∈ G.incHalf w := mem_filter.2 ⟨mem_univ _, hw'⟩
          rw [hincW] at hm; simp only [mem_insert, mem_singleton] at hm
          rcases hm with heq | heq | heq
          · exact absurd (congrArg Prod.fst heq) e.2.2.1
          · exact absurd (congrArg Prod.fst heq) e.2.2.2
          · right; right; rw [Prod.ext_iff] at heq; exact Prod.ext (Subtype.ext heq.1) heq.2
      · rintro (heq | heq | heq)
        · have hge : G'.endPt (e, b) = G'.endPt (⟨fu, hfu_ne⟩, bfu) := congrArg G'.endPt heq
          rw [hge]
          have : G'.endPt (⟨fu, hfu_ne⟩, bfu) = q (G.endPt (fu, bfu)) := by cases bfu <;> rfl
          rw [this, hfu_end]; simp [q, inT]
        · have hge : G'.endPt (e, b) = G'.endPt (⟨fv, hfv_ne⟩, bfv) := congrArg G'.endPt heq
          rw [hge]
          have : G'.endPt (⟨fv, hfv_ne⟩, bfv) = q (G.endPt (fv, bfv)) := by cases bfv <;> rfl
          rw [this, hfv_end]; simp [q, inT]
        · have hge : G'.endPt (e, b) = G'.endPt (⟨fw, hfw_ne⟩, bfw) := congrArg G'.endPt heq
          rw [hge]
          have : G'.endPt (⟨fw, hfw_ne⟩, bfw) = q (G.endPt (fw, bfw)) := by cases bfw <;> rfl
          rw [this, hfw_end]; simp [q, inT]
    have hABC : ∀ i : Fin 3,
        (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0) + (if i ∈ C then 1 else 0) = 1 := by
      intro i
      rw [← G'.label_card_eq_sum_three L' (Sum.inr PUnit.unit)
        (fun h => hf_uv (congrArg Subtype.val (congrArg Prod.fst h)))
        (fun h => hf_uw (congrArg Subtype.val (congrArg Prod.fst h)))
        (fun h => hf_vw (congrArg Subtype.val (congrArg Prod.fst h))) ht_inc i]
      exact hCov' (Sum.inr PUnit.unit) i
    let L : E → Finset (Fin 3) := fun e =>
      if h1 : e = e1 then C
      else if h2 : e = e2 then A
      else if h3 : e = e3 then B
      else L' ⟨e, h1, h2, h3⟩
    have hLe1 : L e1 = C := by dsimp only [L]; rw [dite_eq_left rfl]
    have hLe2 : L e2 = A := by dsimp only [L]; rw [dite_eq_right he12.symm, dite_eq_left rfl]
    have hLe3 : L e3 = B := by dsimp only [L]; rw [dite_eq_right he13.symm, dite_eq_right he23.symm, dite_eq_left rfl]
    have hLfu : L fu = A := by dsimp only [L]; rw [dite_eq_right hfu_ne.1, dite_eq_right hfu_ne.2.1, dite_eq_right hfu_ne.2.2]
    have hLfv : L fv = B := by dsimp only [L]; rw [dite_eq_right hfv_ne.1, dite_eq_right hfv_ne.2.1, dite_eq_right hfv_ne.2.2]
    have hLfw : L fw = C := by dsimp only [L]; rw [dite_eq_right hfw_ne.1, dite_eq_right hfw_ne.2.1, dite_eq_right hfw_ne.2.2]
    refine (G.hasFanRaspaud_iff_label).2 ⟨L, ?_, ?_⟩
    · intro e
      by_cases h1 : e = e1
      · rw [h1, hLe1]; exact hNe' _
      · by_cases h2 : e = e2
        · rw [h2, hLe2]; exact hNe' _
        · by_cases h3 : e = e3
          · rw [h3, hLe3]; exact hNe' _
          · dsimp only [L]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]; exact hNe' _
    · intro z i
      by_cases hzu : z = u
      · rw [hzu, G.label_card_eq_sum_three L u (fun h => he13 (congrArg Prod.fst h))
          (Ne.symm hfu_1) (Ne.symm hfu_3) hincU i]
        change (if i ∈ L e1 then 1 else 0) + (if i ∈ L e3 then 1 else 0) +
          (if i ∈ L fu then 1 else 0) = 1
        rw [hLe1, hLe3, hLfu]; have := hABC i; omega
      · by_cases hzv : z = v
        · rw [hzv, G.label_card_eq_sum_three L v (fun h => he12 (congrArg Prod.fst h))
            (Ne.symm hfv_1) (Ne.symm hfv_2) hincV i]
          change (if i ∈ L e1 then 1 else 0) + (if i ∈ L e2 then 1 else 0) +
            (if i ∈ L fv then 1 else 0) = 1
          rw [hLe1, hLe2, hLfv]; have := hABC i; omega
        · by_cases hzw : z = w
          · rw [hzw, G.label_card_eq_sum_three L w (fun h => he23 (congrArg Prod.fst h))
              (Ne.symm hfw_2) (Ne.symm hfw_3) hincW i]
            change (if i ∈ L e2 then 1 else 0) + (if i ∈ L e3 then 1 else 0) +
              (if i ∈ L fw then 1 else 0) = 1
            rw [hLe2, hLe3, hLfw]; have := hABC i; omega
          · have hnz : ¬ inT z := by simp [inT, hzu, hzv, hzw]
            have hnot_tri : ∀ h : E × Bool, G.endPt h = z → h.1 ≠ e1 ∧ h.1 ≠ e2 ∧ h.1 ≠ e3 := by
              rintro ⟨e, b⟩ hend
              refine ⟨?_, ?_, ?_⟩
              · intro h; subst h
                rcases G.mem_of_endPt_sym2 he1s b hend with h1 | h1
                · exact hnz (Or.inl h1)
                · exact hnz (Or.inr (Or.inl h1))
              · intro h; subst h
                rcases G.mem_of_endPt_sym2 he2s b hend with h1 | h1
                · exact hnz (Or.inr (Or.inl h1))
                · exact hnz (Or.inr (Or.inr h1))
              · intro h; subst h
                rcases G.mem_of_endPt_sym2 he3s b hend with h1 | h1
                · exact hnz (Or.inr (Or.inr h1))
                · exact hnz (Or.inl h1)
            rw [← hCov' (Sum.inl ⟨z, hnz⟩) i]
            symm
            refine card_filter_eq_of_bij _ _ (fun h => (h.1.1, h.2)) ?_ ?_ ?_
            · rintro ⟨e, b⟩ ⟨hi, hend⟩
              refine ⟨by dsimp only [L]; rw [dite_eq_right e.2.1, dite_eq_right e.2.2.1, dite_eq_right e.2.2.2]; exact hi, ?_⟩
              have hq_eq : q (G.endPt (e.1, b)) = Sum.inl ⟨z, hnz⟩ := by
                cases b <;> exact hend
              by_cases ht : inT (G.endPt (e.1, b))
              · simp [q, ht] at hq_eq
              · simp [q, ht] at hq_eq; exact congrArg Subtype.val (Sum.inl.inj hq_eq)
            · rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ _ _ heq
              simp only [Prod.mk.injEq] at heq
              exact Prod.ext (Subtype.ext heq.1) heq.2
            · rintro ⟨e, b⟩ ⟨hi, hend⟩
              have hne := hnot_tri (e, b) hend
              refine ⟨(⟨e, hne⟩, b), ⟨?_, ?_⟩, rfl⟩
              · dsimp only [L] at hi; rw [dite_eq_right hne.1, dite_eq_right hne.2.1, dite_eq_right hne.2.2] at hi; exact hi
              · have : G'.endPt (⟨e, hne⟩, b) = q (G.endPt (e, b)) := by cases b <;> rfl
                rw [this, hend]; simp [q, hnz]
  have hcard : Fintype.card V' < Fintype.card V := by
    have hVsub : Fintype.card {z : V // ¬ inT z} + 3 = Fintype.card V := by
      have hcardT : (univ.filter fun z : V => inT z).card = 3 := by
        have : (univ.filter fun z : V => inT z) = {u, v, w} := by
          ext z; simp [inT]
        rw [this, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hvw_ne]
        · simp [huv_ne, hwu_ne.symm]
      have := card_filter_add_card_filter_not (s := (univ : Finset V)) (p := inT)
      rw [hcardT, card_univ] at this
      have : Fintype.card {z : V // ¬ inT z} = (univ.filter fun z : V => ¬ inT z).card :=
        Fintype.card_subtype _
      omega
    have : Fintype.card V' = Fintype.card {z : V // ¬ inT z} + 1 := by
      simp [V']
    omega
  exact ⟨V', E', inferInstance, inferInstance, inferInstance, inferInstance, G',
    ⟨Sum.inr PUnit.unit⟩, hConn', hB', hLift, hcard⟩

/-! ### Step 3: 4-cycle reduction -/

private lemma straight0123_label_lift (S01 S23 : Finset (Fin 3))
    (h01 : S01 ≠ univ) (h23 : S23 ≠ univ) :
    ∃ L01 L12 L23 L30 : Finset (Fin 3),
      L01 ≠ univ ∧ L12 ≠ univ ∧ L23 ≠ univ ∧ L30 ≠ univ ∧
      (∀ i : Fin 3, (if i ∈ S01 then 1 else 0) + (if i ∈ L30 then 1 else 0) +
        (if i ∈ L01 then 1 else 0) = 1) ∧
      (∀ i : Fin 3, (if i ∈ S01 then 1 else 0) + (if i ∈ L01 then 1 else 0) +
        (if i ∈ L12 then 1 else 0) = 1) ∧
      (∀ i : Fin 3, (if i ∈ S23 then 1 else 0) + (if i ∈ L12 then 1 else 0) +
        (if i ∈ L23 then 1 else 0) = 1) ∧
      (∀ i : Fin 3, (if i ∈ S23 then 1 else 0) + (if i ∈ L23 then 1 else 0) +
        (if i ∈ L30 then 1 else 0) = 1) := by
  revert S01 S23 h01 h23
  decide

private lemma tree0213_label_lift (S0 S1 S2 S3 T : Finset (Fin 3))
    (h0 : S0 ≠ univ) (h1 : S1 ≠ univ) (h2 : S2 ≠ univ) (h3 : S3 ≠ univ) (hT : T ≠ univ)
    (hpA : ∀ i : Fin 3, (if i ∈ S0 then 1 else 0) + (if i ∈ S2 then 1 else 0) +
      (if i ∈ T then 1 else 0) = 1)
    (hpB : ∀ i : Fin 3, (if i ∈ S1 then 1 else 0) + (if i ∈ S3 then 1 else 0) +
      (if i ∈ T then 1 else 0) = 1) :
    ∃ L01 L12 L23 L30 : Finset (Fin 3),
      L01 ≠ univ ∧ L12 ≠ univ ∧ L23 ≠ univ ∧ L30 ≠ univ ∧
      (∀ i : Fin 3, (if i ∈ S0 then 1 else 0) + (if i ∈ L30 then 1 else 0) +
        (if i ∈ L01 then 1 else 0) = 1) ∧
      (∀ i : Fin 3, (if i ∈ S1 then 1 else 0) + (if i ∈ L01 then 1 else 0) +
        (if i ∈ L12 then 1 else 0) = 1) ∧
      (∀ i : Fin 3, (if i ∈ S2 then 1 else 0) + (if i ∈ L12 then 1 else 0) +
        (if i ∈ L23 then 1 else 0) = 1) ∧
      (∀ i : Fin 3, (if i ∈ S3 then 1 else 0) + (if i ∈ L23 then 1 else 0) +
        (if i ∈ L30 then 1 else 0) = 1) := by
  -- Constructive witness: split `T` into `T₀ ⊔ T₁` avoiding `base ∪ T₀ = univ` or `base ∪ T₁ = univ`.
  let b01 := S2 ∩ S3
  let b12 := S3 ∩ S0
  let b23 := S0 ∩ S1
  let b30 := S1 ∩ S2
  have hmem_iff : ∀ (T₀ T₁ : Finset (Fin 3)),
      (∀ i : Fin 3, (if i ∈ T₀ then 1 else 0) + (if i ∈ T₁ then 1 else 0) =
        if i ∈ T then 1 else 0) →
      (∀ i : Fin 3, (if i ∈ S0 then 1 else 0) + (if i ∈ b30 ∪ T₁ then 1 else 0) +
        (if i ∈ b01 ∪ T₀ then 1 else 0) = 1) ∧
      (∀ i : Fin 3, (if i ∈ S1 then 1 else 0) + (if i ∈ b01 ∪ T₀ then 1 else 0) +
        (if i ∈ b12 ∪ T₁ then 1 else 0) = 1) ∧
      (∀ i : Fin 3, (if i ∈ S2 then 1 else 0) + (if i ∈ b12 ∪ T₁ then 1 else 0) +
        (if i ∈ b23 ∪ T₀ then 1 else 0) = 1) ∧
      (∀ i : Fin 3, (if i ∈ S3 then 1 else 0) + (if i ∈ b23 ∪ T₀ then 1 else 0) +
        (if i ∈ b30 ∪ T₁ then 1 else 0) = 1) := by
    intro T₀ T₁ hsplit
    have hbool : ∀ (a0 a1 a2 a3 aT b0 b1 : Bool),
        (if a0 then 1 else 0) + (if a2 then 1 else 0) + (if aT then 1 else 0) = 1 →
        (if a1 then 1 else 0) + (if a3 then 1 else 0) + (if aT then 1 else 0) = 1 →
        (if b0 then 1 else 0) + (if b1 then 1 else 0) = (if aT then 1 else 0) →
        ((if a0 then 1 else 0) + (if (a1 && a2) || b1 then 1 else 0) +
          (if (a2 && a3) || b0 then 1 else 0) = 1) ∧
        ((if a1 then 1 else 0) + (if (a2 && a3) || b0 then 1 else 0) +
          (if (a3 && a0) || b1 then 1 else 0) = 1) ∧
        ((if a2 then 1 else 0) + (if (a3 && a0) || b1 then 1 else 0) +
          (if (a0 && a1) || b0 then 1 else 0) = 1) ∧
        ((if a3 then 1 else 0) + (if (a0 && a1) || b0 then 1 else 0) +
          (if (a1 && a2) || b1 then 1 else 0) = 1) := by decide
    have go : ∀ i : Fin 3,
        ((if i ∈ S0 then 1 else 0) + (if i ∈ b30 ∪ T₁ then 1 else 0) +
          (if i ∈ b01 ∪ T₀ then 1 else 0) = 1) ∧
        ((if i ∈ S1 then 1 else 0) + (if i ∈ b01 ∪ T₀ then 1 else 0) +
          (if i ∈ b12 ∪ T₁ then 1 else 0) = 1) ∧
        ((if i ∈ S2 then 1 else 0) + (if i ∈ b12 ∪ T₁ then 1 else 0) +
          (if i ∈ b23 ∪ T₀ then 1 else 0) = 1) ∧
        ((if i ∈ S3 then 1 else 0) + (if i ∈ b23 ∪ T₀ then 1 else 0) +
          (if i ∈ b30 ∪ T₁ then 1 else 0) = 1) := fun i => by
      have h := hbool (decide (i ∈ S0)) (decide (i ∈ S1)) (decide (i ∈ S2)) (decide (i ∈ S3))
        (decide (i ∈ T)) (decide (i ∈ T₀)) (decide (i ∈ T₁))
        (by simpa using hpA i) (by simpa using hpB i) (by simpa using hsplit i)
      simpa [b01, b12, b23, b30] using h
    exact ⟨fun i => (go i).1, fun i => (go i).2.1, fun i => (go i).2.2.1, fun i => (go i).2.2.2⟩
  have hTcard : T.card ≤ 2 := by
    have hlt : T.card < (univ : Finset (Fin 3)).card :=
      card_lt_card (_root_.ssubset_iff_subset_ne.2 ⟨subset_univ _, hT⟩)
    rw [card_univ, Fintype.card_fin] at hlt; omega
  by_cases hT0 : T = ∅
  · subst hT0
    refine ⟨b01, b12, b23, b30, ?_, ?_, ?_, ?_, ?_⟩
    · intro he; exact h2 (eq_univ_of_forall fun i => (mem_inter.1 (he ▸ mem_univ i)).1)
    · intro he; exact h3 (eq_univ_of_forall fun i => (mem_inter.1 (he ▸ mem_univ i)).1)
    · intro he; exact h0 (eq_univ_of_forall fun i => (mem_inter.1 (he ▸ mem_univ i)).1)
    · intro he; exact h1 (eq_univ_of_forall fun i => (mem_inter.1 (he ▸ mem_univ i)).1)
    · simpa using hmem_iff ∅ ∅ (fun i => by simp)
  · by_cases hT1 : T.card = 1
    · obtain ⟨a, rfl⟩ := card_eq_one.1 hT1
      by_cases hbad : b01 ∪ {a} = univ ∨ b23 ∪ {a} = univ
      · refine ⟨b01, b12 ∪ {a}, b23, b30 ∪ {a}, ?_, ?_, ?_, ?_, ?_⟩
        · intro he; exact h2 (eq_univ_of_forall fun i => (mem_inter.1 (he ▸ mem_univ i)).1)
        · intro he
          rcases hbad with hb | hb
          · have ha_ne : ∃ c : Fin 3, c ≠ a := by
              by_cases ha0 : a = 0
              · exact ⟨1, by subst ha0; decide⟩
              · exact ⟨0, Ne.symm ha0⟩
            obtain ⟨c, hca⟩ := ha_ne
            have hc1 : c ∈ b01 := by
              have := hb ▸ mem_univ c; simp [hca] at this; exact this
            have hc2 : c ∈ b12 := by
              have := he ▸ mem_univ c; simp [hca] at this; exact this
            have := hpA c
            have h0c : c ∈ S0 := (mem_inter.1 hc2).2
            have h2c : c ∈ S2 := (mem_inter.1 hc1).1
            simp [h0c, h2c] at this; omega
          · have ha_ne : ∃ c : Fin 3, c ≠ a := by
              by_cases ha0 : a = 0
              · exact ⟨1, by subst ha0; decide⟩
              · exact ⟨0, Ne.symm ha0⟩
            obtain ⟨c, hca⟩ := ha_ne
            have hc1 : c ∈ b23 := by
              have := hb ▸ mem_univ c; simp [hca] at this; exact this
            have hc2 : c ∈ b12 := by
              have := he ▸ mem_univ c; simp [hca] at this; exact this
            have := hpB c
            have h1c : c ∈ S1 := (mem_inter.1 hc1).2
            have h3c : c ∈ S3 := (mem_inter.1 hc2).1
            simp [h1c, h3c] at this; omega
        · intro he; exact h0 (eq_univ_of_forall fun i => (mem_inter.1 (he ▸ mem_univ i)).1)
        · intro he
          rcases hbad with hb | hb
          · have ha_ne : ∃ c : Fin 3, c ≠ a := by
              by_cases ha0 : a = 0
              · exact ⟨1, by subst ha0; decide⟩
              · exact ⟨0, Ne.symm ha0⟩
            obtain ⟨c, hca⟩ := ha_ne
            have hc1 : c ∈ b01 := by
              have := hb ▸ mem_univ c; simp [hca] at this; exact this
            have hc2 : c ∈ b30 := by
              have := he ▸ mem_univ c; simp [hca] at this; exact this
            have := hpB c
            have h1c : c ∈ S1 := (mem_inter.1 hc2).1
            have h3c : c ∈ S3 := (mem_inter.1 hc1).2
            simp [h1c, h3c] at this; omega
          · have ha_ne : ∃ c : Fin 3, c ≠ a := by
              by_cases ha0 : a = 0
              · exact ⟨1, by subst ha0; decide⟩
              · exact ⟨0, Ne.symm ha0⟩
            obtain ⟨c, hca⟩ := ha_ne
            have hc1 : c ∈ b23 := by
              have := hb ▸ mem_univ c; simp [hca] at this; exact this
            have hc2 : c ∈ b30 := by
              have := he ▸ mem_univ c; simp [hca] at this; exact this
            have := hpA c
            have h0c : c ∈ S0 := (mem_inter.1 hc1).1
            have h2c : c ∈ S2 := (mem_inter.1 hc2).2
            simp [h0c, h2c] at this; omega
        · simpa using hmem_iff ∅ {a} (fun i => by simp)
      · push Not at hbad
        refine ⟨b01 ∪ {a}, b12, b23 ∪ {a}, b30, hbad.1, ?_, hbad.2, ?_, ?_⟩
        · intro he; exact h3 (eq_univ_of_forall fun i => (mem_inter.1 (he ▸ mem_univ i)).1)
        · intro he; exact h1 (eq_univ_of_forall fun i => (mem_inter.1 (he ▸ mem_univ i)).1)
        · simpa using hmem_iff {a} ∅ (fun i => by simp)
    · have hT2 : T.card = 2 := by
        have : 0 < T.card := card_pos.2 (ne_empty_iff_nonempty.1 hT0)
        omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hT2
      have hsub_compl : ∀ (X : Finset (Fin 3)), (∀ i ∈ X, i ∉ ({a, b} : Finset (Fin 3))) →
          ∀ x ∈ ({a, b} : Finset (Fin 3)), X ∪ {x} ≠ univ := by
        intro X hdisj x hx he
        let y := if x = a then b else a
        have hy_mem : y ∈ ({a, b} : Finset (Fin 3)) := by
          dsimp [y]; split_ifs <;> simp
        have hy_ne_x : y ≠ x := by
          dsimp [y]; split_ifs with h
          · exact h ▸ hab.symm
          · have : x = b := by simp [h] at hx; exact hx
            exact this ▸ hab
        have hy_in : y ∈ X ∪ {x} := he ▸ mem_univ y
        simp only [mem_union, mem_singleton] at hy_in
        rcases hy_in with hyX | hyx
        · exact hdisj y hyX hy_mem
        · exact hy_ne_x hyx
      have hnotA : ∀ i ∈ S0 ∪ S2, i ∉ ({a, b} : Finset (Fin 3)) := by
        intro i hi hT'
        have := hpA i
        simp only [mem_union] at hi
        rcases hi with h0i | h2i
        · simp [h0i, hT'] at this
        · simp [h2i, hT'] at this
      have hnotB : ∀ i ∈ S1 ∪ S3, i ∉ ({a, b} : Finset (Fin 3)) := by
        intro i hi hT'
        have := hpB i
        simp only [mem_union] at hi
        rcases hi with h1i | h3i
        · simp [h1i, hT'] at this
        · simp [h3i, hT'] at this
      refine ⟨b01 ∪ {a}, b12 ∪ {b}, b23 ∪ {a}, b30 ∪ {b}, ?_, ?_, ?_, ?_, ?_⟩
      · exact hsub_compl b01 (fun i hi => hnotA i (mem_union_right _ (mem_inter.1 hi).1)) a (by simp)
      · exact hsub_compl b12 (fun i hi => hnotB i (mem_union_right _ (mem_inter.1 hi).1)) b (by simp)
      · exact hsub_compl b23 (fun i hi => hnotA i (mem_union_left _ (mem_inter.1 hi).1)) a (by simp)
      · exact hsub_compl b30 (fun i hi => hnotB i (mem_union_left _ (mem_inter.1 hi).1)) b (by simp)
      · refine hmem_iff {a} {b} (fun i => ?_)
        by_cases hia : i = a <;> by_cases hib : i = b <;> simp_all

/-- 4-cycle reduction: if a simple triangle-free connected bridgeless cubic multigraph contains a
4-cycle, then there is a strictly smaller nonempty connected bridgeless cubic multigraph whose
Fan–Raspaud cover lifts to the original graph. -/
theorem fourCycle_reduction.{u} {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultigraph V E) (hSimp : G.IsSimple) (hTF : G.IsTriangleFree)
    (_hConn : G.IsConnected) (hB : G.IsBridgeless)
    {u0 u1 u2 u3 : V}
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h03 : u0 ≠ u3)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (a01 : G.Adj u0 u1) (a12 : G.Adj u1 u2) (a23 : G.Adj u2 u3) (a30 : G.Adj u3 u0) :
    ∃ (V' E' : Type u) (_ : Fintype V') (_ : Fintype E')
      (_ : DecidableEq V') (_ : DecidableEq E') (G' : CubicMultigraph V' E'),
      Nonempty V' ∧ G'.IsConnected ∧ G'.IsBridgeless ∧
      (G'.HasFanRaspaud → G.HasFanRaspaud) ∧ Fintype.card V' < Fintype.card V := by
  classical
  have hsym : ∀ {e a b}, (G.fst e = a ∧ G.snd e = b) ∨ (G.fst e = b ∧ G.snd e = a) →
      s(G.fst e, G.snd e) = s(a, b) := by
    rintro e a b (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
  have pickEnd : ∀ {e a b}, s(G.fst e, G.snd e) = s(a, b) →
      ∃ ba bb : Bool, G.endPt (e, ba) = a ∧ G.endPt (e, bb) = b := by
    intro e a b hs
    rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, true, h1, h2⟩
    · exact ⟨true, false, h2, h1⟩
  obtain ⟨c01, hc01⟩ := a01
  obtain ⟨c12, hc12⟩ := a12
  obtain ⟨c23, hc23⟩ := a23
  obtain ⟨c30, hc30⟩ := a30
  have s01 : s(G.fst c01, G.snd c01) = s(u0, u1) := hsym hc01
  have s12 : s(G.fst c12, G.snd c12) = s(u1, u2) := hsym hc12
  have s23 : s(G.fst c23, G.snd c23) = s(u2, u3) := hsym hc23
  have s30 : s(G.fst c30, G.snd c30) = s(u3, u0) := hsym hc30
  have hc_ne : ∀ {e e' a b c d}, s(G.fst e, G.snd e) = s(a, b) →
      s(G.fst e', G.snd e') = s(c, d) → s(a, b) ≠ s(c, d) → e ≠ e' := by
    intro e e' a b c d h1 h2 hne he; exact hne (h1.symm.trans ((he ▸ h2)))
  have c01_12 : c01 ≠ c12 := hc_ne s01 s12 (by intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h01 h1; exact h02 h1])
  have c01_23 : c01 ≠ c23 := hc_ne s01 s23 (by intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h02 h1; exact h03 h1])
  have c01_30 : c01 ≠ c30 := hc_ne s01 s30 (by intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h03 h1; exact h13 h2])
  have c12_23 : c12 ≠ c23 := hc_ne s12 s23 (by intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h12 h1; exact h13 h1])
  have c12_30 : c12 ≠ c30 := hc_ne s12 s30 (by intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h13 h1; exact h01 h1.symm])
  have c23_30 : c23 ≠ c30 := hc_ne s23 s30 (by intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h23 h1; exact h02 h1.symm])
  obtain ⟨b01_0, b01_1, hb01_0, hb01_1⟩ := pickEnd s01
  obtain ⟨b12_1, b12_2, hb12_1, hb12_2⟩ := pickEnd s12
  obtain ⟨b23_2, b23_3, hb23_2, hb23_3⟩ := pickEnd s23
  obtain ⟨b30_3, b30_0, hb30_3, hb30_0⟩ := pickEnd s30
  obtain ⟨h0, hf0_end, hf0_a, hf0_b, hinc0⟩ :=
    G.exists_third_incHalf u0 hb01_0 hb30_0 (fun h => c01_30 (congrArg Prod.fst h))
  obtain ⟨h1, hf1_end, hf1_a, hf1_b, hinc1⟩ :=
    G.exists_third_incHalf u1 hb01_1 hb12_1 (fun h => c01_12 (congrArg Prod.fst h))
  obtain ⟨h2, hf2_end, hf2_a, hf2_b, hinc2⟩ :=
    G.exists_third_incHalf u2 hb12_2 hb23_2 (fun h => c12_23 (congrArg Prod.fst h))
  obtain ⟨h3, hf3_end, hf3_a, hf3_b, hinc3⟩ :=
    G.exists_third_incHalf u3 hb23_3 hb30_3 (fun h => c23_30 (congrArg Prod.fst h))
  -- Indexed views over Fin 4.
  let u : Fin 4 → V := mk4 u0 u1 u2 u3
  let f : Fin 4 → E := mk4 h0.1 h1.1 h2.1 h3.1
  let bf : Fin 4 → Bool := mk4 h0.2 h1.2 h2.2 h3.2
  let x : Fin 4 → V := fun k => G.endPt (f k, !bf k)
  let inC : V → Prop := fun z => z = u0 ∨ z = u1 ∨ z = u2 ∨ z = u3
  let isCycEdge : E → Prop := fun e => e = c01 ∨ e = c12 ∨ e = c23 ∨ e = c30
  have hu_inj : Function.Injective u := by
    intro i j h
    fin_cases i <;> fin_cases j <;> dsimp only [u, mk4] at h <;>
      first
      | rfl
      | exact absurd h h01 | exact absurd h h02 | exact absurd h h03
      | exact absurd h h12 | exact absurd h h13 | exact absurd h h23
      | exact absurd h.symm h01 | exact absurd h.symm h02 | exact absurd h.symm h03
      | exact absurd h.symm h12 | exact absurd h.symm h13 | exact absurd h.symm h23
  have hf_end : ∀ k : Fin 4, G.endPt (f k, bf k) = u k := by
    intro k
    fin_cases k
    · exact hf0_end
    · exact hf1_end
    · exact hf2_end
    · exact hf3_end
  have hf_ne_cyc : ∀ k : Fin 4, ¬ isCycEdge (f k) := by
    have chk : ∀ {e a b} {x : V}, s(G.fst e, G.snd e) = s(a, b) →
        ∀ bb : Bool, G.endPt (e, bb) = x → x = a ∨ x = b := by
      intro e a b x hs bb hend
      rcases Sym2.eq_iff.1 hs with ⟨hf, hs'⟩ | ⟨hf, hs'⟩ <;> cases bb <;> simp [endPt] at hend
      · exact Or.inl (hend.symm.trans hf)
      · exact Or.inr (hend.symm.trans hs')
      · exact Or.inr (hend.symm.trans hf)
      · exact Or.inl (hend.symm.trans hs')
    have uniq_end : ∀ {e a} {b1 b2 : Bool}, G.endPt (e, b1) = a → G.endPt (e, b2) = a → b1 = b2 := by
      intro e a b1 b2 e1 e2
      cases b1 <;> cases b2 <;> simp [endPt] at e1 e2 ⊢
      · exact absurd (e1.trans e2.symm) (hSimp.1 e)
      · exact absurd (e2.trans e1.symm) (hSimp.1 e)
    intro k hc
    fin_cases k
    · change isCycEdge h0.1 at hc
      rcases hc with he | he | he | he
      · exact hf0_a (Prod.ext he (uniq_end ((congrArg (fun e => G.endPt (e, h0.2)) he.symm).trans hf0_end) hb01_0))
      · rcases chk s12 h0.2 ((congrArg (fun e => G.endPt (e, h0.2)) he.symm).trans hf0_end) with h | h
        · exact h01 h
        · exact h02 h
      · rcases chk s23 h0.2 ((congrArg (fun e => G.endPt (e, h0.2)) he.symm).trans hf0_end) with h | h
        · exact h02 h
        · exact h03 h
      · exact hf0_b (Prod.ext he (uniq_end ((congrArg (fun e => G.endPt (e, h0.2)) he.symm).trans hf0_end) hb30_0))
    · change isCycEdge h1.1 at hc
      rcases hc with he | he | he | he
      · exact hf1_a (Prod.ext he (uniq_end ((congrArg (fun e => G.endPt (e, h1.2)) he.symm).trans hf1_end) hb01_1))
      · exact hf1_b (Prod.ext he (uniq_end ((congrArg (fun e => G.endPt (e, h1.2)) he.symm).trans hf1_end) hb12_1))
      · rcases chk s23 h1.2 ((congrArg (fun e => G.endPt (e, h1.2)) he.symm).trans hf1_end) with h | h
        · exact h12 h
        · exact h13 h
      · rcases chk s30 h1.2 ((congrArg (fun e => G.endPt (e, h1.2)) he.symm).trans hf1_end) with h | h
        · exact h13 h
        · exact h01 h.symm
    · change isCycEdge h2.1 at hc
      rcases hc with he | he | he | he
      · rcases chk s01 h2.2 ((congrArg (fun e => G.endPt (e, h2.2)) he.symm).trans hf2_end) with h | h
        · exact h02 h.symm
        · exact h12 h.symm
      · exact hf2_a (Prod.ext he (uniq_end ((congrArg (fun e => G.endPt (e, h2.2)) he.symm).trans hf2_end) hb12_2))
      · exact hf2_b (Prod.ext he (uniq_end ((congrArg (fun e => G.endPt (e, h2.2)) he.symm).trans hf2_end) hb23_2))
      · rcases chk s30 h2.2 ((congrArg (fun e => G.endPt (e, h2.2)) he.symm).trans hf2_end) with h | h
        · exact h23 h
        · exact h02 h.symm
    · change isCycEdge h3.1 at hc
      rcases hc with he | he | he | he
      · rcases chk s01 h3.2 ((congrArg (fun e => G.endPt (e, h3.2)) he.symm).trans hf3_end) with h | h
        · exact h03 h.symm
        · exact h13 h.symm
      · rcases chk s12 h3.2 ((congrArg (fun e => G.endPt (e, h3.2)) he.symm).trans hf3_end) with h | h
        · exact h13 h.symm
        · exact h23 h.symm
      · exact hf3_a (Prod.ext he (uniq_end ((congrArg (fun e => G.endPt (e, h3.2)) he.symm).trans hf3_end) hb23_3))
      · exact hf3_b (Prod.ext he (uniq_end ((congrArg (fun e => G.endPt (e, h3.2)) he.symm).trans hf3_end) hb30_3))
  have hf_adj_ux : ∀ k : Fin 4, G.Adj (u k) (x k) := by
    intro k
    refine ⟨f k, ?_⟩
    cases hb : bf k
    · exact Or.inl ⟨by simpa [endPt, hb] using hf_end k, by simp [x, endPt, hb]⟩
    · exact Or.inr ⟨by simp [x, endPt, hb], by simpa [endPt, hb] using hf_end k⟩
  have hf_sym : ∀ k : Fin 4, s(G.fst (f k), G.snd (f k)) = s(u k, x k) := by
    intro k
    cases hb : bf k
    · rw [show G.fst (f k) = u k by simpa [endPt, hb] using hf_end k,
          show G.snd (f k) = x k by simp [x, endPt, hb]]
    · rw [show G.snd (f k) = u k by simpa [endPt, hb] using hf_end k,
          show G.fst (f k) = x k by simp [x, endPt, hb], Sym2.eq_swap]
  have hx_not_inC : ∀ k : Fin 4, ¬ inC (x k) := by
    intro k hxc
    have hneq : x k ≠ u k := by
      intro heq
      have hfend := hf_end k
      have hbb : (!bf k) = bf k :=
        G.isLoopless_endPt_inj (e := f k) (b₁ := !bf k) (b₂ := bf k) hSimp.1 (heq.trans hfend.symm)
      cases hbk : bf k <;> rw [hbk] at hbb <;> cases hbb
    have hfk_adj := hf_adj_ux k
    fin_cases k
    · rcases hxc with h | h | h | h
      · exact hneq h
      · exact hf_ne_cyc 0 (Or.inl (hSimp.2 _ _ ((hf_sym 0).trans (by
          change s(u0, x 0) = _; rw [show x 0 = u1 from h, s01.symm]))))
      · exact hTF u0 u1 u2 ⟨c01, hc01⟩ ⟨c12, hc12⟩ (h ▸ hfk_adj).symm
      · exact hf_ne_cyc 0 (Or.inr (Or.inr (Or.inr
          (hSimp.2 _ _ ((hf_sym 0).trans (by
            change s(u0, x 0) = _; rw [show x 0 = u3 from h, Sym2.eq_swap, s30.symm]))))))
    · rcases hxc with h | h | h | h
      · exact hf_ne_cyc 1 (Or.inl (hSimp.2 _ _ ((hf_sym 1).trans (by
          change s(u1, x 1) = _; rw [show x 1 = u0 from h, Sym2.eq_swap, s01.symm]))))
      · exact hneq h
      · exact hf_ne_cyc 1 (Or.inr (Or.inl (hSimp.2 _ _ ((hf_sym 1).trans (by
          change s(u1, x 1) = _; rw [show x 1 = u2 from h, s12.symm])))))
      · exact hTF u1 u2 u3 ⟨c12, hc12⟩ ⟨c23, hc23⟩ (h ▸ hfk_adj).symm
    · rcases hxc with h | h | h | h
      · exact hTF u0 u1 u2 ⟨c01, hc01⟩ ⟨c12, hc12⟩ (h ▸ hfk_adj)
      · exact hf_ne_cyc 2 (Or.inr (Or.inl (hSimp.2 _ _ ((hf_sym 2).trans (by
          change s(u2, x 2) = _; rw [show x 2 = u1 from h, Sym2.eq_swap, s12.symm])))))
      · exact hneq h
      · exact hf_ne_cyc 2 (Or.inr (Or.inr (Or.inl (hSimp.2 _ _ ((hf_sym 2).trans (by
          change s(u2, x 2) = _; rw [show x 2 = u3 from h, s23.symm]))))))
    · rcases hxc with h | h | h | h
      · exact hf_ne_cyc 3 (Or.inr (Or.inr (Or.inr (hSimp.2 _ _ ((hf_sym 3).trans (by
          change s(u3, x 3) = _; rw [show x 3 = u0 from h, s30.symm]))))))
      · exact hTF u1 u2 u3 ⟨c12, hc12⟩ ⟨c23, hc23⟩ (h ▸ hfk_adj)
      · exact hf_ne_cyc 3 (Or.inr (Or.inr (Or.inl (hSimp.2 _ _ ((hf_sym 3).trans (by
          change s(u3, x 3) = _; rw [show x 3 = u2 from h, Sym2.eq_swap, s23.symm]))))))
      · exact hneq h
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hbb : bf j = bf i ∨ bf j = !bf i := by cases bf j <;> cases bf i <;> simp
    rcases hbb with hb | hb
    · have : u i = u j := (hf_end i).symm.trans (by rw [hij, ← hb]; exact hf_end j)
      exact hne (hu_inj this)
    · have : x i = u j := by
        show G.endPt (f i, !bf i) = u j
        rw [hij, ← hb]; exact hf_end j
      exact hx_not_inC i (this ▸ by fin_cases j <;> simp [u, mk4, inC])
  -- Adjacent x_k are distinct (else a triangle with u_k, u_{k+1}).
  have hx01 : x 0 ≠ x 1 := fun h => hTF (x 0) u0 u1 (hf_adj_ux 0).symm ⟨c01, hc01⟩ (h ▸ hf_adj_ux 1)
  have hx23 : x 2 ≠ x 3 := fun h => hTF (x 2) u2 u3 (hf_adj_ux 2).symm ⟨c23, hc23⟩ (h ▸ hf_adj_ux 3)
  let isLeg : E → Prop := fun e => ∃ k : Fin 4, e = f k
  let isED : E → Prop := fun e => ¬ isCycEdge e ∧ ¬ isLeg e
  have hinc_all : ∀ k : Fin 4, ∀ h : E × Bool, G.endPt h = u k → isCycEdge h.1 ∨ h.1 = f k := by
    intro k ⟨e, b⟩ hend
    fin_cases k
    · have hm : (e, b) ∈ G.incHalf u0 := mem_filter.2 ⟨mem_univ _, hend⟩
      rw [hinc0] at hm; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [isCycEdge, f, mk4]
    · have hm : (e, b) ∈ G.incHalf u1 := mem_filter.2 ⟨mem_univ _, hend⟩
      rw [hinc1] at hm; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [isCycEdge, f, mk4]
    · have hm : (e, b) ∈ G.incHalf u2 := mem_filter.2 ⟨mem_univ _, hend⟩
      rw [hinc2] at hm; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [isCycEdge, f, mk4]
    · have hm : (e, b) ∈ G.incHalf u3 := mem_filter.2 ⟨mem_univ _, hend⟩
      rw [hinc3] at hm; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [isCycEdge, f, mk4]
  have hED_ends : ∀ e : E, isED e → ¬ inC (G.fst e) ∧ ¬ inC (G.snd e) := by
    intro e ⟨hnc, hnl⟩
    refine ⟨?_, ?_⟩
    · rintro (h | h | h | h)
      · rcases hinc_all 0 (e, false) h with hc | hl
        · exact hnc hc
        · exact hnl ⟨0, hl⟩
      · rcases hinc_all 1 (e, false) h with hc | hl
        · exact hnc hc
        · exact hnl ⟨1, hl⟩
      · rcases hinc_all 2 (e, false) h with hc | hl
        · exact hnc hc
        · exact hnl ⟨2, hl⟩
      · rcases hinc_all 3 (e, false) h with hc | hl
        · exact hnc hc
        · exact hnl ⟨3, hl⟩
    · rintro (h | h | h | h)
      · rcases hinc_all 0 (e, true) h with hc | hl
        · exact hnc hc
        · exact hnl ⟨0, hl⟩
      · rcases hinc_all 1 (e, true) h with hc | hl
        · exact hnc hc
        · exact hnl ⟨1, hl⟩
      · rcases hinc_all 2 (e, true) h with hc | hl
        · exact hnc hc
        · exact hnl ⟨2, hl⟩
      · rcases hinc_all 3 (e, true) h with hc | hl
        · exact hnc hc
        · exact hnl ⟨3, hl⟩
  have hcyc_ends : ∀ e : E, isCycEdge e → inC (G.fst e) ∧ inC (G.snd e) := by
    have chk : ∀ {e a b}, s(G.fst e, G.snd e) = s(a, b) → inC a → inC b →
        inC (G.fst e) ∧ inC (G.snd e) := by
      intro e a b hs ha hb
      rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1.symm ▸ ha, h2.symm ▸ hb⟩
      · exact ⟨h1.symm ▸ hb, h2.symm ▸ ha⟩
    rintro e (rfl | rfl | rfl | rfl)
    · exact chk s01 (Or.inl rfl) (Or.inr (Or.inl rfl))
    · exact chk s12 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
    · exact chk s23 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
    · exact chk s30 (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl)
  -- Reachability in D = G \ C avoiding an edge e₀.
  let AdjDWithout (e₀ : E) (a b : V) : Prop :=
    ∃ e : E, e ≠ e₀ ∧ isED e ∧ ((G.fst e = a ∧ G.snd e = b) ∨ (G.fst e = b ∧ G.snd e = a))
  let ConnDWithout (e₀ : E) : V → V → Prop := Relation.ReflTransGen (AdjDWithout e₀)
  let AdjD (a b : V) : Prop :=
    ∃ e : E, isED e ∧ ((G.fst e = a ∧ G.snd e = b) ∨ (G.fst e = b ∧ G.snd e = a))
  let ConnD : V → V → Prop := Relation.ReflTransGen AdjD
  have hAdjD_symm : ∀ a b, AdjD a b → AdjD b a := by
    rintro a b ⟨e, hed, h | h⟩
    · exact ⟨e, hed, Or.inr h⟩
    · exact ⟨e, hed, Or.inl h⟩
  have hConnD_symm : ∀ a b, ConnD a b → ConnD b a :=
    fun _ _ h => rtg_symm hAdjD_symm h
  have hConnD_of_without : ∀ {e₀ a b}, ConnDWithout e₀ a b → ConnD a b :=
    fun h => rtg_mono (fun _ _ ⟨e, _, hed, hend⟩ => ⟨e, hed, hend⟩) h
  -- Key lemma: every vertex in D reaches some leg x_k via a path in D \ {e₀} with f_k ≠ e₀.
  have exists_connD_to_leg : ∀ (e₀ : E) (v : V), ¬ inC v →
      ∃ k : Fin 4, f k ≠ e₀ ∧ ConnDWithout e₀ v (x k) := by
    intro e₀ v hv
    obtain ⟨px, py, e, hne0, hpx, hpy, hpath, hend⟩ :=
      G.exists_exit_edge (S := fun z => ¬ inC z) hv (by simp [inC]) (hB e₀ v u0)
    have hpy' : inC py := not_not.1 hpy
    have hleg : ∃ k : Fin 4, e = f k ∧ px = x k := by
      have find_k : ∀ k : Fin 4, py = u k → ∃ k' : Fin 4, e = f k' ∧ px = x k' := by
        intro k hk
        have : e = f k := by
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hinc_all k (e, true) (h2.trans hk) with hc | hl
            · exact absurd (hpx (by have := (hcyc_ends e hc).1; rwa [h1] at this)) id
            · exact hl
          · rcases hinc_all k (e, false) (h1.trans hk) with hc | hl
            · exact absurd (hpx (by have := (hcyc_ends e hc).2; rwa [h2] at this)) id
            · exact hl
        refine ⟨k, this, ?_⟩
        subst this
        have hpx_end : ∃ b, G.endPt (f k, b) = px := by
          rcases hend with ⟨h1, _⟩ | ⟨_, h1⟩
          · exact ⟨false, h1⟩
          · exact ⟨true, h1⟩
        obtain ⟨b, hb⟩ := hpx_end
        have hne_b : b ≠ bf k := by
          intro hbeq
          have hu_in : inC (u k) := by fin_cases k <;> simp [u, mk4, inC]
          have hpx_u : px = u k := hb.symm.trans (by rw [hbeq]; exact hf_end k)
          exact hpx (hpx_u ▸ hu_in)
        have hb_eq : b = !bf k := (not_eq_of_ne_bool hne_b.symm).symm
        exact hb.symm.trans (by rw [hb_eq])
      rcases hpy' with h | h | h | h
      · exact find_k 0 h
      · exact find_k 1 h
      · exact find_k 2 h
      · exact find_k 3 h
    obtain ⟨k, rfl, rfl⟩ := hleg
    refine ⟨k, hne0, ?_⟩
    refine rtg_mono (fun a b ⟨e', hne', ha, hb, hend'⟩ => ?_) hpath
    refine ⟨e', hne', ⟨?_, ?_⟩, hend'⟩
    · intro hc
      rcases hend' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ha (h1 ▸ (hcyc_ends e' hc).1)
      · exact hb (h1 ▸ (hcyc_ends e' hc).1)
    · rintro ⟨j, rfl⟩
      have hu_in : inC (u j) := by fin_cases j <;> simp [u, mk4, inC]
      have hfu_in : inC (G.fst (f j)) ∨ inC (G.snd (f j)) := by
        cases hbj : bf j
        · left
          have hf_eq : G.fst (f j) = u j :=
            (congrArg (fun b => G.endPt (f j, b)) hbj.symm).trans (hf_end j)
          rw [hf_eq]; exact hu_in
        · right
          have hs_eq : G.snd (f j) = u j :=
            (congrArg (fun b => G.endPt (f j, b)) hbj.symm).trans (hf_end j)
          rw [hs_eq]; exact hu_in
      rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hfu_in with h | h
        · exact ha (h1 ▸ h)
        · exact hb (h2 ▸ h)
      · rcases hfu_in with h | h
        · exact hb (h1 ▸ h)
        · exact ha (h2 ▸ h)
  -- Helper: every vertex in D reaches some leg x_k in G_D.
  have exists_connD_any : ∀ v : V, ¬ inC v → ∃ k : Fin 4, ConnD v (x k) := by
    intro v hv
    obtain ⟨k, _, hk⟩ := exists_connD_to_leg c01 v hv
    exact ⟨k, hConnD_of_without hk⟩
  -- Helper: no x_i is alone in its G_D-component among {x_0, x_1, x_2, x_3}.
  have no_isolated_leg : ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ ConnD (x i) (x j) := by
    intro i
    obtain ⟨j, hne, hj⟩ := exists_connD_to_leg (f i) (x i) (hx_not_inC i)
    exact ⟨j, fun h => hne (h ▸ rfl), hConnD_of_without hj⟩
  -- Common subtype definitions for D and E_D.
  let D := {z : V // ¬ inC z}
  let ED := {e : E // isED e}
  -- Case split on whether {0, 2} and {1, 3} are connected in G_D.
  by_cases hcross : ConnD (x 0) (x 1) ∨ ConnD (x 0) (x 3) ∨ ConnD (x 2) (x 1) ∨ ConnD (x 2) (x 3)
  · -- Cases 1, 2, 3: replace 4-cycle by the 2-vertex tree `02|13`.
    let V' := D ⊕ ULift.{u} Bool
    let E' := (ED ⊕ Fin 4) ⊕ PUnit.{u + 1}
    let vA : V' := Sum.inr (ULift.up false)
    let vB : V' := Sum.inr (ULift.up true)
    let legV : Fin 4 → V' := fun k => if k = 0 ∨ k = 2 then vA else vB
    let xD : Fin 4 → D := fun k => ⟨x k, hx_not_inC k⟩
    let fst' : E' → V'
      | Sum.inl (Sum.inl e) => Sum.inl ⟨G.fst e.1, (hED_ends e.1 e.2).1⟩
      | Sum.inl (Sum.inr k) => legV k
      | Sum.inr _ => vA
    let snd' : E' → V'
      | Sum.inl (Sum.inl e) => Sum.inl ⟨G.snd e.1, (hED_ends e.1 e.2).2⟩
      | Sum.inl (Sum.inr k) => Sum.inl (xD k)
      | Sum.inr _ => vB
    let mapED : ED × Bool → E × Bool := fun h => (h.1.1, h.2)
    let fHalf : E' × Bool → E × Bool
      | (Sum.inl (Sum.inl e), b) => (e.1, b)
      | (Sum.inl (Sum.inr k), _) => (f k, !bf k)
      | (Sum.inr _, _) => (c01, false)
    have hfHalf_fwd : ∀ (z : D) (h : E' × Bool),
        (if h.2 then snd' h.1 else fst' h.1) = Sum.inl z → G.endPt (fHalf h) = z.1 := by
      rintro z ⟨e, b⟩ hh
      cases e with
      | inr _ =>
        cases b <;> simp [fst', snd', vA, vB] at hh
      | inl e =>
        cases e with
        | inl d =>
          cases b
          · change G.fst d.1 = z.1
            have : (Sum.inl ⟨G.fst d.1, (hED_ends d.1 d.2).1⟩ : V') = Sum.inl z := hh
            exact congrArg Subtype.val (Sum.inl.inj this)
          · change G.snd d.1 = z.1
            have : (Sum.inl ⟨G.snd d.1, (hED_ends d.1 d.2).2⟩ : V') = Sum.inl z := hh
            exact congrArg Subtype.val (Sum.inl.inj this)
        | inr k =>
          cases b
          · fin_cases k <;> simp [fst', legV, vA, vB] at hh
          · change G.endPt (f k, !bf k) = z.1
            have : (Sum.inl (xD k) : V') = Sum.inl z := hh
            exact congrArg Subtype.val (Sum.inl.inj this)
    have hfHalf_inj : ∀ (z : D) (h₁ h₂ : E' × Bool),
        (if h₁.2 then snd' h₁.1 else fst' h₁.1) = Sum.inl z →
        (if h₂.2 then snd' h₂.1 else fst' h₂.1) = Sum.inl z →
        fHalf h₁ = fHalf h₂ → h₁ = h₂ := by
      rintro z ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h1 h2 heq
      cases e₁ with
      | inr _ => cases b₁ <;> simp [fst', snd', vA, vB] at h1
      | inl e₁ =>
        cases e₂ with
        | inr _ => cases b₂ <;> simp [fst', snd', vA, vB] at h2
        | inl e₂ =>
          cases e₁ with
          | inl d₁ =>
            cases e₂ with
            | inl d₂ =>
              simp only [fHalf, Prod.mk.injEq] at heq
              exact Prod.ext (congrArg Sum.inl (congrArg Sum.inl (Subtype.ext heq.1))) heq.2
            | inr k₂ =>
              simp only [fHalf, Prod.mk.injEq] at heq
              exact absurd ⟨k₂, heq.1⟩ d₁.2.2
          | inr k₁ =>
            cases e₂ with
            | inl d₂ =>
              simp only [fHalf, Prod.mk.injEq] at heq
              exact absurd ⟨k₁, heq.1.symm⟩ d₂.2.2
            | inr k₂ =>
              have hb1 : b₁ = true := by
                cases b₁
                · fin_cases k₁ <;> simp [fst', legV, vA, vB] at h1
                · rfl
              have hb2 : b₂ = true := by
                cases b₂
                · fin_cases k₂ <;> simp [fst', legV, vA, vB] at h2
                · rfl
              simp only [fHalf, Prod.mk.injEq] at heq
              exact Prod.ext (congrArg Sum.inl (congrArg Sum.inr (hf_inj heq.1))) (hb1.trans hb2.symm)
    have hfHalf_surj : ∀ (z : D) (h : E × Bool), G.endPt h = z.1 →
        ∃ h' : E' × Bool, (if h'.2 then snd' h'.1 else fst' h'.1) = Sum.inl z ∧ fHalf h' = h := by
      rintro z ⟨e, b⟩ hend
      by_cases hc : isCycEdge e
      · have := hcyc_ends e hc
        cases b
        · exact absurd (hend ▸ this.1) z.2
        · exact absurd (hend ▸ this.2) z.2
      · by_cases hl : isLeg e
        · obtain ⟨k, rfl⟩ := hl
          have hu_in : inC (u k) := by fin_cases k <;> simp [u, mk4, inC]
          have hne_b : b ≠ bf k := by
            intro hbeq
            have h1 : G.endPt (f k, bf k) = z.1 := by rwa [← hbeq]
            exact z.2 (h1 ▸ (hf_end k).symm ▸ hu_in)
          have hb_eq : b = !bf k := (not_eq_of_ne_bool hne_b.symm).symm
          refine ⟨(Sum.inl (Sum.inr k), true), ?_, ?_⟩
          · change (Sum.inl (xD k) : V') = Sum.inl z
            apply congrArg Sum.inl; apply Subtype.ext
            show G.endPt (f k, !bf k) = z.1
            rw [← hb_eq]; exact hend
          · simp [fHalf, hb_eq]
        · refine ⟨(Sum.inl (Sum.inl ⟨e, hc, hl⟩), b), ?_, rfl⟩
          cases b
          · change (Sum.inl ⟨G.fst e, (hED_ends e ⟨hc, hl⟩).1⟩ : V') = Sum.inl z
            exact congrArg Sum.inl (Subtype.ext hend)
          · change (Sum.inl ⟨G.snd e, (hED_ends e ⟨hc, hl⟩).2⟩ : V') = Sum.inl z
            exact congrArg Sum.inl (Subtype.ext hend)
    have hne_AB : vA ≠ vB := fun h => by
      have := congrArg (fun x : V' => match x with | Sum.inr u => u.down | Sum.inl _ => false) h
      cases this
    have hne_BA : vB ≠ vA := hne_AB.symm
    have hincA_raw : (univ.filter fun h : E' × Bool => (if h.2 then snd' h.1 else fst' h.1) = vA) =
        {(Sum.inr PUnit.unit, false), (Sum.inl (Sum.inr 0), false), (Sum.inl (Sum.inr 2), false)} := by
      ext ⟨e, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      cases e with
      | inl e =>
        cases e with
        | inl _ =>
          cases b <;> dsimp only [fst', snd', vA] <;> constructor
          · intro h; cases h
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> cases h
          · intro h; cases h
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> cases h
        | inr k =>
          cases b <;> fin_cases k <;> simp [fst', snd', legV, hne_BA, reduceCtorEq] <;>
            constructor <;> intro h <;> exact absurd (Sum.inr.inj (Sum.inl.inj h)) (by decide)
      | inr u =>
        cases u
        cases b <;> simp [fst', snd', hne_BA, reduceCtorEq]
    have hincB_raw : (univ.filter fun h : E' × Bool => (if h.2 then snd' h.1 else fst' h.1) = vB) =
        {(Sum.inr PUnit.unit, true), (Sum.inl (Sum.inr 1), false), (Sum.inl (Sum.inr 3), false)} := by
      ext ⟨e, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      cases e with
      | inl e =>
        cases e with
        | inl _ =>
          cases b <;> dsimp only [fst', snd', vB] <;> constructor
          · intro h; cases h
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> cases h
          · intro h; cases h
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> cases h
        | inr k =>
          cases b <;> fin_cases k <;> simp [fst', snd', legV, hne_AB, reduceCtorEq] <;>
            constructor <;> intro h <;> exact absurd (Sum.inr.inj (Sum.inl.inj h)) (by decide)
      | inr u =>
        cases u
        cases b <;> simp [fst', snd', hne_AB, reduceCtorEq]
    let G' : CubicMultigraph V' E' :=
      { fst := fst'
        snd := snd'
        cubic := fun v' => by
          cases v' with
          | inl z =>
            rw [← G.card_incHalf z.1, incHalf]
            exact card_filter_eq_of_bij _ _ fHalf (hfHalf_fwd z) (hfHalf_inj z) (hfHalf_surj z)
          | inr pb =>
            rcases pb with ⟨b⟩
            cases b
            · change (univ.filter fun h : E' × Bool => (if h.2 then snd' h.1 else fst' h.1) = vA).card = 3
              rw [hincA_raw, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp
            · change (univ.filter fun h : E' × Bool => (if h.2 then snd' h.1 else fst' h.1) = vB).card = 3
              rw [hincB_raw, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp }
    have liftConnD : ∀ (e₀' : E') (e₀ : E),
        (∀ d : ED, d.1 ≠ e₀ → Sum.inl (Sum.inl d) ≠ e₀') →
        ∀ a b : V, ConnDWithout e₀ a b →
          ∀ (ha : ¬ inC a) (hb : ¬ inC b),
            Relation.ReflTransGen (G'.AdjWithout e₀') (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) := by
      intro e₀' e₀ hok a b hab
      induction hab with
      | refl => intro ha hb; exact .refl
      | @tail m n _ hstep ih =>
        intro ha hn
        obtain ⟨e, hne0, hed, hend⟩ := hstep
        have hm := (hED_ends e hed)
        have hmn : ¬ inC m := by rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1 ▸ hm.1; exact h2 ▸ hm.2]
        refine (ih ha hmn).trans (Relation.ReflTransGen.single ⟨Sum.inl (Sum.inl ⟨e, hed⟩), hok ⟨e, hed⟩ hne0, ?_⟩)
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Sum.inl (Subtype.ext h1), congrArg Sum.inl (Subtype.ext h2)⟩
        · exact Or.inr ⟨congrArg Sum.inl (Subtype.ext h1), congrArg Sum.inl (Subtype.ext h2)⟩
    have liftConnD_all : ∀ (e₀' : E'), (∀ d : ED, Sum.inl (Sum.inl d) ≠ e₀') →
        ∀ a b : V, ConnD a b → ∀ (ha : ¬ inC a) (hb : ¬ inC b),
          Relation.ReflTransGen (G'.AdjWithout e₀') (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) := by
      intro e₀' hok a b hab
      induction hab with
      | refl => intro ha hb; exact .refl
      | @tail m n _ hstep ih =>
        intro ha hn
        obtain ⟨e, hed, hend⟩ := hstep
        have hm := hED_ends e hed
        have hmn : ¬ inC m := by rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1 ▸ hm.1; exact h2 ▸ hm.2]
        refine (ih ha hmn).trans (Relation.ReflTransGen.single ⟨Sum.inl (Sum.inl ⟨e, hed⟩), hok ⟨e, hed⟩, ?_⟩)
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Sum.inl (Subtype.ext h1), congrArg Sum.inl (Subtype.ext h2)⟩
        · exact Or.inr ⟨congrArg Sum.inl (Subtype.ext h1), congrArg Sum.inl (Subtype.ext h2)⟩
    have hB' : G'.IsBridgeless := by
      intro e₀' p q
      suffices htoA : ∀ r : V', Relation.ReflTransGen (G'.AdjWithout e₀') r vA by
        exact (htoA p).trans (rtg_symm (fun _ _ h => h.symm) (htoA q))
      have hleg_step : ∀ k : Fin 4, Sum.inl (Sum.inr k) ≠ e₀' →
          G'.AdjWithout e₀' (Sum.inl (xD k)) (legV k) := by
        intro k hne; exact ⟨Sum.inl (Sum.inr k), hne, Or.inr ⟨rfl, rfl⟩⟩
      cases e₀' with
      | inr _ =>
        have hAB : Relation.ReflTransGen (G'.AdjWithout (Sum.inr PUnit.unit)) vA vB := by
          have go : ∀ i j : Fin 4, legV i = vA → legV j = vB → ConnD (x i) (x j) →
              Relation.ReflTransGen (G'.AdjWithout (Sum.inr PUnit.unit)) vA vB := by
            intro i j hi hj hconn
            have hmid := liftConnD_all (Sum.inr PUnit.unit) (fun _ => by simp)
              (x i) (x j) hconn (hx_not_inC i) (hx_not_inC j)
            have hi' : G'.AdjWithout (Sum.inr PUnit.unit) vA (Sum.inl (xD i)) :=
              hi ▸ (hleg_step i (by simp)).symm
            have hj' : G'.AdjWithout (Sum.inr PUnit.unit) (Sum.inl (xD j)) vB :=
              hj ▸ hleg_step j (by simp)
            exact (Relation.ReflTransGen.single hi').trans (hmid.trans (Relation.ReflTransGen.single hj'))
          rcases hcross with h | h | h | h
          · exact go 0 1 (by simp [legV]) (by simp [legV]) h
          · exact go 0 3 (by simp [legV]) (by simp [legV]) h
          · exact go 2 1 (by simp [legV]) (by simp [legV]) h
          · exact go 2 3 (by simp [legV]) (by simp [legV]) h
        have hBA : Relation.ReflTransGen (G'.AdjWithout (Sum.inr PUnit.unit)) vB vA :=
          rtg_symm (fun _ _ h => h.symm) hAB
        intro r
        cases r with
        | inr pb => cases pb with | up b => cases b; exact .refl; exact hBA
        | inl z =>
          obtain ⟨k', _, hk'⟩ := exists_connD_to_leg c01 z.1 z.2
          have hmid := liftConnD (Sum.inr PUnit.unit) c01 (fun _ _ => by simp) z.1 (x k') hk' z.2 (hx_not_inC k')
          refine hmid.trans ((Relation.ReflTransGen.single (hleg_step k' (by simp))).trans ?_)
          fin_cases k'
          · exact .refl
          · exact hBA
          · exact .refl
          · exact hBA
      | inl e₀ =>
        have hBA : G'.AdjWithout (Sum.inl e₀) vB vA := ⟨Sum.inr PUnit.unit, by simp, Or.inr ⟨rfl, rfl⟩⟩
        have htoA_leg : ∀ k : Fin 4, Relation.ReflTransGen (G'.AdjWithout (Sum.inl e₀)) (legV k) vA := by
          intro k
          fin_cases k
          · exact .refl
          · exact Relation.ReflTransGen.single hBA
          · exact .refl
          · exact Relation.ReflTransGen.single hBA
        cases e₀ with
        | inl d₀ =>
          intro r
          cases r with
          | inr pb => cases pb with | up b => cases b; exact .refl; exact Relation.ReflTransGen.single hBA
          | inl z =>
            obtain ⟨k, _, hk⟩ := exists_connD_to_leg d₀.1 z.1 z.2
            have hmid := liftConnD (Sum.inl (Sum.inl d₀)) d₀.1
              (fun d hne heq => hne (congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj heq))))
              z.1 (x k) hk z.2 (hx_not_inC k)
            exact hmid.trans ((Relation.ReflTransGen.single (hleg_step k (by simp))).trans (htoA_leg k))
        | inr k₀ =>
          intro r
          cases r with
          | inr pb => cases pb with | up b => cases b; exact .refl; exact Relation.ReflTransGen.single hBA
          | inl z =>
            obtain ⟨k, hk_ne, hk⟩ := exists_connD_to_leg (f k₀) z.1 z.2
            have hne_k : k ≠ k₀ := fun h => hk_ne (h ▸ rfl)
            have hmid := liftConnD (Sum.inl (Sum.inr k₀)) (f k₀)
              (fun _ _ => by simp) z.1 (x k) hk z.2 (hx_not_inC k)
            exact hmid.trans ((Relation.ReflTransGen.single (hleg_step k (by simp [hne_k]))).trans (htoA_leg k))
    have hConn' : G'.IsConnected := by
      intro p q
      exact rtg_mono (fun _ _ ⟨e, _, he'⟩ => ⟨e, he'⟩) (hB' (Sum.inr PUnit.unit) p q)
    have hLift : G'.HasFanRaspaud → G.HasFanRaspaud := by
      intro hFR'
      obtain ⟨L', hNe', hCov'⟩ := (G'.hasFanRaspaud_iff_label).1 hFR'
      let S : Fin 4 → Finset (Fin 3) := fun k => L' (Sum.inl (Sum.inr k))
      let T : Finset (Fin 3) := L' (Sum.inr PUnit.unit)
      have hincA : G'.incHalf vA =
          {(Sum.inr PUnit.unit, false), (Sum.inl (Sum.inr 0), false), (Sum.inl (Sum.inr 2), false)} := by
        simpa [incHalf, endPt, G'] using hincA_raw
      have hincB : G'.incHalf vB =
          {(Sum.inr PUnit.unit, true), (Sum.inl (Sum.inr 1), false), (Sum.inl (Sum.inr 3), false)} := by
        simpa [incHalf, endPt, G'] using hincB_raw
      have hpA : ∀ i : Fin 3, (if i ∈ S 0 then 1 else 0) + (if i ∈ S 2 then 1 else 0) +
          (if i ∈ T then 1 else 0) = 1 := by
        intro i
        have h := G'.label_card_eq_sum_three L' vA (by simp) (by simp) (by simp) hincA i
        rw [hCov' vA i] at h
        change 1 = (if i ∈ T then 1 else 0) + (if i ∈ S 0 then 1 else 0) + (if i ∈ S 2 then 1 else 0) at h
        omega
      have hpB : ∀ i : Fin 3, (if i ∈ S 1 then 1 else 0) + (if i ∈ S 3 then 1 else 0) +
          (if i ∈ T then 1 else 0) = 1 := by
        intro i
        have h := G'.label_card_eq_sum_three L' vB (by simp) (by simp) (by simp) hincB i
        rw [hCov' vB i] at h
        change 1 = (if i ∈ T then 1 else 0) + (if i ∈ S 1 then 1 else 0) + (if i ∈ S 3 then 1 else 0) at h
        omega
      obtain ⟨L01, L12, L23, L30, hL01, hL12, hL23, hL30, hc0, hc1, hc2, hc3⟩ :=
        tree0213_label_lift (S 0) (S 1) (S 2) (S 3) T
          (hNe' _) (hNe' _) (hNe' _) (hNe' _) (hNe' _) hpA hpB
      let L : E → Finset (Fin 3) := fun e =>
        if e = c01 then L01
        else if e = c12 then L12
        else if e = c23 then L23
        else if e = c30 then L30
        else if e = f 0 then S 0
        else if e = f 1 then S 1
        else if e = f 2 then S 2
        else if e = f 3 then S 3
        else if hed : isED e then L' (Sum.inl (Sum.inl ⟨e, hed⟩))
        else ∅
      have hf_ne_f : ∀ {i j : Fin 4}, i ≠ j → f i ≠ f j := fun hij h => hij (hf_inj h)
      have hLf : ∀ k : Fin 4, L (f k) = S k := by
        intro k
        have hnc := hf_ne_cyc k
        simp only [isCycEdge, not_or] at hnc
        dsimp only [L]
        rw [ite_eq_right hnc.1, ite_eq_right hnc.2.1, ite_eq_right hnc.2.2.1, ite_eq_right hnc.2.2.2]
        fin_cases k
        · change (if f 0 = f 0 then S 0 else _) = S 0; rw [ite_eq_left rfl]
        · change (if f 1 = f 0 then S 0 else if f 1 = f 1 then S 1 else _) = S 1
          rw [ite_eq_right (hf_ne_f (by decide)), ite_eq_left rfl]
        · change (if f 2 = f 0 then S 0 else if f 2 = f 1 then S 1 else if f 2 = f 2 then S 2 else _) = S 2
          rw [ite_eq_right (hf_ne_f (by decide)), ite_eq_right (hf_ne_f (by decide)), ite_eq_left rfl]
        · change (if f 3 = f 0 then S 0 else if f 3 = f 1 then S 1 else if f 3 = f 2 then S 2 else if f 3 = f 3 then S 3 else _) = S 3
          rw [ite_eq_right (hf_ne_f (by decide)), ite_eq_right (hf_ne_f (by decide)), ite_eq_right (hf_ne_f (by decide)), ite_eq_left rfl]
      have hLed : ∀ (e : E) (hed : isED e), L e = L' (Sum.inl (Sum.inl ⟨e, hed⟩)) := by
        intro e hed
        have hnc := hed.1; simp only [isCycEdge, not_or] at hnc
        have hnl := hed.2
        have hne_f : ∀ k : Fin 4, e ≠ f k := fun k h => hnl ⟨k, h⟩
        dsimp only [L]
        rw [ite_eq_right hnc.1, ite_eq_right hnc.2.1, ite_eq_right hnc.2.2.1, ite_eq_right hnc.2.2.2,
          ite_eq_right (hne_f 0), ite_eq_right (hne_f 1), ite_eq_right (hne_f 2), ite_eq_right (hne_f 3), dite_eq_left hed]
      have hLc01 : L c01 = L01 := by dsimp only [L]; rw [ite_eq_left rfl]
      have hLc12 : L c12 = L12 := by dsimp only [L]; rw [ite_eq_right c01_12.symm, ite_eq_left rfl]
      have hLc23 : L c23 = L23 := by dsimp only [L]; rw [ite_eq_right c01_23.symm, ite_eq_right c12_23.symm, ite_eq_left rfl]
      have hLc30 : L c30 = L30 := by dsimp only [L]; rw [ite_eq_right c01_30.symm, ite_eq_right c12_30.symm, ite_eq_right c23_30.symm, ite_eq_left rfl]
      have hL_fHalf : ∀ (z : D) (h : E' × Bool),
          (if h.2 then snd' h.1 else fst' h.1) = Sum.inl z → L (fHalf h).1 = L' h.1 := by
        rintro z ⟨e, b⟩ hh
        cases e with
        | inr _ => cases b <;> simp [fst', snd', vA, vB] at hh
        | inl e =>
          cases e with
          | inl d => exact hLed d.1 d.2
          | inr k => exact hLf k
      refine (G.hasFanRaspaud_iff_label).2 ⟨L, ?_, ?_⟩
      · intro e
        by_cases h1 : e = c01; · rw [h1, hLc01]; exact hL01
        by_cases h2 : e = c12; · rw [h2, hLc12]; exact hL12
        by_cases h3 : e = c23; · rw [h3, hLc23]; exact hL23
        by_cases h4 : e = c30; · rw [h4, hLc30]; exact hL30
        by_cases hl : isLeg e
        · obtain ⟨k, rfl⟩ := hl; rw [hLf k]; exact hNe' _
        · have hed : isED e := ⟨by simp [isCycEdge, h1, h2, h3, h4], hl⟩
          rw [hLed e hed]; exact hNe' _
      · intro z i
        by_cases hz0 : z = u0
        · rw [hz0, G.label_card_eq_sum_three L u0 (fun h => c01_30 (congrArg Prod.fst h))
            (Ne.symm hf0_a) (Ne.symm hf0_b) hinc0 i, hLc01, hLc30,
            show h0.1 = f 0 from rfl, hLf 0]
          have := hc0 i; omega
        by_cases hz1 : z = u1
        · rw [hz1, G.label_card_eq_sum_three L u1 (fun h => c01_12 (congrArg Prod.fst h))
            (Ne.symm hf1_a) (Ne.symm hf1_b) hinc1 i, hLc01, hLc12,
            show h1.1 = f 1 from rfl, hLf 1]
          have := hc1 i; omega
        by_cases hz2 : z = u2
        · rw [hz2, G.label_card_eq_sum_three L u2 (fun h => c12_23 (congrArg Prod.fst h))
            (Ne.symm hf2_a) (Ne.symm hf2_b) hinc2 i, hLc12, hLc23,
            show h2.1 = f 2 from rfl, hLf 2]
          have := hc2 i; omega
        by_cases hz3 : z = u3
        · rw [hz3, G.label_card_eq_sum_three L u3 (fun h => c23_30 (congrArg Prod.fst h))
            (Ne.symm hf3_a) (Ne.symm hf3_b) hinc3 i, hLc23, hLc30,
            show h3.1 = f 3 from rfl, hLf 3]
          have := hc3 i; omega
        · have hnz : ¬ inC z := by simp [inC, hz0, hz1, hz2, hz3]
          rw [← hCov' (Sum.inl ⟨z, hnz⟩) i]
          symm
          refine card_filter_eq_of_bij _ _ fHalf ?_ ?_ ?_
          · intro h ⟨hi, hend⟩
            exact ⟨by rwa [hL_fHalf ⟨z, hnz⟩ h hend], hfHalf_fwd ⟨z, hnz⟩ h hend⟩
          · intro h₁ h₂ ⟨_, hend₁⟩ ⟨_, hend₂⟩ heq
            exact hfHalf_inj ⟨z, hnz⟩ h₁ h₂ hend₁ hend₂ heq
          · intro h ⟨hi, hend⟩
            obtain ⟨h', hh'end, hh'eq⟩ := hfHalf_surj ⟨z, hnz⟩ h hend
            exact ⟨h', ⟨by rwa [← hL_fHalf ⟨z, hnz⟩ h' hh'end, hh'eq], hh'end⟩, hh'eq⟩
    have hcard : Fintype.card V' < Fintype.card V := by
      have hcardC : (univ.filter fun z : V => inC z).card = 4 := by
        have : (univ.filter fun z : V => inC z) = {u0, u1, u2, u3} := by
          ext z; simp [inC]
        rw [this, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [h23]
        · simp [h12, h13]
        · simp [h01, h02, h03]
      have hsum := card_filter_add_card_filter_not (s := (univ : Finset V)) (p := inC)
      rw [hcardC, card_univ] at hsum
      have hD : Fintype.card D = (univ.filter fun z : V => ¬ inC z).card := Fintype.card_subtype _
      have hV' : Fintype.card V' = Fintype.card D + 2 := by simp [V']
      omega
    exact ⟨V', E', inferInstance, inferInstance, inferInstance, inferInstance, G',
      ⟨vA⟩, hConn', hB', hLift, hcard⟩
  · -- Case 4: {0, 2} and {1, 3} are separate G_D-components; replace 4-cycle by straight `01|23`.
    push Not at hcross
    have hc02 : ConnD (x 0) (x 2) := by
      obtain ⟨j, hjne, hj⟩ := no_isolated_leg 0
      fin_cases j
      · exact absurd rfl hjne
      · exact absurd hj hcross.1
      · exact hj
      · exact absurd hj hcross.2.1
    have hc13 : ConnD (x 1) (x 3) := by
      obtain ⟨j, hjne, hj⟩ := no_isolated_leg 1
      fin_cases j
      · exact absurd (hConnD_symm _ _ hj) hcross.1
      · exact absurd rfl hjne
      · exact absurd (hConnD_symm _ _ hj) hcross.2.2.1
      · exact hj
    let V' := D
    let E' := ED ⊕ ULift.{u} Bool
    let xD : Fin 4 → D := fun k => ⟨x k, hx_not_inC k⟩
    let fst' : E' → V'
      | Sum.inl e => ⟨G.fst e.1, (hED_ends e.1 e.2).1⟩
      | Sum.inr (ULift.up false) => xD 0
      | Sum.inr (ULift.up true) => xD 2
    let snd' : E' → V'
      | Sum.inl e => ⟨G.snd e.1, (hED_ends e.1 e.2).2⟩
      | Sum.inr (ULift.up false) => xD 1
      | Sum.inr (ULift.up true) => xD 3
    let fHalf : E' × Bool → E × Bool
      | (Sum.inl e, b) => (e.1, b)
      | (Sum.inr (ULift.up false), false) => (f 0, !bf 0)
      | (Sum.inr (ULift.up false), true) => (f 1, !bf 1)
      | (Sum.inr (ULift.up true), false) => (f 2, !bf 2)
      | (Sum.inr (ULift.up true), true) => (f 3, !bf 3)
    have hfHalf_end : ∀ h : E' × Bool, (if h.2 then snd' h.1 else fst' h.1).1 = G.endPt (fHalf h) := by
      rintro ⟨e, b⟩
      cases e with
      | inl d => cases b <;> rfl
      | inr pb => rcases pb with ⟨b'⟩; cases b' <;> cases b <;> rfl
    have hfHalf_inj : Function.Injective fHalf := by
      rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ heq
      cases e₁ with
      | inl d₁ =>
        cases e₂ with
        | inl d₂ =>
          have h1 : d₁.1 = d₂.1 ∧ b₁ = b₂ := Prod.mk.inj heq
          exact Prod.ext (congrArg Sum.inl (Subtype.ext h1.1)) h1.2
        | inr pb₂ =>
          rcases pb₂ with ⟨b₂'⟩
          cases b₂' <;> cases b₂ <;> have h1 := (Prod.mk.inj heq).1
          · exact absurd ⟨0, h1⟩ d₁.2.2
          · exact absurd ⟨1, h1⟩ d₁.2.2
          · exact absurd ⟨2, h1⟩ d₁.2.2
          · exact absurd ⟨3, h1⟩ d₁.2.2
      | inr pb₁ =>
        rcases pb₁ with ⟨b₁'⟩
        cases e₂ with
        | inl d₂ =>
          cases b₁' <;> cases b₁ <;> have h1 := (Prod.mk.inj heq).1
          · exact absurd ⟨0, h1.symm⟩ d₂.2.2
          · exact absurd ⟨1, h1.symm⟩ d₂.2.2
          · exact absurd ⟨2, h1.symm⟩ d₂.2.2
          · exact absurd ⟨3, h1.symm⟩ d₂.2.2
        | inr pb₂ =>
          rcases pb₂ with ⟨b₂'⟩
          cases b₁' <;> cases b₁ <;> cases b₂' <;> cases b₂ <;>
            have h1 := (Prod.mk.inj heq).1
          all_goals first | rfl | (have := hf_inj h1; contradiction)
    have hfHalf_surj : ∀ h : E × Bool, ¬ inC (G.endPt h) → ∃ h' : E' × Bool, fHalf h' = h := by
      rintro ⟨e, b⟩ hnd
      by_cases hc : isCycEdge e
      · have := hcyc_ends e hc
        cases b
        · exact absurd this.1 hnd
        · exact absurd this.2 hnd
      · by_cases hl : isLeg e
        · obtain ⟨k, rfl⟩ := hl
          have hu_in : inC (u k) := by fin_cases k <;> simp [u, mk4, inC]
          have hne_b : b ≠ bf k := by
            intro hbeq
            have h1 : G.endPt (f k, bf k) = G.endPt (f k, b) := by rw [← hbeq]
            exact hnd (h1 ▸ (hf_end k).symm ▸ hu_in)
          have hb_eq : b = !bf k := (not_eq_of_ne_bool hne_b.symm).symm
          fin_cases k
          · exact ⟨(Sum.inr (ULift.up false), false), by simp [fHalf, hb_eq]⟩
          · exact ⟨(Sum.inr (ULift.up false), true), by simp [fHalf, hb_eq]⟩
          · exact ⟨(Sum.inr (ULift.up true), false), by simp [fHalf, hb_eq]⟩
          · exact ⟨(Sum.inr (ULift.up true), true), by simp [fHalf, hb_eq]⟩
        · exact ⟨(Sum.inl ⟨e, hc, hl⟩, b), rfl⟩
    let G' : CubicMultigraph V' E' :=
      { fst := fst'
        snd := snd'
        cubic := fun z => by
          rw [← G.card_incHalf z.1, incHalf]
          refine card_filter_eq_of_bij _ _ fHalf ?_ ?_ ?_
          · intro h hh; rw [← hfHalf_end h, hh]
          · intro h₁ h₂ _ _ heq; exact hfHalf_inj heq
          · intro h hh
            obtain ⟨h', hh'⟩ := hfHalf_surj h (hh ▸ z.2)
            exact ⟨h', Subtype.ext (by rw [hfHalf_end h', hh', hh]), hh'⟩ }
    have liftConnD : ∀ (e₀' : E') (e₀ : E),
        (∀ d : ED, d.1 ≠ e₀ → Sum.inl d ≠ e₀') →
        ∀ a b : V, ConnDWithout e₀ a b →
          ∀ (ha : ¬ inC a) (hb : ¬ inC b),
            Relation.ReflTransGen (G'.AdjWithout e₀') ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro e₀' e₀ hok a b hab
      induction hab with
      | refl => intro ha hb; exact .refl
      | @tail m n _ hstep ih =>
        intro ha hn
        obtain ⟨e, hne0, hed, hend⟩ := hstep
        have hm := hED_ends e hed
        have hmn : ¬ inC m := by rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1 ▸ hm.1; exact h2 ▸ hm.2]
        refine (ih ha hmn).trans (.single ⟨Sum.inl ⟨e, hed⟩, hok ⟨e, hed⟩ hne0, ?_⟩)
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    have liftConnD_all : ∀ (e₀' : E'), (∀ d : ED, Sum.inl d ≠ e₀') →
        ∀ a b : V, ConnD a b → ∀ (ha : ¬ inC a) (hb : ¬ inC b),
          Relation.ReflTransGen (G'.AdjWithout e₀') ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro e₀' hok a b hab
      induction hab with
      | refl => intro ha hb; exact .refl
      | @tail m n _ hstep ih =>
        intro ha hn
        obtain ⟨e, hed, hend⟩ := hstep
        have hm := hED_ends e hed
        have hmn : ¬ inC m := by rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1 ▸ hm.1; exact h2 ▸ hm.2]
        refine (ih ha hmn).trans (.single ⟨Sum.inl ⟨e, hed⟩, hok ⟨e, hed⟩, ?_⟩)
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    have hB' : G'.IsBridgeless := by
      intro e₀' p q
      cases e₀' with
      | inr pb =>
        have hto0 : ∀ r : D, Relation.ReflTransGen (G'.AdjWithout (Sum.inr pb)) r (xD 0) := by
          intro r
          have h01' : Relation.ReflTransGen (G'.AdjWithout (Sum.inr pb)) (xD 1) (xD 0) := by
            rcases pb with ⟨b⟩
            have hne_ft : (Sum.inr (ULift.up false) : E') ≠ Sum.inr (ULift.up true) := fun h => by
              have := congrArg (fun x : E' => match x with | Sum.inr u => u.down | Sum.inl _ => false) h
              cases this
            cases b
            · have h13 := liftConnD_all (Sum.inr (ULift.up false)) (fun _ => by simp)
                (x 1) (x 3) hc13 (hx_not_inC 1) (hx_not_inC 3)
              have h32 : G'.AdjWithout (Sum.inr (ULift.up false)) (xD 3) (xD 2) :=
                ⟨Sum.inr (ULift.up true), hne_ft.symm, Or.inr ⟨rfl, rfl⟩⟩
              have h20 := liftConnD_all (Sum.inr (ULift.up false)) (fun _ => by simp)
                (x 2) (x 0) (hConnD_symm _ _ hc02) (hx_not_inC 2) (hx_not_inC 0)
              exact h13.trans ((Relation.ReflTransGen.single h32).trans h20)
            · exact Relation.ReflTransGen.single ⟨Sum.inr (ULift.up false), hne_ft, Or.inr ⟨rfl, rfl⟩⟩
          obtain ⟨k, hk⟩ := exists_connD_any r.1 r.2
          have hmid := liftConnD_all (Sum.inr pb) (fun _ => by simp) r.1 (x k) hk r.2 (hx_not_inC k)
          fin_cases k
          · exact hmid
          · exact hmid.trans h01'
          · exact hmid.trans (liftConnD_all (Sum.inr pb) (fun _ => by simp)
              (x 2) (x 0) (hConnD_symm _ _ hc02) (hx_not_inC 2) (hx_not_inC 0))
          · exact hmid.trans ((liftConnD_all (Sum.inr pb) (fun _ => by simp)
              (x 3) (x 1) (hConnD_symm _ _ hc13) (hx_not_inC 3) (hx_not_inC 1)).trans h01')
        exact (hto0 p).trans (rtg_symm (fun _ _ h => h.symm) (hto0 q))
      | inl d₀ =>
        have hAB_disj : ∀ z : V, ¬ (ConnD z (x 0) ∧ ConnD z (x 1)) :=
          fun z ⟨h0z, h1z⟩ => hcross.1 ((hConnD_symm _ _ h0z).trans h1z)
        have hg01 : G'.AdjWithout (Sum.inl d₀) (xD 0) (xD 1) :=
          ⟨Sum.inr (ULift.up false), by simp, Or.inl ⟨rfl, rfl⟩⟩
        have hg23 : G'.AdjWithout (Sum.inl d₀) (xD 2) (xD 3) :=
          ⟨Sum.inr (ULift.up true), by simp, Or.inl ⟨rfl, rfl⟩⟩
        have hED_same : ∀ (e : E), isED e → (ConnD (G.fst e) (x 0) ↔ ConnD (G.snd e) (x 0)) := by
          intro e hed
          have step : AdjD (G.fst e) (G.snd e) := ⟨e, hed, Or.inl ⟨rfl, rfl⟩⟩
          exact ⟨fun h => (hConnD_symm _ _ (Relation.ReflTransGen.single step)).trans h,
            fun h => (Relation.ReflTransGen.single step).trans h⟩
        by_cases hside : ConnD (G.fst d₀.1) (x 0)
        · -- d₀ lies in component A (containing x0, x2), so component B (containing x1, x3) is untouched.
          have hB_intact : ∀ a b : V, ConnD a b → ConnD a (x 1) → ConnDWithout d₀.1 a b := by
            intro a b hab
            induction hab with
            | refl => intro _; exact .refl
            | @tail m n hprev hstep ih =>
              intro ha1
              have hm1 : ConnD m (x 1) := (hConnD_symm _ _ hprev).trans ha1
              obtain ⟨e, hed, hend⟩ := hstep
              have hne_d0 : e ≠ d₀.1 := by
                intro heq
                rw [heq] at hend
                rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hAB_disj (G.fst d₀.1) ⟨hside, h1 ▸ hm1⟩
                · exact hAB_disj (G.snd d₀.1) ⟨(hED_same d₀.1 d₀.2).1 hside, h2 ▸ hm1⟩
              exact (ih ha1).trans (Relation.ReflTransGen.single ⟨e, hne_d0, hed, hend⟩)
          have hx31 : Relation.ReflTransGen (G'.AdjWithout (Sum.inl d₀)) (xD 3) (xD 1) :=
            liftConnD (Sum.inl d₀) d₀.1
              (fun d hne heq => hne (congrArg Subtype.val (Sum.inl.inj heq)))
              (x 3) (x 1) (hB_intact (x 3) (x 1) (hConnD_symm _ _ hc13) (hConnD_symm _ _ hc13))
              (hx_not_inC 3) (hx_not_inC 1)
          have hto1 : ∀ r : D, Relation.ReflTransGen (G'.AdjWithout (Sum.inl d₀)) r (xD 1) := by
            intro r
            obtain ⟨k, _, hk⟩ := exists_connD_to_leg d₀.1 r.1 r.2
            have hmid := liftConnD (Sum.inl d₀) d₀.1
              (fun d hne heq => hne (congrArg Subtype.val (Sum.inl.inj heq)))
              r.1 (x k) hk r.2 (hx_not_inC k)
            fin_cases k
            · exact hmid.trans (Relation.ReflTransGen.single hg01)
            · exact hmid
            · exact hmid.trans ((Relation.ReflTransGen.single hg23).trans hx31)
            · exact hmid.trans hx31
          exact (hto1 p).trans (rtg_symm (fun _ _ h => h.symm) (hto1 q))
        · -- d₀ lies in component B, so component A (containing x0, x2) is untouched.
          have hA_intact : ∀ a b : V, ConnD a b → ConnD a (x 0) → ConnDWithout d₀.1 a b := by
            intro a b hab
            induction hab with
            | refl => intro _; exact .refl
            | @tail m n hprev hstep ih =>
              intro ha0
              have hm0 : ConnD m (x 0) := (hConnD_symm _ _ hprev).trans ha0
              obtain ⟨e, hed, hend⟩ := hstep
              have hne_d0 : e ≠ d₀.1 := by
                intro heq
                rw [heq] at hend
                rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hside (h1 ▸ hm0)
                · exact hside ((hED_same d₀.1 d₀.2).2 (h2 ▸ hm0))
              exact (ih ha0).trans (Relation.ReflTransGen.single ⟨e, hne_d0, hed, hend⟩)
          have hx20 : Relation.ReflTransGen (G'.AdjWithout (Sum.inl d₀)) (xD 2) (xD 0) :=
            liftConnD (Sum.inl d₀) d₀.1
              (fun d hne heq => hne (congrArg Subtype.val (Sum.inl.inj heq)))
              (x 2) (x 0) (hA_intact (x 2) (x 0) (hConnD_symm _ _ hc02) (hConnD_symm _ _ hc02))
              (hx_not_inC 2) (hx_not_inC 0)
          have hto0 : ∀ r : D, Relation.ReflTransGen (G'.AdjWithout (Sum.inl d₀)) r (xD 0) := by
            intro r
            obtain ⟨k, _, hk⟩ := exists_connD_to_leg d₀.1 r.1 r.2
            have hmid := liftConnD (Sum.inl d₀) d₀.1
              (fun d hne heq => hne (congrArg Subtype.val (Sum.inl.inj heq)))
              r.1 (x k) hk r.2 (hx_not_inC k)
            fin_cases k
            · exact hmid
            · exact hmid.trans (Relation.ReflTransGen.single hg01.symm)
            · exact hmid.trans hx20
            · exact hmid.trans ((Relation.ReflTransGen.single hg23.symm).trans hx20)
          exact (hto0 p).trans (rtg_symm (fun _ _ h => h.symm) (hto0 q))
    have hConn' : G'.IsConnected := by
      intro p q
      exact rtg_mono (fun _ _ ⟨e, _, he'⟩ => ⟨e, he'⟩) (hB' (Sum.inr (ULift.up false)) p q)
    have hLift : G'.HasFanRaspaud → G.HasFanRaspaud := by
      intro hFR'
      obtain ⟨L', hNe', hCov'⟩ := (G'.hasFanRaspaud_iff_label).1 hFR'
      let S01 : Finset (Fin 3) := L' (Sum.inr (ULift.up false))
      let S23 : Finset (Fin 3) := L' (Sum.inr (ULift.up true))
      obtain ⟨L01, L12, L23, L30, hL01, hL12, hL23, hL30, hc0, hc1, hc2, hc3⟩ :=
        straight0123_label_lift S01 S23 (hNe' _) (hNe' _)
      let L : E → Finset (Fin 3) := fun e =>
        if e = c01 then L01
        else if e = c12 then L12
        else if e = c23 then L23
        else if e = c30 then L30
        else if e = f 0 then S01
        else if e = f 1 then S01
        else if e = f 2 then S23
        else if e = f 3 then S23
        else if hed : isED e then L' (Sum.inl ⟨e, hed⟩)
        else ∅
      have hL_fHalf : ∀ h : E' × Bool, L (fHalf h).1 = L' h.1 := by
        rintro ⟨e, b⟩
        cases e with
        | inl d =>
          have hnc := d.2.1; simp only [isCycEdge, not_or] at hnc
          have hnl := d.2.2
          have hne_f : ∀ k : Fin 4, d.1 ≠ f k := fun k h => hnl ⟨k, h⟩
          simp [fHalf, L, hnc.1, hnc.2.1, hnc.2.2.1, hnc.2.2.2,
            hne_f 0, hne_f 1, hne_f 2, hne_f 3, d.2]
        | inr pb =>
          rcases pb with ⟨b'⟩
          cases b' <;> cases b
          · have hnc := hf_ne_cyc 0; simp only [isCycEdge, not_or] at hnc
            simp [fHalf, L, hnc.1, hnc.2.1, hnc.2.2.1, hnc.2.2.2, S01]
          · have hnc := hf_ne_cyc 1; simp only [isCycEdge, not_or] at hnc
            simp [fHalf, L, hnc.1, hnc.2.1, hnc.2.2.1, hnc.2.2.2, S01]
          · have hnc := hf_ne_cyc 2; simp only [isCycEdge, not_or] at hnc
            simp [fHalf, L, hnc.1, hnc.2.1, hnc.2.2.1, hnc.2.2.2, S23,
              show f 2 ≠ f 0 from fun h => by have := hf_inj h; omega,
              show f 2 ≠ f 1 from fun h => by have := hf_inj h; omega]
          · have hnc := hf_ne_cyc 3; simp only [isCycEdge, not_or] at hnc
            simp [fHalf, L, hnc.1, hnc.2.1, hnc.2.2.1, hnc.2.2.2, S23,
              show f 3 ≠ f 0 from fun h => by have := hf_inj h; omega,
              show f 3 ≠ f 1 from fun h => by have := hf_inj h; omega,
              show f 3 ≠ f 2 from fun h => by have := hf_inj h; omega]
      have hLc01 : L c01 = L01 := by dsimp only [L]; rw [ite_eq_left rfl]
      have hLc12 : L c12 = L12 := by dsimp only [L]; rw [ite_eq_right c01_12.symm, ite_eq_left rfl]
      have hLc23 : L c23 = L23 := by dsimp only [L]; rw [ite_eq_right c01_23.symm, ite_eq_right c12_23.symm, ite_eq_left rfl]
      have hLc30 : L c30 = L30 := by dsimp only [L]; rw [ite_eq_right c01_30.symm, ite_eq_right c12_30.symm, ite_eq_right c23_30.symm, ite_eq_left rfl]
      refine (G.hasFanRaspaud_iff_label).2 ⟨L, ?_, ?_⟩
      · intro e
        by_cases h1 : e = c01; · rw [h1, hLc01]; exact hL01
        by_cases h2 : e = c12; · rw [h2, hLc12]; exact hL12
        by_cases h3 : e = c23; · rw [h3, hLc23]; exact hL23
        by_cases h4 : e = c30; · rw [h4, hLc30]; exact hL30
        by_cases hl : isLeg e
        · obtain ⟨k, rfl⟩ := hl
          fin_cases k
          · have := hL_fHalf (Sum.inr (ULift.up false), false); simpa [fHalf] using this ▸ hNe' _
          · have := hL_fHalf (Sum.inr (ULift.up false), true); simpa [fHalf] using this ▸ hNe' _
          · have := hL_fHalf (Sum.inr (ULift.up true), false); simpa [fHalf] using this ▸ hNe' _
          · have := hL_fHalf (Sum.inr (ULift.up true), true); simpa [fHalf] using this ▸ hNe' _
        · have hed : isED e := ⟨by simp [isCycEdge, h1, h2, h3, h4], hl⟩
          have := hL_fHalf (Sum.inl ⟨e, hed⟩, false); simpa [fHalf] using this ▸ hNe' _
      · intro z i
        by_cases hz0 : z = u0
        · rw [hz0, G.label_card_eq_sum_three L u0 (fun h => c01_30 (congrArg Prod.fst h))
            (Ne.symm hf0_a) (Ne.symm hf0_b) hinc0 i, hLc01, hLc30]
          have hL0 : L h0.1 = S01 := by simpa [fHalf, f, mk4, S01] using hL_fHalf (Sum.inr (ULift.up false), false)
          rw [hL0]; have := hc0 i; omega
        by_cases hz1 : z = u1
        · rw [hz1, G.label_card_eq_sum_three L u1 (fun h => c01_12 (congrArg Prod.fst h))
            (Ne.symm hf1_a) (Ne.symm hf1_b) hinc1 i, hLc01, hLc12]
          have hL1 : L h1.1 = S01 := by simpa [fHalf, f, mk4, S01] using hL_fHalf (Sum.inr (ULift.up false), true)
          rw [hL1]; have := hc1 i; omega
        by_cases hz2 : z = u2
        · rw [hz2, G.label_card_eq_sum_three L u2 (fun h => c12_23 (congrArg Prod.fst h))
            (Ne.symm hf2_a) (Ne.symm hf2_b) hinc2 i, hLc12, hLc23]
          have hL2 : L h2.1 = S23 := by simpa [fHalf, f, mk4, S23] using hL_fHalf (Sum.inr (ULift.up true), false)
          rw [hL2]; have := hc2 i; omega
        by_cases hz3 : z = u3
        · rw [hz3, G.label_card_eq_sum_three L u3 (fun h => c23_30 (congrArg Prod.fst h))
            (Ne.symm hf3_a) (Ne.symm hf3_b) hinc3 i, hLc23, hLc30]
          have hL3 : L h3.1 = S23 := by simpa [fHalf, f, mk4, S23] using hL_fHalf (Sum.inr (ULift.up true), true)
          rw [hL3]; have := hc3 i; omega
        · have hnz : ¬ inC z := by simp [inC, hz0, hz1, hz2, hz3]
          rw [← hCov' ⟨z, hnz⟩ i]
          symm
          refine card_filter_eq_of_bij _ _ fHalf ?_ ?_ ?_
          · intro h ⟨hi, hend⟩
            exact ⟨by rwa [hL_fHalf h], (hfHalf_end h).symm.trans (congrArg Subtype.val hend)⟩
          · intro h₁ h₂ _ _ heq; exact hfHalf_inj heq
          · intro h ⟨hi, hend⟩
            obtain ⟨h', hh'⟩ := hfHalf_surj h (hend ▸ hnz)
            exact ⟨h', ⟨by rwa [← hL_fHalf h', hh'],
              Subtype.ext (by change (if h'.2 then snd' h'.1 else fst' h'.1).1 = z; rw [hfHalf_end h', hh', hend])⟩, hh'⟩
    have hcard : Fintype.card V' < Fintype.card V := by
      have h1 : Fintype.card D ≤ Fintype.card {w : V // w ≠ u0} :=
        Fintype.card_le_of_injective (fun w : D => (⟨w.1, fun h => w.2 (Or.inl h)⟩ : {w : V // w ≠ u0}))
          (fun _ _ h => Subtype.ext (congrArg (fun x : {w : V // w ≠ u0} => x.1) h))
      have h2 : Fintype.card {w : V // w ≠ u0} < Fintype.card V :=
        Fintype.card_subtype_lt (x := u0) (by simp)
      exact lt_of_le_of_lt h1 h2
    exact ⟨V', E', inferInstance, inferInstance, inferInstance, inferInstance, G',
      ⟨xD 0⟩, hConn', hB', hLift, hcard⟩

/-! ### Main L7 theorem -/

/-- L7: Any smallest nonempty connected bridgeless cubic multigraph with no Fan–Raspaud cover
(#99) is simple, triangle-free, and 4-cycle-free (girth at least 5). -/
theorem smallest_fanRaspaud_counterexample_girth_ge_5.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultigraph V E) (hG : G.IsFanRaspaudCounterexample)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (G' : CubicMultigraph V' E'), G'.IsFanRaspaudCounterexample →
        Fintype.card V ≤ Fintype.card V') :
    G.GirthAtLeast5 := by
  have hloop : G.IsLoopless := G.loopless_of_bridgeless hG.1 hG.2.2.1
  have hSimp : G.IsSimple := by
    refine ⟨hloop, fun e₁ e₂ he => ?_⟩
    by_contra hne
    obtain ⟨V', E', _, _, _, _, G', hG', hlt⟩ := G.digon_reduction hG hne he
    have := hmin V' E' G' hG'
    omega
  have hTF : G.IsTriangleFree := by
    intro u v w huv hvw hwu
    obtain ⟨V', E', _, _, _, _, G', hV', hConn', hB', hLift, hlt⟩ :=
      G.triangle_reduction hSimp hG.2.1 hG.2.2.1 huv hvw hwu
    have hNoFR' : ¬ G'.HasFanRaspaud := fun h => hG.2.2.2 (hLift h)
    have := hmin V' E' G' ⟨hV', hConn', hB', hNoFR'⟩
    omega
  have h4CF : G.IsFourCycleFree := by
    intro u0 u1 u2 u3 h01 h02 h03 h12 h13 h23 a01 a12 a23 a30
    obtain ⟨V', E', _, _, _, _, G', hV', hConn', hB', hLift, hlt⟩ :=
      G.fourCycle_reduction hSimp hTF hG.2.1 hG.2.2.1 h01 h02 h03 h12 h13 h23 a01 a12 a23 a30
    have hNoFR' : ¬ G'.HasFanRaspaud := fun h => hG.2.2.2 (hLift h)
    have := hmin V' E' G' ⟨hV', hConn', hB', hNoFR'⟩
    omega
  exact ⟨hSimp, hTF, h4CF⟩

end Defs

end CubicMultigraph

end Impossible
