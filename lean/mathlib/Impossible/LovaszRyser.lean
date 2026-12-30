module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Tactic.Ring

/-!
# Counterexamples to Lovász's strong form of Ryser's conjecture

A hypergraph is `r`-partite if its vertices can be divided into `r` parts so that every edge has
exactly one vertex in each part. Its matching number is the largest number of pairwise disjoint
edges. Lovász conjectured in 1975 that every `r`-partite hypergraph with at least one edge has a set
of `r - 1` vertices whose deletion reduces the matching number (arXiv 2506.21286, Conjecture 1).
Deleting a vertex deletes the edges that contain it. `LovaszStatement r` is the conjecture for one
`r`. This file proves that it is false for `r = 3, 4, 5, 6, 7` and `9`.

The case `r = 3` is a list of 13 edges on 15 vertices with matching number 3. For every pair of
vertices, three disjoint edges avoid the pair, and the kernel checks this.

The other cases come from one theorem, `IsLovaszSystem.isCounterexample`, with `m = r - 1`. For each
part `c` there is a group of `m` words `w c i`. The word `w c i` has a letter at every position
except `c`. Each word gives two edges, which have one of two special vertices at position `c`. The
words must satisfy four conditions:

1. two words of a group differ at every position;
2. a word is disjoint from exactly one word of each other group;
3. no three words of three groups are pairwise disjoint;
4. two disjoint words survive if one letter is deleted at each position except some `c₁`. This has
   to be checked only if no word outside group `c₁` has two of these letters.

By 1 to 3 the matching number is 2. Now delete a set `S` of at most `m` vertices. If a group keeps
two words and both its special vertices, two disjoint edges are left. So a set that lowers the
matching number needs `m - 1` letters outside position `c` for every group `c` whose special
vertices it avoids.

* With two or more special vertices in `S`, there are not enough letters.
* With one special vertex, at `c₀`, all letters in `S` are at position `c₀`. Then all words of group
  `c₀` survive, also a word of another group, and condition 2 gives two disjoint edges.
* With no special vertex, `S` has at most one letter at each position and none at some position.
  This is condition 4.
-/

@[expose] public section

namespace Impossible

namespace Lovasz

open Finset

/-! ### The conjecture -/

section Statement

variable {V : Type*}

/-- The vertices can be divided into `r` parts so that every edge has exactly one vertex in each. -/
def IsPartite (r : ℕ) (H : Finset (Finset V)) : Prop :=
  ∃ part : V → Fin r, ∀ e ∈ H, ∀ i, ∃! v, v ∈ e ∧ part v = i

/-- The edges in `M` are pairwise disjoint. -/
def IsMatching (M : Finset (Finset V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

open Classical in
/-- The matching number: the largest number of pairwise disjoint edges. -/
noncomputable def matchingNum (H : Finset (Finset V)) : ℕ :=
  (H.powerset.filter IsMatching).sup card

/-- Deleting the vertices in `S` keeps the edges that avoid `S`. -/
def deleteVerts [DecidableEq V] (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  H.filter fun e => Disjoint e S

end Statement

/-- Lovász's conjecture for `r`: every `r`-partite hypergraph with at least one edge has `r - 1`
vertices whose deletion reduces the matching number. -/
def LovaszStatement (r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)), H.Nonempty → IsPartite r H →
    ∃ S : Finset V, S.card = r - 1 ∧ matchingNum (deleteVerts H S) < matchingNum H

/-- `H` is an `r`-partite hypergraph with matching number `k ≥ 1`, and deleting at most `r - 1`
vertices never changes the matching number. -/
structure IsCounterexample {V : Type*} [DecidableEq V] (r k : ℕ) (H : Finset (Finset V)) :
    Prop where
  isPartite : IsPartite r H
  pos : 0 < k
  matchingNum_eq : matchingNum H = k
  matchingNum_deleteVerts : ∀ S : Finset V, S.card ≤ r - 1 → matchingNum (deleteVerts H S) = k

section Matchings

variable {V : Type*}

theorem card_le_matchingNum {H M : Finset (Finset V)} (hM : M ⊆ H) (h : IsMatching M) :
    M.card ≤ matchingNum H := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hM, h⟩)

theorem matchingNum_le {H : Finset (Finset V)} {k : ℕ}
    (h : ∀ M ⊆ H, IsMatching M → M.card ≤ k) : matchingNum H ≤ k := by
  classical
  refine Finset.sup_le fun M hM => ?_
  rw [mem_filter, mem_powerset] at hM
  exact h M hM.1 hM.2

/-- The matching number is the size of some matching, so it is a maximum. -/
theorem exists_isMatching_card_eq (H : Finset (Finset V)) :
    ∃ M ⊆ H, IsMatching M ∧ M.card = matchingNum H := by
  classical
  have hne : (H.powerset.filter IsMatching).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), by simp [IsMatching]⟩⟩
  obtain ⟨M, hM, h⟩ := exists_mem_eq_sup _ hne card
  rw [mem_filter, mem_powerset] at hM
  exact ⟨M, hM.1, hM.2, h.symm⟩

theorem matchingNum_mono {H K : Finset (Finset V)} (h : H ⊆ K) : matchingNum H ≤ matchingNum K :=
  matchingNum_le fun _ hM hm => card_le_matchingNum (hM.trans h) hm

variable [DecidableEq V]

/-- It is enough that no matching has more than `k` edges and that `k` disjoint edges survive every
deletion. -/
theorem IsCounterexample.of_survivors {r k : ℕ} {H : Finset (Finset V)} (hr : IsPartite r H)
    (hk : 0 < k) (le : ∀ M ⊆ H, IsMatching M → M.card ≤ k)
    (ge : ∀ S : Finset V, S.card ≤ r - 1 → ∃ M ⊆ deleteVerts H S, IsMatching M ∧ k ≤ M.card) :
    IsCounterexample r k H := by
  have key : ∀ S : Finset V, S.card ≤ r - 1 → k ≤ matchingNum (deleteVerts H S) := fun S hS =>
    let ⟨_, hM, hm, hc⟩ := ge S hS
    hc.trans (card_le_matchingNum hM hm)
  have sub : ∀ S, matchingNum (deleteVerts H S) ≤ matchingNum H := fun S =>
    matchingNum_mono (filter_subset _ _)
  have hle := matchingNum_le le
  exact ⟨hr, hk, hle.antisymm ((key ∅ (by simp)).trans (sub ∅)),
    fun S hS => ((sub S).trans hle).antisymm (key S hS)⟩

theorem IsCounterexample.not_lovaszStatement {V : Type} [Fintype V] [DecidableEq V] {r k : ℕ}
    {H : Finset (Finset V)} (h : IsCounterexample r k H) : ¬ LovaszStatement r := by
  intro hL
  have hne : H.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    have h0 : matchingNum (∅ : Finset (Finset V)) ≤ 0 := matchingNum_le fun M hM _ => by
      simp [subset_empty.1 hM]
    have := h.pos
    have := h.matchingNum_eq
    omega
  obtain ⟨S, hS, hlt⟩ := hL V H hne h.isPartite
  rw [h.matchingNum_deleteVerts S hS.le, h.matchingNum_eq] at hlt
  exact lt_irrefl _ hlt

end Matchings

/-! ### Edges as words -/

section Words

variable {r : ℕ} {L : Type*} [DecidableEq L]

/-- The edge with the vertex `(i, f i)` in each part `i`. -/
def wordEdge (f : Fin r → L) : Finset (Fin r × L) :=
  univ.image fun i => (i, f i)

theorem mem_wordEdge {f : Fin r → L} {v : Fin r × L} :
    v ∈ wordEdge f ↔ f v.1 = v.2 := by
  simp only [wordEdge, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; rfl
  · intro h; exact ⟨v.1, Prod.ext rfl h⟩

theorem wordEdge_injective : Function.Injective (wordEdge (r := r) (L := L)) := by
  intro f g h
  funext i
  have : (i, f i) ∈ wordEdge g := h ▸ mem_wordEdge.2 rfl
  exact (mem_wordEdge.1 this).symm

theorem disjoint_wordEdge {f g : Fin r → L} :
    Disjoint (wordEdge f) (wordEdge g) ↔ ∀ i, f i ≠ g i := by
  rw [disjoint_left]
  constructor
  · intro h i e
    exact h (a := (i, f i)) (mem_wordEdge.2 rfl) (mem_wordEdge.2 e.symm)
  · intro h v hv hw
    exact h v.1 ((mem_wordEdge.1 hv).trans (mem_wordEdge.1 hw).symm)

theorem disjoint_wordEdge_left {f : Fin r → L} {S : Finset (Fin r × L)} :
    Disjoint (wordEdge f) S ↔ ∀ i, (i, f i) ∉ S := by
  rw [disjoint_left]
  constructor
  · intro h i
    exact h (mem_wordEdge.2 rfl)
  · rintro h ⟨i, a⟩ hv
    obtain rfl : f i = a := mem_wordEdge.1 hv
    exact h i

/-- Hypergraphs whose edges are given by words are `r`-partite. The parts are the positions. -/
theorem isPartite_wordEdge {H : Finset (Finset (Fin r × L))} (h : ∀ e ∈ H, ∃ f, wordEdge f = e) :
    IsPartite r H := by
  refine ⟨Prod.fst, fun e he i => ?_⟩
  obtain ⟨f, rfl⟩ := h e he
  refine ⟨(i, f i), ⟨mem_wordEdge.2 rfl, rfl⟩, ?_⟩
  rintro ⟨j, a⟩ ⟨hv, rfl⟩
  exact Prod.ext rfl (mem_wordEdge.1 hv).symm

end Words

/-! ### The general construction -/

section System

variable {m : ℕ}

/-- `w c i` and `w d j` differ at every position except `c` and `d`. -/
def Apart (w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m) (c : Fin (m + 1)) (i : Fin m)
    (d : Fin (m + 1)) (j : Fin m) : Prop :=
  ∀ e, e ≠ c → e ≠ d → w c i e ≠ w d j e

/-- `w c i` survives if the letter `x e` is deleted at every position `e` except `c₁`. -/
def Survives (w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m) (c₁ : Fin (m + 1))
    (x : Fin (m + 1) → Fin m) (c : Fin (m + 1)) (i : Fin m) : Prop :=
  ∀ e, e ≠ c → e ≠ c₁ → w c i e ≠ x e

/-- The four conditions on the words. Position `c` of `w c i` is not used. -/
structure IsLovaszSystem (w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m) : Prop where
  /-- Two words of a group differ at every position. -/
  sameGroup : ∀ c i j, i ≠ j → Apart w c i c j
  /-- A word is disjoint from exactly one word of each other group. -/
  partner : ∀ c d, c ≠ d → ∀ i, ∃! j, Apart w c i d j
  /-- No three words of three groups are pairwise disjoint. -/
  noTriple : ∀ b c d, b ≠ c → b ≠ d → c ≠ d → ∀ i j k,
    Apart w b i c j → Apart w b i d k → ¬ Apart w c j d k
  /-- Two disjoint words survive the deletion of one letter at each position except `c₁`, if no word
  of a group other than `c₁` contains two of these letters. -/
  transversal : ∀ c₁ x,
    (∀ c d e, c ≠ c₁ → d ≠ c₁ → e ≠ c₁ → d ≠ c → e ≠ c → d ≠ e → ∀ i,
      w c i d = x d → w c i e ≠ x e) →
    ∃ c i d j, Survives w c₁ x c i ∧ Survives w c₁ x d j ∧ Apart w c i d j

/-- The word `w c i` with the special letter `a` at position `c`. -/
def label (w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m) (p : Fin (m + 1) × Bool × Fin m)
    (e : Fin (m + 1)) : Bool ⊕ Fin m :=
  if e = p.1 then .inl p.2.1 else .inr (w p.1 p.2.2 e)

/-- The hypergraph on `(m + 1) * (m + 2)` vertices with two edges for each word. -/
def system (w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m) :
    Finset (Finset (Fin (m + 1) × (Bool ⊕ Fin m))) :=
  univ.image fun p => wordEdge (label w p)

variable {w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m}

theorem Apart.symm {c d : Fin (m + 1)} {i j : Fin m} (h : Apart w c i d j) : Apart w d j c i :=
  fun e hd hc he => h e hc hd he.symm

theorem label_ne_iff {p q : Fin (m + 1) × Bool × Fin m} :
    (∀ e, label w p e ≠ label w q e) ↔
      Apart w p.1 p.2.2 q.1 q.2.2 ∧ (p.1 = q.1 → p.2.1 ≠ q.2.1) := by
  constructor
  · intro h
    refine ⟨fun e hp hq he => h e (by simp [label, hp, hq, he]), fun hpq ha => h p.1 ?_⟩
    simp [label, ← hpq, ha]
  · rintro ⟨h, ha⟩ e he
    unfold label at he
    split_ifs at he with h1 h2 h2
    · exact ha (h1.symm.trans h2) (Sum.inl.inj he)
    · exact h e h1 h2 (Sum.inr.inj he)

theorem mem_system {e : Finset (Fin (m + 1) × (Bool ⊕ Fin m))} :
    e ∈ system w ↔ ∃ p, wordEdge (label w p) = e := by
  simp [system]

theorem card_vertices : Fintype.card (Fin (m + 1) × (Bool ⊕ Fin m)) = (m + 1) * (m + 2) := by
  simp [Nat.add_comm]

namespace IsLovaszSystem

/-- The words of a group are different, so there are `2 * m * (m + 1)` edges. -/
theorem card_system (h : IsLovaszSystem w) (hm : 2 ≤ m) : (system w).card = (m + 1) * (2 * m) := by
  rw [system, card_image_of_injective]
  · simp
  · intro p q hpq
    have hl := fun e => congrFun (wordEdge_injective hpq) e
    have h1 : p.1 = q.1 := by
      by_contra hne
      have := hl p.1
      simp [label, hne] at this
    have h2 : p.2.1 = q.2.1 := by
      have := hl p.1
      simpa [label, h1] using this
    refine Prod.ext h1 (Prod.ext h2 ?_)
    by_contra hne
    have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨e, he⟩ := exists_ne p.1
    have hle := hl e
    simp only [label, h1 ▸ he, ite_false, Sum.inr.injEq, h1] at hle
    exact h.sameGroup q.1 _ _ hne e (h1 ▸ he) (h1 ▸ he) hle

theorem matching_le (h : IsLovaszSystem w) (M : Finset (Finset (Fin (m + 1) × (Bool ⊕ Fin m))))
    (hM : M ⊆ system w) (hm : IsMatching M) : M.card ≤ 2 := by
  by_contra hc
  obtain ⟨e, he, f, hf, g, hg, hef, heg, hfg⟩ := two_lt_card.1 (not_le.1 hc)
  have key : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ p q, wordEdge (label w p) = e → wordEdge (label w q) = f →
      Apart w p.1 p.2.2 q.1 q.2.2 ∧ (p.1 = q.1 → p.2.1 ≠ q.2.1) := by
    rintro e he f hf hne p q rfl rfl
    exact label_ne_iff.1 (disjoint_wordEdge.1 (hm _ he _ hf hne))
  obtain ⟨p, hp⟩ := mem_system.1 (hM he)
  obtain ⟨q, hq⟩ := mem_system.1 (hM hf)
  obtain ⟨s, hs⟩ := mem_system.1 (hM hg)
  have pq := key e he f hf hef p q hp hq
  have ps := key e he g hg heg p s hp hs
  have qs := key f hf g hg hfg q s hq hs
  -- Two edges of a group and one of another group contradict condition 2.
  have two : ∀ p q s : Fin (m + 1) × Bool × Fin m, p.1 = q.1 → p.1 ≠ s.1 →
      Apart w p.1 p.2.2 q.1 q.2.2 → Apart w p.1 p.2.2 s.1 s.2.2 → Apart w q.1 q.2.2 s.1 s.2.2 →
      False := by
    rintro ⟨c, a, i⟩ ⟨d, b, j⟩ ⟨e, t, k⟩ hcd hce h1 h2 h3
    dsimp only at *
    subst hcd
    have hij : i = j := (h.partner e c hce.symm k).unique h2.symm h3.symm
    subst hij
    have : ∃ x, x ≠ c ∧ x ≠ c := ⟨e, hce.symm, hce.symm⟩
    obtain ⟨x, hx, -⟩ := this
    exact h1 x hx hx rfl
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.1 = s.1
    · have a1 := pq.2 h1
      have a2 := ps.2 h2
      have a3 := qs.2 (h1.symm.trans h2)
      cases hx : p.2.1 <;> cases hy : q.2.1 <;> cases hz : s.2.1 <;> simp_all
    · exact two p q s h1 h2 pq.1 ps.1 qs.1
  · by_cases h2 : p.1 = s.1
    · exact two p s q h2 h1 ps.1 pq.1 qs.1.symm
    · by_cases h3 : q.1 = s.1
      · exact two q s p h3 (Ne.symm h1) qs.1 pq.1.symm ps.1.symm
      · exact h.noTriple _ _ _ h1 h2 h3 _ _ _ pq.1 ps.1 qs.1

/-- If at most `k` letters outside position `c` are deleted, at most `k` words of group `c` are
lost. -/
theorem card_lost_le (h : IsLovaszSystem w) (c : Fin (m + 1))
    (S : Finset (Fin (m + 1) × (Bool ⊕ Fin m))) :
    (univ.filter fun i => ∃ e, e ≠ c ∧ (e, Sum.inr (w c i e)) ∈ S).card ≤
      (S.filter fun v => v.1 ≠ c ∧ v.2.isRight).card := by
  classical
  have hex : ∀ i : Fin m, ∃ e, (∃ e, e ≠ c ∧ (e, Sum.inr (w c i e)) ∈ S) →
      e ≠ c ∧ (e, Sum.inr (w c i e)) ∈ S := fun i => by
    by_cases hi : ∃ e, e ≠ c ∧ (e, Sum.inr (w c i e)) ∈ S
    · exact hi.imp fun e he _ => he
    · exact ⟨c, fun h => absurd h hi⟩
  choose f hf using hex
  refine card_le_card_of_injOn (fun i => (f i, Sum.inr (w c i (f i)))) ?_ ?_
  · intro i hi
    have := hf i (by simpa using hi)
    simp [this]
  · intro i hi j _ hij
    have hi := hf i (by simpa using hi)
    simp only [Prod.mk.injEq, Sum.inr.injEq] at hij
    by_contra hne
    exact h.sameGroup c i j hne (f i) hi.1 hi.1 (by rw [hij.2, ← hij.1])

/-- Two disjoint edges avoid `S`. -/
def HasPair (w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m)
    (S : Finset (Fin (m + 1) × (Bool ⊕ Fin m))) : Prop :=
  ∃ p q, (∀ e, (e, label w p e) ∉ S) ∧ (∀ e, (e, label w q e) ∉ S) ∧ ∀ e, label w p e ≠ label w q e

/-- A group that keeps both special vertices and two words has two disjoint edges left. -/
theorem le_card_letters (h : IsLovaszSystem w) {S : Finset (Fin (m + 1) × (Bool ⊕ Fin m))}
    (hS : ¬ HasPair w S) (c : Fin (m + 1)) (hc : ∀ a, (c, Sum.inl a) ∉ S) :
    m ≤ (S.filter fun v => v.1 ≠ c ∧ v.2.isRight).card + 1 := by
  have hle := h.card_lost_le c S
  by_contra hlt
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun i => ∃ e, e ≠ c ∧ (e, Sum.inr (w c i e)) ∈ S)
  rw [card_univ, Fintype.card_fin] at hcard
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1
    (show 1 < (univ.filter fun i => ¬ ∃ e, e ≠ c ∧ (e, Sum.inr (w c i e)) ∈ S).card by omega)
  simp only [mem_filter, mem_univ, true_and, not_exists, not_and] at hi hj
  refine hS ⟨(c, false, i), (c, true, j), fun e => ?_, fun e => ?_,
    label_ne_iff.2 ⟨h.sameGroup c i j hij, by simp⟩⟩
  · by_cases he : e = c
    · subst he; simpa [label] using hc false
    · simpa [label, he] using hi e he
  · by_cases he : e = c
    · subst he; simpa [label] using hc true
    · simpa [label, he] using hj e he

/-- The case without special vertices: one letter is deleted at each position except `c₁`. -/
theorem hasPair_transversal (h : IsLovaszSystem w) {S : Finset (Fin (m + 1) × (Bool ⊕ Fin m))}
    (c₁ : Fin (m + 1)) (x : Fin (m + 1) → Fin m) (hS : ∀ v ∈ S, v.1 ≠ c₁ ∧ v.2 = Sum.inr (x v.1)) :
    HasPair w S := by
  classical
  -- The set of all letters `x e` is only larger.
  let T : Finset (Fin (m + 1) × (Bool ⊕ Fin m)) :=
    (univ.erase c₁).image fun e => (e, Sum.inr (x e))
  have memT : ∀ v, v ∈ T ↔ v.1 ≠ c₁ ∧ v.2 = Sum.inr (x v.1) := by
    rintro ⟨e, b⟩
    simp only [T, mem_image, mem_erase, mem_univ, and_true, Prod.mk.injEq]
    constructor
    · rintro ⟨d, hd, rfl, rfl⟩; exact ⟨hd, rfl⟩
    · rintro ⟨hd, hb⟩; exact ⟨e, hd, rfl, hb.symm⟩
  have hST : S ⊆ T := fun v hv => (memT v).2 (hS v hv)
  suffices HasPair w T by
    obtain ⟨p, q, hp, hq, hpq⟩ := this
    exact ⟨p, q, fun e he => hp e (hST he), fun e he => hq e (hST he), hpq⟩
  by_contra hT
  have special : ∀ c a, (c, Sum.inl a) ∉ T := fun c a hc => by simpa using ((memT _).1 hc).2
  -- By counting, every deleted letter costs group `c` a different word.
  have free : ∀ c d e, c ≠ c₁ → d ≠ c₁ → e ≠ c₁ → d ≠ c → e ≠ c → d ≠ e → ∀ i,
      w c i d = x d → w c i e ≠ x e := by
    intro c d e hc hd he hdc hec hde i hi hi'
    -- Without `(e, x e)` the group loses the same words.
    have hle := h.card_lost_le c (T.erase (e, Sum.inr (x e)))
    have hlost : (univ.filter fun i => ∃ e, e ≠ c ∧ (e, Sum.inr (w c i e)) ∈ T) ⊆
        univ.filter fun j => ∃ e', e' ≠ c ∧
          (e', Sum.inr (w c j e')) ∈ T.erase (e, Sum.inr (x e)) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      obtain ⟨e', he', hj⟩ := hj
      by_cases hee : e' = e
      · subst hee
        have hx : w c j e' = x e' := by simpa using ((memT _).1 hj).2
        have hij : i = j := by
          by_contra hne
          exact h.sameGroup c i j hne e' he' he' (hi'.trans hx.symm)
        subst hij
        exact ⟨d, hdc, mem_erase.2 ⟨by simp [hde], (memT _).2 ⟨hd, by simp [hi]⟩⟩⟩
      · exact ⟨e', he', mem_erase.2 ⟨by simp [hee], hj⟩⟩
    have hsub : (T.erase (e, Sum.inr (x e))).filter (fun v => v.1 ≠ c ∧ v.2.isRight) ⊆
        (((univ.erase c₁).erase c).erase e).image fun e => (e, Sum.inr (x e)) := by
      rintro ⟨e', b⟩ hv
      simp only [mem_filter, mem_erase, memT] at hv
      obtain ⟨⟨hne, hc₁, rfl⟩, hc', -⟩ := hv
      refine mem_image.2 ⟨e', ?_, rfl⟩
      simp only [mem_erase, mem_univ, and_true]
      exact ⟨fun h => hne (by rw [h]), hc', hc₁⟩
    have h1 := (card_le_card hsub).trans card_image_le
    rw [card_erase_of_mem (by simp [he, hec]), card_erase_of_mem (by simp [hc]),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
    have h2 := card_le_card hlost
    -- So two words survive.
    have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun i => ∃ e, e ≠ c ∧ (e, Sum.inr (w c i e)) ∈ T)
    rw [card_univ, Fintype.card_fin] at hcard
    have hm3 : 3 ≤ m + 1 := by
      have : ({c, d, e} : Finset (Fin (m + 1))).card = 3 := by
        rw [card_eq_three]; exact ⟨c, d, e, hdc.symm, hec.symm, hde, rfl⟩
      rw [← this]; simpa using card_le_univ ({c, d, e} : Finset (Fin (m + 1)))
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1
      (show 1 < (univ.filter fun i => ¬ ∃ e, e ≠ c ∧ (e, Sum.inr (w c i e)) ∈ T).card by omega)
    simp only [mem_filter, mem_univ, true_and, not_exists, not_and] at hi hj
    refine hT ⟨(c, false, i), (c, true, j), fun e => ?_, fun e => ?_,
      label_ne_iff.2 ⟨h.sameGroup c i j hij, by simp⟩⟩
    · by_cases he : e = c
      · subst he; simpa [label] using special e false
      · simpa [label, he] using hi e he
    · by_cases he : e = c
      · subst he; simpa [label] using special e true
      · simpa [label, he] using hj e he
  obtain ⟨c, i, d, j, hi, hj, hij⟩ := h.transversal c₁ x free
  have avoid : ∀ c a i, Survives w c₁ x c i → ∀ e, (e, label w (c, a, i) e) ∉ T := by
    intro c a i hi e he
    by_cases hec : e = c
    · subst hec; exact special e a (by simpa [label] using he)
    · have := (memT _).1 he
      exact hi e hec this.1 (by simpa [label, hec] using this.2)
  exact hT ⟨(c, false, i), (d, true, j), avoid c _ i hi, avoid d _ j hj,
    label_ne_iff.2 ⟨hij, by simp⟩⟩

theorem hasPair (h : IsLovaszSystem w) (hm : 2 ≤ m) (S : Finset (Fin (m + 1) × (Bool ⊕ Fin m)))
    (hS : S.card ≤ m) : HasPair w S := by
  classical
  by_contra hp
  have hsplit := card_filter_add_card_filter_not (s := S) (fun v => v.2.isRight = true)
  set R := S.filter fun v => v.2.isRight = true with hR
  set A := S.filter fun v => ¬ v.2.isRight = true with hA
  have memA : ∀ c a, (c, Sum.inl a) ∈ S → (c, Sum.inl a) ∈ A := fun c a h => by simp [hA, h]
  have letters : ∀ c, (S.filter fun v => v.1 ≠ c ∧ v.2.isRight) = R.filter fun v => v.1 ≠ c := by
    intro c; ext v; simp only [hR, mem_filter]; tauto
  have bound : ∀ c, (∀ a, (c, Sum.inl a) ∉ S) → m ≤ (R.filter fun v => v.1 ≠ c).card + 1 := by
    intro c hc
    rw [← letters]; exact h.le_card_letters hp c hc
  -- Some position has no vertex of a set of at most `m` vertices.
  have avoid : ∀ B : Finset (Fin (m + 1) × (Bool ⊕ Fin m)), B.card ≤ m →
      ∃ c, ∀ v ∈ B, v.1 ≠ c := by
    intro B hB
    have : (B.image Prod.fst).card < (univ : Finset (Fin (m + 1))).card := by
      rw [card_univ, Fintype.card_fin]; exact Nat.lt_succ_of_le (card_image_le.trans hB)
    obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card this
    exact ⟨c, fun v hv hvc => hc (mem_image.2 ⟨v, hv, hvc⟩)⟩
  rcases Nat.lt_or_ge 1 A.card with h2 | h1
  · -- At least two special vertices.
    obtain ⟨c, hc⟩ := avoid A (by omega)
    have := bound c fun a ha => hc _ (memA c a ha) rfl
    have := card_filter_le R fun v => v.1 ≠ c
    omega
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · -- No special vertex.
    have hA0 : ∀ c a, (c, Sum.inl a) ∉ S := fun c a ha => by
      have := memA c a ha
      rw [card_eq_zero.1 h0] at this
      simp at this
    have hRS : ∀ v ∈ S, v ∈ R := by
      rintro ⟨c, a | b⟩ hv
      · exact absurd hv (hA0 c a)
      · simp [hR, hv]
    obtain ⟨c₁, hc₁⟩ := avoid S hS
    have one : ∀ c b b', (c, Sum.inr b) ∈ S → (c, Sum.inr b') ∈ S → b = b' := by
      intro c b b' hb hb'
      by_contra hne
      have hb2 := bound c (hA0 c)
      have hcount := card_filter_add_card_filter_not (s := R) (fun v => v.1 ≠ c)
      have : 1 < (R.filter fun v => ¬ v.1 ≠ c).card :=
        one_lt_card.2 ⟨(c, Sum.inr b), by simp [hRS _ hb], (c, Sum.inr b'), by simp [hRS _ hb'],
          by simp [hne]⟩
      omega
    let x : Fin (m + 1) → Fin m := fun c =>
      if hx : ∃ b, (c, Sum.inr b) ∈ S then hx.choose else ⟨0, by omega⟩
    refine hp (h.hasPair_transversal c₁ x ?_)
    rintro ⟨c, a | b⟩ hv
    · exact absurd hv (hA0 c a)
    · refine ⟨hc₁ _ hv, ?_⟩
      have hx : ∃ b, (c, Sum.inr b) ∈ S := ⟨b, hv⟩
      simp only [x, hx, dite_eq_left]
      exact congrArg _ (one c _ _ hv hx.choose_spec)
  · -- One special vertex.
    obtain ⟨⟨c₀, s⟩, hA1⟩ := card_eq_one.1 (show A.card = 1 by omega)
    have hs : (c₀, s) ∈ A := by rw [hA1]; simp
    obtain ⟨a₀, rfl⟩ : ∃ a, s = Sum.inl a := by
      cases s with
      | inl a => exact ⟨a, rfl⟩
      | inr b => simp [hA] at hs
    have only : ∀ c a, (c, Sum.inl a) ∈ S → c = c₀ ∧ a = a₀ := fun c a ha => by
      have := memA c a ha
      rw [hA1] at this
      simpa using this
    -- All deleted letters are at position `c₀`.
    have atc₀ : ∀ e b, (e, Sum.inr b) ∈ S → e = c₀ := by
      intro e b hb
      by_contra hne
      have hb2 := bound e fun a ha => hne (only e a ha).1
      have hcount := card_filter_add_card_filter_not (s := R) (fun v => v.1 ≠ e)
      have : 0 < (R.filter fun v => ¬ v.1 ≠ e).card :=
        card_pos.2 ⟨(e, Sum.inr b), by simp [hR, hb]⟩
      omega
    have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨c, hc⟩ := exists_ne c₀
    -- A word of group `c` survives.
    have hlost := h.card_lost_le c S
    rw [letters] at hlost
    have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun i => ∃ e, e ≠ c ∧ (e, Sum.inr (w c i e)) ∈ S)
    rw [card_univ, Fintype.card_fin] at hcard
    have := card_filter_le R fun v => v.1 ≠ c
    obtain ⟨j, hj⟩ := card_pos.1
      (show 0 < (univ.filter fun i => ¬ ∃ e, e ≠ c ∧ (e, Sum.inr (w c i e)) ∈ S).card by omega)
    simp only [mem_filter, mem_univ, true_and, not_exists, not_and] at hj
    obtain ⟨i, hi, -⟩ := h.partner c c₀ hc j
    refine hp ⟨(c, false, j), (c₀, !a₀, i), fun e he => ?_, fun e he => ?_,
      label_ne_iff.2 ⟨hi, fun h => absurd h hc⟩⟩
    · by_cases hec : e = c
      · subst hec
        exact hc (only e _ (by simpa [label] using he)).1
      · exact hj e hec (by simpa [label, hec] using he)
    · by_cases hec : e = c₀
      · subst hec
        have := (only e _ (by simpa [label] using he)).2
        simp at this
      · exact hec (atc₀ e (w c₀ i e) (by simpa [label, hec] using he))

/-- **The general theorem.** Words with the four conditions give a hypergraph with `m + 1` parts and
matching number 2 that keeps its matching number whenever `m` vertices are deleted. -/
theorem isCounterexample (h : IsLovaszSystem w) (hm : 2 ≤ m) :
    IsCounterexample (m + 1) 2 (system w) := by
  refine .of_survivors (isPartite_wordEdge fun e he => ?_) two_pos h.matching_le fun S hS => ?_
  · obtain ⟨p, hp⟩ := mem_system.1 he
    exact ⟨_, hp⟩
  · obtain ⟨p, q, hp, hq, hpq⟩ := h.hasPair hm S hS
    have hd : Disjoint (wordEdge (label w p)) (wordEdge (label w q)) := disjoint_wordEdge.2 hpq
    refine ⟨{wordEdge (label w p), wordEdge (label w q)}, ?_, ?_, ?_⟩
    · intro e he
      rw [mem_insert, mem_singleton] at he
      rw [deleteVerts, mem_filter]
      rcases he with rfl | rfl
      · exact ⟨mem_system.2 ⟨p, rfl⟩, disjoint_wordEdge_left.2 hp⟩
      · exact ⟨mem_system.2 ⟨q, rfl⟩, disjoint_wordEdge_left.2 hq⟩
    · intro e he f hf hne
      rw [mem_insert, mem_singleton] at he hf
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · exact absurd rfl hne
      · exact hd
      · exact hd.symm
      · exact absurd rfl hne
    · rw [card_pair]
      intro he
      exact hpq 0 (congrFun (wordEdge_injective he) 0)

/-- The general theorem with the size of the hypergraph. -/
theorem exists_isCounterexample (h : IsLovaszSystem w) (hm : 2 ≤ m) :
    ∃ H : Finset (Finset (Fin (m + 1) × (Bool ⊕ Fin m))), IsCounterexample (m + 1) 2 H ∧
      Fintype.card (Fin (m + 1) × (Bool ⊕ Fin m)) = (m + 1) * (m + 2) ∧
      H.card = 2 * (m + 1) * m :=
  ⟨system w, h.isCounterexample hm, card_vertices, by rw [h.card_system hm]; ring⟩

end IsLovaszSystem

end System

/-! ### Checking the four conditions -/

section Check

variable {m : ℕ}

instance (w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m) (c : Fin (m + 1)) (i : Fin m)
    (d : Fin (m + 1)) (j : Fin m) : Decidable (Apart w c i d j) :=
  inferInstanceAs (Decidable (∀ e, e ≠ c → e ≠ d → w c i e ≠ w d j e))

/-- A word of a group other than `c₁` has the letter `v` at position `d` and `u` at position `e`. -/
def clash (w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m) (c₁ d : Fin (m + 1)) (v : Fin m)
    (e : Fin (m + 1)) (u : Fin m) : Prop :=
  d ≠ e ∧ ∃ c, c ≠ c₁ ∧ d ≠ c ∧ e ≠ c ∧ ∃ i, w c i d = v ∧ w c i e = u

instance (w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m) (c₁ d : Fin (m + 1)) (v : Fin m)
    (e : Fin (m + 1)) (u : Fin m) : Decidable (clash w c₁ d v e u) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The words that survive if the letters in `acc` are deleted. -/
def survivors (w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m) (acc : List (Fin (m + 1) × Fin m)) :
    List (Fin (m + 1) × Fin m) :=
  (List.finRange (m + 1)).flatMap fun c => ((List.finRange m).filter fun i =>
    acc.all fun q => q.1 = c ∨ w c i q.1 ≠ q.2).map fun i => (c, i)

/-- Tries all letters at the positions in the list, except where two letters clash, and looks for
two disjoint survivors at the end. -/
def search (w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m) (c₁ : Fin (m + 1)) :
    List (Fin (m + 1)) → List (Fin (m + 1) × Fin m) → Bool
  | [], acc => (survivors w acc).any fun p => (survivors w acc).any fun q => Apart w p.1 p.2 q.1 q.2
  | d :: ds, acc => (List.finRange m).all fun v =>
      (acc.any fun q => clash w c₁ d v q.1 q.2) || search w c₁ ds ((d, v) :: acc)

theorem search_sound {w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m} {c₁ : Fin (m + 1)}
    {x : Fin (m + 1) → Fin m}
    (free : ∀ c d e, c ≠ c₁ → d ≠ c₁ → e ≠ c₁ → d ≠ c → e ≠ c → d ≠ e → ∀ i,
      w c i d = x d → w c i e ≠ x e) :
    ∀ (ds : List (Fin (m + 1))) (acc : List (Fin (m + 1) × Fin m)), search w c₁ ds acc = true →
      (∀ d ∈ ds, d ≠ c₁) → (∀ q ∈ acc, q.1 ≠ c₁ ∧ q.2 = x q.1) →
      (∀ e, e ≠ c₁ → e ∈ ds ∨ (e, x e) ∈ acc) →
      ∃ c i d j, Survives w c₁ x c i ∧ Survives w c₁ x d j ∧ Apart w c i d j
  | [], acc, h, _, _, hall => by
    have surv : ∀ p ∈ survivors w acc, Survives w c₁ x p.1 p.2 := by
      rintro ⟨c, i⟩ hp e hec hec₁
      simp only [survivors, List.mem_flatMap, List.mem_map, List.mem_filter, List.all_eq_true,
        decide_eq_true_eq, Prod.mk.injEq] at hp
      obtain ⟨_, -, _, ⟨-, hi⟩, rfl, rfl⟩ := hp
      have := (hall e hec₁).resolve_left (by simp)
      exact (hi _ this).resolve_left hec
    simp only [search, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨p, hp, q, hq, hpq⟩ := h
    exact ⟨p.1, p.2, q.1, q.2, surv p hp, surv q hq, hpq⟩
  | d :: ds, acc, h, hds, hacc, hall => by
    simp only [search, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
      decide_eq_true_eq] at h
    have hd := hds d (by simp)
    rcases h (x d) (List.mem_finRange _) with ⟨q, hq, hde, c, hc, hdc, hec, i, hi, hi'⟩ | h
    · exact absurd (hi'.trans (hacc q hq).2) (free c d q.1 hc hd (hacc q hq).1 hdc hec hde i hi)
    · refine search_sound free ds _ h (fun e he => hds e (by simp [he])) ?_ ?_
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨hd, rfl⟩
        · exact hacc q hq
      · intro e he
        rcases hall e he with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr (by simp)
          · exact .inl h
        · exact .inr (by simp [h])

/-- The four conditions in a form that is quick to check. -/
theorem IsLovaszSystem.of_check {w : Fin (m + 1) → Fin m → Fin (m + 1) → Fin m}
    (h1 : ∀ c i j, i ≠ j → Apart w c i c j)
    (h2 : ∀ c d, c ≠ d → ∀ i, ∃ j, Apart w c i d j ∧ ∀ k, Apart w c i d k → k = j)
    (h3 : ∀ b c, b ≠ c → ∀ i j, Apart w b i c j → ∀ d, b ≠ d → c ≠ d → ∀ k,
      Apart w b i d k → ¬ Apart w c j d k)
    (h4 : ∀ c₁, search w c₁ ((List.finRange (m + 1)).filter (· ≠ c₁)) [] = true) :
    IsLovaszSystem w where
  sameGroup := h1
  partner := h2
  noTriple b c d hbc hbd hcd i j k hij := h3 b c hbc i j hij d hbd hcd k
  transversal c₁ x free := search_sound free _ _ (h4 c₁) (by simp) (by simp) (by simp)

/-- Reads the words from a table. Row `c` has the words of group `c`. The decimal digits of a number
are the letters at the positions from left to right, and the digit at position `c` is not used. -/
def ofTable (m : ℕ) [NeZero m] (t : List (List ℕ)) (c : Fin (m + 1)) (i : Fin m)
    (e : Fin (m + 1)) : Fin m :=
  Fin.ofNat m ((t.getD c []).getD i 0 / 10 ^ (m - e) % 10)

end Check

/-! ### The case `r = 3` -/

/-- The 13 edges. The three digits of a number are the vertices in the three parts. -/
def edgesThree : List ℕ := [220, 022, 202, 430, 043, 304, 231, 123, 312, 441, 144, 414, 333]

/-- Edge `i` as a word. -/
def wordThree (i : Fin 13) (e : Fin 3) : Fin 5 :=
  Fin.ofNat 5 (edgesThree.getD i 0 / 10 ^ (2 - e : ℕ) % 10)

/-- The hypergraph on 15 vertices. -/
def hypergraphThree : Finset (Finset (Fin 3 × Fin 5)) :=
  univ.image fun i => wordEdge (wordThree i)

theorem mem_hypergraphThree {e : Finset (Fin 3 × Fin 5)} :
    e ∈ hypergraphThree ↔ ∃ i, wordEdge (wordThree i) = e := by
  simp [hypergraphThree]

/-- Edges `i` and `j` are disjoint. -/
def DisjointThree (i j : Fin 13) : Prop := ∀ e, wordThree i e ≠ wordThree j e

instance (i j : Fin 13) : Decidable (DisjointThree i j) :=
  inferInstanceAs (Decidable (∀ e, wordThree i e ≠ wordThree j e))

theorem no_four_disjoint : ∀ i j, DisjointThree i j → ∀ k, DisjointThree i k → DisjointThree j k →
    ∀ l, DisjointThree i l → DisjointThree j l → ¬ DisjointThree k l := by
  decide +kernel

/-- Three disjoint edges avoid any two vertices. -/
theorem three_disjoint : ∀ u v : Fin 3 × Fin 5,
    ∃ i, (∀ e, (e, wordThree i e) ≠ u ∧ (e, wordThree i e) ≠ v) ∧
    ∃ j, (∀ e, (e, wordThree j e) ≠ u ∧ (e, wordThree j e) ≠ v) ∧ DisjointThree i j ∧
    ∃ k, (∀ e, (e, wordThree k e) ≠ u ∧ (e, wordThree k e) ≠ v) ∧ DisjointThree i k ∧
      DisjointThree j k := by
  decide +kernel

/-- Three parts of 5 vertices, 13 edges, matching number 3. -/
theorem isCounterexample_three : IsCounterexample 3 3 hypergraphThree := by
  refine .of_survivors (isPartite_wordEdge fun e he => ?_) three_pos (fun M hM hm => ?_)
    fun S hS => ?_
  · obtain ⟨i, hi⟩ := mem_hypergraphThree.1 he
    exact ⟨_, hi⟩
  · by_contra hc
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
      three_lt_card.1 (not_le.1 hc)
    obtain ⟨i, rfl⟩ := mem_hypergraphThree.1 (hM ha)
    obtain ⟨j, rfl⟩ := mem_hypergraphThree.1 (hM hb)
    obtain ⟨k, rfl⟩ := mem_hypergraphThree.1 (hM hc)
    obtain ⟨l, rfl⟩ := mem_hypergraphThree.1 (hM hd)
    exact no_four_disjoint i j (disjoint_wordEdge.1 (hm _ ha _ hb hab))
      k (disjoint_wordEdge.1 (hm _ ha _ hc hac)) (disjoint_wordEdge.1 (hm _ hb _ hc hbc))
      l (disjoint_wordEdge.1 (hm _ ha _ hd had)) (disjoint_wordEdge.1 (hm _ hb _ hd hbd))
      (disjoint_wordEdge.1 (hm _ hc _ hd hcd))
  · obtain ⟨T, hST, hT⟩ := exists_superset_card_eq (s := S) (n := 2) hS (by simp)
    obtain ⟨u, v, -, rfl⟩ := card_eq_two.1 hT
    obtain ⟨i, hi, j, hj, hij, k, hk, hik, hjk⟩ := three_disjoint u v
    have mem : ∀ i, (∀ e, (e, wordThree i e) ≠ u ∧ (e, wordThree i e) ≠ v) →
        wordEdge (wordThree i) ∈ deleteVerts hypergraphThree S := by
      intro i hi
      refine mem_filter.2 ⟨mem_hypergraphThree.2 ⟨i, rfl⟩, disjoint_wordEdge_left.2 fun e he => ?_⟩
      have := hST he
      simp only [mem_insert, mem_singleton] at this
      exact this.elim (hi e).1 (hi e).2
    have ne : ∀ {i j}, DisjointThree i j →
        wordEdge (wordThree i) ≠ wordEdge (wordThree j) := fun h he =>
      h 0 (congrFun (wordEdge_injective he) 0)
    refine ⟨{wordEdge (wordThree i), wordEdge (wordThree j), wordEdge (wordThree k)}, ?_, ?_, ?_⟩
    · simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem i hi, mem j hj, mem k hk⟩
    · have dij := disjoint_wordEdge.2 hij
      have dik := disjoint_wordEdge.2 hik
      have djk := disjoint_wordEdge.2 hjk
      intro e he f hf hne
      simp only [mem_insert, mem_singleton] at he hf
      rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | assumption | (apply Disjoint.symm; assumption)
    · rw [card_eq_three.2 ⟨_, _, _, ne hij, ne hik, ne hjk, rfl⟩]

/-! ### The cases `r = 4, 5, 6, 7, 9` -/

/-- The words for `r = 4`. -/
def tableFour : List (List ℕ) := [
  [0001, 0112, 0220],
  [1000, 2011, 0022],
  [0100, 1201, 2002],
  [0010, 1120, 2200]]

theorem isLovaszSystem_four : IsLovaszSystem (ofTable 3 tableFour) :=
  .of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The words for `r = 5`. -/
def tableFive : List (List ℕ) := [
  [00021, 01132, 02203, 03310],
  [10002, 20113, 30220, 00331],
  [21000, 32011, 03022, 10033],
  [02100, 13201, 20302, 31003],
  [00210, 11320, 22030, 33100]]

theorem isLovaszSystem_five : IsLovaszSystem (ofTable 4 tableFive) :=
  .of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The words for `r = 6`. -/
def tableSix : List (List ℕ) := [
  [000131, 011242, 022303, 033414, 044020],
  [100013, 201124, 302230, 403341, 004402],
  [310001, 420112, 030223, 140334, 200440],
  [131000, 242011, 303022, 414033, 020044],
  [013100, 124201, 230302, 341403, 402004],
  [001310, 112420, 223030, 334140, 440200]]

theorem isLovaszSystem_six : IsLovaszSystem (ofTable 5 tableSix) :=
  .of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The words for `r = 7`. -/
def tableSeven : List (List ℕ) := [
  [0001025, 0114303, 0233240, 0350534, 0445412, 0522151],
  [5000102, 3011430, 0023324, 4035053, 2044541, 1052215],
  [2500010, 0301143, 4002332, 3403505, 1204454, 5105221],
  [0250001, 3030114, 2400233, 5340350, 4120445, 1510522],
  [1025000, 4303011, 3240023, 0534035, 5412044, 2151052],
  [0102500, 1430301, 3324002, 5053403, 4541204, 2215105],
  [0010250, 1143030, 2332400, 3505340, 4454120, 5221510]]

theorem isLovaszSystem_seven : IsLovaszSystem (ofTable 6 tableSeven) :=
  .of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The words for `r = 9`. -/
def tableNine : List (List ℕ) := [
  [002011043, 016325331, 020277265, 037442476, 045154122, 051660614, 063736700, 074503557],
  [200101304, 601532133, 002727526, 703244647, 504415212, 105066461, 306673070, 407350755],
  [020110430, 160253313, 200772652, 370424764, 450541221, 510606146, 630367007, 740035575],
  [043002011, 331016325, 265020277, 476037442, 122045154, 614051660, 700063736, 557074503],
  [304200101, 133601532, 526002727, 647703244, 212504415, 461105066, 070306673, 755407350],
  [430020110, 313160253, 652200772, 764370424, 221450541, 146510606, 007630367, 575740035],
  [011043002, 325331016, 277265020, 442476037, 154122045, 660614051, 736700063, 503557074],
  [101304200, 532133601, 727526002, 244647703, 415212504, 066461105, 673070306, 350755407],
  [110430020, 253313160, 772652200, 424764370, 541221450, 606146510, 367007630, 035575740]]

theorem isLovaszSystem_nine : IsLovaszSystem (ofTable 8 tableNine) :=
  .of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### The theorems -/

/-- Lovász's conjecture is false for `r = 3`. -/
theorem not_lovaszStatement_three : ¬ LovaszStatement 3 :=
  isCounterexample_three.not_lovaszStatement

/-- Lovász's conjecture is false for `r = 4`. The hypergraph has 20 vertices and 24 edges. -/
theorem not_lovaszStatement_four : ¬ LovaszStatement 4 :=
  (isLovaszSystem_four.isCounterexample (by decide)).not_lovaszStatement

/-- Lovász's conjecture is false for `r = 5`. The hypergraph has 30 vertices and 40 edges. -/
theorem not_lovaszStatement_five : ¬ LovaszStatement 5 :=
  (isLovaszSystem_five.isCounterexample (by decide)).not_lovaszStatement

/-- Lovász's conjecture is false for `r = 6`. The hypergraph has 42 vertices and 60 edges. -/
theorem not_lovaszStatement_six : ¬ LovaszStatement 6 :=
  (isLovaszSystem_six.isCounterexample (by decide)).not_lovaszStatement

/-- Lovász's conjecture is false for `r = 7`. The hypergraph has 56 vertices and 84 edges. -/
theorem not_lovaszStatement_seven : ¬ LovaszStatement 7 :=
  (isLovaszSystem_seven.isCounterexample (by decide)).not_lovaszStatement

/-- Lovász's conjecture is false for `r = 9`. The hypergraph has 90 vertices and 144 edges. -/
theorem not_lovaszStatement_nine : ¬ LovaszStatement 9 :=
  (isLovaszSystem_nine.isCounterexample (by decide)).not_lovaszStatement

/-- Lovász's conjecture is false for `r = 3, 4, 5, 6, 7` and `9`. -/
theorem not_lovaszStatement : ∀ r ∈ [3, 4, 5, 6, 7, 9], ¬ LovaszStatement r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [not_lovaszStatement_three, not_lovaszStatement_four, not_lovaszStatement_five,
    not_lovaszStatement_six, not_lovaszStatement_seven, not_lovaszStatement_nine]

/-- The hypergraph for `r = 3` has 15 vertices and 13 edges.
`IsLovaszSystem.exists_isCounterexample` gives the sizes of the others. -/
theorem card_hypergraphThree : Fintype.card (Fin 3 × Fin 5) = 15 ∧ hypergraphThree.card = 13 := by
  refine ⟨by simp, ?_⟩
  rw [hypergraphThree, card_image_of_injective]
  · simp
  · intro i j h
    have : ∀ i j, (∀ e, wordThree i e = wordThree j e) → i = j := by decide +kernel
    exact this i j fun e => congrFun (wordEdge_injective h) e

end Lovasz

end Impossible
