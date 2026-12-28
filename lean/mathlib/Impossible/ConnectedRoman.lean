module

public import Impossible.RomanNormal
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Domination, connected domination and Roman domination

For a connected graph with at least two vertices, `γ + γ_c + 2 ≤ 2 γ_R`. With `γ_R ≤ 2 γ` this
gives the theorem of Duchet and Meyniel, `γ_c + 2 ≤ 3 γ`.

Proof. Take a minimum Roman dominating function `f` such that a vertex of value 1 only has
neighbors of value 0. Let `a` and `b` be the numbers of vertices of value 1 and 2. The vertices of
positive value dominate, so `γ ≤ a + b`, and `γ_R = a + 2b`. It remains to find a connected
dominating set of size at most `a + 3b - 2`.

Among the sets `D` that induce a connected subgraph and satisfy `z + 2 ≤ 2t`, where `z` and `t`
count the vertices of `D` of value 0 and 2, choose one with `t` maximal. A single vertex of value 2
is such a set. If `D` misses a vertex of value 2, then some connected set contains `D`, one more
vertex of value 2 and at most two more vertices of value 0: follow an edge that leaves the closed
neighborhood of `D`, enlarged by the vertices of value 1 next to it. This contradicts the choice of
`D`, so `D` contains all vertices of value 2. For every vertex of value 1 outside `D` add one of its
neighbors. The neighbor has value 0, so it is adjacent to `D`. The new set is connected and
dominating, and it has at most `(2b - 2) + b + a` vertices.
-/

@[expose] public section

namespace Impossible

open Finset

variable {V : Type*} {G : SimpleGraph V}

/-- Adding a vertex of the closed neighborhood of a connected set keeps the set connected. -/
theorem connected_insert [DecidableEq V] {D : Finset V} {v : V}
    (hD : (G.induce (D : Set V)).Connected) (hv : v ∈ D ∨ ∃ u ∈ D, G.Adj u v) :
    (G.induce ((insert v D : Finset V) : Set V)).Connected := by
  by_cases h : v ∈ D
  · rwa [insert_eq_of_mem h]
  obtain ⟨u, hu, huv⟩ := hv.resolve_left h
  have := SimpleGraph.connected_induce_union (t := {v}) hD.preconnected
    .of_subsingleton (mem_coe.2 hu) rfl huv
  rwa [Set.union_singleton, ← coe_insert] at this

/-- Adding any number of neighbors of a connected set keeps the set connected. -/
theorem connected_union [DecidableEq V] {D : Finset V} (hD : (G.induce (D : Set V)).Connected)
    (W : Finset V) (hW : ∀ w ∈ W, ∃ u ∈ D, G.Adj u w) :
    (G.induce ((W ∪ D : Finset V) : Set V)).Connected := by
  induction W using Finset.induction_on with
  | empty => rwa [empty_union]
  | insert w W _ ih =>
    rw [insert_union]
    obtain ⟨u, hu, huw⟩ := hW w (mem_insert_self w W)
    exact connected_insert (ih fun x hx => hW x (mem_insert_of_mem hx))
      (.inr ⟨u, mem_union_right _ hu, huw⟩)

/-- A set `D` that induces a connected subgraph and contains few vertices of value 0 compared with
its vertices of value 2. -/
def IsThrifty (G : SimpleGraph V) (f : V → ℕ) (D : Finset V) : Prop :=
  (G.induce (D : Set V)).Connected ∧ #{v ∈ D | f v = 0} + 2 ≤ 2 * #{v ∈ D | f v = 2}

/-- A thrifty set that misses a vertex `s` of value 2 can be enlarged to a thrifty set with more
vertices of value 2. -/
theorem IsThrifty.grow {f : V → ℕ} {D : Finset V} (hD : IsThrifty G f D) (hc : G.Connected)
    (hf : IsRoman G f) (hone : ∀ v w, f v = 1 → G.Adj v w → f w = 0) {s : V} (hs : f s = 2)
    (hsD : s ∉ D) :
    ∃ E, IsThrifty G f E ∧ #{v ∈ D | f v = 2} < #{v ∈ E | f v = 2} := by
  classical
  obtain ⟨hconn, hcard⟩ := hD
  -- It suffices to add a vertex of value 2 and at most two other vertices of value 0.
  have key (A : Finset V) (t : V) (ht : f t = 2) (htD : t ∉ D) (hA : #{v ∈ A | f v = 0} ≤ 2)
      (h : (G.induce ((insert t (A ∪ D) : Finset V) : Set V)).Connected) :
      ∃ E, IsThrifty G f E ∧ #{v ∈ D | f v = 2} < #{v ∈ E | f v = 2} := by
    have h2 : #{v ∈ D | f v = 2} + 1 ≤ #{v ∈ insert t (A ∪ D) | f v = 2} := by
      rw [← card_insert_of_notMem (a := t) (by simp [htD])]
      refine card_le_card fun x hx => ?_
      simp only [mem_insert, mem_filter, mem_union] at hx ⊢
      rcases hx with rfl | hx
      · exact ⟨.inl rfl, ht⟩
      · exact ⟨.inr (.inr hx.1), hx.2⟩
    have h0 : #{v ∈ insert t (A ∪ D) | f v = 0} ≤ #{v ∈ A | f v = 0} + #{v ∈ D | f v = 0} := by
      rw [filter_insert, ite_eq_right (by omega), filter_union]
      exact card_union_le _ _
    exact ⟨_, ⟨h, by omega⟩, h2⟩
  let X (v : V) : Prop := v ∈ D ∨ ∃ u ∈ D, G.Adj u v
  by_cases hsX : X s
  · exact key ∅ s hs hsD (by simp) (by
      rw [empty_union]
      exact connected_insert hconn hsX)
  -- An edge `pq` that leaves the enlarged closed neighborhood of `D`.
  obtain ⟨d, hd⟩ : ∃ d, d ∈ D := by
    obtain ⟨d⟩ := hconn.nonempty
    exact ⟨d, d.2⟩
  obtain ⟨w⟩ := hc.preconnected d s
  obtain ⟨⟨⟨p, q⟩, hpq⟩, -, hp, hq⟩ := w.exists_boundary_dart
    {v | X v ∨ f v = 1 ∧ ∃ u, X u ∧ G.Adj u v} (.inl (.inl hd)) (by simp [hsX, hs])
  simp only [Set.mem_ofPred_eq, not_or, not_and, not_exists] at hp hq hpq
  obtain ⟨hqX, hq1⟩ := hq
  have hqD : q ∉ D := fun h => hqX (.inl h)
  have two_le (x y : V) : #{v ∈ ({x, y} : Finset V) | f v = 0} ≤ 2 :=
    (card_filter_le _ _).trans card_le_two
  -- A neighbor of `q` of value 2 is not in `D`.
  have hdef (h : f q = 0) : ∃ t, G.Adj q t ∧ f t = 2 ∧ t ∉ D := by
    obtain ⟨t, htq, ht⟩ := hf.defended q h
    exact ⟨t, htq.symm, ht, fun htD => hqX (.inr ⟨t, htD, htq⟩)⟩
  by_cases hpX : X p
  · have hcp := connected_insert hconn hpX
    have hcq := connected_insert hcp (.inr ⟨p, mem_insert_self _ _, hpq⟩)
    have hne1 : f q ≠ 1 := fun h => hq1 h p hpX hpq
    have := hf.le_two q
    rcases (by omega : f q = 0 ∨ f q = 2) with h | h
    · obtain ⟨t, hqt, ht, htD⟩ := hdef h
      refine key {q, p} t ht htD (two_le q p) ?_
      rw [insert_union, singleton_union]
      exact connected_insert hcq (.inr ⟨q, mem_insert_self _ _, hqt⟩)
    · refine key {p} q h hqD ((card_filter_le _ _).trans (by simp)) ?_
      rwa [singleton_union]
  · obtain ⟨hp1, r, hrX, hrp⟩ := hp.resolve_left hpX
    have hq0 := hone p q hp1 hpq
    obtain ⟨t, hqt, ht, htD⟩ := hdef hq0
    have hcr := connected_insert hconn hrX
    have hcp := connected_insert hcr (.inr ⟨r, mem_insert_self _ _, hrp⟩)
    have hcq := connected_insert hcp (.inr ⟨p, mem_insert_self _ _, hpq⟩)
    refine key {q, p, r} t ht htD ?_ ?_
    · rw [filter_insert, ite_eq_left hq0, filter_insert, ite_eq_right (by omega)]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_filter_le _ _).trans (by simp)))
    · rw [insert_union, insert_union, singleton_union]
      exact connected_insert hcq (.inr ⟨q, mem_insert_self _ _, hqt⟩)

variable [Fintype V]

/-- A connected graph with a vertex of value 2 has a thrifty set that contains all vertices of
value 2. -/
theorem exists_thrifty {f : V → ℕ} (hc : G.Connected) (hf : IsRoman G f)
    (hone : ∀ v w, f v = 1 → G.Adj v w → f w = 0) {t : V} (ht : f t = 2) :
    ∃ D, IsThrifty G f D ∧ ∀ v, f v = 2 → v ∈ D := by
  classical
  have ht' : IsThrifty G f {t} := by
    refine ⟨?_, by simp [filter_singleton, ht]⟩
    rw [coe_singleton]
    exact SimpleGraph.Connected.of_subsingleton
  obtain ⟨D, hD, hmax⟩ := exists_max_image ({D | IsThrifty G f D} : Finset (Finset V))
    (fun D => #{v ∈ D | f v = 2}) ⟨{t}, by simpa using ht'⟩
  simp only [mem_filter, mem_univ, true_and] at hD hmax
  refine ⟨D, hD, fun s hs => by_contra fun hsD => ?_⟩
  obtain ⟨E, hE, hlt⟩ := hD.grow hc hf hone hs hsD
  exact absurd (hmax E hE) (by omega)

variable (G)

/-- In a connected graph with at least two vertices, `γ + γ_c + 2 ≤ 2 γ_R`. -/
theorem domNum_add_connDomNum_add_two_le (hc : G.Connected) [Nontrivial V] :
    domNum G + connDomNum G + 2 ≤ 2 * romanNum G := by
  classical
  obtain ⟨f, hf, hsum, hone, -⟩ := exists_normal_roman G
  have hval (v : V) : f v = 0 ∨ f v = 1 ∨ f v = 2 := by have := hf.le_two v; omega
  have hnbr (v : V) : ∃ w, G.Adj v w := hc.preconnected.exists_adj_of_nontrivial v
  obtain ⟨t, ht⟩ : ∃ t, f t = 2 := by
    have hzero (v : V) (h : f v = 0) : ∃ t, f t = 2 := (hf.defended v h).imp fun _ => And.right
    obtain ⟨v⟩ := hc.nonempty
    rcases hval v with h | h | h
    · exact hzero v h
    · obtain ⟨w, hw⟩ := hnbr v
      exact hzero w (hone v w h hw)
    · exact ⟨v, h⟩
  obtain ⟨D, ⟨hconn, hcard⟩, hD⟩ := exists_thrifty hc hf hone ht
  -- `γ ≤ a + b` and `γ_R = a + 2b`
  have hdom : domNum G ≤ #{v | f v = 1} + #{v | f v = 2} := by
    refine (domNum_le (S := ({v | f v = 1} : Finset V) ∪ ({v | f v = 2} : Finset V))
      fun v => ?_).trans (card_union_le _ _)
    rcases hval v with h | h | h
    · obtain ⟨u, hu, hu2⟩ := hf.defended v h
      exact .inr ⟨u, by simp [hu2], hu⟩
    · simp [h]
    · simp [h]
  have hroman : romanNum G = #{v | f v = 1} + 2 * #{v | f v = 2} := by
    rw [← hsum, card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rcases hval v with h | h | h <;> simp [h]
  -- the connected dominating set
  choose g hg using hnbr
  have hE := connected_union hconn ((({v | f v = 1} : Finset V) \ D).image g) (by
    simp only [mem_image, mem_sdiff, mem_filter, mem_univ, true_and]
    rintro _ ⟨v, ⟨hv, -⟩, rfl⟩
    obtain ⟨u, hu, hu2⟩ := hf.defended _ (hone v _ hv (hg v))
    exact ⟨u, hD u hu2, hu⟩)
  have hcdom := connDomNum_le (fun v => ?_) hE
  · have h1 := hcdom.trans (card_union_le _ _)
    have h2 : #((({v | f v = 1} : Finset V) \ D).image g) ≤ #(({v | f v = 1} : Finset V) \ D) :=
      card_image_le
    have h3 := card_sdiff_add_card_inter ({v | f v = 1} : Finset V) D
    have h4 : #D = #{v ∈ D | f v = 0} + #(({v | f v = 1} : Finset V) ∩ D)
        + #{v ∈ D | f v = 2} := by
      rw [filter_inter, univ_inter, card_filter, card_filter, card_filter, ← sum_add_distrib,
        ← sum_add_distrib, card_eq_sum_ones]
      refine sum_congr rfl fun v _ => ?_
      rcases hval v with h | h | h <;> simp [h]
    have h5 : #{v ∈ D | f v = 2} ≤ #{v | f v = 2} :=
      card_le_card (filter_subset_filter _ (subset_univ D))
    omega
  · by_cases hv : v ∈ D
    · exact .inl (mem_union_right _ hv)
    rcases hval v with h | h | h
    · obtain ⟨u, hu, hu2⟩ := hf.defended v h
      exact .inr ⟨u, mem_union_right _ (hD u hu2), hu⟩
    · exact .inr ⟨g v, mem_union_left _ (mem_image_of_mem g (by simp [h, hv])), (hg v).symm⟩
    · exact absurd (hD v h) hv

/-- In every graph `γ ≤ γ_R`: the vertices of positive value dominate. -/
theorem domNum_le_romanNum : domNum G ≤ romanNum G := by
  obtain ⟨f, hf, hsum⟩ := exists_romanNum G
  have hdom : IsDominating G ({v | f v ≠ 0} : Finset V) := fun v => by
    by_cases h : f v = 0
    · obtain ⟨u, huv, hu⟩ := hf.defended v h
      exact .inr ⟨u, by simp [hu], huv⟩
    · exact .inl (by simpa using h)
  calc domNum G ≤ #{v | f v ≠ 0} := domNum_le hdom
    _ = ∑ v with f v ≠ 0, 1 := card_eq_sum_ones _
    _ ≤ ∑ v with f v ≠ 0, f v :=
      sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.2 (mem_filter.1 hv).2
    _ = romanNum G := by rw [sum_filter_ne_zero, hsum]

/-- In every graph `γ_R ≤ 2 γ`: give the value 2 to the vertices of a dominating set. -/
theorem romanNum_le_two_mul_domNum : romanNum G ≤ 2 * domNum G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_domNum G
  have hf : IsRoman G fun v => if v ∈ S then 2 else 0 := by
    refine ⟨fun v => by split <;> omega, fun v hv => ?_⟩
    have hvS : v ∉ S := fun h => by simp [h] at hv
    obtain ⟨u, hu, huv⟩ := (hS v).resolve_left hvS
    exact ⟨u, huv, by simp [hu]⟩
  refine (romanNum_le hf).trans_eq ?_
  simp [← hcard, mul_comm]

/-- The theorem of Duchet and Meyniel: in a connected graph with at least two vertices,
`γ_c + 2 ≤ 3 γ`. -/
theorem connDomNum_add_two_le (hc : G.Connected) [Nontrivial V] :
    connDomNum G + 2 ≤ 3 * domNum G := by
  have h1 := domNum_add_connDomNum_add_two_le G hc
  have h2 := romanNum_le_two_mul_domNum G
  omega

end Impossible
