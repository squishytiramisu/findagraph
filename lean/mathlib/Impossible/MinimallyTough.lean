module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Minimally tough graphs with large minimum degree

The toughness of a graph is the minimum of `|S| / ω(G - S)` over the vertex sets `S` whose deletion
leaves `ω(G - S) ≥ 2` components. A graph is minimally `t`-tough if its toughness is `t` and deleting
any edge makes it smaller. Hasanvand conjectured that no constant times `t` bounds the minimum degree
of these graphs (arXiv 2505.08131, Conjecture 4.1). `no_constant_bounds_minDegree` proves this.
`exists_minimallyTough_degree_ge` says more: for every rational number `t > 3`, minimally `t`-tough
graphs can have any minimum degree. This also answers Problem 4.2 there for these `t`.

The graph. Take two copies of each number below `n = (t + 1)(a + 1)`, and join two different ones if
the numbers differ by `a` or by more than `2a`. It need not be minimally tough. But its toughness is
`t`, so some subgraph on the same vertices is minimally `t`-tough, and it contains every edge whose
deletion lowers the toughness. Every vertex has many of them if `a` is large.

The toughness is at most `t`: the numbers `0, a + 1, ..., 2a` are independent, and deleting all other
vertices leaves `2(a + 1)` components. `count_parts` shows that it is not smaller. Suppose that at
least two parts are left. Numbers in different parts differ by at most `2a`, but not by `a`.

If no part has two numbers that are more than `2a` apart, then no two of all numbers are. So at most
one number `x` is left together with `x + 2a`. Sort the numbers by their remainder modulo `a`, and put
`x + 2a` in a class of its own. Two numbers in a class then differ by `0` or `a`, so different parts
share a class only if they are the two copies of one number. Counting two places for each of the
`a + 1` classes gives the bound.

If a part has two numbers that are more than `2a` apart, then all others lie between them, in less
than `2a`. The same count works for them. The large part has at most 4 vertices with a remainder that
the others use, and at most 8 with any other remainder.

An edge between `u` and `u + 2a + k` with `1 ≤ k < a` is needed, because `u`, `u + k` and `u + a + m`
for the other `m` from `1` to `a` are independent, and `u` is the only one joined to `u + 2a + k`.
-/

@[expose] public section

namespace Impossible

open Finset

variable {V : Type*}

/-- The number of components that are left when the vertices of `S` are deleted. -/
noncomputable def compCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card (G.induce {v | v ∉ S}).ConnectedComponent

/-- Deleting vertices so that `k ≥ 2` components are left takes at least `t * k` vertices. -/
def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Finset V, 2 ≤ compCount G S → t * compCount G S ≤ S.card

/-- The toughness of `G`, which is the minimum of `|S| / compCount G S`, exists and is `t`. -/
def HasToughness (G : SimpleGraph V) (t : ℝ) : Prop :=
  IsTough G t ∧ ∃ S : Finset V, 2 ≤ compCount G S ∧ t * compCount G S = S.card

/-- The toughness is `t`, and deleting any edge makes it smaller. -/
def IsMinimallyTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  HasToughness G t ∧ ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t

/-! ### Counting components -/

theorem card_le_compCount [Finite V] {β : Type*} (G : SimpleGraph V) (S M : Finset V) (φ : V → β)
    (hφ : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → φ u = φ v) (hM : ∀ v ∈ M, v ∉ S)
    (inj : Set.InjOn φ M) : M.card ≤ compCount G S := by
  classical
  have walk : ∀ u v : {v | v ∉ S}, (G.induce {v | v ∉ S}).Reachable u v → φ u = φ v := by
    rintro u v ⟨p⟩
    induction p with
    | nil => rfl
    | @cons u v _ h _ ih => exact (hφ _ _ u.2 v.2 h).trans ih
  have h : Function.Injective fun v : M =>
      (G.induce {v | v ∉ S}).connectedComponentMk ⟨v, hM v v.2⟩ := by
    intro u v huv
    have := walk _ _ (SimpleGraph.ConnectedComponent.exact huv)
    exact Subtype.ext (inj u.2 v.2 this)
  have := Nat.card_le_card_of_injective _ h
  simpa [compCount] using this

/-! ### The graph -/

/-- Two copies of each number below `n`. Numbers at distance `a` or more than `2a` are joined. -/
def Joined (a x y : ℕ) : Prop := x + a = y ∨ y + a = x ∨ x + 2 * a < y ∨ y + 2 * a < x

theorem Joined.symm {a x y : ℕ} (h : Joined a x y) : Joined a y x := by
  unfold Joined at *; omega

def toughGraph (a n : ℕ) : SimpleGraph (Fin n × Bool) where
  Adj p q := p ≠ q ∧ Joined a p.1 q.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem mod_cases {a x y : ℕ} (h : x % a = y % a) (hxy : ¬ Joined a x y) :
    x = y ∨ x + 2 * a = y ∨ y + 2 * a = x := by
  unfold Joined at hxy
  wlog hle : x ≤ y generalizing x y
  · have := this h.symm (by omega) (by omega)
    omega
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 h
  have : y = x + a * k := by omega
  subst this
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hxy
    · exact h
  have hk3 : k < 3 := by
    by_contra hk3
    have := Nat.mul_le_mul_left a (not_lt.1 hk3)
    omega
  interval_cases k <;> omega

section Count

variable {a n N : ℕ} {ι : Type*} [DecidableEq ι] {κ : Fin n × Bool → ι}

/-- At most 4 numbers that are close to `z` have the same remainder, if it is not that of `z`. -/
theorem card_fiber (z : ℕ) (F : Finset (Fin n × Bool)) (r : ℕ)
    (near : ∀ p ∈ F, z ≤ p.1 + 2 * a ∧ (p.1 : ℕ) ≤ z + 2 * a) (hr : ∀ p ∈ F, (p.1 : ℕ) % a = r)
    (ha : 0 < a) (hz : z % a ≠ r) : F.card ≤ 8 := by
  have : F.card ≤ (range 4 ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn fun p => (((p.1 : ℕ) + 2 * a - z) / a, p.2)
    · intro p hp
      have := near p hp
      have hne : (p.1 : ℕ) ≠ z + 2 * a := by
        intro e
        apply hz
        rw [← hr p hp, e, Nat.add_mul_mod_self_right]
      simp only [coe_product, coe_range, coe_univ, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true]
      rw [Nat.div_lt_iff_lt_mul ha]; omega
    · intro p hp q hq h
      simp only [Prod.mk.injEq] at h
      have hp' := near p hp
      have hq' := near q hq
      have hm : ((p.1 : ℕ)) % a = q.1 % a := (hr p hp).trans (hr q hq).symm
      have e : ∀ m : ℕ, z ≤ m + 2 * a → (m + 2 * a - z + z) % a = m % a := by
        intro m hm; rw [Nat.sub_add_cancel hm]; simp
      have h1 : (((p.1 : ℕ) + 2 * a - z) + z) % a = (((q.1 : ℕ) + 2 * a - z) + z) % a := by
        rw [e _ hp'.1, e _ hq'.1, hm]
      have h2 : ((p.1 : ℕ) + 2 * a - z) % a = ((q.1 : ℕ) + 2 * a - z) % a :=
        Nat.ModEq.add_right_cancel' z h1
      have h3 := Nat.div_add_mod ((p.1 : ℕ) + 2 * a - z) a
      rw [h.1, h2, Nat.div_add_mod] at h3
      exact Prod.ext (Fin.ext (by omega)) h.2
  simpa using this

/-- Numbers that pairwise differ by `0` or `a` are at most two. -/
theorem card_pair (F : Finset (Fin n × Bool))
    (h : ∀ p ∈ F, ∀ q ∈ F, (p.1 : ℕ) = q.1 ∨ (p.1 : ℕ) + a = q.1 ∨ (q.1 : ℕ) + a = p.1) :
    F.card ≤ 4 := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  obtain ⟨lo, hlo, hlo'⟩ := exists_min_image F (fun r => (r.1 : ℕ)) hF
  have : F.card ≤ (({(lo.1 : ℕ), (lo.1 : ℕ) + a} : Finset ℕ) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn fun r => ((r.1 : ℕ), r.2)
    · intro r hr
      have h1 := h r hr lo hlo
      have h2 := hlo' r hr
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true, mem_coe, mem_insert,
        mem_singleton]
      omega
    · intro r _ s _ e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (Fin.ext e.1) e.2
  refine this.trans ?_
  rw [card_product, card_univ, Fintype.card_bool]
  have := card_le_two (a := (lo.1 : ℕ)) (b := (lo.1 : ℕ) + a)
  omega

/-- What is used of the components: joined vertices have the same one, and a vertex that is not
alone has a neighbour. -/
structure Parts (a : ℕ) (T : Finset (Fin n × Bool)) (κ : Fin n × Bool → ι) : Prop where
  same : ∀ p ∈ T, ∀ q ∈ T, Joined a p.1 q.1 → p ≠ q → κ p = κ q
  other : ∀ p ∈ T, ∀ q ∈ T, κ p = κ q → p ≠ q → ∃ r ∈ T, κ r = κ p ∧ Joined a p.1 r.1

omit [DecidableEq ι] in
theorem Parts.apart {T : Finset (Fin n × Bool)} (h : Parts a T κ) {p q} (hp : p ∈ T) (hq : q ∈ T)
    (hne : κ p ≠ κ q) : ¬ Joined a p.1 q.1 := fun hj =>
  hne (h.same p hp q hq hj fun e => hne (e ▸ rfl))

omit [DecidableEq ι] in
/-- Copies of the same number are in different parts only if both are alone. -/
theorem Parts.alone {T : Finset (Fin n × Bool)} (h : Parts a T κ) {p q s} (hp : p ∈ T) (hq : q ∈ T)
    (hs : s ∈ T) (hne : κ p ≠ κ q) (hv : (p.1 : ℕ) = q.1) (hps : κ s = κ p) : s = p := by
  by_contra hsp
  obtain ⟨r, hr, hr1, hr2⟩ := h.other p hp s hs hps.symm (Ne.symm hsp)
  rw [hv] at hr2
  exact h.apart hq hr (by rw [hr1]; exact hne.symm) hr2

/-- The count if two numbers of the same class `ρ` always differ by `0` or `a`. -/
theorem count_of_classes (hN : 4 ≤ N) {T : Finset (Fin n × Bool)} (h : Parts a T κ) (ρ : ℕ → ℕ)
    (hρ : ∀ p ∈ T, ∀ q ∈ T, ρ p.1 = ρ q.1 →
      (p.1 : ℕ) = q.1 ∨ (p.1 : ℕ) + a = q.1 ∨ (q.1 : ℕ) + a = p.1) :
    N * (T.image κ).card + T.card ≤ 2 * N * (T.image fun p => ρ p.1).card + (T.image κ).card := by
  classical
  let part (c : ι) := T.filter fun p => κ p = c
  let slots (c : ι) : Finset (ℕ × Bool) :=
    if (part c).card = 1 then (part c).image fun p => (ρ p.1, p.2)
    else ((part c).image fun p => ρ p.1) ×ˢ univ
  have mem_slots : ∀ c s, s ∈ slots c → ∃ p ∈ T, κ p = c ∧ ρ p.1 = s.1 ∧
      ((part c).card = 1 → p.2 = s.2) := by
    intro c s hs
    simp only [slots] at hs
    split_ifs at hs with h1
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hs
      exact ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2, rfl, fun _ => rfl⟩
    · obtain ⟨p, hp, hps⟩ := mem_image.1 (mem_product.1 hs).1
      exact ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2, hps, fun h => absurd h h1⟩
  have one : ∀ c ∈ T.image κ, N + (part c).card ≤ N * (slots c).card + 1 := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
    have hpp : p ∈ part (κ p) := mem_filter.2 ⟨hp, rfl⟩
    simp only [slots]
    split_ifs with h1
    · obtain ⟨q, hq⟩ := card_eq_one.1 h1
      simp [hq]
    · have hm : (part (κ p)).card ≤ 4 * ((part (κ p)).image fun p => ρ p.1).card := by
        apply card_le_mul_card_image
        intro r _
        refine card_pair (a := a) _ ?_
        intro s hs s' hs'
        exact hρ s (mem_filter.1 (mem_filter.1 hs).1).1 s' (mem_filter.1 (mem_filter.1 hs').1).1
          ((mem_filter.1 hs).2.trans (mem_filter.1 hs').2.symm)
      have hpos : 0 < ((part (κ p)).image fun p => ρ p.1).card := card_pos.2 ⟨_, mem_image_of_mem _ hpp⟩
      rw [card_product, card_univ, Fintype.card_bool]
      generalize ((part (κ p)).image fun p => ρ p.1).card = m at *
      nlinarith
  have disj : ((T.image κ : Finset ι) : Set ι).PairwiseDisjoint slots := by
    intro c _ d _ hcd
    rw [Function.onFun, disjoint_left]
    intro s hs hs'
    obtain ⟨p, hp, rfl, hps, hp1⟩ := mem_slots c s hs
    obtain ⟨q, hq, rfl, hqs, hq1⟩ := mem_slots d s hs'
    have hv : (p.1 : ℕ) = q.1 := by
      have h1 := hρ p hp q hq (hps.trans hqs.symm)
      have h2 := h.apart hp hq hcd
      unfold Joined at h2; omega
    have c1 : ∀ u v, u ∈ T → v ∈ T → κ u ≠ κ v → (u.1 : ℕ) = v.1 → (part (κ u)).card = 1 := by
      intro u v hu hv huv e
      refine card_eq_one.2 ⟨u, ?_⟩
      ext w
      simp only [part, mem_filter, mem_singleton]
      exact ⟨fun hw => h.alone hu hv hw.1 huv e hw.2, fun hw => by subst hw; exact ⟨hu, rfl⟩⟩
    have e2 : p.2 = q.2 := (hp1 (c1 p q hp hq hcd hv)).trans (hq1 (c1 q p hq hp hcd.symm hv.symm)).symm
    exact hcd (congrArg κ (Prod.ext (Fin.ext hv) e2))
  have total : ∑ c ∈ T.image κ, (slots c).card ≤ 2 * (T.image fun p => ρ p.1).card := by
    rw [← card_biUnion disj]
    have : (T.image κ).biUnion slots ⊆ (T.image fun p => ρ p.1) ×ˢ univ := by
      intro s hs
      obtain ⟨c, _, hs⟩ := mem_biUnion.1 hs
      obtain ⟨p, hp, _, hps, _⟩ := mem_slots c s hs
      exact mem_product.2 ⟨mem_image.2 ⟨p, hp, hps⟩, mem_univ _⟩
    refine (card_le_card this).trans ?_
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  have hT : T.card = ∑ c ∈ T.image κ, (part c).card := card_eq_sum_card_image κ T
  have hsum := sum_le_sum one
  rw [sum_add_distrib, sum_add_distrib, ← hT, ← Finset.mul_sum] at hsum
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  nlinarith [Nat.mul_le_mul_left N total]

/-- The main inequality. -/
theorem count_parts (hN : 4 ≤ N) (ha : 0 < a) {T : Finset (Fin n × Bool)} (h : Parts a T κ)
    (two : 2 ≤ (T.image κ).card) :
    N * (T.image κ).card + T.card ≤ 2 * N * (a + 1) + (T.image κ).card := by
  classical
  have apart : ∀ p ∈ T, ∀ q ∈ T, κ p ≠ κ q → (p.1 : ℕ) ≤ q.1 + 2 * a := by
    intro p hp q hq hne
    have := h.apart hp hq hne
    unfold Joined at this; omega
  by_cases far : ∃ p ∈ T, ∃ q ∈ T, κ p = κ q ∧ (p.1 : ℕ) + 2 * a < q.1
  swap
  · -- At most one number `x` is used together with `x + 2a`. Give `x + 2a` a class of its own.
    push Not at far
    have close : ∀ p ∈ T, ∀ q ∈ T, (q.1 : ℕ) ≤ p.1 + 2 * a := by
      intro p hp q hq
      by_cases e : κ p = κ q
      · exact far p hp q hq e
      · exact apart q hq p hp (Ne.symm e)
    obtain ⟨x, hx⟩ : ∃ x, ∀ p ∈ T, ∀ q ∈ T, (q.1 : ℕ) = p.1 + 2 * a → (p.1 : ℕ) = x := by
      by_cases hD : ∃ p ∈ T, ∃ q ∈ T, (q.1 : ℕ) = p.1 + 2 * a
      · obtain ⟨p, hp, q, hq, e⟩ := hD
        refine ⟨p.1, fun p' hp' q' hq' e' => ?_⟩
        have h1 := close p hp q' hq'
        have h2 := close p' hp' q hq
        omega
      · push Not at hD
        exact ⟨0, fun p hp q hq e => absurd e (hD p hp q hq)⟩
    let ρ (y : ℕ) := if y = x + 2 * a then a else y % a
    have lt : ∀ y, y % a < a := fun y => Nat.mod_lt _ ha
    have diff : ∀ p ∈ T, ∀ q ∈ T, (p.1 : ℕ) % a = q.1 % a → (p.1 : ℕ) ≤ q.1 →
        (p.1 : ℕ) = q.1 ∨ (p.1 : ℕ) + a = q.1 ∨ (q.1 : ℕ) = p.1 + 2 * a := by
      intro p hp q hq e hle
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 e
      have hc := close p hp q hq
      have hk3 : k < 3 := by
        by_contra hk3
        have := Nat.mul_le_mul_left a (not_lt.1 hk3)
        omega
      interval_cases k <;> omega
    have hc := count_of_classes hN h ρ ?_
    · have : (T.image fun p => ρ p.1).card ≤ a + 1 := by
        rw [← card_range (a + 1)]
        apply card_le_card
        intro r hr
        obtain ⟨p, _, rfl⟩ := mem_image.1 hr
        have := lt p.1
        simp only [ρ, mem_range]; split_ifs <;> omega
      nlinarith [Nat.mul_le_mul_left (2 * N) this]
    · intro p hp q hq hpq
      have h1 := lt p.1
      have h2 := lt q.1
      simp only [ρ] at hpq
      split_ifs at hpq with h3 h4 h4
      · omega
      · omega
      · omega
      · rcases le_total (p.1 : ℕ) q.1 with hle | hle
        · rcases diff p hp q hq hpq hle with e | e | e
          · omega
          · omega
          · have := hx p hp q hq e; omega
        · rcases diff q hq p hp hpq.symm hle with e | e | e
          · omega
          · omega
          · have := hx q hq p hp e; omega
  · -- One part reaches around all others, which are close together.
    obtain ⟨p, hp, q', hq', hP, hlt⟩ := far
    have hpne : p ≠ q' := by rintro rfl; omega
    obtain ⟨c, hc, hcne⟩ := exists_mem_ne (by omega : 1 < (T.image κ).card) (κ p)
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hc
    have hpq : κ p ≠ κ q := hcne.symm
    let R := T.filter fun r => κ r ≠ κ p
    let P := T.filter fun r => κ r = κ p
    have memR : ∀ r, r ∈ R ↔ r ∈ T ∧ κ r ≠ κ p := fun r => mem_filter
    have memP : ∀ r, r ∈ P ↔ r ∈ T ∧ κ r = κ p := fun r => mem_filter
    have hR : ∀ r ∈ R, (q'.1 : ℕ) ≤ r.1 + 2 * a ∧ (r.1 : ℕ) ≤ p.1 + 2 * a := by
      intro r hr
      obtain ⟨hr, hr'⟩ := (memR r).1 hr
      have h1 := apart r hr p hp hr'
      have h2 := apart q' hq' r hr (by rw [← hP]; exact hr'.symm)
      omega
    have hRP : Parts a R κ := by
      constructor
      · intro u hu v hv
        exact h.same u ((memR u).1 hu).1 v ((memR v).1 hv).1
      · intro u hu v hv e e'
        obtain ⟨r, hr, hr1, hr2⟩ := h.other u ((memR u).1 hu).1 v ((memR v).1 hv).1 e e'
        exact ⟨r, (memR r).2 ⟨hr, by rw [hr1]; exact ((memR u).1 hu).2⟩, hr1, hr2⟩
    have hcR := count_of_classes hN hRP (· % a) (by
      intro u hu v hv e
      have h1 := hR u hu
      have h2 := hR v hv
      rcases le_total (u.1 : ℕ) v.1 with hle | hle
      · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 e
        have hk2 : k < 2 := by
          by_contra hk2
          have := Nat.mul_le_mul_left a (not_lt.1 hk2)
          omega
        interval_cases k <;> omega
      · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 e.symm
        have hk2 : k < 2 := by
          by_contra hk2
          have := Nat.mul_le_mul_left a (not_lt.1 hk2)
          omega
        interval_cases k <;> omega)
    have hqR : q ∈ R := (memR q).2 ⟨hq, hpq.symm⟩
    obtain ⟨lo, hlo, hlo'⟩ := exists_min_image R (fun r => (r.1 : ℕ)) ⟨q, hqR⟩
    obtain ⟨hi, hhi, hhi'⟩ := exists_max_image R (fun r => (r.1 : ℕ)) ⟨q, hqR⟩
    let C := R.image fun r => (r.1 : ℕ) % a
    have hC : C ⊆ range a := by
      intro r hr
      obtain ⟨u, _, rfl⟩ := mem_image.1 hr
      exact mem_range.2 (Nat.mod_lt _ ha)
    have hP1 : (P.filter fun r => (r.1 : ℕ) % a ∈ C).card ≤ 4 := by
      have : (P.filter fun r => (r.1 : ℕ) % a ∈ C).card ≤
          (({(lo.1 : ℕ) + 2 * a, (hi.1 : ℕ) - 2 * a} : Finset ℕ) ×ˢ (univ : Finset Bool)).card := by
        apply card_le_card_of_injOn fun r => ((r.1 : ℕ), r.2)
        · intro r hr
          obtain ⟨hr, hrC⟩ := mem_filter.1 (mem_coe.1 hr)
          obtain ⟨hr, hrP⟩ := (memP r).1 hr
          obtain ⟨u, hu, hur⟩ := mem_image.1 hrC
          obtain ⟨huT, huP⟩ := (memR u).1 hu
          have hne : κ r ≠ κ u := by rw [hrP]; exact huP.symm
          simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true, mem_coe,
            mem_insert, mem_singleton]
          rcases mod_cases hur (h.apart huT hr hne.symm) with e | e | e
          · exfalso
            have h1 := h.alone hr huT hp hne e.symm hrP.symm
            have h2 := h.alone hr huT hq' hne e.symm (by rw [hrP, hP])
            exact hpne (h1.trans h2.symm)
          · left
            have h1 := hlo' u hu
            have h2 := apart r hr lo ((memR lo).1 hlo).1 (by rw [hrP]; exact ((memR lo).1 hlo).2.symm)
            omega
          · right
            have h1 := hhi' u hu
            have h2 := apart hi ((memR hi).1 hhi).1 r hr (by rw [hrP]; exact ((memR hi).1 hhi).2)
            omega
        · intro r _ s _ e
          simp only [Prod.mk.injEq] at e
          exact Prod.ext (Fin.ext e.1) e.2
      refine this.trans ?_
      rw [card_product, card_univ, Fintype.card_bool]
      have := card_le_two (a := (lo.1 : ℕ) + 2 * a) (b := (hi.1 : ℕ) - 2 * a)
      omega
    have hP2 : (P.filter fun r => ¬ (r.1 : ℕ) % a ∈ C).card ≤ 8 * (range a \ C).card := by
      apply card_le_mul_card_image_of_maps_to (f := fun r => (r.1 : ℕ) % a)
      · intro r hr
        exact mem_sdiff.2 ⟨mem_range.2 (Nat.mod_lt _ ha), (mem_filter.1 hr).2⟩
      · intro c hc
        refine card_fiber (a := a) (q.1 : ℕ) _ c ?_ (fun r hr => (mem_filter.1 hr).2) ha ?_
        swap
        · rintro rfl
          exact (mem_sdiff.1 hc).2 (mem_image_of_mem _ hqR)
        intro r hr
        obtain ⟨hr, hrP⟩ := (memP r).1 (mem_filter.1 (mem_filter.1 hr).1).1
        exact ⟨apart q hq r hr (by rw [hrP]; exact hpq.symm), apart r hr q hq (by rw [hrP]; exact hpq)⟩
    have hPc := card_filter_add_card_filter_not (s := P) fun r => (r.1 : ℕ) % a ∈ C
    have hTc := card_filter_add_card_filter_not (s := T) fun r => κ r = κ p
    have hk : (T.image κ).card = (R.image κ).card + 1 := by
      have : T.image κ = insert (κ p) (R.image κ) := by
        ext c
        simp only [mem_image, mem_insert, memR]
        constructor
        · rintro ⟨r, hr, rfl⟩
          by_cases e : κ r = κ p
          · exact Or.inl e
          · exact Or.inr ⟨r, ⟨hr, e⟩, rfl⟩
        · rintro (rfl | ⟨r, hr, rfl⟩)
          · exact ⟨p, hp, rfl⟩
          · exact ⟨r, hr.1, rfl⟩
      rw [this, card_insert_of_notMem]
      intro hmem
      obtain ⟨r, hr, e⟩ := mem_image.1 hmem
      exact ((memR r).1 hr).2 e
    have hs : (range a \ C).card + C.card = a := by
      rw [card_sdiff_add_card_eq_card hC, card_range]
    change N * (R.image κ).card + R.card ≤ 2 * N * C.card + (R.image κ).card at hcR
    change P.card + R.card = T.card at hTc
    rw [hk]
    generalize (range a \ C).card = m at *
    generalize C.card = s at *
    subst hs
    nlinarith [Nat.mul_le_mul_right m hN]

end Count

/-! ### Toughness of the graph -/

/-- An independent set with `a + 1` numbers: `u`, `u + k`, and `u + a + m` for the other `m`. -/
def pick (a u k m : ℕ) : ℕ := if m = 0 then u else if m = k then u + k else u + a + m

theorem pick_le {a u k m : ℕ} (hk : k < a) (hm : m ≤ a) : pick a u k m ≤ u + 2 * a := by
  unfold pick; split_ifs <;> omega

theorem pick_apart {a u k m m' : ℕ} (hk : k < a) (_hm : m ≤ a) (_hm' : m' ≤ a) :
    ¬ Joined a (pick a u k m) (pick a u k m') := by
  unfold Joined pick; split_ifs <;> omega

theorem pick_inj {a u k m m' : ℕ} (hk : k < a) (_hm : m ≤ a) (_hm' : m' ≤ a)
    (h : pick a u k m = pick a u k m') : m = m' := by
  unfold pick at h; split_ifs at h <;> omega

/-- Both copies of the numbers of the independent set. -/
def picks (a n u k : ℕ) : Finset (Fin n × Bool) :=
  univ.filter fun p => ∃ m ≤ a, (p.1 : ℕ) = pick a u k m

theorem card_picks {a n u k : ℕ} (hk : k < a) (hu : u + 2 * a < n) :
    (picks a n u k).card = 2 * (a + 1) := by
  have : picks a n u k = (univ : Finset (Fin (a + 1) × Bool)).image fun p =>
      (⟨pick a u k p.1, (pick_le hk (by omega)).trans_lt hu⟩, p.2) := by
    ext p
    simp only [picks, mem_filter, mem_univ, true_and, mem_image, Prod.exists]
    constructor
    · rintro ⟨m, hm, e⟩
      exact ⟨⟨m, by omega⟩, p.2, Prod.ext (Fin.ext e.symm) rfl⟩
    · rintro ⟨m, b, rfl⟩
      exact ⟨m, by omega, rfl⟩
  rw [this, card_image_of_injective]
  · simp [mul_comm]
  · rintro ⟨m, b⟩ ⟨m', b'⟩ h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (pick_inj hk (by omega) (by omega) h.1)) h.2

theorem picks_apart {a n u k : ℕ} (hk : k < a) {p q} (hp : p ∈ picks a n u k)
    (hq : q ∈ picks a n u k) : ¬ Joined a p.1 q.1 := by
  obtain ⟨m, hm, e⟩ := (mem_filter.1 hp).2
  obtain ⟨m', hm', e'⟩ := (mem_filter.1 hq).2
  rw [e, e']
  exact pick_apart hk hm hm'

theorem isTough_toughGraph {a n : ℕ} {t : ℝ} (ha : 0 < a) (ht : 3 ≤ t)
    (hn : (n : ℝ) = (t + 1) * (a + 1)) : IsTough (toughGraph a n) t := by
  classical
  intro S two
  set G := toughGraph a n with hG
  let κ : Fin n × Bool → Option (G.induce {v | v ∉ S}).ConnectedComponent :=
    fun v => if h : v ∉ S then some ((G.induce {v | v ∉ S}).connectedComponentMk ⟨v, h⟩) else none
  have hκ : ∀ v (h : v ∉ S), κ v = some ((G.induce {v | v ∉ S}).connectedComponentMk ⟨v, h⟩) :=
    fun v h => dite_eq_left h
  have parts : Parts a Sᶜ κ := by
    constructor
    · intro p hp q hq hj hne
      rw [mem_compl] at hp hq
      rw [hκ p hp, hκ q hq]
      congr 1
      exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
        (show (G.induce {v | v ∉ S}).Adj ⟨p, hp⟩ ⟨q, hq⟩ from ⟨hne, hj⟩))
    · intro p hp q hq e hne
      rw [mem_compl] at hp hq
      rw [hκ p hp, hκ q hq] at e
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (Option.some.inj e)
      cases w with
      | nil => exact absurd rfl hne
      | @cons _ r _ h w =>
        refine ⟨r.1, mem_compl.2 r.2, ?_, h.2⟩
        rw [hκ r.1 r.2, hκ p hp]
        congr 1
        exact SimpleGraph.ConnectedComponent.sound h.symm.reachable
  have hle : compCount G S ≤ (Sᶜ.image κ).card := by
    have : Function.Injective fun c : (G.induce {v | v ∉ S}).ConnectedComponent =>
        (⟨some c, by
          induction c using SimpleGraph.ConnectedComponent.ind with
          | h v => exact mem_image.2 ⟨v.1, mem_compl.2 v.2, hκ v.1 v.2⟩⟩ : (Sᶜ.image κ : Finset _)) := by
      intro c d h
      simpa using h
    have := Nat.card_le_card_of_injective _ this
    rwa [Nat.card_eq_fintype_card (α := (Sᶜ.image κ : Finset _)), Fintype.card_coe] at this
  set K := (Sᶜ.image κ).card with hK
  have h4 := count_parts (N := 4) le_rfl ha parts (two.trans hle)
  have hK' : K ≤ 2 * (a + 1) := by
    have h5 := count_parts (N := K + 4) (by omega) ha parts (two.trans hle)
    rw [← hK] at h5
    by_contra hlt
    have := Nat.mul_le_mul_left (K + 4) (not_le.1 hlt)
    have e : (K + 4) * (2 * (a + 1)).succ = 2 * (K + 4) * (a + 1) + (K + 4) := by
      rw [Nat.succ_eq_add_one]; ring
    omega
  rw [← hK] at h4
  have hS := card_compl_add_card S
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hS
  have h4' : 4 * (K : ℝ) + (Sᶜ.card : ℝ) ≤ 2 * 4 * (a + 1) + K := by exact_mod_cast h4
  have hK'' : (K : ℝ) ≤ 2 * (a + 1) := by exact_mod_cast hK'
  have hS' : (Sᶜ.card : ℝ) + S.card = n * 2 := by exact_mod_cast hS
  have hle' : (compCount G S : ℝ) ≤ K := by exact_mod_cast hle
  nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hK''),
    mul_le_mul_of_nonneg_left hle' (by linarith : (0 : ℝ) ≤ t)]

/-- Deleting all vertices but an independent set gives the ratio `t`. -/
theorem le_compCount_picks {a n u k : ℕ} (hk : k < a) (hu : u + 2 * a < n)
    {G : SimpleGraph (Fin n × Bool)} (hG : G ≤ toughGraph a n) :
    2 * (a + 1) ≤ compCount G (picks a n u k)ᶜ := by
  classical
  rw [← card_picks hk hu]
  refine card_le_compCount G _ _ id ?_ (fun v hv => by simpa using hv) Function.injective_id.injOn
  intro p q hp hq h
  rw [notMem_compl] at hp hq
  exact absurd (hG h).2 (picks_apart hk hp hq)

/-- Edges between numbers at distance `2a + k` with `1 ≤ k < a` are needed. -/
theorem adj_of_isTough {a n u k : ℕ} {t : ℝ} (hk : k < a) (hk0 : 0 < k) (ht : 0 ≤ t)
    (hn : (n : ℝ) = (t + 1) * (a + 1))
    {G : SimpleGraph (Fin n × Bool)} (hG : G ≤ toughGraph a n) (tough : IsTough G t)
    (p q : Fin n × Bool) (hp : (p.1 : ℕ) = u) (hq : (q.1 : ℕ) = u + 2 * a + k) :
    G.Adj p q := by
  classical
  by_contra hpq
  have hu : u + 2 * a < n := by have := q.1.2; omega
  set I := picks a n u k with hI
  have hqI : q ∉ I := by
    intro h
    obtain ⟨m, hm, e⟩ := (mem_filter.1 h).2
    have := pick_le (u := u) hk hm
    omega
  let φ (v : Fin n × Bool) := if v = q then (p.1, !p.2) else v
  -- The only neighbour of `q` that is left is the other copy of `p`.
  have only : ∀ v ∈ I, G.Adj q v → v = (p.1, !p.2) := by
    intro v hv h
    obtain ⟨m, hm, e⟩ := (mem_filter.1 hv).2
    have hj := (hG h).2
    have hvp : v.1 = p.1 := by
      apply Fin.ext
      rw [hq, e] at hj
      rw [e, hp]
      unfold Joined pick at *
      split_ifs at * <;> omega
    have hne : v ≠ p := by rintro rfl; exact hpq h.symm
    refine Prod.ext hvp ?_
    by_contra hb
    apply hne
    refine Prod.ext hvp ?_
    change ¬ v.2 = !p.2 at hb
    revert hb
    generalize v.2 = x
    generalize p.2 = y
    revert x y
    decide
  have hφ : ∀ v ∈ I, φ v = v := fun v hv => ite_eq_right fun h => hqI (by rwa [h] at hv)
  have hφq : φ q = (p.1, !p.2) := ite_eq_left rfl
  have left : ∀ v, v ∉ (insert q I)ᶜ → v = q ∨ v ∈ I := by
    intro v hv
    rwa [notMem_compl, mem_insert] at hv
  have hcard : 2 * (a + 1) ≤ compCount G (insert q I)ᶜ := by
    rw [← card_picks hk hu]
    refine card_le_compCount G _ I φ ?_ (fun v hv => by simp [hv]) ?_
    · intro v w hv hw h
      rcases left v hv with e | hv' <;> rcases left w hw with e' | hw'
      · rw [e, e']
      · rw [e] at h ⊢; rw [hφq, hφ w hw']; exact (only w hw' h).symm
      · rw [e'] at h ⊢; rw [hφq, hφ v hv']; exact only v hv' h.symm
      · exact absurd (hG h).2 (picks_apart hk hv' hw')
    · intro v hv w hw h
      rwa [hφ v hv, hφ w hw] at h
  have h1 := tough (insert q I)ᶜ (by omega)
  have h2 := card_compl_add_card (insert q I)
  rw [card_insert_of_notMem hqI, card_picks hk hu, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at h2
  have h2' : ((insert q I)ᶜ.card : ℝ) + (2 * (a + 1) + 1) = n * 2 := by exact_mod_cast h2
  have hcard' : 2 * ((a : ℝ) + 1) ≤ compCount G (insert q I)ᶜ := by exact_mod_cast hcard
  nlinarith [mul_le_mul_of_nonneg_left hcard' ht]

/-- **Minimally `t`-tough graphs can have any minimum degree**, for every rational number `t > 3`.
The toughness of a graph is always rational. -/
theorem exists_minimallyTough_degree_ge (t : ℚ) (ht : 3 < t) (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Nonempty V ∧ IsMinimallyTough G t ∧ ∀ v, d ≤ G.degree v := by
  classical
  obtain ⟨b, hb, c, hc, e⟩ : ∃ b : ℕ, 0 < b ∧ ∃ c : ℕ, 3 * b < c ∧ (t : ℝ) * b = c := by
    have hpos : 0 < t := by linarith
    have hnum : ((t.num.toNat : ℕ) : ℤ) = t.num := Int.toNat_of_nonneg (Rat.num_pos.2 hpos).le
    have hq : t * t.den = (t.num.toNat : ℕ) := by
      rw [Rat.mul_den_eq_num]; exact_mod_cast hnum.symm
    have hden : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
    refine ⟨t.den, t.den_pos, t.num.toNat, ?_, by exact_mod_cast hq⟩
    have : (3 : ℚ) * t.den < (t.num.toNat : ℕ) := by rw [← hq]; nlinarith
    exact_mod_cast this
  let M := 2 * d + 2
  obtain ⟨a, haM⟩ : ∃ a, a + 1 = b * M := ⟨b * M - 1, by
    have : 0 < b * M := Nat.mul_pos hb (by omega)
    omega⟩
  let n := (c + b) * M
  have had : d < a := by
    have : 1 * M ≤ b * M := Nat.mul_le_mul_right _ hb
    omega
  have hn4 : 4 * a + 2 * d + 1 ≤ n := by
    have : (4 * b + 1) * M ≤ (c + b) * M := Nat.mul_le_mul_right _ (by omega)
    have e' : (4 * b + 1) * M = 4 * (b * M) + M := by ring
    change _ ≤ (c + b) * M
    omega
  have hn : (n : ℝ) = ((t : ℝ) + 1) * (a + 1) := by
    have h1 : ((a : ℝ) + 1) = b * M := by exact_mod_cast haM
    rw [h1]
    simp only [n]
    push_cast
    rw [← e]; ring
  have ht' : (3 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨G, hG, tough, min⟩ := exists_minimal_le_of_wellFoundedLT
    (fun G : SimpleGraph (Fin n × Bool) => IsTough G t) (toughGraph a n)
    (isTough_toughGraph (by omega) ht'.le hn)
  refine ⟨Fin n × Bool, inferInstance, G, inferInstance, ⟨(⟨0, by omega⟩, true)⟩, ⟨⟨tough, ?_⟩, ?_⟩, ?_⟩
  · have h1 := le_compCount_picks (u := 0) (k := 0) (by omega : 0 < a) (by omega : 0 + 2 * a < n) hG
    refine ⟨(picks a n 0 0)ᶜ, by omega, ?_⟩
    have h2 := tough (picks a n 0 0)ᶜ (by omega)
    have h3 := card_compl_add_card (picks a n 0 0)
    rw [card_picks (by omega) (by omega), Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at h3
    have h3' : ((picks a n 0 0)ᶜ.card : ℝ) + 2 * (a + 1) = n * 2 := by exact_mod_cast h3
    have h1' : 2 * ((a : ℝ) + 1) ≤ compCount G (picks a n 0 0)ᶜ := by exact_mod_cast h1
    refine le_antisymm h2 ?_
    nlinarith [mul_le_mul_of_nonneg_left h1' (by linarith : (0 : ℝ) ≤ t)]
  · intro e he h
    have := min h (SimpleGraph.deleteEdges_le _)
    induction e using Sym2.ind with
    | mk x y =>
      have := this he
      simp [SimpleGraph.deleteEdges_adj] at this
  · intro v
    have deg : ∀ f : Fin d → Fin n × Bool, Function.Injective f → (∀ i, G.Adj v (f i)) →
        d ≤ G.degree v := by
      intro f hf hadj
      rw [← G.card_neighborFinset_eq_degree]
      calc d = ((univ : Finset (Fin d)).image f).card := by
            rw [card_image_of_injective _ hf]; simp
        _ ≤ _ := card_le_card fun x hx => by
            obtain ⟨i, _, rfl⟩ := mem_image.1 hx
            simpa using hadj i
    have hv := v.1.2
    by_cases hv' : (v.1 : ℕ) + 2 * a + d < n
    · refine deg (fun i => (⟨v.1 + 2 * a + (i + 1), by omega⟩, true)) ?_ fun i =>
        adj_of_isTough (k := i + 1) (by omega) (by omega) (by linarith) hn hG tough _ _ rfl rfl
      intro i j h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Fin.ext (by omega)
    · refine deg (fun i => (⟨v.1 - 2 * a - (i + 1), by omega⟩, true)) ?_ fun i =>
        (adj_of_isTough (u := v.1 - 2 * a - (i + 1)) (k := i + 1) (by omega) (by omega)
          (by linarith) hn hG tough _ _
          rfl (by omega)).symm
      intro i j h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Fin.ext (by omega)

/-- **Hasanvand's conjecture** (arXiv 2505.08131, Conjecture 4.1): no constant times the toughness
bounds the minimum degree of minimally tough graphs. -/
theorem no_constant_bounds_minDegree (c : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (t : ℝ),
      0 < t ∧ IsMinimallyTough G t ∧ c * t ≤ G.minDegree := by
  obtain ⟨d, hd⟩ := exists_nat_ge (c * 4)
  obtain ⟨V, _, G, _, _, hG, hdeg⟩ := exists_minimallyTough_degree_ge 4 (by norm_num) d
  refine ⟨V, inferInstance, G, inferInstance, 4, by norm_num, by exact_mod_cast hG, hd.trans ?_⟩
  exact_mod_cast G.le_minDegree_of_forall_le_degree d hdeg

end Impossible
