module

public import Impossible.BergeFulkersonTables
public import Impossible.PerfectMatchingCovers
public import Mathlib.Algebra.BigOperators.Fin

/-!
# A smallest counterexample to the Berge-Fulkerson conjecture

The conjecture says that every bridgeless cubic graph has six perfect matchings that together use
each edge exactly twice. `smallest_bergeFulkerson_counterexample_petersen_free` proves that a
smallest counterexample does not contain the Petersen graph minus three disjoint edges.

The proof replaces such a piece by a 5-cycle with one more vertex, which has four vertices fewer.
There are two ways to attach it, and at least one gives a graph without a bridge. Six matchings of
the smaller graph can then be changed along paths until they extend to the piece.
-/

@[expose] public section

namespace Impossible

open Finset BergeFulkerson

namespace CubicMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : CubicMultigraph V E)

/-- Six perfect matchings, repeats allowed, that use each edge exactly twice. -/
def HasBergeFulkerson : Prop :=
  ∃ M : Fin 6 → Finset E, (∀ i, G.IsPerfectMatching (M i)) ∧
    ∀ e, (univ.filter fun i => e ∈ M i).card = 2

/-- A nonempty connected bridgeless cubic multigraph without such matchings. -/
def IsBergeFulkersonCounterexample : Prop :=
  Nonempty V ∧ G.IsConnected ∧ G.IsBridgeless ∧ ¬ G.HasBergeFulkerson

lemma hasBergeFulkerson_iff_list : G.HasBergeFulkerson ↔
    ∃ Ms : List (Finset E), Ms.length = 6 ∧ (∀ M ∈ Ms, G.IsPerfectMatching M) ∧
      ∀ e, Ms.countP (fun M => e ∈ M) = 2 := by
  constructor
  · rintro ⟨M, h1, h2⟩
    refine ⟨[M 0, M 1, M 2, M 3, M 4, M 5], rfl, by simp [h1], fun e => ?_⟩
    rw [← h2 e, card_filter]
    simp only [List.countP_cons, List.countP_nil, Fin.sum_univ_six, decide_eq_true_eq]
    omega
  · rintro ⟨Ms, h6, h1, h2⟩
    match Ms, h6 with
    | [a, b, c, d, f, g], _ =>
      refine ⟨![a, b, c, d, f, g], fun i => h1 _ (by fin_cases i <;> simp), fun e => ?_⟩
      have := h2 e
      simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at this
      rw [card_filter, Fin.sum_univ_six]
      simp only [Matrix.cons_val]
      clear h1 h2
      by_cases ha : e ∈ a <;> by_cases hb : e ∈ b <;> by_cases hc : e ∈ c <;>
        by_cases hd : e ∈ d <;> by_cases hf : e ∈ f <;> by_cases hg : e ∈ g <;>
        simp_all

end CubicMultigraph

namespace BergeFulkerson

variable {V E X F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F]

/-! ## Graphs assembled from a piece and the rest -/

/-- `G` consists of `O` and a piece with vertices `Fin nv` and edges `Fin ne`. The three half-edges
at each vertex of the piece are given by `S`: a number below `ne` is an edge, and `ne + l` is the
leg `l`. -/
structure Assembly (G : CubicMultigraph V E) (O : Outer X F) {nv : ℕ} (ne : ℕ)
    (S : Fin nv → Fin 3 → ℕ) where
  edge : F ⊕ Fin ne ≃ E
  outer : X → V
  inner : Fin nv → V
  cover : ∀ v, (∃ x, outer x = v) ∨ ∃ c, inner c = v
  outer_inj : Function.Injective outer
  disj : ∀ x c, outer x ≠ inner c
  half_inl : ∀ f b x, G.endPt (edge (.inl f), b) = outer x ↔ O.p (f, b) = .inl x
  half_inr : ∀ k b x, G.endPt (edge (.inr k), b) ≠ outer x
  slot : Fin nv → Fin 3 → E × Bool
  slot_inj : ∀ c, Function.Injective (slot c)
  slot_end : ∀ c s, G.endPt (slot c s) = inner c
  slot_lt : ∀ c s, S c s < ne + 6
  slot_int : ∀ c s (k : Fin ne), S c s = k → (slot c s).1 = edge (.inr k)
  slot_leg : ∀ c s (l : Fin 6), S c s = ne + l → (slot c s).1 = edge (.inl (O.leg l).1)

namespace Assembly

variable {G : CubicMultigraph V E} {O : Outer X F} {nv ne : ℕ} {S : Fin nv → Fin 3 → ℕ}
  (A : Assembly G O ne S)

include A

omit [Fintype X] in
/-- A perfect matching of `G` is one of `O` together with one of the piece. -/
lemma isPerfectMatching_iff {M : Finset E} {m : Finset F} {x : ℕ}
    (hm : ∀ f, f ∈ m ↔ A.edge (.inl f) ∈ M)
    (hi : ∀ k : Fin ne, x.testBit k = true ↔ A.edge (.inr k) ∈ M)
    (hl : ∀ l : Fin 6, x.testBit (ne + l) = true ↔ (O.leg l).1 ∈ m) :
    G.IsPerfectMatching M ↔ O.IsPM m ∧ pm S x = true := by
  have hout : ∀ v, (univ.filter fun h : E × Bool => h.1 ∈ M ∧ G.endPt h = A.outer v).card =
      (univ.filter fun h : F × Bool => h.1 ∈ m ∧ O.p h = .inl v).card := by
    intro v
    symm
    refine card_bij (fun h _ => (A.edge (.inl h.1), h.2)) ?_ ?_ ?_
    · intro h hh
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      exact ⟨(hm _).1 hh.1, (A.half_inl _ _ _).2 hh.2⟩
    · rintro ⟨f, b⟩ _ ⟨g, c⟩ _ h
      simpa using h
    · rintro ⟨e, b⟩ hh
      simp only [mem_filter, mem_univ, true_and] at hh
      obtain ⟨f | k, rfl⟩ := A.edge.surjective e
      · exact ⟨(f, b), by simpa [hm f] using ⟨hh.1, (A.half_inl _ _ _).1 hh.2⟩, rfl⟩
      · exact absurd hh.2 (A.half_inr _ _ _)
  have hinc : ∀ c, G.incHalf (A.inner c) = univ.image (A.slot c) := by
    intro c
    refine (eq_of_subset_of_card_le (fun h hh => ?_) ?_).symm
    · obtain ⟨s, _, rfl⟩ := mem_image.1 hh
      exact mem_filter.2 ⟨mem_univ _, A.slot_end c s⟩
    · rw [G.card_incHalf, card_image_of_injective _ (A.slot_inj c)]; simp
  have hbit : ∀ c s, (A.slot c s).1 ∈ M ↔ x.testBit (S c s) = true := by
    intro c s
    by_cases h : S c s < ne
    · rw [A.slot_int c s ⟨_, h⟩ rfl, ← hi ⟨_, h⟩]
    · have hlt := A.slot_lt c s
      have he : S c s = ne + (⟨S c s - ne, by omega⟩ : Fin 6) := by simp; omega
      rw [A.slot_leg c s _ he, ← hm, ← hl, ← he]
  have hin : ∀ c, (univ.filter fun h : E × Bool => h.1 ∈ M ∧ G.endPt h = A.inner c).card =
      (x.testBit (S c 0)).toNat + (x.testBit (S c 1)).toNat + (x.testBit (S c 2)).toNat := by
    intro c
    have h1 : (univ.filter fun h : E × Bool => h.1 ∈ M ∧ G.endPt h = A.inner c) =
        (G.incHalf (A.inner c)).filter fun h => h.1 ∈ M := by
      ext h; simp [CubicMultigraph.incHalf, and_comm]
    rw [h1, hinc, filter_image, card_image_of_injective _ (A.slot_inj c), card_filter,
      Fin.sum_univ_three]
    simp only [hbit]
    cases x.testBit (S c 0) <;> cases x.testBit (S c 1) <;> cases x.testBit (S c 2) <;> rfl
  constructor
  · intro h
    refine ⟨fun v => (hout v).symm.trans (h _), ?_⟩
    rw [pm, decide_eq_true_eq]
    exact fun c => (hin c).symm.trans (h _)
  · rintro ⟨h1, h2⟩ v
    rw [pm, decide_eq_true_eq] at h2
    obtain ⟨y, rfl⟩ | ⟨c, rfl⟩ := A.cover v
    · exact (hout y).trans (h1 y)
    · exact (hin c).trans (h2 c)

omit [Fintype X] in
/-- Six matchings of `G` give six masks of the piece whose leg sets `O` realizes. -/
lemma restrict (h : G.HasBergeFulkerson) : ∃ xs : List ℕ, xs.length = 6 ∧
    (∀ x ∈ xs, x < 2 ^ (ne + 6) ∧ pm S x = true) ∧
    (∀ k < ne + 6, xs.countP (fun x => x.testBit k) = 2) ∧ Realizes O (xs.map (· >>> ne)) := by
  obtain ⟨Ms, h6, h1, h2⟩ := G.hasBergeFulkerson_iff_list.1 h
  let bit : Fin (ne + 6) → E := Fin.append (fun k => A.edge (.inr k))
    fun l => A.edge (.inl (O.leg l).1)
  let mask : Finset E → ℕ := fun M => Nat.ofBits fun k => decide (bit k ∈ M)
  let out : Finset E → Finset F := fun M => univ.filter fun f => A.edge (.inl f) ∈ M
  have hbit : ∀ M (k : Fin (ne + 6)), (mask M).testBit k = decide (bit k ∈ M) := fun M k =>
    Nat.testBit_ofBits_lt _ _ k.2
  have hint : ∀ M (k : Fin ne), (mask M).testBit k = true ↔ A.edge (.inr k) ∈ M := fun M k => by
    have := hbit M (k.castAdd 6)
    rw [Fin.val_castAdd] at this
    simp [this, bit]
  have hleg : ∀ M (l : Fin 6), (mask M).testBit (ne + l) = true ↔ (O.leg l).1 ∈ out M :=
    fun M l => by
      have := hbit M (l.natAdd ne)
      rw [Fin.val_natAdd] at this
      simp [this, bit, out]
  have hpm := fun M hM => (A.isPerfectMatching_iff (m := out M) (by simp [out]) (hint M) (hleg M)).1
    (h1 M hM)
  refine ⟨Ms.map mask, by simpa using h6, ?_, ?_, Ms.map out, ?_, ?_⟩
  · intro x hx
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hx
    exact ⟨Nat.ofBits_lt_two_pow _, (hpm M hM).2⟩
  · intro k hk
    rw [List.countP_map, ← h2 (bit ⟨k, hk⟩)]
    exact List.countP_congr fun M _ => by simp [hbit M ⟨k, hk⟩]
  · rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    refine fun M hM => ⟨(hpm M hM).1, fun l => ?_⟩
    rw [Function.comp_apply, Nat.testBit_shiftRight, hleg]
  · intro f
    rw [List.countP_map, ← h2 (A.edge (.inl f))]
    exact List.countP_congr fun M _ => by simp [out]

omit [Fintype X] in
/-- Six matchings of `O` and six of the piece with the same leg sets give six matchings of `G`. -/
lemma extend (xs : List ℕ) (h6 : xs.length = 6) (hpm : ∀ x ∈ xs, pm S x = true)
    (h2 : twice ne xs = true) (hr : Realizes O (xs.map (· >>> ne))) : G.HasBergeFulkerson := by
  classical
  obtain ⟨ms, h1, h3⟩ := hr
  have key : ∃ Ms : List (Finset E), Ms.length = xs.length ∧ (∀ M ∈ Ms, G.IsPerfectMatching M) ∧
      (∀ f, Ms.countP (fun M => A.edge (.inl f) ∈ M) = ms.countP fun m => f ∈ m) ∧
      ∀ k : Fin ne, Ms.countP (fun M => A.edge (.inr k) ∈ M) = xs.countP fun x => x.testBit k := by
    clear h6 h2 h3
    induction xs generalizing ms with
    | nil => cases h1; exact ⟨[], rfl, by simp, by simp, by simp⟩
    | cons x xs ih =>
      rw [List.map_cons] at h1
      cases h1 with
      | @cons m _ ms _ hm h1 =>
      obtain ⟨Ms, g1, g2, g3, g4⟩ := ih (fun y hy => hpm y (List.mem_cons_of_mem _ hy)) ms h1
      let M : Finset E := univ.filter fun e =>
        Sum.elim (fun f => f ∈ m) (fun k : Fin ne => x.testBit k = true) (A.edge.symm e)
      have hM1 : ∀ f, A.edge (.inl f) ∈ M ↔ f ∈ m := fun f => by simp [M]
      have hM2 : ∀ k : Fin ne, A.edge (.inr k) ∈ M ↔ x.testBit k = true := fun k => by simp [M]
      have hM : G.IsPerfectMatching M :=
        (A.isPerfectMatching_iff (fun f => (hM1 f).symm) (fun k => (hM2 k).symm) fun l => by
          rw [← Nat.testBit_shiftRight]; exact (hm.2 l).symm).2 ⟨hm.1, hpm x (by simp)⟩
      refine ⟨M :: Ms, by simp [g1], ?_, ?_, ?_⟩
      · intro N hN
        rcases List.mem_cons.1 hN with rfl | hN
        · exact hM
        · exact g2 N hN
      · intro f; simp [List.countP_cons, g3, hM1]
      · intro k; simp [List.countP_cons, g4, hM2]
  obtain ⟨Ms, g1, g2, g3, g4⟩ := key
  refine G.hasBergeFulkerson_iff_list.2 ⟨Ms, g1.trans h6, g2, fun e => ?_⟩
  obtain ⟨f | k, rfl⟩ := A.edge.surjective e
  · exact (g3 f).trans (h3 f)
  · rw [twice, decide_eq_true_eq] at h2
    exact (g4 k).trans (h2 k k.2)

/-! ## Paths outside the piece -/

omit A [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F] in
/-- Two vertices or legs of `O` that an edge joins. -/
def _root_.Impossible.Outer.Adj (O : Outer X F) (u v : X ⊕ Fin 6) : Prop :=
  ∃ f b, O.p (f, b) = u ∧ O.p (f, !b) = v

omit [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F] in
/-- In a bridgeless graph, each leg is joined to another leg outside the piece. -/
lemma exists_leg_path [Nonempty (Fin nv)] (hB : G.IsBridgeless) (l₀ : Fin 6) :
    ∃ l, l ≠ l₀ ∧ Relation.ReflTransGen O.Adj (.inr l₀) (.inr l) := by
  by_contra hno
  push Not at hno
  obtain ⟨⟨f₀, b₀⟩, hl₀⟩ : ∃ h, O.leg l₀ = h := ⟨_, rfl⟩
  have hp : O.p (f₀, b₀) = .inr l₀ := (O.leg_iff _ _).2 hl₀.symm
  have hstep : Relation.ReflTransGen O.Adj (.inr l₀) (O.p (f₀, !b₀)) :=
    .single ⟨f₀, b₀, hp, rfl⟩
  have hne : ∀ l, O.p (f₀, !b₀) = .inr l → l ≠ l₀ := by
    rintro l h rfl
    have := ((O.leg_iff _ _).1 h).trans hl₀
    simp at this
  let R : V → Prop := fun v => ∃ x, v = A.outer x ∧ Relation.ReflTransGen O.Adj (.inr l₀) (.inl x)
  cases hq : O.p (f₀, !b₀) with
  | inr l => exact hno l (hne l hq) (hq ▸ hstep)
  | inl x =>
    obtain ⟨c⟩ := ‹Nonempty (Fin nv)›
    refine absurd (hB (A.edge (.inl f₀)) (A.outer x) (A.inner c)) ?_
    have hside : ∀ f b, f ≠ f₀ → R (G.endPt (A.edge (.inl f), b)) →
        R (G.endPt (A.edge (.inl f), !b)) := by
      rintro f b hf ⟨y, hy, hr⟩
      have hy := (A.half_inl _ _ _).1 hy
      have hr' := hr.tail ⟨f, b, hy, rfl⟩
      cases hz : O.p (f, !b) with
      | inl z => exact ⟨z, (A.half_inl _ _ _).2 hz, hz ▸ hr'⟩
      | inr l =>
        by_cases hl : l = l₀
        · subst hl
          have := ((O.leg_iff _ _).1 hz).trans hl₀
          exact absurd (congrArg Prod.fst this) hf
        · exact absurd (hz ▸ hr') (hno l hl)
    refine G.not_reflTransGen_adjWithout_of_cut (S := R) ?_ ⟨x, rfl, hq ▸ hstep⟩
      fun ⟨y, hy, _⟩ => A.disj y c hy.symm
    intro e he
    obtain ⟨f | k, rfl⟩ := A.edge.surjective e
    · have hf : f ≠ f₀ := fun h => he (h ▸ rfl)
      exact ⟨hside f false hf, hside f true hf⟩
    · exact ⟨fun ⟨y, hy, _⟩ => absurd hy (A.half_inr k false y),
        fun ⟨y, hy, _⟩ => absurd hy (A.half_inr k true y)⟩

end Assembly

/-! ## The smaller graph -/

/-- The vertex of the smaller piece where each of its places for a leg is. -/
def seat : Fin 6 → Fin 6 := ![1, 2, 3, 4, 5, 5]

/-- The ends of the edges of the smaller piece: a 5-cycle, and an edge from vertex 0 to vertex 5. -/
def smallEnds : Fin 6 → Bool → Fin 6
  | k, false => ![0, 1, 2, 3, 4, 0] k
  | k, true => ![1, 2, 3, 4, 0, 5] k

/-- The half-edges at each vertex of the smaller piece, and its places for legs. -/
def smallHalf : Fin 6 → Fin 3 → (Fin 6 × Bool) ⊕ Fin 6 :=
  ![![.inl (0, false), .inl (4, true), .inl (5, false)],
    ![.inl (0, true), .inl (1, false), .inr 0],
    ![.inl (1, true), .inl (2, false), .inr 1],
    ![.inl (2, true), .inl (3, false), .inr 2],
    ![.inl (3, true), .inl (4, false), .inr 3],
    ![.inl (5, true), .inr 4, .inr 5]]

lemma smallHalf_inj : ∀ c, Function.Injective (smallHalf c) := by decide

lemma smallEnds_eq_iff : ∀ k b c, smallEnds k b = c ↔ ∃ s, smallHalf c s = .inl (k, b) := by decide

lemma seat_eq_iff : ∀ i c, seat i = c ↔ ∃ s, smallHalf c s = .inr i := by decide

section Small

universe u
variable {X F : Type u} [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F]
  (O : Outer X F) (p : Equiv.Perm (Fin 6))

/-- The end of a half-edge of the smaller graph. -/
def smallEnd : (F ⊕ ULift.{u} (Fin 6)) × Bool → X ⊕ ULift.{u} (Fin 6)
  | (.inl f, b) => (O.p (f, b)).map id fun l => ⟨seat (p.symm l)⟩
  | (.inr k, b) => .inr ⟨smallEnds k.down b⟩

/-- The half-edges at a vertex of the smaller piece. -/
def smallSlot (c : Fin 6) (s : Fin 3) : (F ⊕ ULift.{u} (Fin 6)) × Bool :=
  match smallHalf c s with
  | .inl (k, b) => (.inr ⟨k⟩, b)
  | .inr i => (.inl (O.leg (p i)).1, (O.leg (p i)).2)

omit [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F] in
lemma leg_inj : Function.Injective O.leg := fun k l h => by
  have h1 := (O.leg_iff _ k).2 rfl
  rw [h, (O.leg_iff _ l).2 rfl] at h1
  exact (Sum.inr_injective h1).symm

omit [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F] in
lemma smallSlot_inj (c : Fin 6) : Function.Injective (smallSlot O p c) := by
  intro s t h
  refine smallHalf_inj c ?_
  unfold smallSlot at h
  rcases hs : smallHalf c s with ⟨k, b⟩ | i <;> rcases ht : smallHalf c t with ⟨k', b'⟩ | i' <;>
    rw [hs, ht] at h
  · simpa using h
  · simp at h
  · simp at h
  · have h' : O.leg (p i) = O.leg (p i') := by simpa [Prod.ext_iff] using h
    rw [p.injective (leg_inj O h')]

omit [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F] in
lemma smallEnd_eq_inr (h : (F ⊕ ULift.{u} (Fin 6)) × Bool) (c : Fin 6) :
    smallEnd O p h = .inr ⟨c⟩ ↔ ∃ s, smallSlot O p c s = h := by
  unfold smallSlot
  obtain ⟨f | ⟨⟨k⟩⟩, b⟩ := h
  · have h1 : smallEnd O p (.inl f, b) = .inr ⟨c⟩ ↔
        ∃ l, O.p (f, b) = .inr l ∧ seat (p.symm l) = c := by
      rw [smallEnd]
      cases O.p (f, b) <;> simp
    rw [h1]
    constructor
    · rintro ⟨l, hl, hc⟩
      obtain ⟨s, hs⟩ := (seat_eq_iff _ _).1 hc
      exact ⟨s, by rw [hs]; simp [← (O.leg_iff _ _).1 hl]⟩
    · rintro ⟨s, hs⟩
      rcases hh : smallHalf c s with ⟨k, b'⟩ | i <;> rw [hh] at hs
      · simp at hs
      · refine ⟨p i, (O.leg_iff _ _).2 ?_, ?_⟩
        · simp only [Prod.mk.injEq, Sum.inl.injEq] at hs
          exact (Prod.ext hs.1 hs.2).symm
        · rw [Equiv.symm_apply_apply]; exact (seat_eq_iff _ _).2 ⟨s, hh⟩
  · have h1 : smallEnd O p (.inr ⟨k⟩, b) = .inr ⟨c⟩ ↔ smallEnds k b = c := by simp [smallEnd]
    rw [h1, smallEnds_eq_iff]
    refine exists_congr fun s => ?_
    rcases smallHalf c s with ⟨k', b'⟩ | i <;> simp

omit [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F] in
lemma smallEnd_eq_inl (h : (F ⊕ ULift.{u} (Fin 6)) × Bool) (x : X) :
    smallEnd O p h = .inl x ↔ ∃ f, h.1 = .inl f ∧ O.p (f, h.2) = .inl x := by
  obtain ⟨f | k, b⟩ := h
  · rw [smallEnd]
    cases h : O.p (f, b) <;> simp [h]
  · simp [smallEnd]

/-- The graph in which the smaller piece is attached to `O`. -/
def small (hO : ∀ x, (univ.filter fun h => O.p h = .inl x).card = 3) :
    CubicMultigraph (X ⊕ ULift.{u} (Fin 6)) (F ⊕ ULift.{u} (Fin 6)) where
  fst e := smallEnd O p (e, false)
  snd e := smallEnd O p (e, true)
  cubic v := by
    have h0 : ∀ h : (F ⊕ ULift.{u} (Fin 6)) × Bool,
        (if h.2 then smallEnd O p (h.1, true) else smallEnd O p (h.1, false)) = smallEnd O p h := by
      rintro ⟨e, _ | _⟩ <;> rfl
    simp only [h0]
    obtain x | ⟨⟨c⟩⟩ := v
    · rw [← hO x]
      symm
      refine card_bij (fun h _ => (.inl h.1, h.2)) ?_ ?_ ?_
      · intro h hh
        simp only [mem_filter, mem_univ, true_and] at hh ⊢
        exact (smallEnd_eq_inl O p _ _).2 ⟨h.1, rfl, hh⟩
      · rintro ⟨f, b⟩ _ ⟨g, c⟩ _ h
        simpa using h
      · rintro ⟨e, b⟩ hh
        simp only [mem_filter, mem_univ, true_and] at hh
        obtain ⟨f, rfl, hf⟩ := (smallEnd_eq_inl O p _ _).1 hh
        exact ⟨(f, b), by simpa using hf, rfl⟩
    · have h1 : (univ.filter fun h => smallEnd O p h = .inr ⟨c⟩) =
          univ.image (smallSlot O p c) := by
        ext h; simp [smallEnd_eq_inr]
      rw [h1, card_image_of_injective _ (smallSlot_inj O p c)]
      simp

variable (hO : ∀ x, (univ.filter fun h => O.p h = .inl x).card = 3)

lemma endPt_small (h : (F ⊕ ULift.{u} (Fin 6)) × Bool) :
    (small O p hO).endPt h = smallEnd O p h := by
  obtain ⟨e, _ | _⟩ := h <;> rfl

lemma smallSlots_eq (q : Fin 6 → Fin 6) : ∀ c s, smallSlots q c s =
    match smallHalf c s with
    | .inl (k, _) => (k : ℕ)
    | .inr i => 6 + q i := by
  intro c s
  fin_cases c <;> fin_cases s <;> rfl

/-- The smaller graph consists of `O` and the smaller piece. -/
def smallAssembly : Assembly (small O p hO) O 6 (smallSlots p) where
  edge := Equiv.sumCongr (Equiv.refl _) Equiv.ulift.symm
  outer := .inl
  inner c := .inr ⟨c⟩
  cover := by
    rintro (x | ⟨⟨c⟩⟩)
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨c, rfl⟩
  outer_inj := Sum.inl_injective
  disj _ _ := by simp
  half_inl f b x := by
    rw [endPt_small]
    simp [smallEnd_eq_inl]
  half_inr k b x := by
    rw [endPt_small]
    simp [smallEnd_eq_inl]
  slot := smallSlot O p
  slot_inj := smallSlot_inj O p
  slot_end c s := by
    rw [endPt_small]
    exact (smallEnd_eq_inr O p _ c).2 ⟨s, rfl⟩
  slot_lt c s := by
    rw [smallSlots_eq]
    rcases smallHalf c s with ⟨k, b⟩ | i <;> simp <;> omega
  slot_int c s k h := by
    rw [smallSlots_eq] at h
    unfold smallSlot
    generalize smallHalf c s = t at h ⊢
    rcases t with ⟨k', b⟩ | i <;> simp only at h ⊢
    · rw [Fin.ext h]; rfl
    · omega
  slot_leg c s l h := by
    rw [smallSlots_eq] at h
    unfold smallSlot
    generalize smallHalf c s = t at h ⊢
    rcases t with ⟨k', b⟩ | i <;> simp only at h ⊢
    · omega
    · rw [show p i = l from Fin.ext (by omega)]; rfl

/-! ## The smaller graph has no bridge -/

/-- Distances to vertex 0 in the smaller piece without the edge `k`. -/
def rank (k a : Fin 6) : ℕ :=
  if a = 0 then 0 else if a = 5 then 1 else if a ≤ k then a else 5 - a

lemma rank_step : ∀ k a : Fin 6, a ≠ 0 → (k = 5 → a ≠ 5) →
    ∃ j b, j ≠ k ∧ smallEnds j b = a ∧ rank k (smallEnds j !b) < rank k a := by decide

variable {O p hO}

lemma adjWithout_of_half {e₀ e : F ⊕ ULift.{u} (Fin 6)} (he : e ≠ e₀) (b : Bool) :
    (small O p hO).AdjWithout e₀ (smallEnd O p (e, b)) (smallEnd O p (e, !b)) := by
  cases b
  · exact ⟨e, he, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨e, he, .inr ⟨rfl, rfl⟩⟩

/-- Without the edge `e₀`, vertex 0 of the smaller piece can be reached from its other vertices. -/
lemma reach_zero {e₀ : F ⊕ ULift.{u} (Fin 6)} {k : Fin 6}
    (hk : ∀ j, j ≠ k → (.inr ⟨j⟩ : F ⊕ ULift.{u} (Fin 6)) ≠ e₀) (n : ℕ) (a : Fin 6)
    (ha : k = 5 → a ≠ 5) (hn : rank k a ≤ n) :
    Relation.ReflTransGen ((small O p hO).AdjWithout e₀) (.inr ⟨a⟩) (.inr ⟨0⟩) := by
  induction n generalizing a with
  | zero =>
    by_cases h0 : a = 0
    · rw [h0]
    · obtain ⟨j, b, -, -, h⟩ := rank_step k a h0 ha
      omega
  | succ n ih =>
    by_cases h0 : a = 0
    · rw [h0]
    · obtain ⟨j, b, hj, rfl, h⟩ := rank_step k a h0 ha
      refine .head (adjWithout_of_half (hk j hj) b)
        (ih _ ?_ (show rank k (smallEnds j !b) ≤ n by omega))
      rintro rfl
      have : ∀ j b, j ≠ 5 → smallEnds j b ≠ 5 := by decide
      exact this j _ hj

lemma reach_of_path {e₀ : F ⊕ ULift.{u} (Fin 6)} (h₀ : ∀ f, (.inl f : F ⊕ ULift.{u} (Fin 6)) ≠ e₀)
    {u v : X ⊕ Fin 6} (h : Relation.ReflTransGen O.Adj u v) :
    Relation.ReflTransGen ((small O p hO).AdjWithout e₀)
      (u.map id fun l => ⟨seat (p.symm l)⟩) (v.map id fun l => ⟨seat (p.symm l)⟩) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨f, b, h1, h2⟩ := hstep
    have := adjWithout_of_half (O := O) (p := p) (hO := hO) (h₀ f) b
    rw [smallEnd, smallEnd, h1, h2] at this
    exact ih.tail this

/-- The smaller graph has no bridge if a path outside the piece joins one of the two legs at vertex
5 to a leg at another vertex. -/
lemma small_isBridgeless {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : CubicMultigraph V E} {nv ne : ℕ} {S : Fin nv → Fin 3 → ℕ} (A : Assembly G O (ne + 1) S)
    (hB : G.IsBridgeless) {l : Fin 6} (hl4 : l ≠ p 4) (hl5 : l ≠ p 5)
    (hl : Relation.ReflTransGen O.Adj (.inr (p 4)) (.inr l)) :
    (small O p hO).IsBridgeless ∧ (small O p hO).IsConnected := by
  have hsymm : ∀ e₀ a b, (small O p hO).AdjWithout e₀ a b → (small O p hO).AdjWithout e₀ b a :=
    fun _ _ _ => CubicMultigraph.AdjWithout.symm
  -- The smaller piece stays connected without any one edge.
  have hpiece : ∀ (e₀ : F ⊕ ULift.{u} (Fin 6)) (a : Fin 6),
      Relation.ReflTransGen ((small O p hO).AdjWithout e₀) (.inr ⟨a⟩) (.inr ⟨0⟩) := by
    intro e₀ a
    rcases e₀ with f | ⟨⟨k⟩⟩
    · exact reach_zero (k := 0) (fun j _ => by simp) _ a (fun h => absurd h (by decide)) le_rfl
    · by_cases hka : k = 5 ∧ a = 5
      · obtain ⟨rfl, rfl⟩ := hka
        have h1 := reach_of_path (p := p) (hO := hO) (e₀ := .inr ⟨5⟩) (by simp) hl
        simp only [Sum.map_inr, Equiv.symm_apply_apply] at h1
        refine h1.trans (reach_zero (k := 5) (fun j hj => by simpa using hj) _ _
          (fun _ => ?_) le_rfl)
        have hs : ∀ i, i ≠ 4 → i ≠ 5 → seat i ≠ 5 := by decide
        exact hs _ (fun h => hl4 (by rw [← h, Equiv.apply_symm_apply]))
          fun h => hl5 (by rw [← h, Equiv.apply_symm_apply])
      · exact reach_zero (k := k) (fun j hj => by simpa using hj) _ a (by tauto) le_rfl
  let Rel : V → X ⊕ ULift.{u} (Fin 6) → Prop := fun v w =>
    (∃ x, v = A.outer x ∧ w = .inl x) ∨ (∃ c d, v = A.inner c ∧ w = .inr d)
  have hex : ∀ v, ∃ w, Rel v w := by
    intro v
    obtain ⟨x, rfl⟩ | ⟨c, rfl⟩ := A.cover v
    · exact ⟨_, .inl ⟨x, rfl, rfl⟩⟩
    · exact ⟨_, .inr ⟨c, ⟨0⟩, rfl, rfl⟩⟩
  have hB' : (small O p hO).IsBridgeless := by
    intro e₀
    have hcore : ∀ a b : ULift.{u} (Fin 6),
        Relation.ReflTransGen ((small O p hO).AdjWithout e₀) (.inr a) (.inr b) := fun a b =>
      (hpiece e₀ a.down).trans (CubicMultigraph.rtg_symm (hsymm e₀) (hpiece e₀ b.down))
    have hsame : ∀ v w w', Rel v w → Rel v w' →
        Relation.ReflTransGen ((small O p hO).AdjWithout e₀) w w' := by
      rintro v _ _ (⟨x, rfl, rfl⟩ | ⟨c, d, rfl, rfl⟩) (⟨y, h, rfl⟩ | ⟨c', d', h, rfl⟩)
      · rw [A.outer_inj h]
      · exact absurd h (A.disj _ _)
      · exact absurd h.symm (A.disj _ _)
      · exact hcore _ _
    have hend : ∀ f b, Rel (G.endPt (A.edge (.inl f), b)) (smallEnd O p (.inl f, b)) := by
      intro f b
      rw [smallEnd]
      cases h : O.p (f, b) with
      | inl x => exact .inl ⟨x, (A.half_inl _ _ _).2 h, rfl⟩
      | inr l =>
        obtain ⟨x, hx⟩ | ⟨c, hc⟩ := A.cover (G.endPt (A.edge (.inl f), b))
        · rw [(A.half_inl _ _ _).1 hx.symm] at h; cases h
        · exact .inr ⟨c, _, hc.symm, rfl⟩
    have hin : ∀ k b w, Rel (G.endPt (A.edge (.inr k), b)) w → ∃ d, w = .inr d := by
      rintro k b w (⟨x, h, -⟩ | ⟨c, d, -, h⟩)
      · exact absurd h (A.half_inr _ _ _)
      · exact ⟨d, h⟩
    -- An edge of `G` whose deletion corresponds to that of `e₀`.
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : E, ∀ f, A.edge (.inl f) ≠ g₀ →
        (.inl f : F ⊕ ULift.{u} (Fin 6)) ≠ e₀ := by
      rcases e₀ with f | k
      · exact ⟨A.edge (.inl f), fun g hg h => hg (by rw [Sum.inl_injective h])⟩
      · exact ⟨A.edge (.inr 0), fun g _ => by simp⟩
    have hstep : ∀ u v, G.AdjWithout g₀ u v → ∀ a b, Rel u a → Rel v b →
        Relation.ReflTransGen ((small O p hO).AdjWithout e₀) a b := by
      have hhalf : ∀ e b, e ≠ g₀ → ∀ w w', Rel (G.endPt (e, b)) w → Rel (G.endPt (e, !b)) w' →
          Relation.ReflTransGen ((small O p hO).AdjWithout e₀) w w' := by
        intro e b he w w' hw hw'
        obtain ⟨f | k, rfl⟩ := A.edge.surjective e
        · exact (hsame _ _ _ hw (hend f b)).trans
            ((Relation.ReflTransGen.single (adjWithout_of_half (hg₀ f he) b)).trans
              (hsame _ _ _ (hend f !b) hw'))
        · obtain ⟨d, rfl⟩ := hin _ _ _ hw
          obtain ⟨d', rfl⟩ := hin _ _ _ hw'
          exact hcore _ _
      rintro u v ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ a b ha hb
      · exact hhalf e false he a b ha hb
      · exact hhalf e true he a b ha hb
    have hpath : ∀ u v, Relation.ReflTransGen (G.AdjWithout g₀) u v → ∀ a b, Rel u a → Rel v b →
        Relation.ReflTransGen ((small O p hO).AdjWithout e₀) a b := by
      intro u v h a b ha hb
      induction h generalizing b with
      | refl => exact hsame _ _ _ ha hb
      | @tail v w _ hs ih =>
        obtain ⟨c, hc⟩ := hex v
        exact (ih c hc).trans (hstep _ _ hs _ _ hc hb)
    have hlift : ∀ w, ∃ v, Rel v w := by
      have hnv : ∃ c, ∃ v, v = A.inner c := by
        obtain ⟨x, hx⟩ | ⟨c, hc⟩ := A.cover (G.endPt (A.edge (.inr 0), false))
        · exact absurd hx.symm (A.half_inr _ _ _)
        · exact ⟨c, _, rfl⟩
      obtain ⟨c, v, hv⟩ := hnv
      rintro (x | d)
      · exact ⟨_, .inl ⟨x, rfl, rfl⟩⟩
      · exact ⟨v, .inr ⟨c, d, hv, rfl⟩⟩
    intro w w'
    obtain ⟨v, hv⟩ := hlift w
    obtain ⟨v', hv'⟩ := hlift w'
    exact hpath v v' (hB g₀ v v') w w' hv hv'
  refine ⟨hB', fun a b => ?_⟩
  exact CubicMultigraph.rtg_mono (fun _ _ ⟨e, _, h⟩ => ⟨e, h⟩) (hB' (.inr ⟨0⟩) a b)

end Small

/-! ## Cutting the piece out of a graph -/

/-- The data of a case describe a piece with six legs at different vertices. -/
def Case.WellFormed (C : Case) : Prop :=
  Function.Injective C.foot ∧
  (∀ c, Function.Injective (C.slots c)) ∧
  (∀ c s, C.slots c s < 18) ∧
  (∀ c s (k : Fin 12), C.slots c s = k → (C.ends k).1 = c ∨ (C.ends k).2 = c) ∧
  (∀ k : Fin 12, (∃ s, C.slots (C.ends k).1 s = k) ∧ ∃ s, C.slots (C.ends k).2 s = k) ∧
  (∀ c s (l : Fin 6), C.slots c s = 12 + l → C.foot l = c) ∧
  (∀ l : Fin 6, C.slots (C.foot l) 0 < 12 ∧ C.slots (C.foot l) 1 < 12 ∧
    C.slots (C.foot l) 2 = 12 + l) ∧
  (∀ j k, j ≠ k → C.ends j ≠ C.ends k ∧ C.ends j ≠ (C.ends k).swap) ∧
  ∀ k, (C.ends k).1 ≠ (C.ends k).2

instance (C : Case) : Decidable C.WellFormed := by unfold Case.WellFormed; infer_instance

lemma case_wellFormed : ∀ i, (case i).WellFormed := by decide +kernel

lemma case_places : ∀ i, Function.Bijective (case i).place₁ ∧ Function.Bijective (case i).place₂ ∧
    (case i).place₁ 4 = (case i).place₂ 4 ∧ (case i).place₁ 5 ≠ (case i).place₂ 5 := by
  decide +kernel

section Cut

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] in
lemma card_compl_range (φ : Fin 10 → V) (hφ : Function.Injective φ)
    [Fintype {v : V // ∀ c, φ c ≠ v}] :
    Fintype.card {v : V // ∀ c, φ c ≠ v} + 10 = Fintype.card V := by
  classical
  have h1 : (univ.filter fun v => ∀ c, φ c ≠ v) = (univ.image φ)ᶜ := by ext v; simp
  have h2 := card_compl_add_card (univ.image φ)
  rw [card_image_of_injective _ hφ, card_univ, Fintype.card_fin] at h2
  rw [Fintype.card_subtype, h1, h2]

/-- A graph that contains the piece of a case consists of that piece and an `Outer`. -/
lemma exists_assembly (G : CubicMultigraph V E) (hL : G.IsLoopless) {C : Case} (hC : C.WellFormed)
    (φ : Fin 10 → V) (hφ : Function.Injective φ)
    (hadj : ∀ k, G.Adj (φ (C.ends k).1) (φ (C.ends k).2)) :
    ∃ (X F : Type u) (_ : Fintype X) (_ : Fintype F) (_ : DecidableEq X) (_ : DecidableEq F)
      (O : Outer X F), Nonempty (Assembly G O 12 C.slots) ∧
        (∀ x, (univ.filter fun h => O.p h = .inl x).card = 3) ∧
        Fintype.card X + 10 = Fintype.card V := by
  classical
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := hC
  -- The edges of the piece.
  have h1 : ∀ k, ∃ h : E × Bool, G.endPt h = φ (C.ends k).1 ∧
      G.endPt (h.1, !h.2) = φ (C.ends k).2 := by
    intro k
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hadj k
    · exact ⟨(e, false), h1, h2⟩
    · exact ⟨(e, true), h2, h1⟩
  choose g hg1 hg2 using h1
  let ψ : Fin 12 → E := fun k => (g k).1
  let half : Fin 12 → Fin 10 → E × Bool := fun k c =>
    if (C.ends k).1 = c then g k else ((g k).1, !(g k).2)
  have hhalf1 : ∀ k c, (half k c).1 = ψ k := by intro k c; dsimp only [half]; split_ifs <;> rfl
  have hhalf2 : ∀ k c, (C.ends k).1 = c ∨ (C.ends k).2 = c → G.endPt (half k c) = φ c := by
    intro k c h
    dsimp only [half]
    split_ifs with h1
    · rw [hg1, h1]
    · rw [hg2, h.resolve_left h1]
  have hends : ∀ k b v, G.endPt (ψ k, b) = v → v = φ (C.ends k).1 ∨ v = φ (C.ends k).2 := by
    rintro k b v rfl
    by_cases hb : b = (g k).2
    · subst hb; exact .inl (hg1 k)
    · rw [show b = !(g k).2 by cases b <;> cases h : (g k).2 <;> simp_all]
      exact .inr (hg2 k)
  have hψ : Function.Injective ψ := by
    intro j k h
    by_contra hjk
    obtain ⟨n1, n2⟩ := w8 j k hjk
    have e1 := hends k (g j).2 _ (show G.endPt (ψ k, (g j).2) = φ (C.ends j).1 by
      rw [← h]; exact hg1 j)
    have e2 := hends k (!(g j).2) _ (show G.endPt (ψ k, !(g j).2) = φ (C.ends j).2 by
      rw [← h]; exact hg2 j)
    have n3 := w9 j
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact n3 ((hφ e1).trans (hφ e2).symm)
    · exact n1 (Prod.ext (hφ e1) (hφ e2))
    · exact n2 (Prod.ext (hφ e1) (hφ e2))
    · exact n3 ((hφ e1).trans (hφ e2).symm)
  -- The third half-edge at each vertex with a leg.
  have h2 : ∀ l : Fin 6, ∃ h : E × Bool, G.endPt h = φ (C.foot l) ∧ ∀ k, h.1 ≠ ψ k := by
    intro l
    obtain ⟨a1, a2, a3⟩ := w7 l
    have hne : half ⟨_, a1⟩ (C.foot l) ≠ half ⟨_, a2⟩ (C.foot l) := by
      intro h
      have := hψ (by rw [← hhalf1 _ (C.foot l), h, hhalf1] :
        ψ ⟨C.slots (C.foot l) 0, a1⟩ = ψ ⟨C.slots (C.foot l) 1, a2⟩)
      exact absurd (w2 _ (Fin.mk.inj this)) (by decide)
    obtain ⟨h, b1, b2, b3, -⟩ := G.exists_third_incHalf (φ (C.foot l))
      (hhalf2 ⟨_, a1⟩ _ (w4 _ 0 _ rfl)) (hhalf2 ⟨_, a2⟩ _ (w4 _ 1 _ rfl)) hne
    refine ⟨h, b1, fun k hk => ?_⟩
    have hfoot : (C.ends k).1 = C.foot l ∨ (C.ends k).2 = C.foot l := by
      rcases hends k h.2 (φ (C.foot l)) (by rw [← hk]; exact b1) with h' | h'
      · exact .inl (hφ h').symm
      · exact .inr (hφ h').symm
    have hh : h = half k (C.foot l) := by
      refine Prod.ext (hk.trans (hhalf1 _ _).symm) ?_
      refine G.isLoopless_endPt_inj hL (e := h.1) (b1.trans ?_)
      rw [← hhalf2 k _ hfoot, hk, ← hhalf1 k (C.foot l)]
    obtain ⟨s, hs⟩ : ∃ s, C.slots (C.foot l) s = k := by
      rcases hfoot with h | h
      · rw [← h]; exact (w5 k).1
      · rw [← h]; exact (w5 k).2
    fin_cases s
    · exact b2 (by rw [hh]; congr 1; exact Fin.ext hs.symm)
    · exact b3 (by rw [hh]; congr 1; exact Fin.ext hs.symm)
    · have : C.slots (C.foot l) 2 = k := hs
      omega
  choose leg hleg1 hleg2 using h2
  have hleg : Function.Injective leg := fun k l h => w1 (hφ (by rw [← hleg1, h, hleg1]))
  let slot : Fin 10 → Fin 3 → E × Bool := fun c s =>
    if h : C.slots c s < 12 then half ⟨_, h⟩ c
    else leg ⟨C.slots c s - 12, by have := w3 c s; omega⟩
  have hslot1 : ∀ c s (k : Fin 12), C.slots c s = k → slot c s = half k c := by
    intro c s k h
    have hlt : C.slots c s < 12 := by omega
    simp only [slot, hlt, dite_true]
    congr 1
    exact Fin.ext h
  have hslot2 : ∀ c s (l : Fin 6), C.slots c s = 12 + l → slot c s = leg l := by
    intro c s l h
    have hlt : ¬ C.slots c s < 12 := by omega
    simp only [slot, hlt, dite_false]
    congr 1
    exact Fin.ext (by simp only; omega)
  have hcases : ∀ c s, (∃ k : Fin 12, C.slots c s = k) ∨ ∃ l : Fin 6, C.slots c s = 12 + l := by
    intro c s
    by_cases h : C.slots c s < 12
    · exact .inl ⟨⟨_, h⟩, rfl⟩
    · exact .inr ⟨⟨C.slots c s - 12, by have := w3 c s; omega⟩, by simp only; omega⟩
  have hslot_end : ∀ c s, G.endPt (slot c s) = φ c := by
    intro c s
    obtain ⟨k, hk⟩ | ⟨l, hl⟩ := hcases c s
    · rw [hslot1 c s k hk]; exact hhalf2 k c (w4 c s k hk)
    · rw [hslot2 c s l hl, hleg1, w6 c s l hl]
  have hslot_inj : ∀ c, Function.Injective (slot c) := by
    intro c s t h
    obtain ⟨k, hk⟩ | ⟨l, hl⟩ := hcases c s <;> obtain ⟨k', hk'⟩ | ⟨l', hl'⟩ := hcases c t
    · rw [hslot1 c s k hk, hslot1 c t k' hk'] at h
      have := hψ (by rw [← hhalf1 k c, h, hhalf1] : ψ k = ψ k')
      exact w2 c (by rw [hk, hk', this])
    · rw [hslot1 c s k hk, hslot2 c t l' hl'] at h
      exact absurd (by rw [← h, hhalf1]) (hleg2 l' k)
    · rw [hslot2 c s l hl, hslot1 c t k' hk'] at h
      exact absurd (by rw [h, hhalf1]) (hleg2 l k')
    · rw [hslot2 c s l hl, hslot2 c t l' hl'] at h
      exact w2 c (by rw [hl, hl', hleg h])
  have hslot_all : ∀ c h, G.endPt h = φ c → ∃ s, slot c s = h := by
    intro c h hh
    have : univ.image (slot c) = G.incHalf (φ c) := by
      refine eq_of_subset_of_card_le (fun h hh => ?_) ?_
      · obtain ⟨s, _, rfl⟩ := mem_image.1 hh
        exact mem_filter.2 ⟨mem_univ _, hslot_end c s⟩
      · rw [G.card_incHalf, card_image_of_injective _ (hslot_inj c)]; simp
    have h' : h ∈ univ.image (slot c) := this ▸ mem_filter.2 ⟨mem_univ _, hh⟩
    simpa using h'
  -- What remains.
  let X := {v : V // ∀ c, φ c ≠ v}
  let F := {e : E // ∀ k, e ≠ ψ k}
  have hout : ∀ h : F × Bool, (¬ ∃ l, leg l = (h.1.1, h.2)) → ∀ c, φ c ≠ G.endPt (h.1.1, h.2) := by
    rintro ⟨⟨e, he⟩, b⟩ hno c hc
    obtain ⟨s, hs⟩ := hslot_all c _ hc.symm
    obtain ⟨k, hk⟩ | ⟨l, hl⟩ := hcases c s
    · rw [hslot1 c s k hk] at hs
      exact he k (by rw [← hhalf1 k c, hs])
    · exact hno ⟨l, by rw [← hslot2 c s l hl, hs]⟩
  let O : Outer X F :=
    { p := fun h => if hl : ∃ l, leg l = (h.1.1, h.2) then .inr hl.choose
        else .inl ⟨G.endPt (h.1.1, h.2), hout h hl⟩
      leg := fun l => (⟨(leg l).1, hleg2 l⟩, (leg l).2)
      leg_iff := by
        rintro ⟨⟨e, he⟩, b⟩ l
        constructor
        · intro h
          split_ifs at h with hl
          rw [← Sum.inr_injective h]
          have h3 := hl.choose_spec
          exact Prod.ext (Subtype.ext (congrArg Prod.fst h3).symm) (congrArg Prod.snd h3).symm
        · intro h
          have hl : ∃ l, leg l = (e, b) := ⟨l, by
            simp only [Prod.mk.injEq] at h
            exact Prod.ext (congrArg Subtype.val h.1).symm h.2.symm⟩
          rw [dite_eq_left hl]
          congr 1
          refine hleg (hl.choose_spec.trans ?_)
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (congrArg Subtype.val h.1) h.2 }
  have hOp : ∀ (h : F × Bool) (x : X), O.p h = .inl x ↔ G.endPt (h.1.1, h.2) = x.1 := by
    intro h x
    change (if hl : ∃ l, leg l = (h.1.1, h.2) then Sum.inr hl.choose
        else .inl ⟨G.endPt (h.1.1, h.2), hout h hl⟩ : X ⊕ Fin 6) = .inl x ↔ _
    split_ifs with hl
    · obtain ⟨l, hl⟩ := hl
      refine iff_of_false (by simp) ?_
      rw [← hl, hleg1]
      exact x.2 _
    · rw [Sum.inl.injEq, Subtype.ext_iff]
  have hinner : ∀ k b (x : X), G.endPt (ψ k, b) ≠ x.1 := by
    intro k b x h
    rcases hends k b _ h with h | h <;> exact x.2 _ h.symm
  refine ⟨X, F, inferInstance, inferInstance, inferInstance, inferInstance, O, ⟨?_⟩, ?_, ?_⟩
  · refine
      { edge := Equiv.ofBijective (Sum.elim Subtype.val ψ) ⟨?_, ?_⟩
        outer := Subtype.val
        inner := φ
        cover := fun v => ?_
        outer_inj := Subtype.val_injective
        disj := fun x c h => x.2 c h.symm
        half_inl := fun f b x => (hOp (f, b) x).symm
        half_inr := fun k b x => hinner k b x
        slot := slot
        slot_inj := hslot_inj
        slot_end := hslot_end
        slot_lt := w3
        slot_int := fun c s k h => by rw [hslot1 c s k h, hhalf1]; rfl
        slot_leg := fun c s l h => by rw [hslot2 c s l h]; rfl }
    · rintro (f | k) (f' | k') h
      · exact congrArg _ (Subtype.ext h)
      · exact absurd h (f.2 k')
      · exact absurd h.symm (f'.2 k)
      · exact congrArg _ (hψ h)
    · intro e
      by_cases h : ∃ k, e = ψ k
      · obtain ⟨k, rfl⟩ := h; exact ⟨.inr k, rfl⟩
      · exact ⟨.inl ⟨e, not_exists.1 h⟩, rfl⟩
    · by_cases h : ∃ c, φ c = v
      · exact .inr h
      · exact .inl ⟨⟨v, not_exists.1 h⟩, rfl⟩
  · intro x
    rw [← G.card_incHalf x.1]
    refine card_bij (fun h _ => (h.1.1, h.2)) ?_ ?_ ?_
    · intro h hh
      exact mem_filter.2 ⟨mem_univ _, (hOp h x).1 (mem_filter.1 hh).2⟩
    · rintro ⟨f, b⟩ _ ⟨f', b'⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2
    · rintro ⟨e, b⟩ hh
      have hh := (mem_filter.1 hh).2
      have he : ∀ k, e ≠ ψ k := by rintro k rfl; exact hinner k b x hh
      exact ⟨(⟨e, he⟩, b), mem_filter.2 ⟨mem_univ _, (hOp _ x).2 hh⟩, rfl⟩
  · exact card_compl_range φ hφ

/-- A smallest counterexample contains none of the four pieces. -/
lemma no_case (G : CubicMultigraph V E) (hG : G.IsBergeFulkersonCounterexample)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (G' : CubicMultigraph V' E'), G'.IsBergeFulkersonCounterexample →
        Fintype.card V ≤ Fintype.card V')
    (i : Fin 4) (φ : Fin 10 → V) (hφ : Function.Injective φ)
    (hadj : ∀ k, G.Adj (φ ((case i).ends k).1) (φ ((case i).ends k).2)) : False := by
  obtain ⟨hV, -, hB, hno⟩ := hG
  obtain ⟨X, F, _, _, _, _, O, ⟨A⟩, hO, hcard⟩ :=
    exists_assembly G (G.loopless_of_bridgeless hV hB) (case_wellFormed i) φ hφ hadj
  obtain ⟨b1, b2, h4, h5⟩ := case_places i
  obtain ⟨known, hrun, hc1, hc2⟩ : ∃ known, run (case i).slots (case i).rows [] = some known ∧
      covered known (case i).place₁ = true ∧ covered known (case i).place₂ = true := by
    have h := verify_case i
    rw [Case.verify] at h
    cases hr : run (case i).slots (case i).rows [] with
    | none => rw [hr] at h; cases h
    | some known =>
      rw [hr] at h
      exact ⟨known, rfl, Bool.and_eq_true_iff.1 h⟩
  have hknown := run_sound (O := O) (P := G.HasBergeFulkerson)
    (fun xs h1 h2 h3 h4 => A.extend xs h1 h2 h3 h4) _ [] known (by simp) hrun
  -- A bridgeless smaller graph has six matchings, which lead to matchings of `G`.
  have key : ∀ p : Equiv.Perm (Fin 6), covered known p = true →
      (small O p hO).IsBridgeless ∧ (small O p hO).IsConnected → False := by
    rintro p hp ⟨hB', hC'⟩
    have hbf : (small O p hO).HasBergeFulkerson := by
      by_contra hbf
      have h1 := hmin _ _ (small O p hO) ⟨⟨.inr ⟨0⟩⟩, hC', hB', hbf⟩
      rw [Fintype.card_sum, Fintype.card_ulift, Fintype.card_fin] at h1
      omega
    obtain ⟨xs, h1, h2, h3, h4⟩ := (smallAssembly O p hO).restrict hbf
    obtain ⟨s, hs, hperm⟩ := covered_sound hp xs h1 (by simpa using h2) (by simpa using h3)
    exact hno (hknown s hs (h4.perm hperm.symm))
  obtain ⟨l, hl, hpath⟩ := A.exists_leg_path hB ((case i).place₁ 4)
  by_cases h : l = (case i).place₁ 5
  · exact key (Equiv.ofBijective _ b2) hc2 (small_isBridgeless A hB (l := l)
      (by rw [Equiv.ofBijective_apply, ← h4]; exact hl)
      (by rw [Equiv.ofBijective_apply, h]; exact h5)
      (by rw [Equiv.ofBijective_apply, ← h4]; exact hpath))
  · exact key (Equiv.ofBijective _ b1) hc1 (small_isBridgeless A hB (l := l) hl h hpath)

end Cut

/-! ## The Petersen graph and its symmetries -/

/-- The edges of the Petersen graph: the outer 5-cycle, the spokes and the inner 5-cycle. -/
def petersenEnds : Fin 15 → Fin 10 × Fin 10 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    (5, 7), (6, 8), (7, 9), (5, 8), (6, 9)]

/-- Two edges of the Petersen graph have no common vertex. -/
def PetersenDisjoint (a b : Fin 15) : Prop :=
  (petersenEnds a).1 ≠ (petersenEnds b).1 ∧ (petersenEnds a).1 ≠ (petersenEnds b).2 ∧
    (petersenEnds a).2 ≠ (petersenEnds b).1 ∧ (petersenEnds a).2 ≠ (petersenEnds b).2

instance (a b : Fin 15) : Decidable (PetersenDisjoint a b) := by
  unfold PetersenDisjoint; infer_instance

/-- A symmetry given as a list. -/
def symmetry (t : List ℕ) (v : Fin 10) : Fin 10 := Fin.ofNat 10 (t.getD v 0)

lemma symmetryTable_ok : ∀ e ∈ symmetryTable, Function.Injective (symmetry e.2.2) ∧
    ∀ k : Fin 12, ∃ j : Fin 15, e.1.testBit j = false ∧
      (petersenEnds j = ((case (Fin.ofNat 4 e.2.1)).ends k).map (symmetry e.2.2) (symmetry e.2.2) ∨
        (petersenEnds j).swap =
          ((case (Fin.ofNat 4 e.2.1)).ends k).map (symmetry e.2.2) (symmetry e.2.2)) := by
  decide +kernel

lemma symmetryTable_complete : ∀ a b c : Fin 15, PetersenDisjoint a b → PetersenDisjoint a c →
    PetersenDisjoint b c → ∃ e ∈ symmetryTable, e.1 = 2 ^ a.val ||| 2 ^ b.val ||| 2 ^ c.val := by
  decide +kernel

end BergeFulkerson

/-- A smallest counterexample to the Berge-Fulkerson conjecture does not contain the Petersen graph
minus three disjoint edges `a`, `b`, `c`. That is, no injective map `φ` of the ten vertices sends
the other twelve edges to edges of the counterexample. -/
theorem smallest_bergeFulkerson_counterexample_petersen_free.{u}
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultigraph V E) (hG : G.IsBergeFulkersonCounterexample)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (G' : CubicMultigraph V' E'), G'.IsBergeFulkersonCounterexample →
        Fintype.card V ≤ Fintype.card V')
    (a b c : Fin 15) (hab : PetersenDisjoint a b) (hac : PetersenDisjoint a c)
    (hbc : PetersenDisjoint b c) (φ : Fin 10 → V) (hφ : Function.Injective φ) :
    ¬ ∀ j, j ≠ a → j ≠ b → j ≠ c → G.Adj (φ (petersenEnds j).1) (φ (petersenEnds j).2) := by
  intro hadj
  obtain ⟨e, he, hmask⟩ := symmetryTable_complete a b c hab hac hbc
  obtain ⟨h1, h2⟩ := symmetryTable_ok e he
  refine no_case G hG hmin (Fin.ofNat 4 e.2.1) (φ ∘ symmetry e.2.2) (hφ.comp h1) fun k => ?_
  obtain ⟨j, hj, h⟩ := h2 k
  rw [hmask, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow] at hj
  simp only [decide_eq_false_iff_not] at hj
  have h3 := hadj j (fun h => hj.1.1 (congrArg Fin.val h.symm))
    (fun h => hj.1.2 (congrArg Fin.val h.symm)) fun h => hj.2 (congrArg Fin.val h.symm)
  rcases h with h | h
  · have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [Prod.map_fst, Prod.map_snd] at e1 e2
    rwa [e1, e2] at h3
  · have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [Prod.map_fst, Prod.map_snd, Prod.fst_swap, Prod.snd_swap] at e1 e2
    rw [e1, e2] at h3
    exact h3.symm

end Impossible
