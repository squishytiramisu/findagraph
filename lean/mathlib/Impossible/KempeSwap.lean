module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# Swapping two perfect matchings along a path

An `Outer` is what remains of a cubic graph after a piece with six legs is cut out. Two perfect
matchings of it differ in circuits and in paths that join the legs in pairs, so they can be
exchanged along one such path. `Outer.exists_swap` states this.
-/

@[expose] public section

namespace Impossible

open Finset

/-- A graph with six numbered loose ends. Each half-edge `(f, b)` ends at a vertex or is a leg. -/
structure Outer (X F : Type*) where
  /-- Where a half-edge ends. -/
  p : F × Bool → X ⊕ Fin 6
  /-- The half-edge of a leg. -/
  leg : Fin 6 → F × Bool
  leg_iff : ∀ h l, p h = .inr l ↔ h = leg l

namespace Outer

variable {X F : Type*} [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F] (O : Outer X F)

/-- The edge set `m` has exactly one half-edge at each vertex. -/
def IsPM (m : Finset F) : Prop :=
  ∀ x, (univ.filter fun h : F × Bool => h.1 ∈ m ∧ O.p h = .inl x).card = 1

/-- The bits of `a` say which legs belong to `m`. -/
def Trace (m : Finset F) (a : ℕ) : Prop :=
  ∀ l : Fin 6, (O.leg l).1 ∈ m ↔ a.testBit l = true

/-- The graph on vertices and legs formed by the edges in `K`. -/
def graph (K : Finset F) : SimpleGraph (X ⊕ Fin 6) :=
  SimpleGraph.fromRel fun u v => ∃ f ∈ K, O.p (f, false) = u ∧ O.p (f, true) = v

open Classical in
/-- The edges of `K` that can be reached from `r`. -/
noncomputable def part (K : Finset F) (r : X ⊕ Fin 6) : Finset F :=
  K.filter fun f => (O.graph K).Reachable r (O.p (f, false))

variable {O}

omit [Fintype X] [Fintype F] [DecidableEq F] in
lemma reachable_ends {K : Finset F} {f : F} (hf : f ∈ K) :
    (O.graph K).Reachable (O.p (f, false)) (O.p (f, true)) := by
  by_cases h : O.p (f, false) = O.p (f, true)
  · rw [h]
  · exact SimpleGraph.Adj.reachable
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h, Or.inl ⟨f, hf, rfl, rfl⟩⟩)

omit [Fintype X] [Fintype F] [DecidableEq F] in
lemma mem_part {K : Finset F} {r : X ⊕ Fin 6} (h : F × Bool) :
    h.1 ∈ O.part K r ↔ h.1 ∈ K ∧ (O.graph K).Reachable r (O.p h) := by
  obtain ⟨f, b⟩ := h
  simp only [part, mem_filter]
  refine and_congr_right fun hf => ?_
  cases b
  · rfl
  · exact ⟨fun h => h.trans (reachable_ends hf), fun h => h.trans (reachable_ends hf).symm⟩

omit [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F] in
lemma exists_half_of_reachable {K : Finset F} {r v : X ⊕ Fin 6}
    (h : (O.graph K).Reachable r v) (hne : r ≠ v) : ∃ h : F × Bool, h.1 ∈ K ∧ O.p h = v := by
  obtain ⟨w⟩ := h.symm
  cases w with
  | nil => exact absurd rfl hne
  | cons hadj _ =>
    obtain ⟨_, ⟨f, hf, h1, _⟩ | ⟨f, hf, _, h2⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
    · exact ⟨(f, false), hf, h1⟩
    · exact ⟨(f, true), hf, h2⟩

omit [Fintype X] in
/-- Exchanging two perfect matchings on one component gives a perfect matching. -/
lemma isPM_swap {m n : Finset F} (hm : O.IsPM m) (hn : O.IsPM n) (r : X ⊕ Fin 6) :
    O.IsPM (symmDiff m (O.part (symmDiff m n) r)) := by
  classical
  intro x
  by_cases hx : (O.graph (symmDiff m n)).Reachable r (.inl x)
  · rw [← hn x]
    congr 1
    ext h
    simp only [mem_filter, mem_univ, true_and, and_congr_left_iff]
    intro hh
    simp only [mem_symmDiff, mem_part, hh, hx, and_true]
    tauto
  · rw [← hm x]
    congr 1
    ext h
    simp only [mem_filter, mem_univ, true_and, and_congr_left_iff]
    intro hh
    simp only [mem_symmDiff, mem_part, hh, hx, and_false]
    tauto

omit [Fintype X] [Fintype F] [DecidableEq F] in
/-- A component has at most one vertex more than it has edges. -/
lemma card_reachable_le (K : Finset F) (r : X ⊕ Fin 6) (R : Finset (X ⊕ Fin 6))
    (hR : ∀ v, v ∈ R ↔ (O.graph K).Reachable r v) : R.card ≤ (O.part K r).card + 1 := by
  classical
  have key : ∀ v ∈ R.erase r, ∃ f ∈ O.part K r, ∃ u,
      (O.graph K).dist r u < (O.graph K).dist r v ∧
      ((O.p (f, false) = u ∧ O.p (f, true) = v) ∨ (O.p (f, false) = v ∧ O.p (f, true) = u)) := by
    intro v hv
    obtain ⟨hne, hv⟩ := mem_erase.1 hv
    have hreach := (hR v).1 hv
    obtain ⟨w, hw⟩ := hreach.symm.exists_walk_length_eq_dist
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ u _ hadj w =>
      have hlt : (O.graph K).dist r u < (O.graph K).dist r v := by
        have h1 := SimpleGraph.dist_le w
        rw [SimpleGraph.dist_comm (u := r) (v := v), SimpleGraph.dist_comm (u := r) (v := u), ← hw,
          SimpleGraph.Walk.length_cons]
        omega
      obtain ⟨_, ⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
      · exact ⟨f, (mem_part (f, false)).2 ⟨hf, h1 ▸ hreach⟩, u, hlt, Or.inr ⟨h1, h2⟩⟩
      · exact ⟨f, (mem_part (f, true)).2 ⟨hf, h2 ▸ hreach⟩, u, hlt, Or.inl ⟨h1, h2⟩⟩
  have h1 : (R.erase r).card ≤ (O.part K r).card := by
    rcases (R.erase r).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
    · simp [h0]
    have : Nonempty F := ⟨(key v hv).choose⟩
    choose! g hg u hu he using key
    refine card_le_card_of_injOn g (fun v hv => hg v hv) ?_
    intro v hv w hw hgw
    have h1 := he v hv
    have h2 := he w hw
    have h3 := hu v hv
    have h4 := hu w hw
    rw [← hgw] at h2
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩
    · exact b.symm.trans d
    · rw [a.symm.trans c] at h3; rw [← b.symm.trans d] at h4; omega
    · rw [b.symm.trans d] at h3; rw [← a.symm.trans c] at h4; omega
    · exact a.symm.trans c
  have h2 := pred_card_le_card_erase (s := R) (a := r)
  omega

omit [Fintype X] in
/-- Two perfect matchings differ in no or in two half-edges at each vertex. -/
lemma card_diff_at {m n : Finset F} (hm : O.IsPM m) (hn : O.IsPM n) {x : X}
    (hex : ∃ h : F × Bool, h.1 ∈ symmDiff m n ∧ O.p h = .inl x) :
    (univ.filter fun h : F × Bool => h.1 ∈ symmDiff m n ∧ O.p h = .inl x).card = 2 := by
  obtain ⟨a, ha⟩ := card_eq_one.1 (hm x)
  obtain ⟨b, hb⟩ := card_eq_one.1 (hn x)
  have ha' : ∀ h : F × Bool, h.1 ∈ m ∧ O.p h = .inl x ↔ h = a := fun h => by
    simpa using Finset.ext_iff.1 ha h
  have hb' : ∀ h : F × Bool, h.1 ∈ n ∧ O.p h = .inl x ↔ h = b := fun h => by
    simpa using Finset.ext_iff.1 hb h
  have hmem : ∀ h : F × Bool, h.1 ∈ symmDiff m n ∧ O.p h = .inl x ↔
      (h = a ∧ h ≠ b) ∨ (h = b ∧ h ≠ a) := by
    intro h
    simp only [ne_eq, ← ha', ← hb', mem_symmDiff]
    tauto
  have hab : a ≠ b := by
    obtain ⟨h, hh⟩ := hex
    rcases (hmem h).1 hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 ▸ h2
    · exact (h1 ▸ h2).symm
  rw [show (univ.filter fun h : F × Bool => h.1 ∈ symmDiff m n ∧ O.p h = .inl x) = {a, b} by
    ext h
    rw [mem_filter, hmem h, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨mem_univ _, Or.inl ⟨rfl, hab⟩⟩
      · exact ⟨mem_univ _, Or.inr ⟨rfl, hab.symm⟩⟩]
  exact card_pair hab

/-- A component of the difference of two perfect matchings that has a leg has exactly two. -/
lemma card_legs {m n : Finset F} (hm : O.IsPM m) (hn : O.IsPM n) {l : Fin 6}
    (hl : (O.leg l).1 ∈ symmDiff m n) (B : Finset (Fin 6))
    (hB : ∀ k, k ∈ B ↔ (O.graph (symmDiff m n)).Reachable (.inr l) (.inr k)) : B.card = 2 := by
  classical
  set K := symmDiff m n
  let A : Finset X := univ.filter fun x => (O.graph K).Reachable (.inr l) (.inl x)
  have hR : ∀ v, v ∈ A.disjSum B ↔ (O.graph K).Reachable (.inr l) v := by
    rintro (x | k) <;> simp [A, hB]
  have hle := card_reachable_le K (.inr l) (A.disjSum B) hR
  have hsum : 2 * (O.part K (.inr l)).card = 2 * A.card + B.card := by
    have h1 : (O.part K (.inr l) ×ˢ (univ : Finset Bool)).card =
        ∑ v ∈ A.disjSum B,
          ((O.part K (.inr l) ×ˢ (univ : Finset Bool)).filter fun h => O.p h = v).card :=
      card_eq_sum_card_fiberwise fun h hh => by
        have hh := (mem_product.1 (mem_coe.1 hh)).1
        exact mem_coe.2 ((hR _).2 ((mem_part h).1 hh).2)
    rw [card_product, card_univ, Fintype.card_bool, sum_disjSum] at h1
    have h2 : ∀ x ∈ A,
        ((O.part K (.inr l) ×ˢ (univ : Finset Bool)).filter fun h => O.p h = .inl x).card = 2 := by
      intro x hx
      have hx := (mem_filter.1 hx).2
      rw [← card_diff_at hm hn (exists_half_of_reachable hx (by simp))]
      congr 1
      ext h
      simp only [mem_filter, mem_product, mem_univ, and_true, true_and, mem_part]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hx⟩, h2⟩
    have h3 : ∀ k ∈ B,
        ((O.part K (.inr l) ×ˢ (univ : Finset Bool)).filter fun h => O.p h = .inr k).card = 1 := by
      intro k hk
      have hk := (hB k).1 hk
      have hin : (O.leg k).1 ∈ K := by
        by_cases hlk : l = k
        · exact hlk ▸ hl
        · obtain ⟨h, h1, h2⟩ := exists_half_of_reachable hk (by simpa using hlk)
          exact (O.leg_iff h k).1 h2 ▸ h1
      refine card_eq_one.2 ⟨O.leg k, ?_⟩
      ext h
      simp only [mem_filter, mem_product, mem_univ, and_true, mem_part, mem_singleton, O.leg_iff]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨⟨hin, ((O.leg_iff _ k).2 rfl).symm ▸ hk⟩, rfl⟩
    rw [sum_congr rfl h2, sum_congr rfl h3] at h1
    simp only [sum_const, smul_eq_mul, mul_one] at h1
    omega
  rw [card_disjSum] at hle
  have hpos : 0 < B.card := card_pos.2 ⟨l, (hB l).2 (.refl _)⟩
  omega

/-- The legs in which `m` and `n` differ are paired up by `q`, and `m` and `n` can be exchanged so
that exactly the two legs of any one pair change. No edge is used more or less often. -/
theorem exists_swap {m n : Finset F} (hm : O.IsPM m) (hn : O.IsPM n) :
    ∃ q : Fin 6 → Fin 6, ∀ l, (O.leg l).1 ∈ symmDiff m n →
      (O.leg (q l)).1 ∈ symmDiff m n ∧ q l ≠ l ∧ q (q l) = l ∧
      ∃ m' n', O.IsPM m' ∧ O.IsPM n' ∧
        (∀ k, (O.leg k).1 ∈ m' ↔ ((O.leg k).1 ∈ m ↔ ¬(k = l ∨ k = q l))) ∧
        (∀ k, (O.leg k).1 ∈ n' ↔ ((O.leg k).1 ∈ n ↔ ¬(k = l ∨ k = q l))) ∧
        ∀ f, (if f ∈ m' then 1 else 0) + (if f ∈ n' then 1 else 0) =
          (if f ∈ m then 1 else 0) + (if f ∈ n then 1 else 0) := by
  classical
  let K := symmDiff m n
  let B : Fin 6 → Finset (Fin 6) := fun l =>
    univ.filter fun k => (O.graph K).Reachable (.inr l) (.inr k)
  have hB : ∀ l k, k ∈ B l ↔ (O.graph K).Reachable (.inr l) (.inr k) := by simp [B]
  have hq : ∀ l, (O.leg l).1 ∈ K → ∃ k, k ≠ l ∧ B l = {l, k} := by
    intro l hl
    have h2 := card_legs hm hn hl (B l) (hB l)
    have hmem : l ∈ B l := (hB l l).2 (.refl _)
    obtain ⟨k, hk⟩ := card_eq_one.1 (show ((B l).erase l).card = 1 by
      rw [card_erase_of_mem hmem, h2])
    refine ⟨k, (mem_erase.1 (hk ▸ mem_singleton_self k : k ∈ (B l).erase l)).1, ?_⟩
    rw [← insert_erase hmem, hk]
  choose! q hne hq using hq
  have hin : ∀ l, (O.leg l).1 ∈ K → (O.leg (q l)).1 ∈ K := by
    intro l hl
    have h1 : q l ∈ B l := hq l hl ▸ by simp
    obtain ⟨h, h2, h3⟩ := exists_half_of_reachable ((hB _ _).1 h1) (by simpa using (hne l hl).symm)
    exact (O.leg_iff h _).1 h3 ▸ h2
  refine ⟨q, fun l hl => ⟨hin l hl, hne l hl, ?_, ?_⟩⟩
  · have h1 : (O.graph K).Reachable (.inr l) (.inr (q l)) := (hB _ _).1 (hq l hl ▸ by simp)
    have h2 : l ∈ B (q l) := (hB _ _).2 h1.symm
    rw [hq _ (hin l hl), mem_insert, mem_singleton] at h2
    rcases h2 with h2 | h2
    · exact absurd h2.symm (hne l hl)
    · exact h2.symm
  · have hK : symmDiff n m = K := symmDiff_comm n m
    refine ⟨symmDiff m (O.part K (.inr l)), symmDiff n (O.part K (.inr l)), isPM_swap hm hn _,
      hK ▸ isPM_swap hn hm _, ?_, ?_, ?_⟩
    all_goals
      have hleg : ∀ k, (O.leg k).1 ∈ O.part K (.inr l) ↔ k = l ∨ k = q l := by
        intro k
        rw [mem_part, (O.leg_iff _ k).2 rfl, ← hB, hq l hl, mem_insert, mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨hl, Or.inl rfl⟩
          · exact ⟨hin l hl, Or.inr rfl⟩
    · intro k
      rw [mem_symmDiff, hleg]
      tauto
    · intro k
      rw [mem_symmDiff, hleg]
      tauto
    · intro f
      have hsub : f ∈ O.part K (.inr l) → f ∈ K := fun h => (mem_part (f, false)).1 h |>.1
      by_cases h1 : f ∈ m <;> by_cases h2 : f ∈ n <;>
        by_cases h3 : f ∈ O.part K (.inr l) <;>
        simp_all [mem_symmDiff, K]

end Outer

end Impossible
