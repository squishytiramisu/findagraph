module

public import Impossible.KempeSwap
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Forall2
public import Mathlib.Tactic.FinCases

/-!
# Finite checks for a reduction of the Berge-Fulkerson conjecture

A piece of a cubic graph with six legs meets six perfect matchings in six sets of legs. A list of
six bit masks describes these sets, and `Realizes` says that the rest of the graph allows them.

`run` goes through a table of such lists and accepts a row for one of two reasons. The piece itself
allows the list, or exchanging two of the matchings along a path always leads to an earlier row.
`search` lists what a smaller piece allows, and checks that each list is in the table.
-/

@[expose] public section

namespace Impossible

namespace BergeFulkerson

open Finset

/-! ## Rows of a table -/

/-- One row of a table. -/
inductive Row
  /-- Six perfect matchings of the piece that use each of its edges twice. -/
  | win (xs : List ℕ)
  /-- Exchange the first two sets; each way to pair their legs has a pair from the last list. -/
  | swap (a b : ℕ) (rest pairs : List ℕ)

/-- Insert a number into a sorted list. -/
def insert (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => bif a.ble b then a :: b :: l else b :: insert a l

/-- Sort a list. -/
def sort : List ℕ → List ℕ
  | [] => []
  | a :: l => insert a (sort l)

/-- The mask of the legs `k` and `l`. -/
def pairMask (k l : ℕ) : ℕ := 2 ^ k ||| 2 ^ l

/-- The legs can be paired up without using a pair from `w`. -/
def avoids (w : List ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, l :: ls => ls.any fun k => !w.contains (pairMask l k) && avoids w n (ls.erase k)

/-- The mask `x` selects exactly one of the three half-edges at each vertex. -/
def pm {nv : ℕ} (S : Fin nv → Fin 3 → ℕ) (x : ℕ) : Bool :=
  decide (∀ c,
    (x.testBit (S c 0)).toNat + (x.testBit (S c 1)).toNat + (x.testBit (S c 2)).toNat = 1)

/-- Each bit below `n` is set in exactly two of the masks. -/
def twice (n : ℕ) (xs : List ℕ) : Bool :=
  decide (∀ k < n, xs.countP (fun x => x.testBit k) = 2)

/-- The leg sets of a row. -/
def Row.state : Row → List ℕ
  | .win xs => xs.map (· >>> 12)
  | .swap a b r _ => sort (a :: b :: r)

/-- Check one row, given the rows before it. -/
def Row.check (S : Fin 10 → Fin 3 → ℕ) (known : List (List ℕ)) : Row → Bool
  | .win xs => xs.length == 6 && xs.all (pm S) && twice 12 xs
  | .swap a b r w =>
    w.all (fun c => known.contains (sort ((a ^^^ c) :: (b ^^^ c) :: r))) &&
      !avoids w 6 ((List.range 6).filter fun l => (a ^^^ b).testBit l)

/-- Check a table, and list its leg sets. -/
def run (S : Fin 10 → Fin 3 → ℕ) : List Row → List (List ℕ) → Option (List (List ℕ))
  | [], known => some known
  | r :: rs, known => bif r.check S known then run S rs (r.state :: known) else none

/-- Go through all ways to choose `n` more masks from a list such that no bit is set more than
twice.
`one` and `two` have the bits set at least once and twice so far. -/
def search (test : List ℕ → Bool) : ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | _ + 1, [], n, _, _, acc => n != 0 || test acc
  | fuel + 1, m :: ms, n, one, two, acc =>
    search test fuel ms n one two acc &&
      (n == 0 || m &&& two != 0 ||
        search test fuel (m :: ms) (n - 1) (one ||| m) (two ||| (one &&& m)) (m :: acc))

/-! ## The smaller piece: a 5-cycle with one more vertex -/

/-- The three edges or legs at each vertex. Bits 0 to 5 are edges, and bit `6 + l` is leg `l`. -/
def smallSlots (p : Fin 6 → Fin 6) : Fin 6 → Fin 3 → ℕ :=
  ![![0, 4, 5], ![0, 1, 6 + p 0], ![1, 2, 6 + p 1], ![2, 3, 6 + p 2], ![3, 4, 6 + p 3],
    ![5, 6 + p 4, 6 + p 5]]

/-- The perfect matchings of the smaller piece. -/
def smallMatchings (p : Fin 6 → Fin 6) : List ℕ :=
  (List.range 4096).reverse.filter (pm (smallSlots p))

/-- What is checked for one set of three edges removed from the Petersen graph. -/
structure Case where
  /-- The other twelve edges. -/
  ends : Fin 12 → Fin 10 × Fin 10
  /-- The vertex of each leg. -/
  foot : Fin 6 → Fin 10
  /-- The three edges or legs at each vertex. Bit `12 + l` is leg `l`. -/
  slots : Fin 10 → Fin 3 → ℕ
  /-- The legs of the smaller piece, in the first way to attach it. -/
  place₁ : Fin 6 → Fin 6
  /-- The legs of the smaller piece, in the second way to attach it. -/
  place₂ : Fin 6 → Fin 6
  /-- The table. -/
  rows : List Row

/-- All leg sets that the smaller piece allows are in the list. -/
def covered (known : List (List ℕ)) (p : Fin 6 → Fin 6) : Bool :=
  search (fun acc => known.contains (acc.map (· >>> 6))) 30 (smallMatchings p) 6 0 0 []

/-- The table is right, and contains all leg sets that the two smaller graphs allow. -/
def Case.verify (C : Case) : Bool :=
  match run C.slots C.rows [] with
  | none => false
  | some known => covered known C.place₁ && covered known C.place₂

/-! ## Correctness of the checks -/

lemma insert_perm (a : ℕ) (l : List ℕ) : (insert a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
    rw [insert]
    cases a.ble b
    · exact (ih.cons b).trans (.swap a b l)
    · exact .refl _

lemma sort_perm (l : List ℕ) : (sort l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact (insert_perm a _).trans (ih.cons a)

lemma avoids_of_pairing {w : List ℕ} {q : ℕ → ℕ} (n : ℕ) (ls : List ℕ) (hnd : ls.Nodup)
    (hq : ∀ l ∈ ls, q l ∈ ls ∧ q l ≠ l ∧ q (q l) = l ∧ pairMask l (q l) ∉ w) :
    avoids w n ls = true := by
  induction n generalizing ls with
  | zero => rfl
  | succ n ih =>
    cases ls with
    | nil => rfl
    | cons l ls =>
      obtain ⟨h1, h2, h3, h4⟩ := hq l (by simp)
      have hmem : q l ∈ ls := (List.mem_cons.1 h1).resolve_left h2
      have hnd' := (List.nodup_cons.1 hnd)
      rw [avoids, List.any_eq_true]
      refine ⟨q l, hmem, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨by simpa using h4, ih _ (hnd'.2.erase _) fun k hk => ?_⟩
      obtain ⟨hk1, hk2⟩ := (hnd'.2.mem_erase_iff).1 hk
      obtain ⟨g1, g2, g3, g4⟩ := hq k (List.mem_cons_of_mem _ hk2)
      refine ⟨(hnd'.2.mem_erase_iff).2 ⟨fun h => ?_, (List.mem_cons.1 g1).resolve_left fun h => ?_⟩,
        g2, g3, g4⟩
      · have : k = l := by rw [← g3, h, h3]
        exact hnd'.1 (this ▸ hk2)
      · exact hk1 (by rw [← g3, h])

section Realizes

variable {X F : Type*} [Fintype F] [DecidableEq X] [DecidableEq F] (O : Outer X F)

/-- Six perfect matchings of `O` use each edge twice, and their leg sets are the masks in `s`. -/
def Realizes (s : List ℕ) : Prop :=
  ∃ ms : List (Finset F), List.Forall₂ (fun m a => O.IsPM m ∧ O.Trace m a) ms s ∧
    ∀ f, ms.countP (fun m => f ∈ m) = 2

variable {O}

lemma Realizes.perm {s t : List ℕ} (h : Realizes O s) (hst : s.Perm t) : Realizes O t := by
  obtain ⟨ms, h1, h2⟩ := h
  obtain ⟨ns, h3, h4⟩ : Relation.Comp List.Perm
      (List.Forall₂ fun (m : Finset F) a => O.IsPM m ∧ O.Trace m a) ms t := by
    rw [← List.forall₂_comp_perm_eq_perm_comp_forall₂]
    exact ⟨s, h1, hst⟩
  exact ⟨ns, h4, fun f => (h3.countP_eq _) ▸ h2 f⟩

lemma testBit_pairMask (k l : Fin 6) (j : Fin 6) :
    (pairMask k l).testBit j = true ↔ j = k ∨ j = l := by
  revert j k l; decide

omit [Fintype F] [DecidableEq X] [DecidableEq F] in
lemma trace_swap {m m' : Finset F} {a : ℕ} {k l : Fin 6} (h : O.Trace m a)
    (h' : ∀ j, (O.leg j).1 ∈ m' ↔ ((O.leg j).1 ∈ m ↔ ¬(j = k ∨ j = l))) :
    O.Trace m' (a ^^^ pairMask k l) := by
  intro j
  rw [h' j, h j, ← testBit_pairMask, Nat.testBit_xor]
  cases a.testBit j <;> cases (pairMask k l).testBit j <;> simp

variable [Fintype X]

/-- A checked row leads to the goal, if all rows before it do. -/
lemma swap_sound {P : Prop} {known : List (List ℕ)} (hk : ∀ s ∈ known, Realizes O s → P)
    {S : Fin 10 → Fin 3 → ℕ} {a b : ℕ} {r w : List ℕ}
    (h : (Row.swap a b r w).check S known = true) (hr : Realizes O (a :: b :: r)) : P := by
  obtain ⟨ms, h1, h2⟩ := hr
  cases h1 with
  | @cons m _ ms' _ hm h1 =>
  cases h1 with
  | @cons n _ rs _ hn h1 =>
  rw [Row.check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hw, hav⟩ := h
  obtain ⟨q, hq⟩ := Outer.exists_swap hm.1 hn.1
  have hd : ∀ l : Fin 6, (O.leg l).1 ∈ symmDiff m n ↔ (a ^^^ b).testBit l = true := by
    intro l
    rw [mem_symmDiff, hm.2 l, hn.2 l, Nat.testBit_xor]
    cases a.testBit l <;> cases b.testBit l <;> simp
  by_contra hP
  refine absurd (avoids_of_pairing (w := w)
    (q := fun k => if hk : k < 6 then (q ⟨k, hk⟩ : Fin 6) else k) 6 _
    (List.nodup_range.filter _) fun k hk' => ?_) (by rw [hav]; simp)
  rw [List.mem_filter, List.mem_range] at hk'
  obtain ⟨hk6, hkd⟩ := hk'
  obtain ⟨g1, g2, g3, m', n', hm', hn', tm, tn, hc⟩ := hq ⟨k, hk6⟩ ((hd _).2 hkd)
  simp only [hk6, dite_true, Fin.is_lt, Fin.eta, List.mem_filter, List.mem_range, true_and]
  refine ⟨(hd _).1 g1, fun h => g2 (Fin.ext h), congrArg Fin.val g3, fun hin => hP ?_⟩
  have hkn := hw _ hin
  rw [List.contains_iff_mem] at hkn
  refine hk _ hkn (Realizes.perm ?_ (sort_perm _).symm)
  refine ⟨m' :: n' :: rs, .cons ⟨hm', trace_swap hm.2 tm⟩ (.cons ⟨hn', trace_swap hn.2 tn⟩ h1), ?_⟩
  intro f
  have := h2 f
  have := hc f
  simp only [List.countP_cons, decide_eq_true_eq] at *
  omega

/-- All leg sets of a checked table lead to the goal. -/
lemma run_sound {P : Prop} {S : Fin 10 → Fin 3 → ℕ}
    (hwin : ∀ xs : List ℕ, xs.length = 6 → (∀ x ∈ xs, pm S x = true) → twice 12 xs = true →
      Realizes O (xs.map (· >>> 12)) → P)
    (rows : List Row) (known known' : List (List ℕ)) (hk : ∀ s ∈ known, Realizes O s → P)
    (h : run S rows known = some known') : ∀ s ∈ known', Realizes O s → P := by
  induction rows generalizing known with
  | nil => cases h; exact hk
  | cons r rs ih =>
    rw [run] at h
    cases hc : r.check S known with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      refine ih _ (fun s hs => ?_) h
      rcases List.mem_cons.1 hs with rfl | hs
      · cases r with
        | win xs =>
          simp only [Row.check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
          exact hwin xs hc.1.1 hc.1.2 hc.2
        | swap a b r w => exact fun hr => swap_sound hk hc (hr.perm (sort_perm _))
      · exact hk s hs

end Realizes

/-- The search reaches every choice of masks that sets each bit below `w` twice. -/
lemma search_sound {test : List ℕ → Bool} {w : ℕ} (fuel : ℕ) (ms : List ℕ) (n one two : ℕ)
    (acc s : List ℕ) (hms : ∀ m ∈ ms, m < 2 ^ w) (hs : ∀ x ∈ s, x ∈ ms) (hn : s.length = n)
    (hone : ∀ k < w, one.testBit k = true ↔ 1 ≤ acc.countP fun x => x.testBit k)
    (htwo : ∀ k < w, two.testBit k = true ↔ 2 ≤ acc.countP fun x => x.testBit k)
    (hcov : ∀ k < w, (s.countP fun x => x.testBit k) + (acc.countP fun x => x.testBit k) = 2)
    (h : search test fuel ms n one two acc = true) :
    ∃ acc', acc'.Perm (s ++ acc) ∧ test acc' = true := by
  induction fuel generalizing ms n one two acc s with
  | zero => cases h
  | succ fuel ih =>
    cases ms with
    | nil =>
      have h0 : s = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using hs x hx
      subst h0
      subst hn
      exact ⟨acc, .refl _, by simpa [search] using h⟩
    | cons m ms =>
      rw [search, Bool.and_eq_true] at h
      by_cases hm : m ∈ s
      · obtain ⟨t, ht⟩ : ∃ t, s.Perm (m :: t) := ⟨_, List.perm_cons_erase hm⟩
        have hcount : ∀ k, (s.countP fun x => x.testBit k) =
            (t.countP fun x => x.testBit k) + if m.testBit k = true then 1 else 0 := fun k => by
          rw [ht.countP_eq, List.countP_cons]
        have hlen := ht.length_eq
        rw [List.length_cons] at hlen
        have hand : m &&& two = 0 := by
          refine Nat.eq_of_testBit_eq fun k => ?_
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hk : k < w
          · have h1 := hcov k hk
            have h2 := htwo k hk
            have h3 := hcount k
            cases hb : m.testBit k
            · rfl
            · rw [hb] at h3
              rw [Bool.true_and, ← Bool.not_eq_true, h2]
              simp only [ite_true] at h3
              omega
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hms m (by simp))
              (Nat.pow_le_pow_right (by omega) (not_lt.1 hk))), Bool.false_and]
        have h' : search test fuel (m :: ms) (n - 1) (one ||| m) (two ||| (one &&& m)) (m :: acc) =
            true := by
          have hn0 : (n == 0) = false := by simp; omega
          simpa [hn0, hand] using h.2
        obtain ⟨acc', h1, h2⟩ := ih (m :: ms) (n - 1) _ _ (m :: acc) t hms
          (fun x hx => hs x (ht.mem_iff.2 (List.mem_cons_of_mem _ hx))) (by omega)
          (fun k hk => by
            rw [Nat.testBit_or, Bool.or_eq_true, hone k hk, List.countP_cons]
            cases m.testBit k <;> simp)
          (fun k hk => by
            rw [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, hone k hk,
              htwo k hk, List.countP_cons]
            cases m.testBit k <;>
              simp only [Bool.false_eq_true, and_false, or_false, and_true, reduceIte] <;> omega)
          (fun k hk => by
            have h1 := hcov k hk
            have h2 := hcount k
            rw [List.countP_cons]
            omega) h'
        exact ⟨acc', h1.trans (List.perm_middle.trans (ht.symm.append_right acc)), h2⟩
      · exact ih ms n one two acc s (fun x hx => hms x (List.mem_cons_of_mem _ hx))
          (fun x hx => (List.mem_cons.1 (hs x hx)).resolve_left fun h => hm (h ▸ hx))
          hn hone htwo hcov h.1

lemma covered_sound {known : List (List ℕ)} {p : Fin 6 → Fin 6} (h : covered known p = true)
    (xs : List ℕ) (hlen : xs.length = 6) (hxs : ∀ x ∈ xs, x < 4096 ∧ pm (smallSlots p) x = true)
    (hcov : ∀ k < 12, (xs.countP fun x => x.testBit k) = 2) :
    ∃ s ∈ known, s.Perm (xs.map (· >>> 6)) := by
  have hmem : ∀ x, x ∈ smallMatchings p ↔ x < 4096 ∧ pm (smallSlots p) x = true := fun x => by
    rw [smallMatchings, List.mem_filter, List.mem_reverse, List.mem_range]
  rw [covered] at h
  generalize smallMatchings p = ms at h hmem
  obtain ⟨acc, h1, h2⟩ := search_sound (w := 12) 30 ms 6 0 0 [] xs
    (fun m hm => ((hmem m).1 hm).1) (fun x hx => (hmem x).2 (hxs x hx)) hlen (by simp) (by simp)
    (by simpa using hcov) h
  rw [List.contains_iff_mem] at h2
  exact ⟨_, h2, (by simpa using h1 : acc.Perm xs).map _⟩

end BergeFulkerson

end Impossible
