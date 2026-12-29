import Findagraph.SimpleGraph

/-!
# Cubic Multipoles, Label Systems, Parity, Kempe Strengthening, and Petersen

Pure Lean 4 core (no Mathlib, no `sorry`, no `admit`, no `axiom`, no `native_decide`,
no `bv_decide`). Every finite fact is proved by `rfl`, `decide` on small split goals,
or direct structural/arithmetic proof.

Covers obligations:
* **L1**: Label counts (10, 7, 15), ordered vertex-triple counts (36, 24, 90), and
  unordered vertex-triple counts (6, 4, 15) for `FourCover` (#57), `FanRaspaud` (#99),
  and `BergeFulkerson` (#98).
* **L2**: Parity lemma for boundary tuples of any cubic multipole (`countLeg i % 2 = V % 2`
  and `V % 2 = K % 2`), and corollary that every cubic 1-pole has an empty relation in
  all three systems.
* **L5**: Explicit Petersen graph is not 4-coverable (#57): it has exactly 6 perfect
  matchings, any two share at least one edge (distinct ones share exactly one), and any
  four miss an edge (or cover some edge 3 times).
* **L6**: Formal cubic multipole model (vertices, internal edges, ordered legs, straight
  edges, parallel edges, self-loops), labellings, boundary relation `Rel`, `join` (with
  `dual` parameter for #95), `selfGlue`, join/self-glue soundness & completeness,
  containment/replacement theorem, and the Kempe strengthening lemma.
* **L7 (finite part)**: Exact relation containments:
  - digon ⊇ single straight edge (all three systems)
  - triangle ⊇ single vertex (all three systems)
  - 4-cycle (legs `0, 1, 2, 3` in cyclic order) ⊇ straight pair `01|23`,
    straight pair `03|12`, and 2-vertex tree `02|13` in `FanRaspaud` (#99).
-/

namespace Findagraph.Multipole

/-! ## Bitmask helpers for subsets of `Fin n` -/

/-- Full bitmask on `n` indices: `2 ^ n - 1`. -/
def fullMask (n : Nat) : Nat := 2 ^ n - 1

/-- Number of bits `< n` set in `a`. -/
def bitCount (n a : Nat) : Nat :=
  sumList (List.finRange n) (fun i => if a.testBit i.val then 1 else 0)

/-- Swap bit `i` and bit `j` in a natural number bitmask. -/
def swapBits (i j a : Nat) : Nat :=
  let bi := a.testBit i
  let bj := a.testBit j
  if bi == bj then a
  else (a ^^^ (1 <<< i)) ^^^ (1 <<< j)

theorem testBit_one_shiftLeft (i k : Nat) : (1 <<< i).testBit k = decide (k = i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i ≤ k
  · simp only [h, decide_true, Bool.true_and]
    by_cases heq : k = i
    · subst heq; simp
    · have hpos : k - i ≠ 0 := by omega
      simp only [heq, decide_false, Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact hpos
  · have hne : k ≠ i := by omega
    simp [h, hne]

theorem testBit_swapBits_self_l (i j a : Nat) :
    (swapBits i j a).testBit i = a.testBit j := by
  unfold swapBits
  by_cases h : i = j
  · subst h; simp
  · cases hbi : a.testBit i <;> cases hbj : a.testBit j
    · simp [hbi]
    · have : (if (false == true) = true then a else a ^^^ 1 <<< i ^^^ 1 <<< j) =
             a ^^^ 1 <<< i ^^^ 1 <<< j := rfl
      simp only [this]
      rw [Nat.testBit_xor, Nat.testBit_xor, testBit_one_shiftLeft, testBit_one_shiftLeft, hbi]
      simp [h]
    · have : (if (true == false) = true then a else a ^^^ 1 <<< i ^^^ 1 <<< j) =
             a ^^^ 1 <<< i ^^^ 1 <<< j := rfl
      simp only [this]
      rw [Nat.testBit_xor, Nat.testBit_xor, testBit_one_shiftLeft, testBit_one_shiftLeft, hbi]
      simp [h]
    · simp [hbi]

theorem testBit_swapBits_self_r (i j a : Nat) :
    (swapBits i j a).testBit j = a.testBit i := by
  unfold swapBits
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    cases hbi : a.testBit i <;> cases hbj : a.testBit j
    · simp [hbj]
    · have : (if (false == true) = true then a else a ^^^ 1 <<< i ^^^ 1 <<< j) =
             a ^^^ 1 <<< i ^^^ 1 <<< j := rfl
      simp only [this]
      rw [Nat.testBit_xor, Nat.testBit_xor, testBit_one_shiftLeft, testBit_one_shiftLeft, hbj]
      simp [hji]
    · have : (if (true == false) = true then a else a ^^^ 1 <<< i ^^^ 1 <<< j) =
             a ^^^ 1 <<< i ^^^ 1 <<< j := rfl
      simp only [this]
      rw [Nat.testBit_xor, Nat.testBit_xor, testBit_one_shiftLeft, testBit_one_shiftLeft, hbj]
      simp [hji]
    · simp [hbj]

theorem testBit_swapBits_other {i j k a : Nat} (hki : k ≠ i) (hkj : k ≠ j) :
    (swapBits i j a).testBit k = a.testBit k := by
  unfold swapBits
  cases hbi : a.testBit i <;> cases hbj : a.testBit j
  · simp
  · have : (if (false == true) = true then a else a ^^^ 1 <<< i ^^^ 1 <<< j) =
           a ^^^ 1 <<< i ^^^ 1 <<< j := rfl
    simp only [this]
    rw [Nat.testBit_xor, Nat.testBit_xor, testBit_one_shiftLeft, testBit_one_shiftLeft]
    simp [hki, hkj]
  · have : (if (true == false) = true then a else a ^^^ 1 <<< i ^^^ 1 <<< j) =
           a ^^^ 1 <<< i ^^^ 1 <<< j := rfl
    simp only [this]
    rw [Nat.testBit_xor, Nat.testBit_xor, testBit_one_shiftLeft, testBit_one_shiftLeft]
    simp [hki, hkj]
  · simp

theorem swapBits_invol (i j a : Nat) : swapBits i j (swapBits i j a) = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hki : k = i
  · subst hki; rw [testBit_swapBits_self_l, testBit_swapBits_self_r]
  · by_cases hkj : k = j
    · subst hkj; rw [testBit_swapBits_self_r, testBit_swapBits_self_l]
    · rw [testBit_swapBits_other hki hkj, testBit_swapBits_other hki hkj]

theorem swapBits_eq_of_testBit_eq {i j a : Nat} (h : a.testBit i = a.testBit j) :
    swapBits i j a = a := by
  unfold swapBits
  simp [h]

theorem lt_two_pow_of_testBit_false {n a : Nat} (h : ∀ k ≥ n, a.testBit k = false) :
    a < 2 ^ n := by
  induction n generalizing a with
  | zero =>
    have ha0 : a = 0 := Nat.eq_of_testBit_eq fun k => by
      rw [Nat.zero_testBit]; exact h k (Nat.zero_le k)
    omega
  | succ n ih =>
    have hdiv : a / 2 < 2 ^ n := ih (fun k hk => by
      rw [← Nat.testBit_succ]
      exact h (k + 1) (by omega))
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    omega

theorem testBit_false_of_lt_two_pow {n a k : Nat} (ha : a < 2 ^ n) (hk : k ≥ n) :
    a.testBit k = false := by
  have hle : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hlt : a < 2 ^ k := Nat.lt_of_lt_of_le ha hle
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hd : a / 2 ^ k = 0 := Nat.div_eq_of_lt hlt
  simp [hd]

private theorem nodup_filter_list {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    cases hp : p a
    · exact ih h.2
    · exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

private theorem nodup_flatMap_list {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∈ f b → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ih hl.2 (fun b hb => hf b (by simp [hb]))
      (fun b hb c hc hne x hxb hxc => hdisj b (by simp [hb]) c (by simp [hc]) hne x hxb hxc), ?_⟩
    intro x hxa y hyt heq
    subst heq
    rw [List.mem_flatMap] at hyt
    rcases hyt with ⟨b, hb, hxb⟩
    have hne : a ≠ b := fun he => hl.1 (he ▸ hb)
    exact hdisj a (by simp) b (by simp [hb]) hne x hxa hxb

theorem swapBits_lt_pow2 {n i j a : Nat} (hi : i < n) (hj : j < n) (ha : a < 2 ^ n) :
    swapBits i j a < 2 ^ n := by
  apply lt_two_pow_of_testBit_false
  intro k hk
  rw [testBit_swapBits_other (by omega) (by omega)]
  exact testBit_false_of_lt_two_pow ha hk

theorem bitCount_swapBits {n i j a : Nat} (hi : i < n) (hj : j < n) :
    bitCount n (swapBits i j a) = bitCount n a := by
  unfold bitCount
  by_cases hij : i = j
  · subst hij
    rw [swapBits_eq_of_testBit_eq rfl]
  · let fi : Fin n := ⟨i, hi⟩
    let fj : Fin n := ⟨j, hj⟩
    have hfij : fi ≠ fj := fun h => hij (congrArg Fin.val h)
    have hsplit : ∀ (g : Fin n → Nat),
        sumList (List.finRange n) g =
          g fi + g fj + sumList (List.finRange n) (fun k => if k = fi || k = fj then 0 else g k) := by
      intro g
      have h1 : ∀ k ∈ List.finRange n,
          g k = (if k = fi then g fi else 0) + (if k = fj then g fj else 0) +
                (if k = fi || k = fj then 0 else g k) := by
        intro k _
        by_cases h1 : k = fi
        · subst h1; simp [hfij]
        · by_cases h2 : k = fj
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [sumList_congr h1, sumList_add, sumList_add,
          sumList_ite_eq (List.finRange n) (List.nodup_finRange n) fi (List.mem_finRange fi) (g fi),
          sumList_ite_eq (List.finRange n) (List.nodup_finRange n) fj (List.mem_finRange fj) (g fj)]
    rw [hsplit (fun k => if (swapBits i j a).testBit k.val then 1 else 0),
        hsplit (fun k => if a.testBit k.val then 1 else 0)]
    have hrest :
        sumList (List.finRange n) (fun k =>
          if (k = fi || k = fj) = true then 0 else if (swapBits i j a).testBit k.val then 1 else 0) =
        sumList (List.finRange n) (fun k =>
          if (k = fi || k = fj) = true then 0 else if a.testBit k.val then 1 else 0) := by
      apply sumList_congr
      intro k _
      by_cases h1 : k = fi
      · simp [h1]
      · by_cases h2 : k = fj
        · simp [h2]
        · have hk1 : k.val ≠ i := fun h => h1 (Fin.ext h)
          have hk2 : k.val ≠ j := fun h => h2 (Fin.ext h)
          simp [h1, h2, testBit_swapBits_other hk1 hk2]
    rw [hrest]
    simp only [fi, fj, testBit_swapBits_self_l, testBit_swapBits_self_r]
    omega

theorem testBit_fullMask {n k : Nat} : (fullMask n).testBit k = decide (k < n) := by
  unfold fullMask
  exact Nat.testBit_two_pow_sub_one n k

theorem bitCount_fullMask (n : Nat) : bitCount n (fullMask n) = n := by
  unfold bitCount
  rw [sumList_congr (g := fun _ => 1)]
  · simp [sumList_const, List.length_finRange]
  · intro i _
    simp [testBit_fullMask, i.isLt]

/-- Three bitmasks partition `Fin n`: pairwise disjoint and union is `fullMask n`. -/
def isMatchingPartition (n a b c : Nat) : Bool :=
  ((a &&& b) == 0) && ((a &&& c) == 0) && ((b &&& c) == 0) &&
  ((a ||| b ||| c) == fullMask n)

theorem isMatchingPartition_iff_exactOne {n a b c : Nat} :
    isMatchingPartition n a b c = true ↔
      (∀ i < n,
        (if a.testBit i then 1 else 0) +
        (if b.testBit i then 1 else 0) +
        (if c.testBit i then 1 else 0) = 1) ∧
      (∀ i ≥ n, a.testBit i = false ∧ b.testBit i = false ∧ c.testBit i = false) := by
  unfold isMatchingPartition
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hab, hac⟩, hbc⟩, hunion⟩
    constructor
    · intro i hi
      have h1 : (a.testBit i && b.testBit i) = false := by
        simpa [Nat.testBit_and] using congrArg (fun x => x.testBit i) hab
      have h2 : (a.testBit i && c.testBit i) = false := by
        simpa [Nat.testBit_and] using congrArg (fun x => x.testBit i) hac
      have h3 : (b.testBit i && c.testBit i) = false := by
        simpa [Nat.testBit_and] using congrArg (fun x => x.testBit i) hbc
      have hu : (a.testBit i || b.testBit i || c.testBit i) = true := by
        have := congrArg (fun x => x.testBit i) hunion
        simpa [Nat.testBit_or, testBit_fullMask, hi] using this
      cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;>
        simp_all
    · intro i hi
      have hnot : ¬ (i < n) := by omega
      have hu : (a.testBit i || b.testBit i || c.testBit i) = false := by
        have := congrArg (fun x => x.testBit i) hunion
        simpa [Nat.testBit_or, testBit_fullMask, hnot] using this
      cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;>
        simp_all
  · rintro ⟨hlt, hge⟩
    have hbit_disj : ∀ (x y : Nat),
        (∀ i, ¬ (x.testBit i = true ∧ y.testBit i = true)) → x &&& y = 0 := by
      intro x y h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · apply hbit_disj; intro i ⟨ha, hb⟩
      by_cases hi : i < n
      · have := hlt i hi; simp only [ha, hb, ↓reduceIte] at this; omega
      · have := (hge i (by omega)).1; simp [this] at ha
    · apply hbit_disj; intro i ⟨ha, hc⟩
      by_cases hi : i < n
      · have := hlt i hi; simp only [ha, hc, ↓reduceIte] at this; omega
      · have := (hge i (by omega)).1; simp [this] at ha
    · apply hbit_disj; intro i ⟨hb, hc⟩
      by_cases hi : i < n
      · have := hlt i hi; simp only [hb, hc, ↓reduceIte] at this; omega
      · have := (hge i (by omega)).2.1; simp [this] at hb
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_or, testBit_fullMask]
      by_cases hi : i < n
      · have := hlt i hi
        cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;>
          simp_all
      · have ⟨ha, hb, hc⟩ := hge i (by omega)
        simp [ha, hb, hc, hi]

theorem isMatchingPartition_third_eq {n a b c : Nat} (h : isMatchingPartition n a b c = true) :
    c = fullMask n ^^^ a ^^^ b := by
  have ⟨hlt, hge⟩ := isMatchingPartition_iff_exactOne.mp h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor, testBit_fullMask]
  by_cases hi : i < n
  · have := hlt i hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;>
      simp_all
  · have ⟨ha, hb, hc⟩ := hge i (by omega)
    simp [ha, hb, hc, hi]

theorem isMatchingPartition_swapBits {n i j a b c : Nat}
    (hi : i < n) (hj : j < n) (h : isMatchingPartition n a b c = true) :
    isMatchingPartition n (swapBits i j a) (swapBits i j b) (swapBits i j c) = true := by
  have ⟨hlt, hge⟩ := isMatchingPartition_iff_exactOne.mp h
  apply isMatchingPartition_iff_exactOne.mpr
  constructor
  · intro k hk
    by_cases hki : k = i
    · subst hki; simpa [testBit_swapBits_self_l] using hlt j hj
    · by_cases hkj : k = j
      · subst hkj; simpa [testBit_swapBits_self_r] using hlt i hi
      · simpa [testBit_swapBits_other hki hkj] using hlt k hk
  · intro k hk
    have hki : k ≠ i := by omega
    have hkj : k ≠ j := by omega
    simpa [testBit_swapBits_other hki hkj] using hge k hk

theorem isMatchingPartition_comm12 {n a b c : Nat} :
    isMatchingPartition n a b c = isMatchingPartition n b a c := by
  unfold isMatchingPartition
  have h1 : a &&& b = b &&& a := Nat.and_comm a b
  have h2 : a ||| b = b ||| a := Nat.or_comm a b
  simp only [h1, h2]
  cases ((b &&& a) == 0) <;> cases ((a &&& c) == 0) <;> cases ((b &&& c) == 0) <;>
    cases ((b ||| a ||| c) == fullMask n) <;> rfl

theorem isMatchingPartition_comm23 {n a b c : Nat} :
    isMatchingPartition n a b c = isMatchingPartition n a c b := by
  unfold isMatchingPartition
  have h1 : b &&& c = c &&& b := Nat.and_comm b c
  have h2 : a ||| b ||| c = a ||| c ||| b := by
    rw [Nat.or_assoc, Nat.or_comm b c, ← Nat.or_assoc]
  simp only [h1, h2]
  cases ((a &&& b) == 0) <;> cases ((a &&& c) == 0) <;> cases ((c &&& b) == 0) <;>
    cases ((a ||| c ||| b) == fullMask n) <;> rfl

/-! ## Label Systems and L1 (Exact Counts) -/

/-- A general label system for cubic multipoles, including `dual` so #95 (Tutte 5-flow) fits cleanly. -/
structure LabelSystem where
  numIndices : Nat
  labels : List Nat
  labels_bound : ∀ a ∈ labels, a < 2 ^ numIndices
  labels_nodup : labels.Nodup
  dual : Nat → Nat
  dual_mem : ∀ a ∈ labels, dual a ∈ labels
  dual_dual : ∀ a ∈ labels, dual (dual a) = a
  validTriple : Nat → Nat → Nat → Bool
  validTriple_mem1 : ∀ {a b c}, validTriple a b c = true → a ∈ labels
  validTriple_mem2 : ∀ {a b c}, validTriple a b c = true → b ∈ labels
  validTriple_mem3 : ∀ {a b c}, validTriple a b c = true → c ∈ labels
  validTriple_comm12 : ∀ a b c, validTriple a b c = validTriple b a c
  validTriple_comm23 : ∀ a b c, validTriple a b c = validTriple a c b

theorem LabelSystem.validTriple_rotL (S : LabelSystem) (a b c : Nat) :
    S.validTriple a b c = S.validTriple b c a := by
  rw [S.validTriple_comm12, S.validTriple_comm23]

theorem LabelSystem.validTriple_rotR (S : LabelSystem) (a b c : Nat) :
    S.validTriple a b c = S.validTriple c a b := by
  rw [S.validTriple_comm23, S.validTriple_comm12]

/-- A label system derived from matching covers (`dual = id`, vertex rule = `isMatchingPartition`). -/
structure MatchingSystem where
  numIndices : Nat
  allowSize : Nat → Bool
  no_full : allowSize numIndices = false
  allowSize_zero_or_pos : allowSize 0 = false ∨ numIndices ≥ 1

def MatchingSystem.toLabelSystem (M : MatchingSystem) : LabelSystem where
  numIndices := M.numIndices
  labels := (List.range (2 ^ M.numIndices)).filter (fun a => M.allowSize (bitCount M.numIndices a))
  labels_bound := fun _ ha => List.mem_range.mp (List.mem_filter.mp ha).1
  labels_nodup := nodup_filter_list _ List.nodup_range
  dual := id
  dual_mem := fun _ h => h
  dual_dual := fun _ _ => rfl
  validTriple a b c :=
    M.allowSize (bitCount M.numIndices a) &&
    M.allowSize (bitCount M.numIndices b) &&
    M.allowSize (bitCount M.numIndices c) &&
    isMatchingPartition M.numIndices a b c
  validTriple_mem1 := by
    intro a b c h
    simp only [Bool.and_eq_true] at h
    have ⟨_, hge⟩ := isMatchingPartition_iff_exactOne.mp h.2
    have hab : a < 2 ^ M.numIndices :=
      lt_two_pow_of_testBit_false fun k hk => (hge k hk).1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hab, h.1.1.1⟩
  validTriple_mem2 := by
    intro a b c h
    simp only [Bool.and_eq_true] at h
    have ⟨_, hge⟩ := isMatchingPartition_iff_exactOne.mp h.2
    have hbb : b < 2 ^ M.numIndices :=
      lt_two_pow_of_testBit_false fun k hk => (hge k hk).2.1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hbb, h.1.1.2⟩
  validTriple_mem3 := by
    intro a b c h
    simp only [Bool.and_eq_true] at h
    have ⟨_, hge⟩ := isMatchingPartition_iff_exactOne.mp h.2
    have hcb : c < 2 ^ M.numIndices :=
      lt_two_pow_of_testBit_false fun k hk => (hge k hk).2.2
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hcb, h.1.2⟩
  validTriple_comm12 a b c := by
    rw [isMatchingPartition_comm12]
    cases M.allowSize (bitCount M.numIndices a) <;>
    cases M.allowSize (bitCount M.numIndices b) <;>
    cases M.allowSize (bitCount M.numIndices c) <;>
    cases isMatchingPartition M.numIndices b a c <;> rfl
  validTriple_comm23 a b c := by
    rw [isMatchingPartition_comm23]
    cases M.allowSize (bitCount M.numIndices a) <;>
    cases M.allowSize (bitCount M.numIndices b) <;>
    cases M.allowSize (bitCount M.numIndices c) <;>
    cases isMatchingPartition M.numIndices a c b <;> rfl

theorem MatchingSystem.mem_labels_iff (M : MatchingSystem) (a : Nat) :
    a ∈ M.toLabelSystem.labels ↔
      a < 2 ^ M.numIndices ∧ M.allowSize (bitCount M.numIndices a) = true := by
  simp [MatchingSystem.toLabelSystem, List.mem_filter, List.mem_range]

theorem MatchingSystem.swapBits_mem (M : MatchingSystem) {i j a : Nat}
    (hi : i < M.numIndices) (hj : j < M.numIndices) (ha : a ∈ M.toLabelSystem.labels) :
    swapBits i j a ∈ M.toLabelSystem.labels := by
  rw [M.mem_labels_iff] at ha ⊢
  exact ⟨swapBits_lt_pow2 hi hj ha.1, by rw [bitCount_swapBits hi hj]; exact ha.2⟩

theorem MatchingSystem.swapBits_validTriple (M : MatchingSystem) {i j a b c : Nat}
    (hi : i < M.numIndices) (hj : j < M.numIndices)
    (h : M.toLabelSystem.validTriple a b c = true) :
    M.toLabelSystem.validTriple (swapBits i j a) (swapBits i j b) (swapBits i j c) = true := by
  simp only [MatchingSystem.toLabelSystem, Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, isMatchingPartition_swapBits hi hj h.2⟩
  · rw [bitCount_swapBits hi hj]; exact h.1.1.1
  · rw [bitCount_swapBits hi hj]; exact h.1.1.2
  · rw [bitCount_swapBits hi hj]; exact h.1.2

theorem MatchingSystem.isMatchingPartition_of_validTriple (M : MatchingSystem) {a b c : Nat}
    (h : M.toLabelSystem.validTriple a b c = true) :
    isMatchingPartition M.numIndices a b c = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

/-- In any `MatchingSystem`, no valid triple contains two equal labels (because `0, 0, full`
    is disallowed by `no_full`, and any nonzero label overlaps itself). -/
theorem MatchingSystem.validTriple_pairwise_ne (M : MatchingSystem) {a b c : Nat}
    (h : M.toLabelSystem.validTriple a b c = true) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hp := M.isMatchingPartition_of_validTriple h
  have hc_mem := M.toLabelSystem.validTriple_mem3 h
  have ha_mem := M.toLabelSystem.validTriple_mem1 h
  have hb_mem := M.toLabelSystem.validTriple_mem2 h
  have hno_eq : ∀ x y z, M.toLabelSystem.validTriple x y z = true → x ≠ y := by
    intro x y z hv heq
    subst heq
    have hpx := M.isMatchingPartition_of_validTriple hv
    have ⟨hlt, hge⟩ := isMatchingPartition_iff_exactOne.mp hpx
    have hx0 : ∀ i, x.testBit i = false := by
      intro i
      by_cases hi : i < M.numIndices
      · have := hlt i hi; cases hx : x.testBit i
        · rfl
        · simp [hx] at this; omega
      · exact (hge i (by omega)).1
    have hzf : z = fullMask M.numIndices := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_fullMask]
      by_cases hi : i < M.numIndices
      · have := hlt i hi; simp [hx0 i] at this; simp [hi]; exact of_decide_eq_true (by cases hz : z.testBit i <;> simp_all)
      · simp [hi]; exact (hge i (by omega)).2.2
    have hz_mem := M.toLabelSystem.validTriple_mem3 hv
    rw [M.mem_labels_iff, hzf, bitCount_fullMask, M.no_full] at hz_mem
    cases hz_mem.2
  refine ⟨hno_eq a b c h, ?_, ?_⟩
  · have h' : M.toLabelSystem.validTriple a c b = true := by
      rwa [← M.toLabelSystem.validTriple_comm23]
    exact hno_eq a c b h'
  · have h' : M.toLabelSystem.validTriple b c a = true := by
      rwa [← M.toLabelSystem.validTriple_rotL]
    exact hno_eq b c a h'

/-- #57 FourCover: 4 indices, label size 1 or 2. -/
def FourCover : MatchingSystem where
  numIndices := 4
  allowSize s := s == 1 || s == 2
  no_full := rfl
  allowSize_zero_or_pos := Or.inl rfl

/-- #99 FanRaspaud: 3 indices, label size 0, 1, or 2. -/
def FanRaspaud : MatchingSystem where
  numIndices := 3
  allowSize s := s == 0 || s == 1 || s == 2
  no_full := rfl
  allowSize_zero_or_pos := Or.inr (by omega)

/-- #98 BergeFulkerson: 6 indices, label size exactly 2. -/
def BergeFulkerson : MatchingSystem where
  numIndices := 6
  allowSize s := s == 2
  no_full := rfl
  allowSize_zero_or_pos := Or.inl rfl

/-- Fast exact enumerator for ordered valid triples of a `MatchingSystem`. -/
def orderedTriples (M : MatchingSystem) : List (Nat × Nat × Nat) :=
  let S := M.toLabelSystem
  S.labels.flatMap fun a =>
    S.labels.filterMap fun b =>
      let c := fullMask M.numIndices ^^^ a ^^^ b
      if S.validTriple a b c then some (a, b, c) else none

/-- Unordered valid triples represented strictly sorted (`a < b < c`). -/
def unorderedTriples (M : MatchingSystem) : List (Nat × Nat × Nat) :=
  (orderedTriples M).filter fun t => t.1 < t.2.1 && t.2.1 < t.2.2

theorem mem_orderedTriples_iff (M : MatchingSystem) (t : Nat × Nat × Nat) :
    t ∈ orderedTriples M ↔ M.toLabelSystem.validTriple t.1 t.2.1 t.2.2 = true := by
  rcases t with ⟨a, b, c⟩
  unfold orderedTriples
  simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', _, b', _, hval, rfl, rfl, rfl⟩; exact hval
  · intro hval
    have h1 := M.toLabelSystem.validTriple_mem1 hval
    have h2 := M.toLabelSystem.validTriple_mem2 hval
    have hc : c = fullMask M.numIndices ^^^ a ^^^ b :=
      isMatchingPartition_third_eq (M.isMatchingPartition_of_validTriple hval)
    exact ⟨a, h1, b, h2, hc ▸ hval, rfl, rfl, hc.symm⟩

theorem mem_unorderedTriples_iff (M : MatchingSystem) (t : Nat × Nat × Nat) :
    t ∈ unorderedTriples M ↔
      M.toLabelSystem.validTriple t.1 t.2.1 t.2.2 = true ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  simp [unorderedTriples, List.mem_filter, mem_orderedTriples_iff]

/-- Every valid triple has a unique strictly sorted permutation in `unorderedTriples`. -/
theorem validTriple_exists_sorted (M : MatchingSystem) {a b c : Nat}
    (h : M.toLabelSystem.validTriple a b c = true) :
    ∃ x y z, (x, y, z) ∈ unorderedTriples M ∧
      ((x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
       (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
       (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a)) := by
  have ⟨hab, hac, hbc⟩ := M.validTriple_pairwise_ne h
  by_cases h1 : a < b
  · by_cases h2 : b < c
    · exact ⟨a, b, c, (mem_unorderedTriples_iff M (a, b, c)).mpr ⟨h, h1, h2⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · by_cases h3 : a < c
      · have h' : M.toLabelSystem.validTriple a c b = true := by rwa [← M.toLabelSystem.validTriple_comm23]
        exact ⟨a, c, b, (mem_unorderedTriples_iff M (a, c, b)).mpr ⟨h', h3, by dsimp; omega⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · have h' : M.toLabelSystem.validTriple c a b = true := by rwa [← M.toLabelSystem.validTriple_rotR]
        exact ⟨c, a, b, (mem_unorderedTriples_iff M (c, a, b)).mpr ⟨h', by dsimp; omega, h1⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
  · by_cases h2 : a < c
    · have h' : M.toLabelSystem.validTriple b a c = true := by rwa [← M.toLabelSystem.validTriple_comm12]
      exact ⟨b, a, c, (mem_unorderedTriples_iff M (b, a, c)).mpr ⟨h', by dsimp; omega, h2⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
    · by_cases h3 : b < c
      · have h' : M.toLabelSystem.validTriple b c a = true := by rwa [← M.toLabelSystem.validTriple_rotL]
        exact ⟨b, c, a, (mem_unorderedTriples_iff M (b, c, a)).mpr ⟨h', h3, by dsimp; omega⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
      · have h' : M.toLabelSystem.validTriple c b a = true := by
          rw [← M.toLabelSystem.validTriple_comm23, ← M.toLabelSystem.validTriple_comm12, ← M.toLabelSystem.validTriple_comm23]
          exact h
        exact ⟨c, b, a, (mem_unorderedTriples_iff M (c, b, a)).mpr ⟨h', by dsimp; omega, by dsimp; omega⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩

-- Helper for fast split computation of list lengths
private def rowCount (M : MatchingSystem) (ls : List Nat) (a : Nat) : Nat :=
  (ls.filter fun b => M.toLabelSystem.validTriple a b (fullMask M.numIndices ^^^ a ^^^ b)).length

private def urowCount (M : MatchingSystem) (ls : List Nat) (a : Nat) : Nat :=
  (ls.filter fun b =>
    let c := fullMask M.numIndices ^^^ a ^^^ b
    a < b && b < c && M.toLabelSystem.validTriple a b c).length

private theorem filterMap_length_eq_filter {α β : Type} (l : List α) (p : α → Bool) (f : α → β) :
    (l.filterMap fun x => if p x then some (f x) else none).length = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x t ih => cases h : p x <;> simp [h, ih]

private theorem flatMap_length_eq_sum {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = sumList l (fun x => (f x).length) := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [List.flatMap_cons, ih]

private theorem orderedTriples_length_eq_sum (M : MatchingSystem) (ls : List Nat)
    (hls : M.toLabelSystem.labels = ls) :
    (orderedTriples M).length = sumList ls (rowCount M ls) := by
  show (M.toLabelSystem.labels.flatMap fun a =>
    M.toLabelSystem.labels.filterMap fun b =>
      if M.toLabelSystem.validTriple a b (fullMask M.numIndices ^^^ a ^^^ b) = true
      then some (a, b, fullMask M.numIndices ^^^ a ^^^ b) else none).length = _
  rw [hls, flatMap_length_eq_sum]
  apply sumList_congr
  intro a _
  unfold rowCount
  rw [filterMap_length_eq_filter]

private theorem unorderedTriples_length_eq_sum (M : MatchingSystem) (ls : List Nat)
    (hls : M.toLabelSystem.labels = ls) :
    (unorderedTriples M).length = sumList ls (urowCount M ls) := by
  show ((M.toLabelSystem.labels.flatMap fun a =>
    M.toLabelSystem.labels.filterMap fun b =>
      if M.toLabelSystem.validTriple a b (fullMask M.numIndices ^^^ a ^^^ b) = true
      then some (a, b, fullMask M.numIndices ^^^ a ^^^ b) else none).filter
    fun t => t.1 < t.2.1 && t.2.1 < t.2.2).length = _
  rw [hls, List.filter_flatMap, flatMap_length_eq_sum]
  apply sumList_congr
  intro a _
  unfold urowCount
  have h1 : ∀ l : List Nat,
      ((l.filterMap fun b =>
          if M.toLabelSystem.validTriple a b (fullMask M.numIndices ^^^ a ^^^ b) = true
          then some (a, b, fullMask M.numIndices ^^^ a ^^^ b) else none).filter
        fun t => t.1 < t.2.1 && t.2.1 < t.2.2).length =
      (l.filter fun b =>
        a < b && b < fullMask M.numIndices ^^^ a ^^^ b &&
        M.toLabelSystem.validTriple a b (fullMask M.numIndices ^^^ a ^^^ b)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons b t ih =>
      by_cases hv : M.toLabelSystem.validTriple a b (fullMask M.numIndices ^^^ a ^^^ b) = true
      · by_cases hlt : (decide (a < b) && decide (b < fullMask M.numIndices ^^^ a ^^^ b)) = true <;>
          simp [hv, hlt, ih]
      · simp [hv, ih]
  rw [h1]

-- Explicit label lists (proved equal to `toLabelSystem.labels`)
def fcLabels : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12]
def frLabels : List Nat := [0, 1, 2, 3, 4, 5, 6]
def bfLabels : List Nat := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]

-- L1: Label counts (10, 7, 15)
theorem fourCover_labels_eq : FourCover.toLabelSystem.labels = fcLabels := by decide
theorem fanRaspaud_labels_eq : FanRaspaud.toLabelSystem.labels = frLabels := by decide
theorem bergeFulkerson_labels_eq : BergeFulkerson.toLabelSystem.labels = bfLabels := by decide

theorem fourCover_labels_count : FourCover.toLabelSystem.labels.length = 10 := by
  rw [fourCover_labels_eq]; rfl
theorem fanRaspaud_labels_count : FanRaspaud.toLabelSystem.labels.length = 7 := by
  rw [fanRaspaud_labels_eq]; rfl
theorem bergeFulkerson_labels_count : BergeFulkerson.toLabelSystem.labels.length = 15 := by
  rw [bergeFulkerson_labels_eq]; rfl

-- L1: Ordered vertex-triple counts (36, 24, 90)
theorem fourCover_ordered_triples_count : (orderedTriples FourCover).length = 36 := by
  rw [orderedTriples_length_eq_sum FourCover fcLabels fourCover_labels_eq]
  rw [show fcLabels = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12] from rfl]
  simp only [sumList_cons, sumList_nil]
  rw [show rowCount FourCover [1, 2, 3, 4, 5, 6, 8, 9, 10, 12] 1  = 6 by decide,
      show rowCount FourCover [1, 2, 3, 4, 5, 6, 8, 9, 10, 12] 2  = 6 by decide,
      show rowCount FourCover [1, 2, 3, 4, 5, 6, 8, 9, 10, 12] 3  = 2 by decide,
      show rowCount FourCover [1, 2, 3, 4, 5, 6, 8, 9, 10, 12] 4  = 6 by decide,
      show rowCount FourCover [1, 2, 3, 4, 5, 6, 8, 9, 10, 12] 5  = 2 by decide,
      show rowCount FourCover [1, 2, 3, 4, 5, 6, 8, 9, 10, 12] 6  = 2 by decide,
      show rowCount FourCover [1, 2, 3, 4, 5, 6, 8, 9, 10, 12] 8  = 6 by decide,
      show rowCount FourCover [1, 2, 3, 4, 5, 6, 8, 9, 10, 12] 9  = 2 by decide,
      show rowCount FourCover [1, 2, 3, 4, 5, 6, 8, 9, 10, 12] 10 = 2 by decide,
      show rowCount FourCover [1, 2, 3, 4, 5, 6, 8, 9, 10, 12] 12 = 2 by decide]

theorem fanRaspaud_ordered_triples_count : (orderedTriples FanRaspaud).length = 24 := by
  rw [orderedTriples_length_eq_sum FanRaspaud frLabels fanRaspaud_labels_eq]
  rw [show frLabels = [0, 1, 2, 3, 4, 5, 6] from rfl]
  simp only [sumList_cons, sumList_nil]
  rw [show rowCount FanRaspaud [0, 1, 2, 3, 4, 5, 6] 0 = 6 by decide,
      show rowCount FanRaspaud [0, 1, 2, 3, 4, 5, 6] 1 = 4 by decide,
      show rowCount FanRaspaud [0, 1, 2, 3, 4, 5, 6] 2 = 4 by decide,
      show rowCount FanRaspaud [0, 1, 2, 3, 4, 5, 6] 3 = 2 by decide,
      show rowCount FanRaspaud [0, 1, 2, 3, 4, 5, 6] 4 = 4 by decide,
      show rowCount FanRaspaud [0, 1, 2, 3, 4, 5, 6] 5 = 2 by decide,
      show rowCount FanRaspaud [0, 1, 2, 3, 4, 5, 6] 6 = 2 by decide]

private theorem bf_row_3  : rowCount BergeFulkerson bfLabels 3  = 6 := by decide
private theorem bf_row_5  : rowCount BergeFulkerson bfLabels 5  = 6 := by decide
private theorem bf_row_6  : rowCount BergeFulkerson bfLabels 6  = 6 := by decide
private theorem bf_row_9  : rowCount BergeFulkerson bfLabels 9  = 6 := by decide
private theorem bf_row_10 : rowCount BergeFulkerson bfLabels 10 = 6 := by decide
private theorem bf_row_12 : rowCount BergeFulkerson bfLabels 12 = 6 := by decide
private theorem bf_row_17 : rowCount BergeFulkerson bfLabels 17 = 6 := by decide
private theorem bf_row_18 : rowCount BergeFulkerson bfLabels 18 = 6 := by decide
private theorem bf_row_20 : rowCount BergeFulkerson bfLabels 20 = 6 := by decide
private theorem bf_row_24 : rowCount BergeFulkerson bfLabels 24 = 6 := by decide
private theorem bf_row_33 : rowCount BergeFulkerson bfLabels 33 = 6 := by decide
private theorem bf_row_34 : rowCount BergeFulkerson bfLabels 34 = 6 := by decide
private theorem bf_row_36 : rowCount BergeFulkerson bfLabels 36 = 6 := by decide
private theorem bf_row_40 : rowCount BergeFulkerson bfLabels 40 = 6 := by decide
private theorem bf_row_48 : rowCount BergeFulkerson bfLabels 48 = 6 := by decide

theorem bergeFulkerson_ordered_triples_count : (orderedTriples BergeFulkerson).length = 90 := by
  rw [orderedTriples_length_eq_sum BergeFulkerson bfLabels bergeFulkerson_labels_eq]
  change sumList bfLabels (rowCount BergeFulkerson bfLabels) = 90
  have : ∀ a ∈ bfLabels, rowCount BergeFulkerson bfLabels a = 6 := by
    intro a ha
    simp only [bfLabels, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bf_row_3
    · exact bf_row_5
    · exact bf_row_6
    · exact bf_row_9
    · exact bf_row_10
    · exact bf_row_12
    · exact bf_row_17
    · exact bf_row_18
    · exact bf_row_20
    · exact bf_row_24
    · exact bf_row_33
    · exact bf_row_34
    · exact bf_row_36
    · exact bf_row_40
    · exact bf_row_48
  rw [sumList_congr this, sumList_const]
  rfl

-- L1: Unordered vertex-triple counts (6, 4, 15)
theorem fourCover_unordered_triples_count : (unorderedTriples FourCover).length = 6 := by
  rw [unorderedTriples_length_eq_sum FourCover fcLabels fourCover_labels_eq]
  decide

theorem fanRaspaud_unordered_triples_count : (unorderedTriples FanRaspaud).length = 4 := by
  rw [unorderedTriples_length_eq_sum FanRaspaud frLabels fanRaspaud_labels_eq]
  decide

private theorem bf_urow_3  : urowCount BergeFulkerson bfLabels 3  = 3 := by decide
private theorem bf_urow_5  : urowCount BergeFulkerson bfLabels 5  = 3 := by decide
private theorem bf_urow_6  : urowCount BergeFulkerson bfLabels 6  = 3 := by decide
private theorem bf_urow_9  : urowCount BergeFulkerson bfLabels 9  = 2 := by decide
private theorem bf_urow_10 : urowCount BergeFulkerson bfLabels 10 = 2 := by decide
private theorem bf_urow_12 : urowCount BergeFulkerson bfLabels 12 = 2 := by decide
private theorem bf_urow_17 : urowCount BergeFulkerson bfLabels 17 = 0 := by decide
private theorem bf_urow_18 : urowCount BergeFulkerson bfLabels 18 = 0 := by decide
private theorem bf_urow_20 : urowCount BergeFulkerson bfLabels 20 = 0 := by decide
private theorem bf_urow_24 : urowCount BergeFulkerson bfLabels 24 = 0 := by decide
private theorem bf_urow_33 : urowCount BergeFulkerson bfLabels 33 = 0 := by decide
private theorem bf_urow_34 : urowCount BergeFulkerson bfLabels 34 = 0 := by decide
private theorem bf_urow_36 : urowCount BergeFulkerson bfLabels 36 = 0 := by decide
private theorem bf_urow_40 : urowCount BergeFulkerson bfLabels 40 = 0 := by decide
private theorem bf_urow_48 : urowCount BergeFulkerson bfLabels 48 = 0 := by decide

theorem bergeFulkerson_unordered_triples_count : (unorderedTriples BergeFulkerson).length = 15 := by
  rw [unorderedTriples_length_eq_sum BergeFulkerson bfLabels bergeFulkerson_labels_eq]
  have heq : ∀ l : List Nat, l = bfLabels →
      sumList l (urowCount BergeFulkerson l) =
        urowCount BergeFulkerson bfLabels 3 + urowCount BergeFulkerson bfLabels 5 +
        urowCount BergeFulkerson bfLabels 6 + urowCount BergeFulkerson bfLabels 9 +
        urowCount BergeFulkerson bfLabels 10 + urowCount BergeFulkerson bfLabels 12 +
        urowCount BergeFulkerson bfLabels 17 + urowCount BergeFulkerson bfLabels 18 +
        urowCount BergeFulkerson bfLabels 20 + urowCount BergeFulkerson bfLabels 24 +
        urowCount BergeFulkerson bfLabels 33 + urowCount BergeFulkerson bfLabels 34 +
        urowCount BergeFulkerson bfLabels 36 + urowCount BergeFulkerson bfLabels 40 +
        urowCount BergeFulkerson bfLabels 48 := by
    intro l hl; subst hl
    simp only [bfLabels, sumList_cons, sumList_nil]; omega
  rw [heq bfLabels rfl,
      bf_urow_3, bf_urow_5, bf_urow_6, bf_urow_9, bf_urow_10,
      bf_urow_12, bf_urow_17, bf_urow_18, bf_urow_20, bf_urow_24,
      bf_urow_33, bf_urow_34, bf_urow_36, bf_urow_40, bf_urow_48]

/-! ## L6: Formal Cubic Multipole Model -/

/-- An endpoint of an edge in a cubic multipole: either a vertex or a dangling leg. -/
inductive Port (V K : Nat) where
  | vert (v : Fin V)
  | leg (l : Fin K)
  deriving DecidableEq, Repr

/-- A half-edge: an edge index paired with a side (`true` = first port, `false` = second port). -/
abbrev HalfEdge (E : Nat) := Fin E × Bool

/-- The list of all `2 * E` half-edges. -/
def allHalfEdges (E : Nat) : List (HalfEdge E) :=
  (List.finRange E).flatMap fun e => [(e, true), (e, false)]

theorem mem_allHalfEdges {E : Nat} (h : HalfEdge E) : h ∈ allHalfEdges E := by
  rcases h with ⟨e, b⟩
  unfold allHalfEdges
  rw [List.mem_flatMap]
  refine ⟨e, List.mem_finRange e, ?_⟩
  cases b <;> simp

theorem nodup_allHalfEdges (E : Nat) : (allHalfEdges E).Nodup := by
  unfold allHalfEdges
  apply nodup_flatMap_list (List.nodup_finRange E)
  · intro e _; simp
  · intro e₁ _ e₂ _ hne h hmem₁ hmem₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem₁ hmem₂
    rcases hmem₁ with h1 | h1 <;> rcases hmem₂ with h2 | h2
    · exact hne (congrArg Prod.fst (h1.symm.trans h2))
    · exact hne (congrArg Prod.fst (h1.symm.trans h2))
    · exact hne (congrArg Prod.fst (h1.symm.trans h2))
    · exact hne (congrArg Prod.fst (h1.symm.trans h2))

/-- Endpoint port of a half-edge. -/
def portOf {V K E : Nat} (edges : Fin E → Port V K × Port V K) (h : HalfEdge E) : Port V K :=
  if h.2 then (edges h.1).1 else (edges h.1).2

/-- The list of half-edges incident to a given port (self-loops appear twice). -/
def halfEdgesAt {V K E : Nat} (edges : Fin E → Port V K × Port V K) (p : Port V K) :
    List (HalfEdge E) :=
  (allHalfEdges E).filter fun h => decide (portOf edges h = p)

theorem mem_halfEdgesAt_iff {V K E : Nat} (edges : Fin E → Port V K × Port V K)
    (p : Port V K) (h : HalfEdge E) :
    h ∈ halfEdgesAt edges p ↔ portOf edges h = p := by
  simp [halfEdgesAt, List.mem_filter, mem_allHalfEdges]

/-- A formal cubic `K`-pole on `V` vertices. Allows straight edges, parallel edges, and self-loops. -/
structure Multipole (V K : Nat) where
  numEdges : Nat
  edges : Fin numEdges → Port V K × Port V K
  leg_deg_one : ∀ l : Fin K, (halfEdgesAt edges (Port.leg l)).length = 1
  vert_deg_three : ∀ v : Fin V, (halfEdgesAt edges (Port.vert v)).length = 3

/-- The unique half-edge incident to leg `l`. -/
def legHalfEdge {V K : Nat} (M : Multipole V K) (l : Fin K) : HalfEdge M.numEdges :=
  match h : halfEdgesAt M.edges (Port.leg l) with
  | [x] => x
  | [] => False.elim (by have := M.leg_deg_one l; rw [h] at this; cases this)
  | _ :: _ :: _ => False.elim (by have := M.leg_deg_one l; rw [h] at this; cases this)

theorem legHalfEdge_mem {V K : Nat} (M : Multipole V K) (l : Fin K) :
    legHalfEdge M l ∈ halfEdgesAt M.edges (Port.leg l) := by
  unfold legHalfEdge
  have hlen := M.leg_deg_one l
  split
  · rename_i x h; rw [h]; simp
  · rename_i h; rw [h] at hlen; cases hlen
  · rename_i h; rw [h] at hlen; cases hlen

theorem portOf_legHalfEdge {V K : Nat} (M : Multipole V K) (l : Fin K) :
    portOf M.edges (legHalfEdge M l) = Port.leg l :=
  (mem_halfEdgesAt_iff M.edges (Port.leg l) _).mp (legHalfEdge_mem M l)

theorem eq_legHalfEdge_of_portOf {V K : Nat} (M : Multipole V K) (l : Fin K)
    (h : HalfEdge M.numEdges) (hp : portOf M.edges h = Port.leg l) :
    h = legHalfEdge M l := by
  have hmem : h ∈ halfEdgesAt M.edges (Port.leg l) :=
    (mem_halfEdgesAt_iff M.edges (Port.leg l) h).mpr hp
  have hlen := M.leg_deg_one l
  have hlm := legHalfEdge_mem M l
  generalize halfEdgesAt M.edges (Port.leg l) = xs at hmem hlen hlm
  cases xs with
  | nil => simp at hlen
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem hlm
      rw [hmem, hlm]
    | cons _ _ => simp at hlen

/-- The edge index incident to leg `l`. -/
def legEdge {V K : Nat} (M : Multipole V K) (l : Fin K) : Fin M.numEdges :=
  (legHalfEdge M l).1

/-- Label carried by half-edge `h` under edge-labelling `f` (`dual` on the second port). -/
def halfLabel (S : LabelSystem) {E : Nat} (f : Fin E → Nat) (h : HalfEdge E) : Nat :=
  if h.2 then f h.1 else S.dual (f h.1)

theorem halfLabel_dual_flip (S : LabelSystem) {E : Nat} (f : Fin E → Nat)
    (hf : ∀ e, f e ∈ S.labels) (h : HalfEdge E) :
    S.dual (halfLabel S f h) = halfLabel S f (h.1, !h.2) := by
  rcases h with ⟨e, b⟩
  cases b
  · simp [halfLabel, S.dual_dual _ (hf e)]
  · simp [halfLabel]

theorem halfLabel_mem (S : LabelSystem) {E : Nat} (f : Fin E → Nat)
    (hf : ∀ e, f e ∈ S.labels) (h : HalfEdge E) :
    halfLabel S f h ∈ S.labels := by
  rcases h with ⟨e, b⟩
  cases b
  · exact S.dual_mem _ (hf e)
  · exact hf e

/-- Boundary label observed at leg `l`. -/
def boundaryLabel (S : LabelSystem) {V K : Nat} (M : Multipole V K) (f : Fin M.numEdges → Nat)
    (l : Fin K) : Nat :=
  halfLabel S f (legHalfEdge M l)

/-- Boundary tuple of an edge-labelling. -/
def boundaryTuple (S : LabelSystem) {V K : Nat} (M : Multipole V K) (f : Fin M.numEdges → Nat) :
    Fin K → Nat :=
  fun l => boundaryLabel S M f l

/-- Check the vertex rule at vertex `v` using the three incident half-edges. -/
def validAtVertex (S : LabelSystem) {V K : Nat} (M : Multipole V K)
    (f : Fin M.numEdges → Nat) (v : Fin V) : Prop :=
  ∃ h₁ h₂ h₃ : HalfEdge M.numEdges,
    halfEdgesAt M.edges (Port.vert v) = [h₁, h₂, h₃] ∧
    S.validTriple (halfLabel S f h₁) (halfLabel S f h₂) (halfLabel S f h₃) = true

theorem validAtVertex_perm_iff (S : LabelSystem) {V K : Nat} (M : Multipole V K)
    (f : Fin M.numEdges → Nat) (v : Fin V)
    {h₁ h₂ h₃ : HalfEdge M.numEdges}
    (hs : halfEdgesAt M.edges (Port.vert v) = [h₁, h₂, h₃]) :
    validAtVertex S M f v ↔
      S.validTriple (halfLabel S f h₁) (halfLabel S f h₂) (halfLabel S f h₃) = true := by
  constructor
  · rintro ⟨a, b, c, heq, hval⟩
    rw [hs] at heq
    simp only [List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, _⟩
    exact hval
  · intro hval
    exact ⟨h₁, h₂, h₃, hs, hval⟩

/-- Validity of `validTriple` is independent of the ordering of the three incident half-edges. -/
private theorem validTriple_perm3 (S : LabelSystem) {α : Type} {f : α → Nat}
    {x y z a b d : α} (hp : [x, y, z].Perm [a, b, d]) (hnd : [a, b, d].Nodup)
    (hval : S.validTriple (f x) (f y) (f z) = true) :
    S.validTriple (f a) (f b) (f d) = true := by
  have hmem1 : a ∈ [x, y, z] := hp.symm.subset (by simp)
  have hmem2 : b ∈ [x, y, z] := hp.symm.subset (by simp)
  have hmem3 : d ∈ [x, y, z] := hp.symm.subset (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h12, h13⟩, h23, _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2 hmem3
  rcases hmem1 with rfl | rfl | rfl <;>
  rcases hmem2 with rfl | rfl | rfl <;>
  rcases hmem3 with rfl | rfl | rfl <;>
  first
  | contradiction
  | exact hval
  | (rw [S.validTriple_comm23]; exact hval)
  | (rw [S.validTriple_comm12]; exact hval)
  | (rw [S.validTriple_rotL]; exact hval)
  | (rw [S.validTriple_rotR]; exact hval)
  | (rw [S.validTriple_comm23, S.validTriple_comm12, S.validTriple_comm23]; exact hval)

theorem validAtVertex_of_perm (S : LabelSystem) {V K : Nat} (M : Multipole V K)
    (f : Fin M.numEdges → Nat) (v : Fin V)
    {a b c : HalfEdge M.numEdges}
    (hp : (halfEdgesAt M.edges (Port.vert v)).Perm [a, b, c])
    (hval : S.validTriple (halfLabel S f a) (halfLabel S f b) (halfLabel S f c) = true) :
    validAtVertex S M f v := by
  have hlen := M.vert_deg_three v
  cases hx : halfEdgesAt M.edges (Port.vert v) with
  | nil => rw [hx] at hlen; simp at hlen
  | cons x r1 =>
    cases r1 with
    | nil => rw [hx] at hlen; simp at hlen
    | cons y r2 =>
      cases r2 with
      | nil => rw [hx] at hlen; simp at hlen
      | cons z r3 =>
        cases r3 with
        | cons _ _ => rw [hx] at hlen; simp at hlen
        | nil =>
          rw [hx] at hp
          refine ⟨x, y, z, hx, ?_⟩
          -- All 6 permutations of a 3-element list preserve `validTriple`.
          have hmem_x : x ∈ [a, b, c] := hp.subset (by simp)
          have hmem_y : y ∈ [a, b, c] := hp.subset (by simp)
          have hmem_z : z ∈ [a, b, c] := hp.subset (by simp)
          have hnd : [x, y, z].Nodup := by
            rw [← hx]
            exact nodup_filter_list _ (nodup_allHalfEdges M.numEdges)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
          rcases hnd with ⟨⟨hxy, hxz⟩, hyz, _⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_x hmem_y hmem_z
          rcases hmem_x with rfl | rfl | rfl <;>
          rcases hmem_y with rfl | rfl | rfl <;>
          rcases hmem_z with rfl | rfl | rfl <;>
          first
          | contradiction
          | exact hval
          | (rw [S.validTriple_comm23]; exact hval)
          | (rw [S.validTriple_comm12]; exact hval)
          | (rw [S.validTriple_rotL]; exact hval)
          | (rw [S.validTriple_rotR]; exact hval)
          | (rw [S.validTriple_comm23, S.validTriple_comm12, S.validTriple_comm23]; exact hval)

/-- A valid edge-labelling of a cubic multipole `M` in label system `S`. -/
structure ValidLabelling (S : LabelSystem) {V K : Nat} (M : Multipole V K)
    (f : Fin M.numEdges → Nat) : Prop where
  edge_mem : ∀ e : Fin M.numEdges, f e ∈ S.labels
  vert_ok : ∀ v : Fin V, validAtVertex S M f v

/-- The boundary relation of a multipole: the set of boundary tuples of valid labellings. -/
def Rel (S : LabelSystem) {V K : Nat} (M : Multipole V K) : (Fin K → Nat) → Prop :=
  fun t => ∃ f, ValidLabelling S M f ∧ boundaryTuple S M f = t

/-- A multipole is connected and bridgeless if deleting any single edge leaves all vertices
    mutually reachable via internal edges. -/
inductive ReachWithout {V K : Nat} (M : Multipole V K) (e_del : Fin M.numEdges) :
    Fin V → Fin V → Prop where
  | refl (v : Fin V) : ReachWithout M e_del v v
  | step {u v w : Fin V} (e : Fin M.numEdges) (hne : e ≠ e_del)
      (hadj : M.edges e = (Port.vert u, Port.vert v) ∨ M.edges e = (Port.vert v, Port.vert u))
      (hrest : ReachWithout M e_del v w) : ReachWithout M e_del u w

def Bridgeless {V K : Nat} (M : Multipole V K) : Prop :=
  ∀ (e : Fin M.numEdges) (u v : Fin V), ReachWithout M e u v

/-- A closed graph (`K = 0`) is coverable / labellable in `S` iff some valid labelling exists. -/
def HasLabelling (S : LabelSystem) {V K : Nat} (M : Multipole V K) : Prop :=
  ∃ f, ValidLabelling S M f

theorem hasLabelling_iff_rel_nonempty (S : LabelSystem) {V K : Nat} (M : Multipole V K) :
    HasLabelling S M ↔ ∃ t, Rel S M t := by
  constructor
  · rintro ⟨f, hf⟩; exact ⟨boundaryTuple S M f, f, hf, rfl⟩
  · rintro ⟨_, f, hf, _⟩; exact ⟨f, hf⟩

/-! ## L2: Parity Lemma and 1-Pole Corollary -/

/-- Sum over all `2 * E` half-edges equals sum over all ports (vertices + legs). -/
private theorem sum_allHalfEdges_eq_ports {V K E : Nat} (edges : Fin E → Port V K × Port V K)
    (g : HalfEdge E → Nat) :
    sumList (allHalfEdges E) g =
      sumList (List.finRange V) (fun v => sumList (halfEdgesAt edges (Port.vert v)) g) +
      sumList (List.finRange K) (fun l => sumList (halfEdgesAt edges (Port.leg l)) g) := by
  have hpart : ∀ (p : Port V K),
      sumList (halfEdgesAt edges p) g =
        sumList (allHalfEdges E) (fun h => if portOf edges h = p then g h else 0) := by
    intro p
    unfold halfEdgesAt
    induction allHalfEdges E with
    | nil => rfl
    | cons x t ih =>
      by_cases h : portOf edges x = p <;> simp [h, ih]
  rw [sumList_congr (fun v _ => hpart (Port.vert v)),
      sumList_congr (fun l _ => hpart (Port.leg l))]
  rw [sumList_swap (List.finRange V), sumList_swap (List.finRange K), ← sumList_add]
  apply sumList_congr
  intro h _
  cases hp : portOf edges h with
  | vert v₀ =>
    have h1 : sumList (List.finRange V) (fun v => if (Port.vert v₀ : Port V K) = Port.vert v then g h else 0) = g h := by
      rw [sumList_congr (g := fun v => if v = v₀ then g h else 0)]
      · exact sumList_ite_eq (List.finRange V) (List.nodup_finRange V) v₀ (List.mem_finRange v₀) (g h)
      · intro v _
        by_cases heq : v = v₀
        · subst heq; simp
        · simp [heq, Ne.symm heq]
    have h2 : sumList (List.finRange K) (fun l => if (Port.vert v₀ : Port V K) = Port.leg l then g h else 0) = 0 := by
      rw [sumList_congr (g := fun _ => 0)]
      · simp [sumList_const]
      · intro l _; simp
    rw [h1, h2, Nat.add_zero]
  | leg l₀ =>
    have h1 : sumList (List.finRange V) (fun v => if (Port.leg l₀ : Port V K) = Port.vert v then g h else 0) = 0 := by
      rw [sumList_congr (g := fun _ => 0)]
      · simp [sumList_const]
      · intro v _; simp
    have h2 : sumList (List.finRange K) (fun l => if (Port.leg l₀ : Port V K) = Port.leg l then g h else 0) = g h := by
      rw [sumList_congr (g := fun l => if l = l₀ then g h else 0)]
      · exact sumList_ite_eq (List.finRange K) (List.nodup_finRange K) l₀ (List.mem_finRange l₀) (g h)
      · intro l _
        by_cases heq : l = l₀
        · subst heq; simp
        · simp [heq, Ne.symm heq]
    rw [h1, h2, Nat.zero_add]

private theorem sum_allHalfEdges_eq_edges {E : Nat} (g : HalfEdge E → Nat) :
    sumList (allHalfEdges E) g =
      sumList (List.finRange E) (fun e => g (e, true) + g (e, false)) := by
  unfold allHalfEdges
  induction List.finRange E with
  | nil => rfl
  | cons e t ih =>
    simp [List.flatMap_cons, ih, Nat.add_assoc]

/-- **L2 (Parity of vertices vs legs)**: for ANY cubic multipole `M` on `V` vertices and `K` legs
    (allowing straight edges, parallel edges, and self-loops), `3 * V + K = 2 * |E(M)|`,
    so `V % 2 = K % 2`. -/
theorem multipole_handshaking {V K : Nat} (M : Multipole V K) :
    3 * V + K = 2 * M.numEdges := by
  have h := sum_allHalfEdges_eq_ports M.edges (fun _ => 1)
  have hL : sumList (allHalfEdges M.numEdges) (fun _ => 1) = 2 * M.numEdges := by
    rw [sum_allHalfEdges_eq_edges]
    rw [sumList_congr (g := fun _ => 2) (fun _ _ => rfl)]
    simp [sumList_const, List.length_finRange, Nat.mul_comm]
  have hV : sumList (List.finRange V) (fun v => sumList (halfEdgesAt M.edges (Port.vert v)) (fun _ => 1)) = 3 * V := by
    rw [sumList_congr (g := fun _ => 3)]
    · simp [sumList_const, List.length_finRange, Nat.mul_comm]
    · intro v _; simp [sumList_const, M.vert_deg_three v]
  have hK : sumList (List.finRange K) (fun l => sumList (halfEdgesAt M.edges (Port.leg l)) (fun _ => 1)) = K := by
    rw [sumList_congr (g := fun _ => 1)]
    · simp [sumList_const, List.length_finRange]
    · intro l _; simp [sumList_const, M.leg_deg_one l]
  rw [hL, hV, hK] at h
  omega

theorem multipole_verts_legs_parity {V K : Nat} (M : Multipole V K) :
    V % 2 = K % 2 := by
  have := multipole_handshaking M
  omega

/-- Number of legs whose boundary label contains index `i`. -/
def legIndexCount (K : Nat) (t : Fin K → Nat) (i : Nat) : Nat :=
  countFin K (fun l => (t l).testBit i)

/-- **L2 (Parity lemma for boundary tuples)**: in any matching-cover system and any cubic
    multipole `M` on `V` vertices and `K` legs, every index `i < numIndices` appears on a
    number of legs congruent to `V` mod 2 (and hence congruent to `K` mod 2). -/
theorem parity_lemma (MS : MatchingSystem) {V K : Nat} (M : Multipole V K)
    {t : Fin K → Nat} (ht : Rel MS.toLabelSystem M t)
    {i : Nat} (hi : i < MS.numIndices) :
    legIndexCount K t i % 2 = V % 2 := by
  rcases ht with ⟨f, hf, rfl⟩
  let g : HalfEdge M.numEdges → Nat := fun h => if (f h.1).testBit i then 1 else 0
  have h := sum_allHalfEdges_eq_ports M.edges g
  -- LHS is even because each edge contributes 2 * g(e).
  have hL : sumList (allHalfEdges M.numEdges) g =
      2 * sumList (List.finRange M.numEdges) (fun e => if (f e).testBit i then 1 else 0) := by
    rw [sum_allHalfEdges_eq_edges, sumList_add]
    have hgt : sumList (List.finRange M.numEdges) (fun e => g (e, true)) =
               sumList (List.finRange M.numEdges) (fun e => if (f e).testBit i then 1 else 0) := rfl
    have hgf : sumList (List.finRange M.numEdges) (fun e => g (e, false)) =
               sumList (List.finRange M.numEdges) (fun e => if (f e).testBit i then 1 else 0) := rfl
    rw [hgt, hgf]; omega
  -- Vertex sum is exactly V because each vertex sees bit i on exactly 1 half-edge.
  have hV : sumList (List.finRange V) (fun v => sumList (halfEdgesAt M.edges (Port.vert v)) g) = V := by
    rw [sumList_congr (g := fun _ => 1)]
    · simp [sumList_const, List.length_finRange]
    · intro v _
      rcases hf.vert_ok v with ⟨h₁, h₂, h₃, heq, hval⟩
      rw [heq]
      simp only [sumList_cons, sumList_nil, g]
      have ⟨hlt, _⟩ := isMatchingPartition_iff_exactOne.mp (MS.isMatchingPartition_of_validTriple hval)
      have hb := hlt i hi
      have hl : ∀ x : HalfEdge M.numEdges, halfLabel MS.toLabelSystem f x = f x.1 := by
        intro x; rcases x with ⟨e, b⟩; cases b <;> rfl
      simp only [hl] at hb
      omega
  -- Leg sum is exactly `legIndexCount`.
  have hK : sumList (List.finRange K) (fun l => sumList (halfEdgesAt M.edges (Port.leg l)) g) =
      legIndexCount K (boundaryTuple MS.toLabelSystem M f) i := by
    unfold legIndexCount countFin boundaryTuple boundaryLabel
    apply sumList_congr
    intro l _
    have hlen := M.leg_deg_one l
    have hlm := legHalfEdge_mem M l
    have hsing : halfEdgesAt M.edges (Port.leg l) = [legHalfEdge M l] := by
      generalize halfEdgesAt M.edges (Port.leg l) = xs at hlen hlm
      cases xs with
      | nil => simp at hlen
      | cons x rest =>
        cases rest with
        | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlm
          subst hlm; rfl
        | cons _ _ => simp at hlen
    rw [hsing, sumList_cons, sumList_nil, Nat.add_zero]
    have hl : halfLabel MS.toLabelSystem f (legHalfEdge M l) = f (legHalfEdge M l).1 := by
      rcases legHalfEdge M l with ⟨e, b⟩; cases b <;> rfl
    simp [g, hl]
  rw [hL, hV, hK] at h
  omega

/-- **L2 Corollary**: Any cubic 1-pole has an EMPTY boundary relation in any matching system
    that forbids the full label (in particular `FourCover`, `FanRaspaud`, `BergeFulkerson`). -/
theorem one_pole_empty_rel (MS : MatchingSystem) {V : Nat} (M : Multipole V 1)
    (t : Fin 1 → Nat) : ¬ Rel MS.toLabelSystem M t := by
  intro ht
  have hpar := multipole_verts_legs_parity M
  have hVodd : V % 2 = 1 := by omega
  have ht0_mem : t 0 ∈ MS.toLabelSystem.labels := by
    rcases ht with ⟨f, hf, rfl⟩
    exact halfLabel_mem MS.toLabelSystem f hf.edge_mem (legHalfEdge M 0)
  rw [MS.mem_labels_iff] at ht0_mem
  have hall_one : ∀ i < MS.numIndices, (t 0).testBit i = true := by
    intro i hi
    have hp := parity_lemma MS M ht hi
    rw [hVodd] at hp
    unfold legIndexCount countFin at hp
    have h1 : sumList (List.finRange 1) (fun l => if (t l).testBit i then 1 else 0) =
              (if (t 0).testBit i then 1 else 0) := by
      simp [List.finRange_succ, List.finRange_zero]
    rw [h1] at hp
    cases hb : (t 0).testBit i <;> simp_all
  have ht0_full : t 0 = fullMask MS.numIndices := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_fullMask]
    by_cases hi : i < MS.numIndices
    · simp [hi, hall_one i hi]
    · simp [hi, testBit_false_of_lt_two_pow ht0_mem.1 (Nat.le_of_not_lt hi)]
  rw [ht0_full, bitCount_fullMask, MS.no_full] at ht0_mem
  cases ht0_mem.2

theorem one_pole_empty_fourCover {V : Nat} (M : Multipole V 1) (t : Fin 1 → Nat) :
    ¬ Rel FourCover.toLabelSystem M t := one_pole_empty_rel FourCover M t

theorem one_pole_empty_fanRaspaud {V : Nat} (M : Multipole V 1) (t : Fin 1 → Nat) :
    ¬ Rel FanRaspaud.toLabelSystem M t := one_pole_empty_rel FanRaspaud M t

theorem one_pole_empty_bergeFulkerson {V : Nat} (M : Multipole V 1) (t : Fin 1 → Nat) :
    ¬ Rel BergeFulkerson.toLabelSystem M t := one_pole_empty_rel BergeFulkerson M t

/-! ## L6 continued: Permute, Join, Self-Glue, Soundness & Completeness, Containment -/

/-- A bijection on `Fin n`. -/
structure FinEquiv (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

/-- Relabel the legs of a multipole by a bijection `σ` (`new leg l` is `old leg σ.invFun l`). -/
def permuteLegs {V K : Nat} (M : Multipole V K) (σ : FinEquiv K) : Multipole V K where
  numEdges := M.numEdges
  edges e :=
    let mapP : Port V K → Port V K := fun p => match p with
      | Port.vert v => Port.vert v
      | Port.leg l => Port.leg (σ.toFun l)
    (mapP (M.edges e).1, mapP (M.edges e).2)
  leg_deg_one l := by
    have heq :
        halfEdgesAt (fun e =>
          let mapP : Port V K → Port V K := fun p => match p with
            | Port.vert v => Port.vert v
            | Port.leg x => Port.leg (σ.toFun x)
          (mapP (M.edges e).1, mapP (M.edges e).2)) (Port.leg l) =
        halfEdgesAt M.edges (Port.leg (σ.invFun l)) := by
      unfold halfEdgesAt
      apply List.filter_congr
      intro h _
      unfold portOf
      simp only [decide_eq_decide]
      have hmap : ∀ (p : Port V K),
          (match p with | Port.vert v => Port.vert v | Port.leg x => Port.leg (σ.toFun x)) = Port.leg l ↔
          p = Port.leg (σ.invFun l) := by
        intro p; cases p with
        | vert v => simp
        | leg x =>
          constructor
          · intro he; injection he with h'; apply congrArg Port.leg; rw [← h', σ.left_inv]
          · intro he; injection he with h'; apply congrArg Port.leg; rw [h', σ.right_inv]
      cases h.2 <;> simp [hmap]
    rw [heq]; exact M.leg_deg_one (σ.invFun l)
  vert_deg_three v := by
    have heq :
        halfEdgesAt (fun e =>
          let mapP : Port V K → Port V K := fun p => match p with
            | Port.vert u => Port.vert u
            | Port.leg x => Port.leg (σ.toFun x)
          (mapP (M.edges e).1, mapP (M.edges e).2)) (Port.vert v) =
        halfEdgesAt M.edges (Port.vert v) := by
      unfold halfEdgesAt
      apply List.filter_congr
      intro h _
      unfold portOf
      simp only [decide_eq_decide]
      have hmap : ∀ (p : Port V K),
          (match p with | Port.vert u => Port.vert u | Port.leg x => Port.leg (σ.toFun x)) = Port.vert v ↔
          p = Port.vert v := by
        intro p; cases p <;> simp
      cases h.2 <;> simp [hmap]
    rw [heq]; exact M.vert_deg_three v

theorem rel_permuteLegs_iff (S : LabelSystem) {V K : Nat} (M : Multipole V K)
    (σ : FinEquiv K) (t : Fin K → Nat) :
    Rel S (permuteLegs M σ) t ↔ Rel S M (fun l => t (σ.toFun l)) := by
  have h_vert : ∀ v, halfEdgesAt (permuteLegs M σ).edges (Port.vert v) =
      halfEdgesAt M.edges (Port.vert v) := by
    intro v; unfold permuteLegs halfEdgesAt; apply List.filter_congr
    intro h _; unfold portOf; simp only [decide_eq_decide]
    have hmap : ∀ (p : Port V K),
        (match p with | Port.vert u => Port.vert u | Port.leg x => Port.leg (σ.toFun x)) = Port.vert v ↔
        p = Port.vert v := fun p => by cases p <;> simp
    cases h.2 <;> simp [hmap]
  have h_leg : ∀ l, halfEdgesAt (permuteLegs M σ).edges (Port.leg l) =
      halfEdgesAt M.edges (Port.leg (σ.invFun l)) := by
    intro l; unfold permuteLegs halfEdgesAt; apply List.filter_congr
    intro h _; unfold portOf; simp only [decide_eq_decide]
    have hmap : ∀ (p : Port V K),
        (match p with | Port.vert v => Port.vert v | Port.leg x => Port.leg (σ.toFun x)) = Port.leg l ↔
        p = Port.leg (σ.invFun l) := fun p => by
      cases p with
      | vert v => simp
      | leg x =>
        constructor
        · intro he; injection he with h'; apply congrArg Port.leg; rw [← h', σ.left_inv]
        · intro he; injection he with h'; apply congrArg Port.leg; rw [h', σ.right_inv]
    cases h.2 <;> simp [hmap]
  have h_leg_eq : ∀ l, legHalfEdge (permuteLegs M σ) l = legHalfEdge M (σ.invFun l) := by
    intro l
    apply eq_legHalfEdge_of_portOf M (σ.invFun l)
    have hm := legHalfEdge_mem (permuteLegs M σ) l
    rw [h_leg l] at hm
    exact (mem_halfEdgesAt_iff M.edges _ _).mp hm
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f, ⟨hf.edge_mem, fun v => ?_⟩, ?_⟩
    · rcases hf.vert_ok v with ⟨h₁, h₂, h₃, heq, hval⟩
      rw [h_vert v] at heq
      exact ⟨h₁, h₂, h₃, heq, hval⟩
    · funext l
      show halfLabel S f (legHalfEdge M l) = halfLabel S f (legHalfEdge (permuteLegs M σ) (σ.toFun l))
      rw [h_leg_eq, σ.left_inv]
  · rintro ⟨f, hf, ht⟩
    refine ⟨f, ⟨hf.edge_mem, fun v => ?_⟩, ?_⟩
    · rcases hf.vert_ok v with ⟨h₁, h₂, h₃, heq, hval⟩
      exact ⟨h₁, h₂, h₃, by rw [h_vert v]; exact heq, hval⟩
    · funext l
      show halfLabel S f (legHalfEdge (permuteLegs M σ) l) = t l
      rw [h_leg_eq]
      have := congrFun ht (σ.invFun l)
      simpa [boundaryTuple, boundaryLabel, σ.right_inv] using this

/-- Skip a single index `e₀ : Fin n` when indexing `Fin (n - 1)`. -/
def skipFin {n : Nat} (e₀ : Fin n) (i : Fin (n - 1)) : Fin n :=
  if h : i.val < e₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipFin_ne {n : Nat} (e₀ : Fin n) (i : Fin (n - 1)) : skipFin e₀ i ≠ e₀ := by
  unfold skipFin
  by_cases h : i.val < e₀.val
  · simp [h]; intro he; have := congrArg Fin.val he; dsimp at this; omega
  · simp [h]; intro he; have := congrArg Fin.val he; dsimp at this; omega

theorem skipFin_injective {n : Nat} (e₀ : Fin n) {i j : Fin (n - 1)}
    (h : skipFin e₀ i = skipFin e₀ j) : i = j := by
  unfold skipFin at h
  by_cases hi : i.val < e₀.val <;> by_cases hj : j.val < e₀.val <;>
    simp only [hi, hj, ↓reduceDIte] at h
  · exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
  · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

def unskipFin {n : Nat} (e₀ e : Fin n) (hne : e ≠ e₀) : Fin (n - 1) :=
  if h : e.val < e₀.val then ⟨e.val, by have := e.isLt; have := e₀.isLt; omega⟩
  else ⟨e.val - 1, by have := e.isLt; have : e.val ≠ e₀.val := fun he => hne (Fin.ext he); omega⟩

theorem skipFin_unskipFin {n : Nat} (e₀ e : Fin n) (hne : e ≠ e₀) :
    skipFin e₀ (unskipFin e₀ e hne) = e := by
  unfold skipFin unskipFin
  have hne' : e.val ≠ e₀.val := fun h => hne (Fin.ext h)
  by_cases h : e.val < e₀.val
  · simp [h]
  · have hge : ¬ (e.val - 1 < e₀.val) := by omega
    simp [h, hge]; apply Fin.ext; dsimp; omega

theorem unskipFin_skipFin {n : Nat} (e₀ : Fin n) (i : Fin (n - 1)) :
    unskipFin e₀ (skipFin e₀ i) (skipFin_ne e₀ i) = i :=
  skipFin_injective e₀ (skipFin_unskipFin e₀ (skipFin e₀ i) (skipFin_ne e₀ i))

/-- Sum of `a` and `b` combined into a `Fin (K₁ + K₂) → Nat` tuple. -/
def combineTuples {K₁ K₂ : Nat} (t₁ : Fin K₁ → Nat) (t₂ : Fin K₂ → Nat) : Fin (K₁ + K₂) → Nat :=
  fun l =>
    if h : l.val < K₁ then t₁ ⟨l.val, h⟩
    else t₂ ⟨l.val - K₁, by omega⟩

/-- Extend a tuple `t : Fin K → Nat` with one extra label `c` at `Fin.last K`. -/
def snocTuple {K : Nat} (t : Fin K → Nat) (c : Nat) : Fin (K + 1) → Nat :=
  fun l =>
    if h : l.val < K then t ⟨l.val, h⟩ else c

private theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun x hx y hy hxy => hinj x (by simp [hx]) y (by simp [hy]) hxy)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    exact hl.1 ((hinj a (by simp) b (by simp [hb]) hfb.symm) ▸ hb)

/-- The opposite end of leg `l` in a multipole `M` (proved never to be `Port.leg l`). -/
private def liftPortM {V₁ V₂ K₁ K₂ : Nat} (p : Port V₁ (K₁ + 1)) (hp : p ≠ Port.leg (Fin.last K₁)) :
    Port (V₁ + V₂) (K₁ + K₂) :=
  match p with
  | Port.vert v => Port.vert ⟨v.val, by omega⟩
  | Port.leg l =>
    Port.leg ⟨l.val, by
      have hne : l.val ≠ K₁ := fun h => hp (by congr 1; exact Fin.ext h)
      have := l.isLt; omega⟩

private def liftPortN {V₁ V₂ K₁ K₂ : Nat} (p : Port V₂ (K₂ + 1)) (hp : p ≠ Port.leg (Fin.last K₂)) :
    Port (V₁ + V₂) (K₁ + K₂) :=
  match p with
  | Port.vert v => Port.vert ⟨V₁ + v.val, by omega⟩
  | Port.leg l =>
    Port.leg ⟨K₁ + l.val, by
      have hne : l.val ≠ K₂ := fun h => hp (by congr 1; exact Fin.ext h)
      have := l.isLt; omega⟩

private theorem portOf_other_ne_leg {V K : Nat} (M : Multipole V K) (l : Fin K) :
    portOf M.edges ((legHalfEdge M l).1, !(legHalfEdge M l).2) ≠ Port.leg l := by
  intro heq
  have h := eq_legHalfEdge_of_portOf M l ((legHalfEdge M l).1, !(legHalfEdge M l).2) heq
  have := congrArg Prod.snd h
  cases (legHalfEdge M l).2 <;> simp at this

private theorem portOf_skip_ne_leg {V K : Nat} (M : Multipole V K) (l : Fin K)
    (i : Fin (M.numEdges - 1)) (b : Bool) :
    portOf M.edges (skipFin (legEdge M l) i, b) ≠ Port.leg l := by
  intro heq
  have h := eq_legHalfEdge_of_portOf M l (skipFin (legEdge M l) i, b) heq
  exact skipFin_ne (legEdge M l) i (congrArg Prod.fst h)

/-- Helper: build the edge function of `joinLast M N`. -/
def joinLastEdges {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1)) :
    Fin (1 + (M.numEdges - 1) + (N.numEdges - 1)) →
      Port (V₁ + V₂) (K₁ + K₂) × Port (V₁ + V₂) (K₁ + K₂) :=
  let hA := legHalfEdge M (Fin.last K₁)
  let hB := legHalfEdge N (Fin.last K₂)
  fun idx =>
    if h0 : idx.val = 0 then
      (liftPortM (portOf M.edges (hA.1, !hA.2)) (portOf_other_ne_leg M (Fin.last K₁)),
       liftPortN (portOf N.edges (hB.1, !hB.2)) (portOf_other_ne_leg N (Fin.last K₂)))
    else if h1 : idx.val - 1 < M.numEdges - 1 then
      let i : Fin (M.numEdges - 1) := ⟨idx.val - 1, h1⟩
      let e := skipFin (legEdge M (Fin.last K₁)) i
      (liftPortM (portOf M.edges (e, true)) (portOf_skip_ne_leg M (Fin.last K₁) i true),
       liftPortM (portOf M.edges (e, false)) (portOf_skip_ne_leg M (Fin.last K₁) i false))
    else
      let j : Fin (N.numEdges - 1) := ⟨idx.val - 1 - (M.numEdges - 1), by omega⟩
      let e := skipFin (legEdge N (Fin.last K₂)) j
      (liftPortN (portOf N.edges (e, true)) (portOf_skip_ne_leg N (Fin.last K₂) j true),
       liftPortN (portOf N.edges (e, false)) (portOf_skip_ne_leg N (Fin.last K₂) j false))

/-- Map a surviving half-edge of `joinLast M N` back to a half-edge of `M` or `N`. -/
def joinHalfSrc {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (h : HalfEdge (1 + (M.numEdges - 1) + (N.numEdges - 1))) :
    Sum (HalfEdge M.numEdges) (HalfEdge N.numEdges) :=
  let hA := legHalfEdge M (Fin.last K₁)
  let hB := legHalfEdge N (Fin.last K₂)
  if h0 : h.1.val = 0 then
    if h.2 then Sum.inl (hA.1, !hA.2) else Sum.inr (hB.1, !hB.2)
  else if h1 : h.1.val - 1 < M.numEdges - 1 then
    Sum.inl (skipFin (legEdge M (Fin.last K₁)) ⟨h.1.val - 1, h1⟩, h.2)
  else
    Sum.inr (skipFin (legEdge N (Fin.last K₂)) ⟨h.1.val - 1 - (M.numEdges - 1), by omega⟩, h.2)

/-- Map a non-glued half-edge of `M` to its unique half-edge in `joinLast M N`. -/
def joinHalfOfM {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (h : HalfEdge M.numEdges) :
    HalfEdge (1 + (M.numEdges - 1) + (N.numEdges - 1)) :=
  let eA := legEdge M (Fin.last K₁)
  if he : h.1 = eA then
    (⟨0, by omega⟩, true)
  else
    let i := unskipFin eA h.1 he
    (⟨1 + i.val, by omega⟩, h.2)

/-- Map a non-glued half-edge of `N` to its unique half-edge in `joinLast M N`. -/
def joinHalfOfN {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (h : HalfEdge N.numEdges) :
    HalfEdge (1 + (M.numEdges - 1) + (N.numEdges - 1)) :=
  let eB := legEdge N (Fin.last K₂)
  if he : h.1 = eB then
    (⟨0, by omega⟩, false)
  else
    let j := unskipFin eB h.1 he
    (⟨1 + (M.numEdges - 1) + j.val, by omega⟩, h.2)

private theorem liftPortM_inj {V₁ V₂ K₁ K₂ : Nat}
    {p₁ p₂ : Port V₁ (K₁ + 1)}
    (h1 : p₁ ≠ Port.leg (Fin.last K₁)) (h2 : p₂ ≠ Port.leg (Fin.last K₁))
    (heq : liftPortM (V₂ := V₂) (K₂ := K₂) p₁ h1 = liftPortM p₂ h2) : p₁ = p₂ := by
  cases p₁ with
  | vert v₁ =>
    cases p₂ with
    | vert v₂ =>
      simp only [liftPortM] at heq
      injection heq with hv
      exact congrArg Port.vert (Fin.ext (by simpa using congrArg Fin.val hv))
    | leg l₂ => simp only [liftPortM] at heq; cases heq
  | leg l₁ =>
    cases p₂ with
    | vert v₂ => simp only [liftPortM] at heq; cases heq
    | leg l₂ =>
      simp only [liftPortM] at heq
      injection heq with hl
      exact congrArg Port.leg (Fin.ext (by simpa using congrArg Fin.val hl))

private theorem liftPortN_inj {V₁ V₂ K₁ K₂ : Nat}
    {p₁ p₂ : Port V₂ (K₂ + 1)}
    (h1 : p₁ ≠ Port.leg (Fin.last K₂)) (h2 : p₂ ≠ Port.leg (Fin.last K₂))
    (heq : liftPortN (V₁ := V₁) (K₁ := K₁) p₁ h1 = liftPortN p₂ h2) : p₁ = p₂ := by
  cases p₁ with
  | vert v₁ =>
    cases p₂ with
    | vert v₂ =>
      simp only [liftPortN] at heq
      injection heq with hv
      exact congrArg Port.vert (Fin.ext (by have := congrArg Fin.val hv; dsimp at this; omega))
    | leg l₂ => simp only [liftPortN] at heq; cases heq
  | leg l₁ =>
    cases p₂ with
    | vert v₂ => simp only [liftPortN] at heq; cases heq
    | leg l₂ =>
      simp only [liftPortN] at heq
      injection heq with hl
      exact congrArg Port.leg (Fin.ext (by have := congrArg Fin.val hl; dsimp at this; omega))

private theorem liftPortM_ne_liftPortN {V₁ V₂ K₁ K₂ : Nat}
    (pM : Port V₁ (K₁ + 1)) (hM : pM ≠ Port.leg (Fin.last K₁))
    (pN : Port V₂ (K₂ + 1)) (hN : pN ≠ Port.leg (Fin.last K₂)) :
    liftPortM (V₂ := V₂) (K₂ := K₂) pM hM ≠ liftPortN (V₁ := V₁) (K₁ := K₁) pN hN := by
  cases pM with
  | vert vM =>
    cases pN with
    | vert vN =>
      simp only [liftPortM, liftPortN]; intro heq
      injection heq with hv; have := congrArg Fin.val hv; dsimp at this; have := vM.isLt; omega
    | leg lN => simp only [liftPortM, liftPortN]; intro heq; cases heq
  | leg lM =>
    cases pN with
    | vert vN => simp only [liftPortM, liftPortN]; intro heq; cases heq
    | leg lN =>
      simp only [liftPortM, liftPortN]; intro heq
      injection heq with hl; have := congrArg Fin.val hl; dsimp at this
      have hne : lM.val ≠ K₁ := fun h => hM (by congr 1; exact Fin.ext h)
      have := lM.isLt; omega

private theorem portOf_joinLastEdges_inl {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (h : HalfEdge (1 + (M.numEdges - 1) + (N.numEdges - 1))) (hm : HalfEdge M.numEdges)
    (hs : joinHalfSrc M N h = Sum.inl hm) :
    ∃ hp : portOf M.edges hm ≠ Port.leg (Fin.last K₁),
      portOf (joinLastEdges M N) h = liftPortM (portOf M.edges hm) hp := by
  unfold joinHalfSrc at hs
  unfold portOf joinLastEdges
  by_cases h0 : h.1.val = 0
  · simp only [h0, ↓reduceDIte] at hs ⊢
    cases hb : h.2
    · simp [hb] at hs
    · simp [hb] at hs; subst hs
      exact ⟨portOf_other_ne_leg M (Fin.last K₁), rfl⟩
  · simp only [h0, ↓reduceDIte] at hs ⊢
    by_cases h1 : h.1.val - 1 < M.numEdges - 1
    · simp only [h1, ↓reduceDIte] at hs ⊢
      injection hs with hs'; subst hs'
      cases hb : h.2 <;> exact ⟨portOf_skip_ne_leg M (Fin.last K₁) _ _, rfl⟩
    · simp [h1] at hs

private theorem portOf_joinLastEdges_inr {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (h : HalfEdge (1 + (M.numEdges - 1) + (N.numEdges - 1))) (hn : HalfEdge N.numEdges)
    (hs : joinHalfSrc M N h = Sum.inr hn) :
    ∃ hp : portOf N.edges hn ≠ Port.leg (Fin.last K₂),
      portOf (joinLastEdges M N) h = liftPortN (portOf N.edges hn) hp := by
  unfold joinHalfSrc at hs
  unfold portOf joinLastEdges
  by_cases h0 : h.1.val = 0
  · simp only [h0, ↓reduceDIte] at hs ⊢
    cases hb : h.2
    · simp [hb] at hs; subst hs
      exact ⟨portOf_other_ne_leg N (Fin.last K₂), rfl⟩
    · simp [hb] at hs
  · simp only [h0, ↓reduceDIte] at hs ⊢
    by_cases h1 : h.1.val - 1 < M.numEdges - 1
    · simp [h1] at hs
    · simp only [h1, ↓reduceDIte] at hs ⊢
      injection hs with hs'; subst hs'
      cases hb : h.2 <;> exact ⟨portOf_skip_ne_leg N (Fin.last K₂) _ _, rfl⟩

-- Clean characterization of `halfEdgesAt` in `joinLast` as a permutation of the image of `M` or `N`
theorem joinHalfSrc_joinHalfOfM {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (h : HalfEdge M.numEdges) (hne : h ≠ legHalfEdge M (Fin.last K₁)) :
    joinHalfSrc M N (joinHalfOfM M N h) = Sum.inl h := by
  unfold joinHalfSrc joinHalfOfM
  rcases h with ⟨e, b⟩
  by_cases he : e = legEdge M (Fin.last K₁)
  · simp only [he, ↓reduceDIte, ↓reduceIte]
    dsimp only [legEdge] at he ⊢
    subst he
    have hb : b ≠ (legHalfEdge M (Fin.last K₁)).2 := fun hb' => hne (Prod.ext rfl hb')
    have hnb : (!(legHalfEdge M (Fin.last K₁)).2) = b := by
      cases h2 : (legHalfEdge M (Fin.last K₁)).2 <;> cases b <;> simp_all
    rw [hnb]
  · simp only [he, ↓reduceDIte]
    have hnz : 1 + (unskipFin (legEdge M (Fin.last K₁)) e he).val ≠ 0 := by omega
    have hlt : 1 + (unskipFin (legEdge M (Fin.last K₁)) e he).val - 1 < M.numEdges - 1 := by
      have := (unskipFin (legEdge M (Fin.last K₁)) e he).isLt; omega
    simp only [hnz, hlt, ↓reduceDIte]
    congr 1
    apply Prod.ext
    · have : (⟨1 + (unskipFin (legEdge M (Fin.last K₁)) e he).val - 1, hlt⟩ : Fin (M.numEdges - 1)) =
             unskipFin (legEdge M (Fin.last K₁)) e he := Fin.ext (by dsimp; omega)
      rw [this, skipFin_unskipFin]
    · rfl

theorem joinHalfSrc_joinHalfOfN {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (h : HalfEdge N.numEdges) (hne : h ≠ legHalfEdge N (Fin.last K₂)) :
    joinHalfSrc M N (joinHalfOfN M N h) = Sum.inr h := by
  unfold joinHalfSrc joinHalfOfN
  rcases h with ⟨e, b⟩
  by_cases he : e = legEdge N (Fin.last K₂)
  · simp only [he, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    dsimp only [legEdge] at he ⊢
    subst he
    have hb : b ≠ (legHalfEdge N (Fin.last K₂)).2 := fun hb' => hne (Prod.ext rfl hb')
    have hnb : (!(legHalfEdge N (Fin.last K₂)).2) = b := by
      cases h2 : (legHalfEdge N (Fin.last K₂)).2 <;> cases b <;> simp_all
    rw [hnb]
  · simp only [he, ↓reduceDIte]
    have hnz : 1 + (M.numEdges - 1) + (unskipFin (legEdge N (Fin.last K₂)) e he).val ≠ 0 := by omega
    have hge : ¬ (1 + (M.numEdges - 1) + (unskipFin (legEdge N (Fin.last K₂)) e he).val - 1 < M.numEdges - 1) := by omega
    simp only [hnz, hge, ↓reduceDIte]
    congr 1
    apply Prod.ext
    · have : (⟨1 + (M.numEdges - 1) + (unskipFin (legEdge N (Fin.last K₂)) e he).val - 1 - (M.numEdges - 1), by omega⟩ : Fin (N.numEdges - 1)) =
             unskipFin (legEdge N (Fin.last K₂)) e he := Fin.ext (by dsimp; omega)
      rw [this, skipFin_unskipFin]
    · rfl

theorem joinHalfOfM_joinHalfSrc {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (h : HalfEdge (1 + (M.numEdges - 1) + (N.numEdges - 1))) (hm : HalfEdge M.numEdges)
    (hs : joinHalfSrc M N h = Sum.inl hm) :
    joinHalfOfM M N hm = h := by
  rcases h with ⟨idx, b⟩
  unfold joinHalfSrc at hs
  by_cases h0 : idx.val = 0
  · simp only [h0, ↓reduceDIte] at hs
    cases b
    · simp at hs
    · simp at hs; subst hs
      unfold joinHalfOfM
      simp only [legEdge, ↓reduceDIte]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · simp only [h0, ↓reduceDIte] at hs
    by_cases h1 : idx.val - 1 < M.numEdges - 1
    · simp only [h1, ↓reduceDIte] at hs
      injection hs with hs'
      subst hs'
      unfold joinHalfOfM
      have hne := skipFin_ne (legEdge M (Fin.last K₁)) ⟨idx.val - 1, h1⟩
      simp only [hne, ↓reduceDIte, unskipFin_skipFin]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · simp [h1] at hs

theorem joinHalfOfN_joinHalfSrc {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (h : HalfEdge (1 + (M.numEdges - 1) + (N.numEdges - 1))) (hn : HalfEdge N.numEdges)
    (hs : joinHalfSrc M N h = Sum.inr hn) :
    joinHalfOfN M N hn = h := by
  rcases h with ⟨idx, b⟩
  unfold joinHalfSrc at hs
  by_cases h0 : idx.val = 0
  · simp only [h0, ↓reduceDIte] at hs
    cases b
    · simp at hs; subst hs
      unfold joinHalfOfN
      simp only [legEdge, ↓reduceDIte]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · simp at hs
  · simp only [h0, ↓reduceDIte] at hs
    by_cases h1 : idx.val - 1 < M.numEdges - 1
    · simp [h1] at hs
    · simp only [h1, ↓reduceDIte] at hs
      injection hs with hs'
      subst hs'
      unfold joinHalfOfN
      have hne := skipFin_ne (legEdge N (Fin.last K₂)) ⟨idx.val - 1 - (M.numEdges - 1), by omega⟩
      simp only [hne, ↓reduceDIte, unskipFin_skipFin]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

private theorem perm_of_nodup_iff {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  exact (List.perm_ext_iff_of_nodup h1 h2).mpr hiff

private theorem joinHalfOfM_perm {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (pM : Port V₁ (K₁ + 1)) (hpM : pM ≠ Port.leg (Fin.last K₁)) :
    (halfEdgesAt (joinLastEdges M N) (liftPortM pM hpM)).Perm
      ((halfEdgesAt M.edges pM).map (joinHalfOfM M N)) := by
  have hnd1 : (halfEdgesAt (joinLastEdges M N) (liftPortM pM hpM)).Nodup :=
    nodup_filter_list _ (nodup_allHalfEdges _)
  have hnd2 : ((halfEdgesAt M.edges pM).map (joinHalfOfM M N)).Nodup := by
    apply nodup_map_on (nodup_filter_list _ (nodup_allHalfEdges _))
    intro a ha b hb heq
    have hna : a ≠ legHalfEdge M (Fin.last K₁) := by
      intro h; subst h
      have := (mem_halfEdgesAt_iff M.edges pM _).mp ha
      rw [portOf_legHalfEdge] at this; exact hpM this.symm
    have hnb : b ≠ legHalfEdge M (Fin.last K₁) := by
      intro h; subst h
      have := (mem_halfEdgesAt_iff M.edges pM _).mp hb
      rw [portOf_legHalfEdge] at this; exact hpM this.symm
    have := congrArg (joinHalfSrc M N) heq
    rw [joinHalfSrc_joinHalfOfM M N a hna, joinHalfSrc_joinHalfOfM M N b hnb] at this
    exact Sum.inl.inj this
  apply perm_of_nodup_iff hnd1 hnd2
  intro h
  constructor
  · intro hh
    have hport := (mem_halfEdgesAt_iff (joinLastEdges M N) _ h).mp hh
    cases hs : joinHalfSrc M N h with
    | inl hm =>
      rcases portOf_joinLastEdges_inl M N h hm hs with ⟨hmp, heq⟩
      rw [heq] at hport
      have hm_eq : portOf M.edges hm = pM := liftPortM_inj hmp hpM hport
      rw [List.mem_map]
      exact ⟨hm, (mem_halfEdgesAt_iff M.edges pM hm).mpr hm_eq,
             joinHalfOfM_joinHalfSrc M N h hm hs⟩
    | inr hn =>
      rcases portOf_joinLastEdges_inr M N h hn hs with ⟨hnp, heq⟩
      rw [heq] at hport
      exact False.elim (liftPortM_ne_liftPortN pM hpM (portOf N.edges hn) hnp hport.symm)
  · intro hh
    rw [List.mem_map] at hh
    rcases hh with ⟨hm, hhm, rfl⟩
    have hm_eq := (mem_halfEdgesAt_iff M.edges pM hm).mp hhm
    have hna : hm ≠ legHalfEdge M (Fin.last K₁) := by
      intro he; subst he; rw [portOf_legHalfEdge] at hm_eq; exact hpM hm_eq.symm
    apply (mem_halfEdgesAt_iff _ _ _).mpr
    rcases portOf_joinLastEdges_inl M N (joinHalfOfM M N hm) hm
      (joinHalfSrc_joinHalfOfM M N hm hna) with ⟨_, heq⟩
    rw [heq]
    cases hm_eq; rfl

private theorem joinHalfOfN_perm {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (pN : Port V₂ (K₂ + 1)) (hpN : pN ≠ Port.leg (Fin.last K₂)) :
    (halfEdgesAt (joinLastEdges M N) (liftPortN pN hpN)).Perm
      ((halfEdgesAt N.edges pN).map (joinHalfOfN M N)) := by
  have hnd1 : (halfEdgesAt (joinLastEdges M N) (liftPortN pN hpN)).Nodup :=
    nodup_filter_list _ (nodup_allHalfEdges _)
  have hnd2 : ((halfEdgesAt N.edges pN).map (joinHalfOfN M N)).Nodup := by
    apply nodup_map_on (nodup_filter_list _ (nodup_allHalfEdges _))
    intro a ha b hb heq
    have hna : a ≠ legHalfEdge N (Fin.last K₂) := by
      intro h; subst h
      have := (mem_halfEdgesAt_iff N.edges pN _).mp ha
      rw [portOf_legHalfEdge] at this; exact hpN this.symm
    have hnb : b ≠ legHalfEdge N (Fin.last K₂) := by
      intro h; subst h
      have := (mem_halfEdgesAt_iff N.edges pN _).mp hb
      rw [portOf_legHalfEdge] at this; exact hpN this.symm
    have := congrArg (joinHalfSrc M N) heq
    rw [joinHalfSrc_joinHalfOfN M N a hna, joinHalfSrc_joinHalfOfN M N b hnb] at this
    exact Sum.inr.inj this
  apply perm_of_nodup_iff hnd1 hnd2
  intro h
  constructor
  · intro hh
    have hport := (mem_halfEdgesAt_iff (joinLastEdges M N) _ h).mp hh
    cases hs : joinHalfSrc M N h with
    | inl hm =>
      rcases portOf_joinLastEdges_inl M N h hm hs with ⟨hmp, heq⟩
      rw [heq] at hport
      exact False.elim (liftPortM_ne_liftPortN (portOf M.edges hm) hmp pN hpN hport)
    | inr hn =>
      rcases portOf_joinLastEdges_inr M N h hn hs with ⟨hnp, heq⟩
      rw [heq] at hport
      have hn_eq : portOf N.edges hn = pN := liftPortN_inj hnp hpN hport
      rw [List.mem_map]
      exact ⟨hn, (mem_halfEdgesAt_iff N.edges pN hn).mpr hn_eq,
             joinHalfOfN_joinHalfSrc M N h hn hs⟩
  · intro hh
    rw [List.mem_map] at hh
    rcases hh with ⟨hn, hhn, rfl⟩
    have hn_eq := (mem_halfEdgesAt_iff N.edges pN hn).mp hhn
    have hnb : hn ≠ legHalfEdge N (Fin.last K₂) := by
      intro he; subst he; rw [portOf_legHalfEdge] at hn_eq; exact hpN hn_eq.symm
    apply (mem_halfEdgesAt_iff _ _ _).mpr
    rcases portOf_joinLastEdges_inr M N (joinHalfOfN M N hn) hn
      (joinHalfSrc_joinHalfOfN M N hn hnb) with ⟨_, heq⟩
    rw [heq]
    cases hn_eq; rfl

/-- **Join** two cubic multipoles along their last legs (`Fin.last K₁` and `Fin.last K₂`). -/
def joinLast {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1)) :
    Multipole (V₁ + V₂) (K₁ + K₂) where
  numEdges := 1 + (M.numEdges - 1) + (N.numEdges - 1)
  edges := joinLastEdges M N
  leg_deg_one l := by
    by_cases hl : l.val < K₁
    · let lM : Fin (K₁ + 1) := ⟨l.val, by omega⟩
      have hne : Port.leg lM ≠ (Port.leg (Fin.last K₁) : Port V₁ (K₁ + 1)) := by
        intro he; injection he with he'; have := congrArg Fin.val he'; simp [lM, Fin.last] at this; omega
      have hlift : liftPortM (Port.leg lM) hne = (Port.leg l : Port (V₁ + V₂) (K₁ + K₂)) := by
        simp [liftPortM, lM]
      have hp := joinHalfOfM_perm M N (Port.leg lM) hne
      rw [hlift] at hp
      rw [hp.length_eq, List.length_map, M.leg_deg_one lM]
    · let lN : Fin (K₂ + 1) := ⟨l.val - K₁, by omega⟩
      have hne : Port.leg lN ≠ (Port.leg (Fin.last K₂) : Port V₂ (K₂ + 1)) := by
        intro he; injection he with he'; have := congrArg Fin.val he'; simp [lN, Fin.last] at this; omega
      have hlift : liftPortN (Port.leg lN) hne = (Port.leg l : Port (V₁ + V₂) (K₁ + K₂)) := by
        simp [liftPortN, lN]; apply Fin.ext; dsimp; omega
      have hp := joinHalfOfN_perm M N (Port.leg lN) hne
      rw [hlift] at hp
      rw [hp.length_eq, List.length_map, N.leg_deg_one lN]
  vert_deg_three v := by
    by_cases hv : v.val < V₁
    · let vM : Fin V₁ := ⟨v.val, hv⟩
      have hne : Port.vert vM ≠ (Port.leg (Fin.last K₁) : Port V₁ (K₁ + 1)) := by intro h; cases h
      have hlift : liftPortM (Port.vert vM) hne = (Port.vert v : Port (V₁ + V₂) (K₁ + K₂)) := by
        simp [liftPortM, vM]
      have hp := joinHalfOfM_perm M N (Port.vert vM) hne
      rw [hlift] at hp
      rw [hp.length_eq, List.length_map, M.vert_deg_three vM]
    · let vN : Fin V₂ := ⟨v.val - V₁, by omega⟩
      have hne : Port.vert vN ≠ (Port.leg (Fin.last K₂) : Port V₂ (K₂ + 1)) := by intro h; cases h
      have hlift : liftPortN (Port.vert vN) hne = (Port.vert v : Port (V₁ + V₂) (K₁ + K₂)) := by
        simp [liftPortN, vN]; apply Fin.ext; dsimp; omega
      have hp := joinHalfOfN_perm M N (Port.vert vN) hne
      rw [hlift] at hp
      rw [hp.length_eq, List.length_map, N.vert_deg_three vN]

/-- **L6: Join soundness and completeness** (with arbitrary `dual` for #95).
    A tuple `t` is in `Rel S (joinLast M N)` iff there exist compatible tuples
    `tM ∈ Rel S M` and `tN ∈ Rel S N` with `tN (last) = S.dual (tM (last))` whose
    remaining legs combine to `t`. -/
theorem joinLast_sound_complete (S : LabelSystem) {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1)) (t : Fin (K₁ + K₂) → Nat) :
    Rel S (joinLast M N) t ↔
      ∃ (tM : Fin (K₁ + 1) → Nat) (tN : Fin (K₂ + 1) → Nat),
        Rel S M tM ∧ Rel S N tN ∧
        tN (Fin.last K₂) = S.dual (tM (Fin.last K₁)) ∧
        combineTuples (fun l : Fin K₁ => tM l.castSucc) (fun l : Fin K₂ => tN l.castSucc) = t := by
  let hA := legHalfEdge M (Fin.last K₁)
  let hB := legHalfEdge N (Fin.last K₂)
  let eA := hA.1
  let eB := hB.1
  constructor
  · -- Completeness (from a valid labelling `g` of `joinLast M N`)
    rintro ⟨g, hg, rfl⟩
    let c := g ⟨0, show 0 < (joinLast M N).numEdges by dsimp [joinLast]; omega⟩
    let fM : Fin M.numEdges → Nat := fun e =>
      if he : e = eA then
        if hA.2 then S.dual c else c
      else
        g ⟨1 + (unskipFin eA e he).val,
          show 1 + (unskipFin eA e he).val < (joinLast M N).numEdges by
            have := (unskipFin eA e he).isLt; dsimp [joinLast]; omega⟩
    let fN : Fin N.numEdges → Nat := fun e =>
      if he : e = eB then
        if hB.2 then c else S.dual c
      else
        g ⟨1 + (M.numEdges - 1) + (unskipFin eB e he).val,
          show 1 + (M.numEdges - 1) + (unskipFin eB e he).val < (joinLast M N).numEdges by
            have := (unskipFin eB e he).isLt; dsimp [joinLast]; omega⟩
    have hfM_mem : ∀ e, fM e ∈ S.labels := by
      intro e; dsimp only [fM]
      by_cases he : e = eA
      · simp only [he, ↓reduceDIte]; cases hA.2
        · exact hg.edge_mem _
        · exact S.dual_mem _ (hg.edge_mem _)
      · simp only [he, ↓reduceDIte]; exact hg.edge_mem _
    have hfN_mem : ∀ e, fN e ∈ S.labels := by
      intro e; dsimp only [fN]
      by_cases he : e = eB
      · simp only [he, ↓reduceDIte]; cases hB.2
        · exact S.dual_mem _ (hg.edge_mem _)
        · exact hg.edge_mem _
      · simp only [he, ↓reduceDIte]; exact hg.edge_mem _
    have hc_mem : c ∈ S.labels := hg.edge_mem _
    have hhlM : ∀ hm : HalfEdge M.numEdges, hm ≠ hA →
        halfLabel S fM hm = halfLabel S g (joinHalfOfM M N hm) := by
      intro ⟨e, b⟩ hne
      unfold halfLabel joinHalfOfM
      by_cases he : e = eA
      · have he' : e = legEdge M (Fin.last K₁) := he
        simp only [he', ↓reduceDIte, ↓reduceIte, fM]
        have hb : b ≠ hA.2 := fun hb' => hne (Prod.ext he hb')
        cases ha2 : hA.2 <;> cases b
        · exact absurd ha2.symm hb
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [dite_eq_left (show legEdge M (Fin.last K₁) = eA from rfl)]; rfl
        · simp only [↓reduceIte, Bool.false_eq_true]
          rw [dite_eq_left (show legEdge M (Fin.last K₁) = eA from rfl)]
          exact S.dual_dual c hc_mem
        · exact absurd ha2.symm hb
      · have hne' : e ≠ legEdge M (Fin.last K₁) := he
        simp only [hne', ↓reduceDIte, fM, he]
        cases b <;> rfl
    have hhlN : ∀ hn : HalfEdge N.numEdges, hn ≠ hB →
        halfLabel S fN hn = halfLabel S g (joinHalfOfN M N hn) := by
      intro ⟨e, b⟩ hne
      unfold halfLabel joinHalfOfN
      by_cases he : e = eB
      · have he' : e = legEdge N (Fin.last K₂) := he
        simp only [he', ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, fN]
        have hb : b ≠ hB.2 := fun hb' => hne (Prod.ext he hb')
        cases hb2 : hB.2 <;> cases b
        · exact absurd hb2.symm hb
        · simp only [↓reduceIte, Bool.false_eq_true]
          rw [dite_eq_left (show legEdge N (Fin.last K₂) = eB from rfl)]; rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [dite_eq_left (show legEdge N (Fin.last K₂) = eB from rfl)]; rfl
        · exact absurd hb2.symm hb
      · have hne' : e ≠ legEdge N (Fin.last K₂) := he
        simp only [hne', ↓reduceDIte, fN, he]
        cases b <;> rfl
    have hfM_vert : ∀ v : Fin V₁, validAtVertex S M fM v := by
      intro v
      let vJ : Fin (V₁ + V₂) := ⟨v.val, by omega⟩
      have hne : Port.vert v ≠ (Port.leg (Fin.last K₁) : Port V₁ (K₁ + 1)) := by intro h; cases h
      have hp := joinHalfOfM_perm M N (Port.vert v) hne
      have hlift : liftPortM (Port.vert v) hne = (Port.vert vJ : Port (V₁ + V₂) (K₁ + K₂)) := by
        simp [liftPortM, vJ]
      rw [hlift] at hp
      rcases hg.vert_ok vJ with ⟨x, y, z, hxyz, hval⟩
      change halfEdgesAt (joinLastEdges M N) (Port.vert vJ) = [x, y, z] at hxyz
      rw [hxyz] at hp
      have hlen := M.vert_deg_three v
      cases hxs : halfEdgesAt M.edges (Port.vert v) with
      | nil => rw [hxs] at hlen; simp at hlen
      | cons a r1 =>
        cases r1 with
        | nil => rw [hxs] at hlen; simp at hlen
        | cons b r2 =>
          cases r2 with
          | nil => rw [hxs] at hlen; simp at hlen
          | cons d r3 =>
            cases r3 with
            | cons _ _ => rw [hxs] at hlen; simp at hlen
            | nil =>
              rw [hxs] at hp
              have hna : a ≠ hA := by
                intro he
                have := (mem_halfEdgesAt_iff M.edges (Port.vert v) a).mp (by rw [hxs]; simp)
                rw [he, portOf_legHalfEdge] at this; cases this
              have hnb : b ≠ hA := by
                intro he
                have := (mem_halfEdgesAt_iff M.edges (Port.vert v) b).mp (by rw [hxs]; simp)
                rw [he, portOf_legHalfEdge] at this; cases this
              have hnd : d ≠ hA := by
                intro he
                have := (mem_halfEdgesAt_iff M.edges (Port.vert v) d).mp (by rw [hxs]; simp)
                rw [he, portOf_legHalfEdge] at this; cases this
              have hval_mapped : S.validTriple (halfLabel S g (joinHalfOfM M N a))
                  (halfLabel S g (joinHalfOfM M N b)) (halfLabel S g (joinHalfOfM M N d)) = true := by
                have hndJ : [joinHalfOfM M N a, joinHalfOfM M N b, joinHalfOfM M N d].Nodup := by
                  have hnd_all := nodup_filter_list
                    (fun h => decide (portOf (joinLastEdges M N) h = Port.vert vJ))
                    (nodup_allHalfEdges (1 + (M.numEdges - 1) + (N.numEdges - 1)))
                  have hxnd : [x, y, z].Nodup := by rwa [← hxyz]
                  exact hp.nodup_iff.mp hxnd
                exact validTriple_perm3 S (f := halfLabel S g) hp hndJ hval
              exact ⟨a, b, d, hxs, by rwa [hhlM a hna, hhlM b hnb, hhlM d hnd]⟩
    have hfN_vert : ∀ v : Fin V₂, validAtVertex S N fN v := by
      intro v
      let vJ : Fin (V₁ + V₂) := ⟨V₁ + v.val, by omega⟩
      have hne : Port.vert v ≠ (Port.leg (Fin.last K₂) : Port V₂ (K₂ + 1)) := by intro h; cases h
      have hp := joinHalfOfN_perm M N (Port.vert v) hne
      have hlift : liftPortN (Port.vert v) hne = (Port.vert vJ : Port (V₁ + V₂) (K₁ + K₂)) := by
        simp [liftPortN, vJ]
      rw [hlift] at hp
      rcases hg.vert_ok vJ with ⟨x, y, z, hxyz, hval⟩
      change halfEdgesAt (joinLastEdges M N) (Port.vert vJ) = [x, y, z] at hxyz
      rw [hxyz] at hp
      have hlen := N.vert_deg_three v
      cases hxs : halfEdgesAt N.edges (Port.vert v) with
      | nil => rw [hxs] at hlen; simp at hlen
      | cons a r1 =>
        cases r1 with
        | nil => rw [hxs] at hlen; simp at hlen
        | cons b r2 =>
          cases r2 with
          | nil => rw [hxs] at hlen; simp at hlen
          | cons d r3 =>
            cases r3 with
            | cons _ _ => rw [hxs] at hlen; simp at hlen
            | nil =>
              rw [hxs] at hp
              have hna : a ≠ hB := by
                intro he
                have := (mem_halfEdgesAt_iff N.edges (Port.vert v) a).mp (by rw [hxs]; simp)
                rw [he, portOf_legHalfEdge] at this; cases this
              have hnb : b ≠ hB := by
                intro he
                have := (mem_halfEdgesAt_iff N.edges (Port.vert v) b).mp (by rw [hxs]; simp)
                rw [he, portOf_legHalfEdge] at this; cases this
              have hnd : d ≠ hB := by
                intro he
                have := (mem_halfEdgesAt_iff N.edges (Port.vert v) d).mp (by rw [hxs]; simp)
                rw [he, portOf_legHalfEdge] at this; cases this
              have hval_mapped : S.validTriple (halfLabel S g (joinHalfOfN M N a))
                  (halfLabel S g (joinHalfOfN M N b)) (halfLabel S g (joinHalfOfN M N d)) = true := by
                have hndJ : [joinHalfOfN M N a, joinHalfOfN M N b, joinHalfOfN M N d].Nodup := by
                  have hnd_all := nodup_filter_list
                    (fun h => decide (portOf (joinLastEdges M N) h = Port.vert vJ))
                    (nodup_allHalfEdges (1 + (M.numEdges - 1) + (N.numEdges - 1)))
                  exact hp.nodup_iff.mp (by rwa [← hxyz])
                exact validTriple_perm3 S (f := halfLabel S g) hp hndJ hval
              exact ⟨a, b, d, hxs, by rwa [hhlN a hna, hhlN b hnb, hhlN d hnd]⟩
    refine ⟨boundaryTuple S M fM, boundaryTuple S N fN,
      ⟨fM, ⟨hfM_mem, hfM_vert⟩, rfl⟩, ⟨fN, ⟨hfN_mem, hfN_vert⟩, rfl⟩, ?_, ?_⟩
    · -- Compatibility on the glued legs
      show halfLabel S fN hB = S.dual (halfLabel S fM hA)
      unfold halfLabel; dsimp only [fM, fN, eA, eB]
      simp only [↓reduceDIte]
      have hcd : S.dual (S.dual c) = c := S.dual_dual c (hg.edge_mem _)
      cases hA.2 <;> cases hB.2 <;> simp only [Bool.false_eq_true, ↓reduceIte, hcd]
    · -- Remaining legs agree
      funext l
      unfold combineTuples boundaryTuple boundaryLabel
      by_cases hl : l.val < K₁
      · simp only [hl, ↓reduceDIte]
        let lM : Fin (K₁ + 1) := ⟨l.val, by omega⟩
        have hne : Port.leg lM ≠ (Port.leg (Fin.last K₁) : Port V₁ (K₁ + 1)) := by
          intro he; injection he with he'; have := congrArg Fin.val he'; simp [lM, Fin.last] at this; omega
        have hna : legHalfEdge M lM ≠ hA := by
          intro he; have := congrArg (portOf M.edges) he
          rw [portOf_legHalfEdge, portOf_legHalfEdge] at this; exact hne this
        have hleg_eq : joinHalfOfM M N (legHalfEdge M lM) = legHalfEdge (joinLast M N) l := by
          apply eq_legHalfEdge_of_portOf (joinLast M N) l
          rcases portOf_joinLastEdges_inl M N (joinHalfOfM M N (legHalfEdge M lM))
            (legHalfEdge M lM) (joinHalfSrc_joinHalfOfM M N _ hna) with ⟨_, heq⟩
          show portOf (joinLastEdges M N) _ = Port.leg l
          rw [heq]
          have hpl : portOf M.edges (legHalfEdge M lM) = Port.leg lM := portOf_legHalfEdge M lM
          have hml : ∀ (p : Port V₁ (K₁ + 1)) (hp : p ≠ Port.leg (Fin.last K₁)),
              p = Port.leg lM → liftPortM (V₂ := V₂) (K₂ := K₂) p hp = Port.leg l := by
            intro p hp he; subst he; simp [liftPortM, lM]
          exact hml _ _ hpl
        change halfLabel S fM (legHalfEdge M lM) = halfLabel S g (legHalfEdge (joinLast M N) l)
        rw [hhlM _ hna, hleg_eq]
      · simp only [hl, ↓reduceDIte]
        let lN : Fin (K₂ + 1) := ⟨l.val - K₁, by omega⟩
        have hne : Port.leg lN ≠ (Port.leg (Fin.last K₂) : Port V₂ (K₂ + 1)) := by
          intro he; injection he with he'; have := congrArg Fin.val he'; simp [lN, Fin.last] at this; omega
        have hnb : legHalfEdge N lN ≠ hB := by
          intro he; have := congrArg (portOf N.edges) he
          rw [portOf_legHalfEdge, portOf_legHalfEdge] at this; exact hne this
        have hleg_eq : joinHalfOfN M N (legHalfEdge N lN) = legHalfEdge (joinLast M N) l := by
          apply eq_legHalfEdge_of_portOf (joinLast M N) l
          rcases portOf_joinLastEdges_inr M N (joinHalfOfN M N (legHalfEdge N lN))
            (legHalfEdge N lN) (joinHalfSrc_joinHalfOfN M N _ hnb) with ⟨_, heq⟩
          show portOf (joinLastEdges M N) _ = Port.leg l
          rw [heq]
          have hpl : portOf N.edges (legHalfEdge N lN) = Port.leg lN := portOf_legHalfEdge N lN
          have hnl : ∀ (p : Port V₂ (K₂ + 1)) (hp : p ≠ Port.leg (Fin.last K₂)),
              p = Port.leg lN → liftPortN (V₁ := V₁) (K₁ := K₁) p hp = Port.leg l := by
            intro p hp he; subst he; simp [liftPortN, lN]; apply Fin.ext; dsimp; omega
          exact hnl _ _ hpl
        change halfLabel S fN (legHalfEdge N lN) = halfLabel S g (legHalfEdge (joinLast M N) l)
        rw [hhlN _ hnb, hleg_eq]
  · -- Soundness (from compatible valid labellings `fM` of `M` and `fN` of `N`)
    rintro ⟨tM, tN, ⟨fM, hfM, rfl⟩, ⟨fN, hfN, rfl⟩, hcompat, rfl⟩
    let g : Fin (1 + (M.numEdges - 1) + (N.numEdges - 1)) → Nat := fun idx =>
      if h0 : idx.val = 0 then
        halfLabel S fM (hA.1, !hA.2)
      else if h1 : idx.val - 1 < M.numEdges - 1 then
        fM (skipFin eA ⟨idx.val - 1, h1⟩)
      else
        fN (skipFin eB ⟨idx.val - 1 - (M.numEdges - 1), by omega⟩)
    have hg_mem : ∀ idx, g idx ∈ S.labels := by
      intro idx; dsimp only [g]
      by_cases h0 : idx.val = 0
      · simp only [h0, ↓reduceDIte]; exact halfLabel_mem S fM hfM.edge_mem _
      · simp only [h0, ↓reduceDIte]
        by_cases h1 : idx.val - 1 < M.numEdges - 1
        · simp only [h1, ↓reduceDIte]; exact hfM.edge_mem _
        · simp only [h1, ↓reduceDIte]; exact hfN.edge_mem _
    have hhlM : ∀ hm : HalfEdge M.numEdges, hm ≠ hA →
        halfLabel S g (joinHalfOfM M N hm) = halfLabel S fM hm := by
      intro ⟨e, b⟩ hne
      unfold halfLabel joinHalfOfM
      by_cases he : e = eA
      · have he' : e = legEdge M (Fin.last K₁) := he
        simp only [he', ↓reduceDIte, ↓reduceIte, g]
        have hb : b ≠ hA.2 := fun hb' => hne (Prod.ext he hb')
        have hb_eq : b = !hA.2 := by cases ha2 : hA.2 <;> cases b <;> simp_all
        subst hb_eq
        cases ha2 : hA.2 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> rfl
      · have he' : e ≠ legEdge M (Fin.last K₁) := he
        simp only [he', ↓reduceDIte, g]
        have hnz : 1 + (unskipFin (legEdge M (Fin.last K₁)) e he').val ≠ 0 := by omega
        have hlt : 1 + (unskipFin (legEdge M (Fin.last K₁)) e he').val - 1 < M.numEdges - 1 := by
          have := (unskipFin (legEdge M (Fin.last K₁)) e he').isLt; omega
        simp only [hnz, hlt, ↓reduceDIte]
        have hsk : skipFin eA ⟨1 + (unskipFin (legEdge M (Fin.last K₁)) e he').val - 1, hlt⟩ = e := by
          have : (⟨1 + (unskipFin (legEdge M (Fin.last K₁)) e he').val - 1, hlt⟩ : Fin (M.numEdges - 1)) =
                 unskipFin (legEdge M (Fin.last K₁)) e he' := Fin.ext (by dsimp; omega)
          rw [this]; exact skipFin_unskipFin (legEdge M (Fin.last K₁)) e he'
        have hfe : fM (skipFin eA ⟨1 + (unskipFin (legEdge M (Fin.last K₁)) e he').val - 1, hlt⟩) = fM e :=
          congrArg fM hsk
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, hfe]
    have hhlN : ∀ hn : HalfEdge N.numEdges, hn ≠ hB →
        halfLabel S g (joinHalfOfN M N hn) = halfLabel S fN hn := by
      intro ⟨e, b⟩ hne
      unfold halfLabel joinHalfOfN
      by_cases he : e = eB
      · have he' : e = legEdge N (Fin.last K₂) := he
        simp only [he', ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, g]
        have hb : b ≠ hB.2 := fun hb' => hne (Prod.ext he hb')
        have hdual_eq : S.dual (halfLabel S fM (hA.1, !hA.2)) = halfLabel S fN (eB, !hB.2) := by
          have hf1 : S.dual (halfLabel S fM (hA.1, !hA.2)) = halfLabel S fM hA := by
            have := halfLabel_dual_flip S fM hfM.edge_mem (hA.1, !hA.2)
            simpa only [Bool.not_not] using this
          have hf2 : S.dual (halfLabel S fN hB) = halfLabel S fN (eB, !hB.2) :=
            halfLabel_dual_flip S fN hfN.edge_mem hB
          have hcm : halfLabel S fN hB = S.dual (halfLabel S fM hA) := hcompat
          rw [hf1, ← hf2, hcm, S.dual_dual _ (halfLabel_mem S fM hfM.edge_mem _)]
        have hb_eq : b = !hB.2 := by cases hb2 : hB.2 <;> cases b <;> simp_all
        rw [hb_eq]
        exact hdual_eq
      · have he' : e ≠ legEdge N (Fin.last K₂) := he
        simp only [he', ↓reduceDIte, g]
        have hnz : 1 + (M.numEdges - 1) + (unskipFin (legEdge N (Fin.last K₂)) e he').val ≠ 0 := by omega
        have hge : ¬ (1 + (M.numEdges - 1) + (unskipFin (legEdge N (Fin.last K₂)) e he').val - 1 < M.numEdges - 1) := by omega
        simp only [hnz, hge, ↓reduceDIte]
        have hsk : skipFin eB ⟨1 + (M.numEdges - 1) + (unskipFin (legEdge N (Fin.last K₂)) e he').val - 1 - (M.numEdges - 1), by omega⟩ = e := by
          have : (⟨1 + (M.numEdges - 1) + (unskipFin (legEdge N (Fin.last K₂)) e he').val - 1 - (M.numEdges - 1), by omega⟩ : Fin (N.numEdges - 1)) =
                 unskipFin (legEdge N (Fin.last K₂)) e he' := Fin.ext (by dsimp; omega)
          rw [this]; exact skipFin_unskipFin (legEdge N (Fin.last K₂)) e he'
        have hfe : fN (skipFin eB ⟨1 + (M.numEdges - 1) + (unskipFin (legEdge N (Fin.last K₂)) e he').val - 1 - (M.numEdges - 1), by omega⟩) = fN e :=
          congrArg fN hsk
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, hfe]
    refine ⟨g, ⟨hg_mem, fun v => ?_⟩, ?_⟩
    · by_cases hv : v.val < V₁
      · let vM : Fin V₁ := ⟨v.val, hv⟩
        have hne : Port.vert vM ≠ (Port.leg (Fin.last K₁) : Port V₁ (K₁ + 1)) := by intro h; cases h
        have hp := joinHalfOfM_perm M N (Port.vert vM) hne
        have hlift : liftPortM (Port.vert vM) hne = (Port.vert v : Port (V₁ + V₂) (K₁ + K₂)) := by
          simp [liftPortM, vM]
        rw [hlift] at hp
        rcases hfM.vert_ok vM with ⟨a, b, d, hxs, hval⟩
        rw [hxs] at hp
        have hna : a ≠ hA := by
          intro he
          have hmem : a ∈ halfEdgesAt M.edges (Port.vert vM) := by rw [hxs]; simp
          have := (mem_halfEdgesAt_iff M.edges (Port.vert vM) a).mp hmem
          rw [he, portOf_legHalfEdge] at this; cases this
        have hnb : b ≠ hA := by
          intro he
          have hmem : b ∈ halfEdgesAt M.edges (Port.vert vM) := by rw [hxs]; simp
          have := (mem_halfEdgesAt_iff M.edges (Port.vert vM) b).mp hmem
          rw [he, portOf_legHalfEdge] at this; cases this
        have hnd : d ≠ hA := by
          intro he
          have hmem : d ∈ halfEdgesAt M.edges (Port.vert vM) := by rw [hxs]; simp
          have := (mem_halfEdgesAt_iff M.edges (Port.vert vM) d).mp hmem
          rw [he, portOf_legHalfEdge] at this; cases this
        have hval_g := hval
        exact validAtVertex_of_perm S (joinLast M N) g v hp (by
          show S.validTriple (halfLabel S g (joinHalfOfM M N a))
            (halfLabel S g (joinHalfOfM M N b)) (halfLabel S g (joinHalfOfM M N d)) = true
          rw [hhlM a hna, hhlM b hnb, hhlM d hnd]; exact hval_g)
      · let vN : Fin V₂ := ⟨v.val - V₁, by omega⟩
        have hne : Port.vert vN ≠ (Port.leg (Fin.last K₂) : Port V₂ (K₂ + 1)) := by intro h; cases h
        have hp := joinHalfOfN_perm M N (Port.vert vN) hne
        have hlift : liftPortN (Port.vert vN) hne = (Port.vert v : Port (V₁ + V₂) (K₁ + K₂)) := by
          simp [liftPortN, vN]; apply Fin.ext; dsimp; omega
        rw [hlift] at hp
        rcases hfN.vert_ok vN with ⟨a, b, d, hxs, hval⟩
        rw [hxs] at hp
        have hna : a ≠ hB := by
          intro he
          have hmem : a ∈ halfEdgesAt N.edges (Port.vert vN) := by rw [hxs]; simp
          have := (mem_halfEdgesAt_iff N.edges (Port.vert vN) a).mp hmem
          rw [he, portOf_legHalfEdge] at this; cases this
        have hnb : b ≠ hB := by
          intro he
          have hmem : b ∈ halfEdgesAt N.edges (Port.vert vN) := by rw [hxs]; simp
          have := (mem_halfEdgesAt_iff N.edges (Port.vert vN) b).mp hmem
          rw [he, portOf_legHalfEdge] at this; cases this
        have hnd : d ≠ hB := by
          intro he
          have hmem : d ∈ halfEdgesAt N.edges (Port.vert vN) := by rw [hxs]; simp
          have := (mem_halfEdgesAt_iff N.edges (Port.vert vN) d).mp hmem
          rw [he, portOf_legHalfEdge] at this; cases this
        exact validAtVertex_of_perm S (joinLast M N) g v hp (by
          show S.validTriple (halfLabel S g (joinHalfOfN M N a))
            (halfLabel S g (joinHalfOfN M N b)) (halfLabel S g (joinHalfOfN M N d)) = true
          rw [hhlN a hna, hhlN b hnb, hhlN d hnd]; exact hval)
    · funext l
      unfold boundaryTuple boundaryLabel combineTuples
      by_cases hl : l.val < K₁
      · simp only [hl, ↓reduceDIte]
        let lM : Fin (K₁ + 1) := ⟨l.val, by omega⟩
        have hne : Port.leg lM ≠ (Port.leg (Fin.last K₁) : Port V₁ (K₁ + 1)) := by
          intro he; injection he with he'; have := congrArg Fin.val he'; simp [lM, Fin.last] at this; omega
        have hna : legHalfEdge M lM ≠ hA := by
          intro he; have := congrArg (portOf M.edges) he
          rw [portOf_legHalfEdge, portOf_legHalfEdge] at this; exact hne this
        have hleg_eq : joinHalfOfM M N (legHalfEdge M lM) = legHalfEdge (joinLast M N) l := by
          apply eq_legHalfEdge_of_portOf (joinLast M N) l
          rcases portOf_joinLastEdges_inl M N (joinHalfOfM M N (legHalfEdge M lM))
            (legHalfEdge M lM) (joinHalfSrc_joinHalfOfM M N _ hna) with ⟨_, heq⟩
          show portOf (joinLastEdges M N) _ = Port.leg l
          rw [heq]
          have hpl : portOf M.edges (legHalfEdge M lM) = Port.leg lM := portOf_legHalfEdge M lM
          have hml : ∀ (p : Port V₁ (K₁ + 1)) (hp : p ≠ Port.leg (Fin.last K₁)),
              p = Port.leg lM → liftPortM (V₂ := V₂) (K₂ := K₂) p hp = Port.leg l := by
            intro p hp he; subst he; simp [liftPortM, lM]
          exact hml _ _ hpl
        exact (congrArg (halfLabel S g) hleg_eq.symm).trans (hhlM _ hna)
      · simp only [hl, ↓reduceDIte]
        let lN : Fin (K₂ + 1) := ⟨l.val - K₁, by omega⟩
        have hne : Port.leg lN ≠ (Port.leg (Fin.last K₂) : Port V₂ (K₂ + 1)) := by
          intro he; injection he with he'; have := congrArg Fin.val he'; simp [lN, Fin.last] at this; omega
        have hnb : legHalfEdge N lN ≠ hB := by
          intro he; have := congrArg (portOf N.edges) he
          rw [portOf_legHalfEdge, portOf_legHalfEdge] at this; exact hne this
        have hleg_eq : joinHalfOfN M N (legHalfEdge N lN) = legHalfEdge (joinLast M N) l := by
          apply eq_legHalfEdge_of_portOf (joinLast M N) l
          rcases portOf_joinLastEdges_inr M N (joinHalfOfN M N (legHalfEdge N lN))
            (legHalfEdge N lN) (joinHalfSrc_joinHalfOfN M N _ hnb) with ⟨_, heq⟩
          show portOf (joinLastEdges M N) _ = Port.leg l
          rw [heq]
          have hpl : portOf N.edges (legHalfEdge N lN) = Port.leg lN := portOf_legHalfEdge N lN
          have hnl : ∀ (p : Port V₂ (K₂ + 1)) (hp : p ≠ Port.leg (Fin.last K₂)),
              p = Port.leg lN → liftPortN (V₁ := V₁) (K₁ := K₁) p hp = Port.leg l := by
            intro p hp he; subst he; simp [liftPortN, lN]; apply Fin.ext; dsimp; omega
          exact hnl _ _ hpl
        exact (congrArg (halfLabel S g) hleg_eq.symm).trans (hhlN _ hnb)

/-- Swap two indices `a, b : Fin K` as a `FinEquiv K`. -/
def swapFin {K : Nat} (a b : Fin K) : FinEquiv K where
  toFun x := if x = a then b else if x = b then a else x
  invFun x := if x = a then b else if x = b then a else x
  left_inv x := by
    by_cases h1 : x = a
    · subst h1; by_cases h2 : x = b <;> simp [h2]
    · by_cases h2 : x = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv x := by
    by_cases h1 : x = a
    · subst h1; by_cases h2 : x = b <;> simp [h2]
    · by_cases h2 : x = b
      · subst h2; simp [h1]
      · simp [h1, h2]

/-- General `join` along arbitrary legs `a : Fin (K₁ + 1)` and `b : Fin (K₂ + 1)`. -/
def join {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (a : Fin (K₁ + 1)) (b : Fin (K₂ + 1)) : Multipole (V₁ + V₂) (K₁ + K₂) :=
  joinLast (permuteLegs M (swapFin a (Fin.last K₁))) (permuteLegs N (swapFin b (Fin.last K₂)))

theorem join_sound_complete (S : LabelSystem) {V₁ V₂ K₁ K₂ : Nat}
    (M : Multipole V₁ (K₁ + 1)) (N : Multipole V₂ (K₂ + 1))
    (a : Fin (K₁ + 1)) (b : Fin (K₂ + 1)) (t : Fin (K₁ + K₂) → Nat) :
    Rel S (join M N a b) t ↔
      ∃ (tM : Fin (K₁ + 1) → Nat) (tN : Fin (K₂ + 1) → Nat),
        Rel S M tM ∧ Rel S N tN ∧
        tN b = S.dual (tM a) ∧
        combineTuples
          (fun l : Fin K₁ => tM ((swapFin a (Fin.last K₁)).toFun l.castSucc))
          (fun l : Fin K₂ => tN ((swapFin b (Fin.last K₂)).toFun l.castSucc)) = t := by
  unfold join
  rw [joinLast_sound_complete]
  simp only [rel_permuteLegs_iff]
  constructor
  · rintro ⟨tM', tN', hM, hN, hcompat, rfl⟩
    refine ⟨fun l => tM' ((swapFin a (Fin.last K₁)).toFun l),
            fun l => tN' ((swapFin b (Fin.last K₂)).toFun l),
            hM, hN, ?_, ?_⟩
    · simpa [swapFin] using hcompat
    · funext l; unfold combineTuples
      by_cases hl : l.val < K₁
      · simp only [hl, ↓reduceDIte]
        have h := (swapFin a (Fin.last K₁)).left_inv ⟨l.val, by omega⟩
        change tM' ((swapFin a (Fin.last K₁)).toFun ((swapFin a (Fin.last K₁)).invFun ⟨l.val, by omega⟩)) = tM' ⟨l.val, by omega⟩
        rw [(swapFin a (Fin.last K₁)).right_inv]
      · simp only [hl, ↓reduceDIte]
        change tN' ((swapFin b (Fin.last K₂)).toFun ((swapFin b (Fin.last K₂)).invFun ⟨l.val - K₁, by omega⟩)) = tN' ⟨l.val - K₁, by omega⟩
        rw [(swapFin b (Fin.last K₂)).right_inv]
  · rintro ⟨tM, tN, hM, hN, hcompat, rfl⟩
    let σM := swapFin a (Fin.last K₁)
    let σN := swapFin b (Fin.last K₂)
    refine ⟨fun l => tM (σM.invFun l), fun l => tN (σN.invFun l), ?_, ?_, ?_, ?_⟩
    · have : (fun l => tM (σM.invFun (σM.toFun l))) = tM := by funext l; rw [σM.left_inv]
      rwa [this]
    · have : (fun l => tN (σN.invFun (σN.toFun l))) = tN := by funext l; rw [σN.left_inv]
      rwa [this]
    · have h1 : σM.invFun (Fin.last K₁) = a := by
        show (if Fin.last K₁ = a then Fin.last K₁ else if Fin.last K₁ = Fin.last K₁ then a else Fin.last K₁) = a
        split <;> simp_all
      have h2 : σN.invFun (Fin.last K₂) = b := by
        show (if Fin.last K₂ = b then Fin.last K₂ else if Fin.last K₂ = Fin.last K₂ then b else Fin.last K₂) = b
        split <;> simp_all
      change tN (σN.invFun (Fin.last K₂)) = S.dual (tM (σM.invFun (Fin.last K₁)))
      rw [h1, h2]; exact hcompat
    · funext l; unfold combineTuples
      by_cases hl : l.val < K₁
      · simp only [hl, ↓reduceDIte]; rfl
      · simp only [hl, ↓reduceDIte]; rfl

/-! ### Self-glue (gluing two legs of one multipole belonging to distinct edges) -/

private def liftPortSG {V K : Nat} (p : Port V (K + 2))
    (hp1 : p ≠ Port.leg (Fin.last K).castSucc)
    (hp2 : p ≠ Port.leg (Fin.last (K + 1))) : Port V K :=
  match p with
  | Port.vert v => Port.vert v
  | Port.leg l =>
    Port.leg ⟨l.val, by
      have h1 : l.val ≠ K := fun h => hp1 (by congr 1; exact Fin.ext h)
      have h2 : l.val ≠ K + 1 := fun h => hp2 (by congr 1; exact Fin.ext h)
      have := l.isLt; omega⟩

/-- Skip two distinct indices `e₁, e₂ : Fin n` when indexing `Fin (n - 2)`. -/
def skipTwo {n : Nat} (e₁ e₂ : Fin n) (i : Fin (n - 2)) : Fin n :=
  let a := min e₁.val e₂.val
  let b := max e₁.val e₂.val
  if i.val < a then ⟨i.val, by omega⟩
  else if i.val + 1 < b then ⟨i.val + 1, by omega⟩
  else ⟨i.val + 2, by omega⟩

theorem skipTwo_ne1 {n : Nat} (e₁ e₂ : Fin n) (hne : e₁ ≠ e₂) (i : Fin (n - 2)) :
    skipTwo e₁ e₂ i ≠ e₁ := by
  have hne' : e₁.val ≠ e₂.val := fun h => hne (Fin.ext h)
  unfold skipTwo; intro he; have hv := congrArg Fin.val he; dsimp only at hv
  by_cases h1 : i.val < min e₁.val e₂.val
  · simp [h1] at hv; omega
  · by_cases h2 : i.val + 1 < max e₁.val e₂.val
    · simp [h1, h2] at hv; omega
    · simp [h1, h2] at hv; omega

theorem skipTwo_ne2 {n : Nat} (e₁ e₂ : Fin n) (hne : e₁ ≠ e₂) (i : Fin (n - 2)) :
    skipTwo e₁ e₂ i ≠ e₂ := by
  have hne' : e₁.val ≠ e₂.val := fun h => hne (Fin.ext h)
  unfold skipTwo; intro he; have hv := congrArg Fin.val he; dsimp only at hv
  by_cases h1 : i.val < min e₁.val e₂.val
  · simp [h1] at hv; omega
  · by_cases h2 : i.val + 1 < max e₁.val e₂.val
    · simp [h1, h2] at hv; omega
    · simp [h1, h2] at hv; omega

def unskipTwo {n : Nat} (e₁ e₂ e : Fin n) (hne : e₁ ≠ e₂) (h1 : e ≠ e₁) (h2 : e ≠ e₂) :
    Fin (n - 2) :=
  let a := min e₁.val e₂.val
  let b := max e₁.val e₂.val
  have hne' : e₁.val ≠ e₂.val := fun h => hne (Fin.ext h)
  have h1' : e.val ≠ e₁.val := fun h => h1 (Fin.ext h)
  have h2' : e.val ≠ e₂.val := fun h => h2 (Fin.ext h)
  have := e.isLt; have := e₁.isLt; have := e₂.isLt
  if ha : e.val < a then ⟨e.val, by omega⟩
  else if hb : e.val < b then ⟨e.val - 1, by omega⟩
  else ⟨e.val - 2, by omega⟩

theorem skipTwo_unskipTwo {n : Nat} (e₁ e₂ e : Fin n) (hne : e₁ ≠ e₂) (h1 : e ≠ e₁) (h2 : e ≠ e₂) :
    skipTwo e₁ e₂ (unskipTwo e₁ e₂ e hne h1 h2) = e := by
  have hne' : e₁.val ≠ e₂.val := fun h => hne (Fin.ext h)
  have h1' : e.val ≠ e₁.val := fun h => h1 (Fin.ext h)
  have h2' : e.val ≠ e₂.val := fun h => h2 (Fin.ext h)
  unfold skipTwo unskipTwo
  by_cases ha : e.val < min e₁.val e₂.val
  · simp [ha]
  · by_cases hb : e.val < max e₁.val e₂.val
    · have hge : ¬ (e.val - 1 < min e₁.val e₂.val) := by omega
      have hlt : e.val - 1 + 1 < max e₁.val e₂.val := by omega
      simp [ha, hb, hge, hlt]; apply Fin.ext; dsimp; omega
    · have hge : ¬ (e.val - 2 < min e₁.val e₂.val) := by omega
      have hge2 : ¬ (e.val - 2 + 1 < max e₁.val e₂.val) := by omega
      simp [ha, hb, hge, hge2]; apply Fin.ext; dsimp; omega

theorem unskipTwo_skipTwo {n : Nat} (e₁ e₂ : Fin n) (hne : e₁ ≠ e₂) (i : Fin (n - 2)) :
    unskipTwo e₁ e₂ (skipTwo e₁ e₂ i) hne (skipTwo_ne1 e₁ e₂ hne i) (skipTwo_ne2 e₁ e₂ hne i) = i := by
  have hne' : e₁.val ≠ e₂.val := fun h => hne (Fin.ext h)
  unfold unskipTwo skipTwo
  by_cases ha : i.val < min e₁.val e₂.val
  · simp [ha]
  · by_cases hb : i.val + 1 < max e₁.val e₂.val
    · have h1 : ¬ (i.val + 1 < min e₁.val e₂.val) := by omega
      simp [ha, hb, h1]
    · have h1 : ¬ (i.val + 2 < min e₁.val e₂.val) := by omega
      have h2 : ¬ (i.val + 2 < max e₁.val e₂.val) := by omega
      simp [ha, hb, h1, h2]

private theorem sg_other1_ne {V K : Nat} (M : Multipole V (K + 2))
    (hdiff : legEdge M (Fin.last K).castSucc ≠ legEdge M (Fin.last (K + 1))) :
    let hA := legHalfEdge M (Fin.last K).castSucc
    portOf M.edges (hA.1, !hA.2) ≠ Port.leg (Fin.last K).castSucc ∧
    portOf M.edges (hA.1, !hA.2) ≠ Port.leg (Fin.last (K + 1)) := by
  refine ⟨portOf_other_ne_leg M _, fun he => ?_⟩
  have heq := eq_legHalfEdge_of_portOf M (Fin.last (K + 1)) _ he
  exact hdiff (by simpa [legEdge] using congrArg Prod.fst heq)

private theorem liftPortSG_inj {V K : Nat} {p₁ p₂ : Port V (K + 2)}
    (h1a : p₁ ≠ Port.leg (Fin.last K).castSucc) (h1b : p₁ ≠ Port.leg (Fin.last (K + 1)))
    (h2a : p₂ ≠ Port.leg (Fin.last K).castSucc) (h2b : p₂ ≠ Port.leg (Fin.last (K + 1)))
    (heq : liftPortSG p₁ h1a h1b = liftPortSG p₂ h2a h2b) : p₁ = p₂ := by
  cases p₁ with
  | vert v₁ =>
    cases p₂ with
    | vert v₂ => simp only [liftPortSG] at heq; injection heq with hv; exact congrArg Port.vert hv
    | leg l₂ => simp only [liftPortSG] at heq; cases heq
  | leg l₁ =>
    cases p₂ with
    | vert v₂ => simp only [liftPortSG] at heq; cases heq
    | leg l₂ =>
      simp only [liftPortSG] at heq
      injection heq with hl
      exact congrArg Port.leg (Fin.ext (by simpa using congrArg Fin.val hl))

private theorem sg_other2_ne {V K : Nat} (M : Multipole V (K + 2))
    (hdiff : legEdge M (Fin.last K).castSucc ≠ legEdge M (Fin.last (K + 1))) :
    let hB := legHalfEdge M (Fin.last (K + 1))
    portOf M.edges (hB.1, !hB.2) ≠ Port.leg (Fin.last K).castSucc ∧
    portOf M.edges (hB.1, !hB.2) ≠ Port.leg (Fin.last (K + 1)) := by
  refine ⟨fun he => ?_, portOf_other_ne_leg M _⟩
  have h := eq_legHalfEdge_of_portOf M (Fin.last K).castSucc _ he
  exact hdiff (congrArg Prod.fst h).symm

private theorem sg_skip_ne {V K : Nat} (M : Multipole V (K + 2))
    (hdiff : legEdge M (Fin.last K).castSucc ≠ legEdge M (Fin.last (K + 1)))
    (i : Fin (M.numEdges - 2)) (b : Bool) :
    let e := skipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) i
    portOf M.edges (e, b) ≠ Port.leg (Fin.last K).castSucc ∧
    portOf M.edges (e, b) ≠ Port.leg (Fin.last (K + 1)) := by
  refine ⟨fun he => ?_, fun he => ?_⟩
  · have h := eq_legHalfEdge_of_portOf M _ _ he
    exact skipTwo_ne1 _ _ hdiff i (congrArg Prod.fst h)
  · have h := eq_legHalfEdge_of_portOf M _ _ he
    exact skipTwo_ne2 _ _ hdiff i (congrArg Prod.fst h)

/-- **Self-glue** the last two legs of a cubic multipole `M` (requiring they lie on distinct edges,
    so no vertex-free loop is created). Self-loops at a vertex and straight edges are handled cleanly. -/
def selfGlueLastEdges {V K : Nat} (M : Multipole V (K + 2))
    (hdiff : legEdge M (Fin.last K).castSucc ≠ legEdge M (Fin.last (K + 1))) :
    Fin (1 + (M.numEdges - 2)) → Port V K × Port V K :=
  let hA := legHalfEdge M (Fin.last K).castSucc
  let hB := legHalfEdge M (Fin.last (K + 1))
  let hneA := sg_other1_ne M hdiff
  let hneB := sg_other2_ne M hdiff
  fun idx =>
    if h0 : idx.val = 0 then
      (liftPortSG (portOf M.edges (hA.1, !hA.2)) hneA.1 hneA.2,
       liftPortSG (portOf M.edges (hB.1, !hB.2)) hneB.1 hneB.2)
    else
      let i : Fin (M.numEdges - 2) := ⟨idx.val - 1, by omega⟩
      let e := skipTwo hA.1 hB.1 i
      let ht := sg_skip_ne M hdiff i true
      let hf := sg_skip_ne M hdiff i false
      (liftPortSG (portOf M.edges (e, true)) ht.1 ht.2,
       liftPortSG (portOf M.edges (e, false)) hf.1 hf.2)

private def sgHalfSrc {V K : Nat} (M : Multipole V (K + 2))
    (h : HalfEdge (1 + (M.numEdges - 2))) : HalfEdge M.numEdges :=
  let hA := legHalfEdge M (Fin.last K).castSucc
  let hB := legHalfEdge M (Fin.last (K + 1))
  if h0 : h.1.val = 0 then
    if h.2 then (hA.1, !hA.2) else (hB.1, !hB.2)
  else
    (skipTwo hA.1 hB.1 ⟨h.1.val - 1, by omega⟩, h.2)

private def sgHalfOf {V K : Nat} (M : Multipole V (K + 2))
    (hdiff : legEdge M (Fin.last K).castSucc ≠ legEdge M (Fin.last (K + 1)))
    (h : HalfEdge M.numEdges) : HalfEdge (1 + (M.numEdges - 2)) :=
  let eA := legEdge M (Fin.last K).castSucc
  let eB := legEdge M (Fin.last (K + 1))
  if h1 : h.1 = eA then (⟨0, by omega⟩, true)
  else if h2 : h.1 = eB then (⟨0, by omega⟩, false)
  else (⟨1 + (unskipTwo eA eB h.1 hdiff h1 h2).val, by omega⟩, h.2)

private theorem sg_src_ne_legs {V K : Nat} (M : Multipole V (K + 2))
    (hdiff : legEdge M (Fin.last K).castSucc ≠ legEdge M (Fin.last (K + 1)))
    (h : HalfEdge (1 + (M.numEdges - 2))) :
    portOf M.edges (sgHalfSrc M h) ≠ Port.leg (Fin.last K).castSucc ∧
    portOf M.edges (sgHalfSrc M h) ≠ Port.leg (Fin.last (K + 1)) := by
  unfold sgHalfSrc
  by_cases h0 : h.1.val = 0
  · simp only [h0, ↓reduceDIte]
    cases h.2
    · exact sg_other2_ne M hdiff
    · exact sg_other1_ne M hdiff
  · simp only [h0, ↓reduceDIte]
    exact sg_skip_ne M hdiff _ _

private theorem portOf_sgEdges_eq_src {V K : Nat} (M : Multipole V (K + 2))
    (hdiff : legEdge M (Fin.last K).castSucc ≠ legEdge M (Fin.last (K + 1)))
    (h : HalfEdge (1 + (M.numEdges - 2))) :
    portOf (selfGlueLastEdges M hdiff) h =
      liftPortSG (portOf M.edges (sgHalfSrc M h)) (sg_src_ne_legs M hdiff h).1 (sg_src_ne_legs M hdiff h).2 := by
  rcases h with ⟨idx, b⟩
  unfold portOf selfGlueLastEdges sgHalfSrc
  by_cases h0 : idx.val = 0
  · simp only [h0, ↓reduceDIte]; cases b <;> rfl
  · simp only [h0, ↓reduceDIte]; cases b <;> rfl

private theorem sgHalfSrc_sgHalfOf {V K : Nat} (M : Multipole V (K + 2))
    (hdiff : legEdge M (Fin.last K).castSucc ≠ legEdge M (Fin.last (K + 1)))
    (h : HalfEdge M.numEdges)
    (h1 : h ≠ legHalfEdge M (Fin.last K).castSucc)
    (h2 : h ≠ legHalfEdge M (Fin.last (K + 1))) :
    sgHalfSrc M (sgHalfOf M hdiff h) = h := by
  rcases h with ⟨e, b⟩
  unfold sgHalfSrc sgHalfOf
  by_cases he1 : e = legEdge M (Fin.last K).castSucc
  · simp only [he1, ↓reduceDIte, ↓reduceIte]
    have hb : b ≠ (legHalfEdge M (Fin.last K).castSucc).2 := fun hb' => h1 (Prod.ext he1 hb')
    have hnb : (!(legHalfEdge M (Fin.last K).castSucc).2) = b := by
      cases ha2 : (legHalfEdge M (Fin.last K).castSucc).2 <;> cases b <;> simp_all
    exact Prod.ext rfl hnb
  · by_cases he2 : e = legEdge M (Fin.last (K + 1))
    · simp only [he2, ↓reduceDIte]
      have hb : b ≠ (legHalfEdge M (Fin.last (K + 1))).2 := fun hb' => h2 (Prod.ext he2 hb')
      have hnb : (!(legHalfEdge M (Fin.last (K + 1))).2) = b := by
        cases hb2 : (legHalfEdge M (Fin.last (K + 1))).2 <;> cases b <;> simp_all
      have hne_ba : legEdge M (Fin.last (K + 1)) ≠ legEdge M (Fin.last K).castSucc := hdiff.symm
      simp only [hne_ba, ↓reduceDIte]
      exact Prod.ext rfl hnb
    · simp only [he1, he2, ↓reduceDIte]
      have hnz : 1 + (unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) e hdiff he1 he2).val ≠ 0 := by omega
      simp only [hnz, ↓reduceDIte]
      apply Prod.ext
      · have hsk : (⟨1 + (unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) e hdiff he1 he2).val - 1,
            by have := (unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) e hdiff he1 he2).isLt; omega⟩ : Fin (M.numEdges - 2)) =
            unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) e hdiff he1 he2 :=
          Fin.ext (by dsimp; omega)
        change skipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) _ = e
        rw [hsk]; exact skipTwo_unskipTwo _ _ e hdiff he1 he2
      · rfl

private theorem sgHalfOf_sgHalfSrc {V K : Nat} (M : Multipole V (K + 2))
    (hdiff : legEdge M (Fin.last K).castSucc ≠ legEdge M (Fin.last (K + 1)))
    (h : HalfEdge (1 + (M.numEdges - 2))) :
    sgHalfOf M hdiff (sgHalfSrc M h) = h := by
  rcases h with ⟨idx, b⟩
  unfold sgHalfSrc sgHalfOf
  by_cases h0 : idx.val = 0
  · simp only [h0, ↓reduceDIte]
    cases b
    · have hne : (legHalfEdge M (Fin.last (K + 1))).1 ≠ legEdge M (Fin.last K).castSucc := hdiff.symm
      have h2eq : (legHalfEdge M (Fin.last (K + 1))).1 = legEdge M (Fin.last (K + 1)) := rfl
      change (if h1 : (legHalfEdge M (Fin.last (K + 1))).1 = legEdge M (Fin.last K).castSucc then _
              else if h2 : (legHalfEdge M (Fin.last (K + 1))).1 = legEdge M (Fin.last (K + 1)) then _ else _) = (idx, false)
      rw [dite_eq_right hne, dite_eq_left h2eq]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · have h1eq : (legHalfEdge M (Fin.last K).castSucc).1 = legEdge M (Fin.last K).castSucc := rfl
      change (if h1 : (legHalfEdge M (Fin.last K).castSucc).1 = legEdge M (Fin.last K).castSucc then _ else _) = (idx, true)
      rw [dite_eq_left h1eq]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · simp only [h0, ↓reduceDIte]
    have h1 := skipTwo_ne1 (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) hdiff ⟨idx.val - 1, by omega⟩
    have h2 := skipTwo_ne2 (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) hdiff ⟨idx.val - 1, by omega⟩
    split
    · contradiction
    · split
      · contradiction
      · have hu := unskipTwo_skipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) hdiff ⟨idx.val - 1, by omega⟩
        have hval := congrArg Fin.val hu
        have hpos : 0 < idx.val := Nat.pos_of_ne_zero h0
        apply Prod.ext
        · apply Fin.ext; dsimp only at hval ⊢
          calc 1 + (unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1)))
                    (skipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) ⟨idx.val - 1, by omega⟩)
                    hdiff _ _).val
              = 1 + (idx.val - 1) := by congr 1
            _ = idx.val := by omega
        · rfl

private theorem sgHalfOf_perm {V K : Nat} (M : Multipole V (K + 2))
    (hdiff : legEdge M (Fin.last K).castSucc ≠ legEdge M (Fin.last (K + 1)))
    (p : Port V (K + 2))
    (hp1 : p ≠ Port.leg (Fin.last K).castSucc)
    (hp2 : p ≠ Port.leg (Fin.last (K + 1))) :
    (halfEdgesAt (selfGlueLastEdges M hdiff) (liftPortSG p hp1 hp2)).Perm
      ((halfEdgesAt M.edges p).map (sgHalfOf M hdiff)) := by
  have hnd1 : (halfEdgesAt (selfGlueLastEdges M hdiff) (liftPortSG p hp1 hp2)).Nodup :=
    nodup_filter_list _ (nodup_allHalfEdges _)
  have hnd2 : ((halfEdgesAt M.edges p).map (sgHalfOf M hdiff)).Nodup := by
    apply nodup_map_on (nodup_filter_list _ (nodup_allHalfEdges _))
    intro a ha b hb heq
    have ha1 : a ≠ legHalfEdge M (Fin.last K).castSucc := by
      intro h; subst h; have := (mem_halfEdgesAt_iff M.edges p _).mp ha
      rw [portOf_legHalfEdge] at this; exact hp1 this.symm
    have ha2 : a ≠ legHalfEdge M (Fin.last (K + 1)) := by
      intro h; subst h; have := (mem_halfEdgesAt_iff M.edges p _).mp ha
      rw [portOf_legHalfEdge] at this; exact hp2 this.symm
    have hb1 : b ≠ legHalfEdge M (Fin.last K).castSucc := by
      intro h; subst h; have := (mem_halfEdgesAt_iff M.edges p _).mp hb
      rw [portOf_legHalfEdge] at this; exact hp1 this.symm
    have hb2 : b ≠ legHalfEdge M (Fin.last (K + 1)) := by
      intro h; subst h; have := (mem_halfEdgesAt_iff M.edges p _).mp hb
      rw [portOf_legHalfEdge] at this; exact hp2 this.symm
    have := congrArg (sgHalfSrc M) heq
    rwa [sgHalfSrc_sgHalfOf M hdiff a ha1 ha2, sgHalfSrc_sgHalfOf M hdiff b hb1 hb2] at this
  apply perm_of_nodup_iff hnd1 hnd2
  intro h
  constructor
  · intro hh
    have hport := (mem_halfEdgesAt_iff (selfGlueLastEdges M hdiff) _ h).mp hh
    rw [portOf_sgEdges_eq_src] at hport
    have hsrc_eq : portOf M.edges (sgHalfSrc M h) = p :=
      liftPortSG_inj _ _ hp1 hp2 hport
    rw [List.mem_map]
    exact ⟨sgHalfSrc M h, (mem_halfEdgesAt_iff M.edges p _).mpr hsrc_eq,
           sgHalfOf_sgHalfSrc M hdiff h⟩
  · intro hh
    rw [List.mem_map] at hh
    rcases hh with ⟨hm, hhm, rfl⟩
    have hm_eq := (mem_halfEdgesAt_iff M.edges p hm).mp hhm
    have h1 : hm ≠ legHalfEdge M (Fin.last K).castSucc := by
      intro h; subst h; rw [portOf_legHalfEdge] at hm_eq; exact hp1 hm_eq.symm
    have h2 : hm ≠ legHalfEdge M (Fin.last (K + 1)) := by
      intro h; subst h; rw [portOf_legHalfEdge] at hm_eq; exact hp2 hm_eq.symm
    apply (mem_halfEdgesAt_iff _ _ _).mpr
    rw [portOf_sgEdges_eq_src]
    have hsrc : sgHalfSrc M (sgHalfOf M hdiff hm) = hm := sgHalfSrc_sgHalfOf M hdiff hm h1 h2
    have hcongr : ∀ (x : HalfEdge M.numEdges) (hx1 : portOf M.edges x ≠ Port.leg (Fin.last K).castSucc)
        (hx2 : portOf M.edges x ≠ Port.leg (Fin.last (K + 1))), x = hm →
        liftPortSG (portOf M.edges x) hx1 hx2 = liftPortSG p hp1 hp2 := by
      intro x hx1 hx2 hx; subst hx; cases hm_eq; rfl
    exact hcongr _ _ _ hsrc

def selfGlueLast {V K : Nat} (M : Multipole V (K + 2))
    (hdiff : legEdge M (Fin.last K).castSucc ≠ legEdge M (Fin.last (K + 1))) :
    Multipole V K where
  numEdges := 1 + (M.numEdges - 2)
  edges := selfGlueLastEdges M hdiff
  leg_deg_one l := by
    let lM : Fin (K + 2) := ⟨l.val, by omega⟩
    have hp1 : Port.leg lM ≠ (Port.leg (Fin.last K).castSucc : Port V (K + 2)) := by
      intro he; injection he with he'; have := congrArg Fin.val he'; simp [lM, Fin.last] at this; omega
    have hp2 : Port.leg lM ≠ (Port.leg (Fin.last (K + 1)) : Port V (K + 2)) := by
      intro he; injection he with he'; have := congrArg Fin.val he'; simp [lM, Fin.last] at this; omega
    have hlift : liftPortSG (Port.leg lM) hp1 hp2 = Port.leg l := by simp [liftPortSG, lM]
    have hp := sgHalfOf_perm M hdiff (Port.leg lM) hp1 hp2
    rw [hlift] at hp
    rw [hp.length_eq, List.length_map, M.leg_deg_one lM]
  vert_deg_three v := by
    have hp1 : Port.vert v ≠ (Port.leg (Fin.last K).castSucc : Port V (K + 2)) := by intro h; cases h
    have hp2 : Port.vert v ≠ (Port.leg (Fin.last (K + 1)) : Port V (K + 2)) := by intro h; cases h
    have hp := sgHalfOf_perm M hdiff (Port.vert v) hp1 hp2
    have hlen := hp.length_eq
    rw [List.length_map, M.vert_deg_three v] at hlen
    exact hlen

/-- **L6: Self-glue soundness and completeness** (with arbitrary `dual` for #95). -/
theorem selfGlueLast_sound_complete (S : LabelSystem) {V K : Nat} (M : Multipole V (K + 2))
    (hdiff : legEdge M (Fin.last K).castSucc ≠ legEdge M (Fin.last (K + 1)))
    (t : Fin K → Nat) :
    Rel S (selfGlueLast M hdiff) t ↔
      ∃ tM : Fin (K + 2) → Nat,
        Rel S M tM ∧
        tM (Fin.last (K + 1)) = S.dual (tM (Fin.last K).castSucc) ∧
        (fun l : Fin K => tM ⟨l.val, by omega⟩) = t := by
  let hA := legHalfEdge M (Fin.last K).castSucc
  let hB := legHalfEdge M (Fin.last (K + 1))
  let eA := hA.1
  let eB := hB.1
  constructor
  · rintro ⟨g, hg, rfl⟩
    let c := g ⟨0, show 0 < (selfGlueLast M hdiff).numEdges by dsimp [selfGlueLast]; omega⟩
    let fM : Fin M.numEdges → Nat := fun e =>
      if h1 : e = eA then (if hA.2 then S.dual c else c)
      else if h2 : e = eB then (if hB.2 then c else S.dual c)
      else g ⟨1 + (unskipTwo eA eB e hdiff h1 h2).val,
        show 1 + (unskipTwo eA eB e hdiff h1 h2).val < (selfGlueLast M hdiff).numEdges by
          have := (unskipTwo eA eB e hdiff h1 h2).isLt; dsimp [selfGlueLast]; omega⟩
    have hc_mem : c ∈ S.labels := hg.edge_mem _
    have hfM_mem : ∀ e, fM e ∈ S.labels := by
      intro e; dsimp only [fM]
      by_cases h1 : e = eA
      · rw [dite_eq_left h1]
        by_cases ha : hA.2 = true
        · rw [ite_eq_left ha]; exact S.dual_mem c hc_mem
        · rw [ite_eq_right ha]; exact hc_mem
      · rw [dite_eq_right h1]
        by_cases h2 : e = eB
        · rw [dite_eq_left h2]
          by_cases hb : hB.2 = true
          · rw [ite_eq_left hb]; exact hc_mem
          · rw [ite_eq_right hb]; exact S.dual_mem c hc_mem
        · rw [dite_eq_right h2]; exact hg.edge_mem _
    have hhl : ∀ hm : HalfEdge M.numEdges, hm ≠ hA → hm ≠ hB →
        halfLabel S fM hm = halfLabel S g (sgHalfOf M hdiff hm) := by
      intro ⟨e, b⟩ hn1 hn2
      unfold halfLabel sgHalfOf
      by_cases he1 : e = eA
      · have he1' : e = legEdge M (Fin.last K).castSucc := he1
        simp only [he1', ↓reduceDIte, ↓reduceIte, fM]
        have hb : b ≠ hA.2 := fun hb' => hn1 (Prod.ext he1 hb')
        cases ha2 : hA.2 <;> cases b
        · exact absurd ha2.symm hb
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [dite_eq_left (show legEdge M (Fin.last K).castSucc = eA from rfl)]; rfl
        · simp only [↓reduceIte, Bool.false_eq_true]
          rw [dite_eq_left (show legEdge M (Fin.last K).castSucc = eA from rfl)]
          exact S.dual_dual c hc_mem
        · exact absurd ha2.symm hb
      · by_cases he2 : e = eB
        · have he1' : e ≠ legEdge M (Fin.last K).castSucc := he1
          have he2' : e = legEdge M (Fin.last (K + 1)) := he2
          simp only [he2', ↓reduceDIte, fM]
          have hb : b ≠ hB.2 := fun hb' => hn2 (Prod.ext he2 hb')
          have hne_raw : (legHalfEdge M (Fin.last (K + 1))).1 ≠ (legHalfEdge M (Fin.last K).castSucc).1 := hdiff.symm
          have hne_ba' : legEdge M (Fin.last (K + 1)) ≠ eA := hdiff.symm
          cases hb2 : hB.2 <;> cases b
          · exact absurd hb2.symm hb
          · simp only [hne_ba', ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
            dsimp only [eA, eB, hA, hB, legEdge, c]
            simp only [hne_raw, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [hne_ba', ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
            dsimp only [eA, eB, hA, hB, legEdge, c]
            simp only [hne_raw, ↓reduceDIte]; rfl
          · exact absurd hb2.symm hb
        · have he1' : e ≠ legEdge M (Fin.last K).castSucc := he1
          have he2' : e ≠ legEdge M (Fin.last (K + 1)) := he2
          simp only [he1', he2', ↓reduceDIte, fM, he1, he2]
          cases b <;> rfl
    have hfM_vert : ∀ v : Fin V, validAtVertex S M fM v := by
      intro v
      have hp1 : Port.vert v ≠ (Port.leg (Fin.last K).castSucc : Port V (K + 2)) := by intro h; cases h
      have hp2 : Port.vert v ≠ (Port.leg (Fin.last (K + 1)) : Port V (K + 2)) := by intro h; cases h
      have hp := sgHalfOf_perm M hdiff (Port.vert v) hp1 hp2
      change (halfEdgesAt (selfGlueLastEdges M hdiff) (Port.vert v)).Perm
        ((halfEdgesAt M.edges (Port.vert v)).map (sgHalfOf M hdiff)) at hp
      rcases hg.vert_ok v with ⟨x, y, z, hxyz, hval⟩
      change halfEdgesAt (selfGlueLastEdges M hdiff) (Port.vert v) = [x, y, z] at hxyz
      rw [hxyz] at hp
      have hlen := M.vert_deg_three v
      cases hxs : halfEdgesAt M.edges (Port.vert v) with
      | nil => rw [hxs] at hlen; simp at hlen
      | cons a r1 =>
        cases r1 with
        | nil => rw [hxs] at hlen; simp at hlen
        | cons b r2 =>
          cases r2 with
          | nil => rw [hxs] at hlen; simp at hlen
          | cons d r3 =>
            cases r3 with
            | cons _ _ => rw [hxs] at hlen; simp at hlen
            | nil =>
              rw [hxs] at hp
              have hnot_leg : ∀ q, q ∈ halfEdgesAt M.edges (Port.vert v) → q ≠ hA ∧ q ≠ hB := by
                intro q hq
                have hqp := (mem_halfEdgesAt_iff M.edges (Port.vert v) q).mp hq
                exact ⟨(fun he => by rw [he, portOf_legHalfEdge] at hqp; cases hqp),
                       (fun he => by rw [he, portOf_legHalfEdge] at hqp; cases hqp)⟩
              have hna := hnot_leg a (by rw [hxs]; simp)
              have hnb := hnot_leg b (by rw [hxs]; simp)
              have hnd := hnot_leg d (by rw [hxs]; simp)
              have hval_m : S.validTriple (halfLabel S g (sgHalfOf M hdiff a))
                  (halfLabel S g (sgHalfOf M hdiff b)) (halfLabel S g (sgHalfOf M hdiff d)) = true := by
                have hndJ : [sgHalfOf M hdiff a, sgHalfOf M hdiff b, sgHalfOf M hdiff d].Nodup := by
                  have hxnd : [x, y, z].Nodup := by
                    rw [← hxyz]; exact nodup_filter_list _ (nodup_allHalfEdges _)
                  exact hp.nodup_iff.mp hxnd
                exact validTriple_perm3 S (f := halfLabel S g) hp hndJ hval
              exact ⟨a, b, d, hxs, by rwa [hhl a hna.1 hna.2, hhl b hnb.1 hnb.2, hhl d hnd.1 hnd.2]⟩
    refine ⟨boundaryTuple S M fM, ⟨fM, ⟨hfM_mem, hfM_vert⟩, rfl⟩, ?_, ?_⟩
    · show halfLabel S fM hB = S.dual (halfLabel S fM hA)
      unfold halfLabel; dsimp only [fM, eA, eB]
      have hne : hB.1 ≠ hA.1 := hdiff.symm
      simp only [hne, ↓reduceDIte]
      have hcd : S.dual (S.dual c) = c := S.dual_dual c (hg.edge_mem _)
      cases hA.2 <;> cases hB.2 <;> simp only [Bool.false_eq_true, ↓reduceIte, hcd]
    · funext l
      let lM : Fin (K + 2) := ⟨l.val, by omega⟩
      have hp1 : Port.leg lM ≠ (Port.leg (Fin.last K).castSucc : Port V (K + 2)) := by
        intro he; injection he with he'; have := congrArg Fin.val he'; simp [lM, Fin.last] at this; omega
      have hp2 : Port.leg lM ≠ (Port.leg (Fin.last (K + 1)) : Port V (K + 2)) := by
        intro he; injection he with he'; have := congrArg Fin.val he'; simp [lM, Fin.last] at this; omega
      have hn1 : legHalfEdge M lM ≠ hA := fun he => by
        have := congrArg (portOf M.edges) he; rw [portOf_legHalfEdge, portOf_legHalfEdge] at this; exact hp1 this
      have hn2 : legHalfEdge M lM ≠ hB := fun he => by
        have := congrArg (portOf M.edges) he; rw [portOf_legHalfEdge, portOf_legHalfEdge] at this; exact hp2 this
      have hleg_eq : sgHalfOf M hdiff (legHalfEdge M lM) = legHalfEdge (selfGlueLast M hdiff) l := by
        apply eq_legHalfEdge_of_portOf (selfGlueLast M hdiff) l
        show portOf (selfGlueLastEdges M hdiff) _ = Port.leg l
        rw [portOf_sgEdges_eq_src]
        have hsrc := sgHalfSrc_sgHalfOf M hdiff (legHalfEdge M lM) hn1 hn2
        have hcongr : ∀ (x : HalfEdge M.numEdges) (hx1 : portOf M.edges x ≠ Port.leg (Fin.last K).castSucc)
            (hx2 : portOf M.edges x ≠ Port.leg (Fin.last (K + 1))), x = legHalfEdge M lM →
            liftPortSG (portOf M.edges x) hx1 hx2 = Port.leg l := by
          intro x hx1 hx2 hx; subst hx
          have hpl := portOf_legHalfEdge M lM
          have : ∀ (p : Port V (K + 2)) (hp1' : p ≠ Port.leg (Fin.last K).castSucc)
              (hp2' : p ≠ Port.leg (Fin.last (K + 1))), p = Port.leg lM → liftPortSG p hp1' hp2' = Port.leg l := by
            intro p hp1' hp2' he; subst he; simp [liftPortSG, lM]
          exact this _ _ _ hpl
        exact hcongr _ _ _ hsrc
      show halfLabel S fM (legHalfEdge M lM) = halfLabel S g (legHalfEdge (selfGlueLast M hdiff) l)
      rw [hhl _ hn1 hn2, hleg_eq]
  · rintro ⟨tM, ⟨fM, hfM, rfl⟩, hcompat, rfl⟩
    let g : Fin (1 + (M.numEdges - 2)) → Nat := fun idx =>
      if h0 : idx.val = 0 then halfLabel S fM (hA.1, !hA.2)
      else fM (skipTwo eA eB ⟨idx.val - 1, by omega⟩)
    have hg_mem : ∀ idx, g idx ∈ S.labels := by
      intro idx; dsimp only [g]
      by_cases h0 : idx.val = 0
      · simp only [h0, ↓reduceDIte]; exact halfLabel_mem S fM hfM.edge_mem _
      · simp only [h0, ↓reduceDIte]; exact hfM.edge_mem _
    have hhl : ∀ hm : HalfEdge M.numEdges, hm ≠ hA → hm ≠ hB →
        halfLabel S g (sgHalfOf M hdiff hm) = halfLabel S fM hm := by
      intro ⟨e, b⟩ hn1 hn2
      unfold halfLabel sgHalfOf
      by_cases he1 : e = eA
      · have he1' : e = legEdge M (Fin.last K).castSucc := he1
        simp only [he1', ↓reduceDIte, ↓reduceIte, g]
        have hb : b ≠ hA.2 := fun hb' => hn1 (Prod.ext he1 hb')
        have hb_eq : b = !hA.2 := by cases ha2 : hA.2 <;> cases b <;> simp_all
        subst hb_eq
        cases ha2 : hA.2 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> rfl
      · by_cases he2 : e = eB
        · have he1' : e ≠ legEdge M (Fin.last K).castSucc := he1
          have he2' : e = legEdge M (Fin.last (K + 1)) := he2
          simp only [he2', ↓reduceDIte, g]
          have hb : b ≠ hB.2 := fun hb' => hn2 (Prod.ext he2 hb')
          have hdual_eq : S.dual (halfLabel S fM (hA.1, !hA.2)) = halfLabel S fM (eB, !hB.2) := by
            have hf1 : S.dual (halfLabel S fM (hA.1, !hA.2)) = halfLabel S fM hA := by
              have := halfLabel_dual_flip S fM hfM.edge_mem (hA.1, !hA.2)
              simpa only [Bool.not_not] using this
            have hf2 : S.dual (halfLabel S fM hB) = halfLabel S fM (eB, !hB.2) :=
              halfLabel_dual_flip S fM hfM.edge_mem hB
            have hcm : halfLabel S fM hB = S.dual (halfLabel S fM hA) := hcompat
            rw [hf1, ← hf2, hcm, S.dual_dual _ (halfLabel_mem S fM hfM.edge_mem _)]
          have hb_eq : b = !hB.2 := by cases hb2 : hB.2 <;> cases b <;> simp_all
          subst hb_eq
          have hne_raw : (legHalfEdge M (Fin.last (K + 1))).1 ≠ (legHalfEdge M (Fin.last K).castSucc).1 := hdiff.symm
          dsimp only [eA, eB, hA, hB, legEdge] at he2 ⊢
          rw [he2]
          simp only [hne_raw, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          exact hdual_eq
        · have he1' : e ≠ legEdge M (Fin.last K).castSucc := he1
          have he2' : e ≠ legEdge M (Fin.last (K + 1)) := he2
          simp only [he1', he2', ↓reduceDIte, g]
          have hnz : 1 + (unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) e hdiff he1' he2').val ≠ 0 := by omega
          simp only [hnz, ↓reduceDIte]
          have hsk : skipTwo eA eB ⟨1 + (unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) e hdiff he1' he2').val - 1,
              by have := (unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) e hdiff he1' he2').isLt; omega⟩ = e := by
            have : (⟨1 + (unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) e hdiff he1' he2').val - 1,
                by have := (unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) e hdiff he1' he2').isLt; omega⟩ : Fin (M.numEdges - 2)) =
                unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) e hdiff he1' he2' :=
              Fin.ext (by dsimp; omega)
            rw [this]; exact skipTwo_unskipTwo _ _ e hdiff he1' he2'
          have hfe : fM (skipTwo eA eB ⟨1 + (unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) e hdiff he1' he2').val - 1,
              by have := (unskipTwo (legEdge M (Fin.last K).castSucc) (legEdge M (Fin.last (K + 1))) e hdiff he1' he2').isLt; omega⟩) = fM e :=
            congrArg fM hsk
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, hfe]
    refine ⟨g, ⟨hg_mem, fun v => ?_⟩, ?_⟩
    · have hp1 : Port.vert v ≠ (Port.leg (Fin.last K).castSucc : Port V (K + 2)) := by intro h; cases h
      have hp2 : Port.vert v ≠ (Port.leg (Fin.last (K + 1)) : Port V (K + 2)) := by intro h; cases h
      have hp := sgHalfOf_perm M hdiff (Port.vert v) hp1 hp2
      rcases hfM.vert_ok v with ⟨a, b, d, hxs, hval⟩
      rw [hxs] at hp
      have hnot_leg : ∀ q, q ∈ halfEdgesAt M.edges (Port.vert v) → q ≠ hA ∧ q ≠ hB := by
        intro q hq
        have hqp := (mem_halfEdgesAt_iff M.edges (Port.vert v) q).mp hq
        exact ⟨(fun he => by rw [he, portOf_legHalfEdge] at hqp; cases hqp),
               (fun he => by rw [he, portOf_legHalfEdge] at hqp; cases hqp)⟩
      have hna := hnot_leg a (by rw [hxs]; simp)
      have hnb := hnot_leg b (by rw [hxs]; simp)
      have hnd := hnot_leg d (by rw [hxs]; simp)
      have hval_g := hval
      exact validAtVertex_of_perm S (selfGlueLast M hdiff) g v hp (by
        show S.validTriple (halfLabel S g (sgHalfOf M hdiff a))
          (halfLabel S g (sgHalfOf M hdiff b)) (halfLabel S g (sgHalfOf M hdiff d)) = true
        rw [hhl a hna.1 hna.2, hhl b hnb.1 hnb.2, hhl d hnd.1 hnd.2]; exact hval_g)
    · funext l
      let lM : Fin (K + 2) := ⟨l.val, by omega⟩
      have hp1 : Port.leg lM ≠ (Port.leg (Fin.last K).castSucc : Port V (K + 2)) := by
        intro he; injection he with he'; have := congrArg Fin.val he'; simp [lM, Fin.last] at this; omega
      have hp2 : Port.leg lM ≠ (Port.leg (Fin.last (K + 1)) : Port V (K + 2)) := by
        intro he; injection he with he'; have := congrArg Fin.val he'; simp [lM, Fin.last] at this; omega
      have hn1 : legHalfEdge M lM ≠ hA := fun he => by
        have := congrArg (portOf M.edges) he; rw [portOf_legHalfEdge, portOf_legHalfEdge] at this; exact hp1 this
      have hn2 : legHalfEdge M lM ≠ hB := fun he => by
        have := congrArg (portOf M.edges) he; rw [portOf_legHalfEdge, portOf_legHalfEdge] at this; exact hp2 this
      have hleg_eq : sgHalfOf M hdiff (legHalfEdge M lM) = legHalfEdge (selfGlueLast M hdiff) l := by
        apply eq_legHalfEdge_of_portOf (selfGlueLast M hdiff) l
        show portOf (selfGlueLastEdges M hdiff) _ = Port.leg l
        rw [portOf_sgEdges_eq_src]
        have hsrc := sgHalfSrc_sgHalfOf M hdiff (legHalfEdge M lM) hn1 hn2
        have hcongr : ∀ (x : HalfEdge M.numEdges) (hx1 : portOf M.edges x ≠ Port.leg (Fin.last K).castSucc)
            (hx2 : portOf M.edges x ≠ Port.leg (Fin.last (K + 1))), x = legHalfEdge M lM →
            liftPortSG (portOf M.edges x) hx1 hx2 = Port.leg l := by
          intro x hx1 hx2 hx; subst hx
          have hpl := portOf_legHalfEdge M lM
          have : ∀ (p : Port V (K + 2)) (hp1' : p ≠ Port.leg (Fin.last K).castSucc)
              (hp2' : p ≠ Port.leg (Fin.last (K + 1))), p = Port.leg lM → liftPortSG p hp1' hp2' = Port.leg l := by
            intro p hp1' hp2' he; subst he; simp [liftPortSG, lM]
          exact this _ _ _ hpl
        exact hcongr _ _ _ hsrc
      unfold boundaryTuple boundaryLabel
      exact (congrArg (halfLabel S g) hleg_eq.symm).trans (hhl _ hn1 hn2)

/-! ### Monotonicity & Containment Theorem (L6) -/

/-- Relation containment `Rel S C' ⊆ Rel S C`. -/
def RelSubset (S : LabelSystem) {V₁ V₂ K : Nat} (C' : Multipole V₁ K) (C : Multipole V₂ K) : Prop :=
  ∀ t : Fin K → Nat, Rel S C' t → Rel S C t

theorem relSubset_permuteLegs (S : LabelSystem) {V₁ V₂ K : Nat}
    {C' : Multipole V₁ K} {C : Multipole V₂ K}
    (h : RelSubset S C' C) (σ : FinEquiv K) :
    RelSubset S (permuteLegs C' σ) (permuteLegs C σ) := by
  intro t ht
  rw [rel_permuteLegs_iff] at ht ⊢
  exact h _ ht

theorem relSubset_join_left (S : LabelSystem) {V₁ V₂ V₃ K₁ K₂ : Nat}
    {C' : Multipole V₁ (K₁ + 1)} {C : Multipole V₂ (K₁ + 1)} (D : Multipole V₃ (K₂ + 1))
    (a : Fin (K₁ + 1)) (b : Fin (K₂ + 1)) (h : RelSubset S C' C) :
    RelSubset S (join C' D a b) (join C D a b) := by
  intro t ht
  rw [join_sound_complete] at ht ⊢
  rcases ht with ⟨tC, tD, hC, hD, hcompat, heq⟩
  exact ⟨tC, tD, h tC hC, hD, hcompat, heq⟩

theorem relSubset_selfGlueLast (S : LabelSystem) {V₁ V₂ K : Nat}
    {C' : Multipole V₁ (K + 2)} {C : Multipole V₂ (K + 2)}
    (hdiff' : legEdge C' (Fin.last K).castSucc ≠ legEdge C' (Fin.last (K + 1)))
    (hdiff : legEdge C (Fin.last K).castSucc ≠ legEdge C (Fin.last (K + 1)))
    (h : RelSubset S C' C) :
    RelSubset S (selfGlueLast C' hdiff') (selfGlueLast C hdiff) := by
  intro t ht
  rw [selfGlueLast_sound_complete] at ht ⊢
  rcases ht with ⟨tC, hC, hcompat, heq⟩
  exact ⟨tC, h tC hC, hcompat, heq⟩

/-- **L6: Containment / Replacement Theorem**.
    If `R(C') ⊆ R(C)` and `G' = join C' D a b` is valid & bridgeless (explicit hypothesis on `G'`),
    then:
    1. Every valid labelling of `G'` induces a valid labelling of `G = join C D a b` (and in fact
       `R(G') ⊆ R(G)`).
    2. Contrapositively: if `G` has no valid labelling, then `G'` has no valid labelling (while
       remaining a valid bridgeless cubic graph). -/
theorem containment_join (S : LabelSystem) {V₁ V₂ V₃ K₁ K₂ : Nat}
    (C' : Multipole V₁ (K₁ + 1)) (C : Multipole V₂ (K₁ + 1)) (D : Multipole V₃ (K₂ + 1))
    (a : Fin (K₁ + 1)) (b : Fin (K₂ + 1))
    (hsub : RelSubset S C' C)
    (_hvalid : Bridgeless (join C' D a b)) :
    (HasLabelling S (join C' D a b) → HasLabelling S (join C D a b)) ∧
    (¬ HasLabelling S (join C D a b) → ¬ HasLabelling S (join C' D a b)) := by
  have h1 : HasLabelling S (join C' D a b) → HasLabelling S (join C D a b) := by
    rw [hasLabelling_iff_rel_nonempty, hasLabelling_iff_rel_nonempty]
    rintro ⟨t, ht⟩
    exact ⟨t, relSubset_join_left S D a b hsub t ht⟩
  exact ⟨h1, fun hno hyes => hno (h1 hyes)⟩

/-- Close all `K` legs of `M` against `K` legs of `D` (gluing leg `i` of `M` to leg `i` of `D`,
    so `D` represents the outside of `M` in a closed cubic graph `G`). -/
def compatiblePair (S : LabelSystem) {K : Nat} (t₁ t₂ : Fin K → Nat) : Prop :=
  ∀ l : Fin K, t₂ l = S.dual (t₁ l)

/-- A closed decomposition `G = C ∪_K D` has a valid labelling iff some `t ∈ Rel S C` pairs with
    `t' ∈ Rel S D` via `dual`. -/
def GluedHasLabelling (S : LabelSystem) {V₁ V₂ K : Nat}
    (C : Multipole V₁ K) (D : Multipole V₂ K) : Prop :=
  ∃ t : Fin K → Nat, Rel S C t ∧ Rel S D (fun l => S.dual (t l))

theorem containment_glued (S : LabelSystem) {V₁ V₂ V₃ K : Nat}
    (C' : Multipole V₁ K) (C : Multipole V₂ K) (D : Multipole V₃ K)
    (hsub : RelSubset S C' C) :
    (GluedHasLabelling S C' D → GluedHasLabelling S C D) ∧
    (¬ GluedHasLabelling S C D → ¬ GluedHasLabelling S C' D) := by
  have h1 : GluedHasLabelling S C' D → GluedHasLabelling S C D := by
    rintro ⟨t, htC', htD⟩
    exact ⟨t, hsub t htC', htD⟩
  exact ⟨h1, fun hno hyes => hno (h1 hyes)⟩

/-! ## L6: Kempe Strengthening Lemma -/

/-- A subset `W` of edges of `D` is `{i, j}`-Kempe-closed in labelling `f` if at every vertex `v`,
    any two edges incident to `v` that carry **exactly one** of `i, j` agree on `W`. -/
def isIJEdge (i j a : Nat) : Bool :=
  xor (a.testBit i) (a.testBit j)

def IsKempeClosed {V K : Nat} (D : Multipole V K) (f : Fin D.numEdges → Nat)
    (i j : Nat) (W : Fin D.numEdges → Bool) : Prop :=
  ∀ (v : Fin V) (h₁ h₂ : HalfEdge D.numEdges),
    h₁ ∈ halfEdgesAt D.edges (Port.vert v) →
    h₂ ∈ halfEdgesAt D.edges (Port.vert v) →
    isIJEdge i j (f h₁.1) = true →
    isIJEdge i j (f h₂.1) = true →
    W h₁.1 = W h₂.1

/-- Swap indices `i` and `j` on all edges in `W`. -/
def applyKempeSwap {E : Nat} (i j : Nat) (W : Fin E → Bool) (f : Fin E → Nat) : Fin E → Nat :=
  fun e => if W e then swapBits i j (f e) else f e

private theorem swapBits_eq_self_of_not_isIJ {i j a : Nat} (h : isIJEdge i j a = false) :
    swapBits i j a = a := by
  apply swapBits_eq_of_testBit_eq
  unfold isIJEdge at h
  cases ha : a.testBit i <;> cases hb : a.testBit j <;> simp_all

/-- **L6: Kempe swap validity**.
    In any `MatchingSystem`, swapping `i` and `j` along any `{i, j}`-Kempe-closed edge set `W`
    maps a valid labelling of `D` to another valid labelling of `D`. -/
theorem kempe_swap_valid (MS : MatchingSystem) {V K : Nat} (D : Multipole V K)
    {f : Fin D.numEdges → Nat} (hf : ValidLabelling MS.toLabelSystem D f)
    {i j : Nat} (hi : i < MS.numIndices) (hj : j < MS.numIndices)
    {W : Fin D.numEdges → Bool} (hW : IsKempeClosed D f i j W) :
    ValidLabelling MS.toLabelSystem D (applyKempeSwap i j W f) where
  edge_mem e := by
    unfold applyKempeSwap
    by_cases hw : W e = true
    · simp only [hw, ↓reduceIte]; exact MS.swapBits_mem hi hj (hf.edge_mem e)
    · simp only [hw]; exact hf.edge_mem e
  vert_ok v := by
    rcases hf.vert_ok v with ⟨h₁, h₂, h₃, heq, hval⟩
    refine ⟨h₁, h₂, h₃, heq, ?_⟩
    have hl : ∀ (g : Fin D.numEdges → Nat) (x : HalfEdge D.numEdges),
        halfLabel MS.toLabelSystem g x = g x.1 := fun _ ⟨_, b⟩ => by cases b <;> rfl
    simp only [hl] at hval ⊢
    have hm1 : h₁ ∈ halfEdgesAt D.edges (Port.vert v) := by rw [heq]; simp
    have hm2 : h₂ ∈ halfEdgesAt D.edges (Port.vert v) := by rw [heq]; simp
    have hm3 : h₃ ∈ halfEdgesAt D.edges (Port.vert v) := by rw [heq]; simp
    -- Case split: does ANY of the three incident edges carry `{i, j}` with `W = true`?
    by_cases hswap : (isIJEdge i j (f h₁.1) && W h₁.1) ||
                     (isIJEdge i j (f h₂.1) && W h₂.1) ||
                     (isIJEdge i j (f h₃.1) && W h₃.1)
    · -- All `{i, j}`-edges at `v` have `W = true`, so `applyKempeSwap` equals `swapBits` on all 3!
      have hagree : ∀ (x : HalfEdge D.numEdges), x ∈ halfEdgesAt D.edges (Port.vert v) →
          applyKempeSwap i j W f x.1 = swapBits i j (f x.1) := by
        intro x hx
        unfold applyKempeSwap
        by_cases hij : isIJEdge i j (f x.1) = true
        · have hwx : W x.1 = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hswap
            rcases hswap with (⟨h1, w1⟩ | ⟨h2, w2⟩) | ⟨h3, w3⟩
            · rw [hW v x h₁ hx hm1 hij h1]; exact w1
            · rw [hW v x h₂ hx hm2 hij h2]; exact w2
            · rw [hW v x h₃ hx hm3 hij h3]; exact w3
          simp [hwx]
        · have hnot : isIJEdge i j (f x.1) = false := by cases h : isIJEdge i j (f x.1) <;> simp_all
          rw [swapBits_eq_self_of_not_isIJ hnot]
          split <;> rfl
      rw [hagree h₁ hm1, hagree h₂ hm2, hagree h₃ hm3]
      exact MS.swapBits_validTriple hi hj hval
    · -- No `{i, j}`-edge at `v` has `W = true`, so none of the 3 labels change!
      have hkeep : ∀ (x : HalfEdge D.numEdges),
          (isIJEdge i j (f x.1) && W x.1) = false →
          applyKempeSwap i j W f x.1 = f x.1 := by
        intro x hx
        unfold applyKempeSwap
        by_cases hw : W x.1 = true
        · simp only [hw, Bool.and_true] at hx
          simp [hw, swapBits_eq_self_of_not_isIJ hx]
        · simp [hw]
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hswap
      rw [hkeep h₁ hswap.1.1, hkeep h₂ hswap.1.2, hkeep h₃ hswap.2]
      exact hval

/-- Swap `i` and `j` on a subset `L : Fin K → Bool` of boundary legs of a tuple `t`. -/
def swapTupleOn {K : Nat} (i j : Nat) (L : Fin K → Bool) (t : Fin K → Nat) : Fin K → Nat :=
  fun l => if L l then swapBits i j (t l) else t l

/-- At any vertex `v`, in a valid labelling of `D` under a `MatchingSystem`,
    the number of `{i, j}`-half-edges incident to `v` is either `0` or `2`. -/
theorem ij_deg_zero_or_two (MS : MatchingSystem) {V K : Nat} (D : Multipole V K)
    {f : Fin D.numEdges → Nat} (hf : ValidLabelling MS.toLabelSystem D f)
    {i j : Nat} (hi : i < MS.numIndices) (hj : j < MS.numIndices) (v : Fin V) :
    ((halfEdgesAt D.edges (Port.vert v)).filter fun h => isIJEdge i j (f h.1)).length = 0 ∨
    ((halfEdgesAt D.edges (Port.vert v)).filter fun h => isIJEdge i j (f h.1)).length = 2 := by
  rcases hf.vert_ok v with ⟨h₁, h₂, h₃, heq, hval⟩
  rw [heq]
  have hl : ∀ x : HalfEdge D.numEdges, halfLabel MS.toLabelSystem f x = f x.1 := fun ⟨_, b⟩ => by cases b <;> rfl
  simp only [hl] at hval
  have ⟨hlt, _⟩ := isMatchingPartition_iff_exactOne.mp (MS.isMatchingPartition_of_validTriple hval)
  have hci := hlt i hi
  have hcj := hlt j hj
  unfold isIJEdge
  cases bi1 : (f h₁.1).testBit i <;> cases bi2 : (f h₂.1).testBit i <;> cases bi3 : (f h₃.1).testBit i <;>
  cases bj1 : (f h₁.1).testBit j <;> cases bj2 : (f h₂.1).testBit j <;> cases bj3 : (f h₃.1).testBit j <;>
    simp_all

/-- The `{i, j}`-half-edges induce a **fixed-point-free involution** on the set of
    `{i, j}`-half-edges incident to vertices (pairing each incoming `{i, j}`-half-edge with the
    unique other `{i, j}`-half-edge at that vertex). -/
private def ijPartnerAt {V K : Nat} (D : Multipole V K) (f : Fin D.numEdges → Nat)
    (i j : Nat) (h : HalfEdge D.numEdges) : Option (HalfEdge D.numEdges) :=
  match portOf D.edges h with
  | Port.leg _ => none
  | Port.vert v =>
    match ((halfEdgesAt D.edges (Port.vert v)).filter fun x => isIJEdge i j (f x.1)).filter (fun x => decide (x ≠ h)) with
    | [other] => some other
    | _ => none

/-- A walk step follows an `{i, j}`-edge across to its opposite half-edge, then switches to
    the unique other `{i, j}`-half-edge at that vertex. -/
private def nextIJLeg {V K : Nat} (D : Multipole V K) (f : Fin D.numEdges → Nat)
    (i j : Nat) (h : HalfEdge D.numEdges) : Sum (Fin K) (HalfEdge D.numEdges) :=
  let opp : HalfEdge D.numEdges := (h.1, !h.2)
  match portOf D.edges opp with
  | Port.leg l => Sum.inl l
  | Port.vert _ =>
    match ijPartnerAt D f i j opp with
    | some nxt => Sum.inr nxt
    | none => Sum.inr opp -- unreachable when `isIJEdge i j (f h.1) = true`

/-- **L6: Boundary Kempe-pairing representation**.
    A pairing `P` of the `{i, j}`-legs of `t` is represented as a fixed-point-free involution
    `pair : Fin K → Fin K` on the `{i, j}`-legs of `t`. -/
def IsIJLegPairing {K : Nat} (i j : Nat) (t : Fin K → Nat) (pair : Fin K → Fin K) : Prop :=
  (∀ l, isIJEdge i j (t l) = true → isIJEdge i j (t (pair l)) = true ∧ pair l ≠ l ∧ pair (pair l) = l) ∧
  (∀ l, isIJEdge i j (t l) = false → pair l = l)

/-- A leg subset `L : Fin K → Bool` is a union of pairs from `pair` (i.e. closed under `pair`). -/
def IsPairUnion {K : Nat} (pair : Fin K → Fin K) (L : Fin K → Bool) : Prop :=
  ∀ l, L (pair l) = L l

/-- **L6: Kempe-extensibility predicate (one step of Kempe closure)**.
    Tuple `t` survives inside a set `S'` of boundary tuples if:
    `t ∈ S'`, AND for every pair of distinct indices `i, j < MS.numIndices`, there exists a
    perfect matching `pair` of the `{i, j}`-legs of `t` such that swapping `i` and `j` on ANY
    union of pairs keeps the tuple inside `S'`. -/
def KempeSurvives (MS : MatchingSystem) {K : Nat}
    (S' : (Fin K → Nat) → Prop) (t : Fin K → Nat) : Prop :=
  S' t ∧
  ∀ i j : Nat, i < MS.numIndices → j < MS.numIndices → i ≠ j →
    ∃ pair : Fin K → Fin K,
      IsIJLegPairing i j t pair ∧
      ∀ L : Fin K → Bool, IsPairUnion pair L → S' (swapTupleOn i j L t)

/-- `m`-th iteration of Kempe closure starting from `S₀`. -/
def kempeIter (MS : MatchingSystem) {K : Nat}
    (S₀ : (Fin K → Nat) → Prop) : Nat → (Fin K → Nat) → Prop
  | 0 => S₀
  | m + 1 => KempeSurvives MS (kempeIter MS S₀ m)

/-- The Kempe closure `K(S₀) = ⋂_m kempeIter MS S₀ m` (greatest fixed point of `KempeSurvives`
    below `S₀`). -/
def KempeClosure (MS : MatchingSystem) {K : Nat}
    (S₀ : (Fin K → Nat) → Prop) (t : Fin K → Nat) : Prop :=
  ∀ m : Nat, kempeIter MS S₀ m t

/-- A tuple `t` is parity-admissible for `MS` on `K` legs if every leg label is valid and
    every index `i < MS.numIndices` appears on `≡ K (mod 2)` legs. -/
def ParityAdmissible (MS : MatchingSystem) {K : Nat} (t : Fin K → Nat) : Prop :=
  (∀ l : Fin K, t l ∈ MS.toLabelSystem.labels) ∧
  (∀ i < MS.numIndices, legIndexCount K t i % 2 = K % 2)

theorem parityAdmissible_of_rel (MS : MatchingSystem) {V K : Nat} (M : Multipole V K)
    {t : Fin K → Nat} (ht : Rel MS.toLabelSystem M t) : ParityAdmissible MS t := by
  refine ⟨?_, ?_⟩
  · rcases ht with ⟨f, hf, rfl⟩
    exact fun l => halfLabel_mem MS.toLabelSystem f hf.edge_mem (legHalfEdge M l)
  · intro i hi
    rw [parity_lemma MS M ht hi, multipole_verts_legs_parity M]

/-- Two half-edges are in the same `{i, j}`-component of `f` in `D` if connected by a chain
    of `{i, j}`-edges sharing vertices. -/
inductive SameIJComp {V K : Nat} (D : Multipole V K) (f : Fin D.numEdges → Nat)
    (i j : Nat) : Fin D.numEdges → Fin D.numEdges → Prop where
  | refl (e : Fin D.numEdges) : SameIJComp D f i j e e
  | step {e₁ e₂ e₃ : Fin D.numEdges} (v : Fin V)
      (h1 : ∃ b, (e₁, b) ∈ halfEdgesAt D.edges (Port.vert v))
      (h2 : ∃ b, (e₂, b) ∈ halfEdgesAt D.edges (Port.vert v))
      (hij1 : isIJEdge i j (f e₁) = true)
      (hij2 : isIJEdge i j (f e₂) = true)
      (hrest : SameIJComp D f i j e₂ e₃) : SameIJComp D f i j e₁ e₃

theorem sameIJComp_symm {V K : Nat} (D : Multipole V K) (f : Fin D.numEdges → Nat)
    (i j : Nat) {e₁ e₂ : Fin D.numEdges} (h : SameIJComp D f i j e₁ e₂) :
    SameIJComp D f i j e₂ e₁ := by
  induction h with
  | refl e => exact SameIJComp.refl e
  | step v h1 h2 hij1 hij2 _ ih =>
    have htrans : ∀ {a b c}, SameIJComp D f i j a b → SameIJComp D f i j b c → SameIJComp D f i j a c := by
      intro a b c hab hbc
      induction hab with
      | refl _ => exact hbc
      | step v' h1' h2' hi1' hi2' _ ih' => exact SameIJComp.step v' h1' h2' hi1' hi2' (ih' hbc)
    exact htrans ih (SameIJComp.step v h2 h1 hij2 hij1 (SameIJComp.refl _))

theorem sameIJComp_trans {V K : Nat} (D : Multipole V K) (f : Fin D.numEdges → Nat)
    (i j : Nat) {e₁ e₂ e₃ : Fin D.numEdges}
    (h1 : SameIJComp D f i j e₁ e₂) (h2 : SameIJComp D f i j e₂ e₃) :
    SameIJComp D f i j e₁ e₃ := by
  induction h1 with
  | refl _ => exact h2
  | step v ha hb hi1 hi2 _ ih => exact SameIJComp.step v ha hb hi1 hi2 (ih h2)

/-- Every `{i, j}`-edge belongs to a component whose edge indicator is `IsKempeClosed`. -/
theorem isKempeClosed_of_comp {V K : Nat} (D : Multipole V K) (f : Fin D.numEdges → Nat)
    (i j : Nat) (P : Fin D.numEdges → Prop)
    (hP : ∀ e₁ e₂, SameIJComp D f i j e₁ e₂ → (P e₁ ↔ P e₂)) :
    ∀ [DecidablePred P], IsKempeClosed D f i j (fun e => decide (P e)) := by
  intro _ v h₁ h₂ hm1 hm2 hij1 hij2
  have hs : SameIJComp D f i j h₁.1 h₂.1 :=
    SameIJComp.step v ⟨h₁.2, hm1⟩ ⟨h₂.2, hm2⟩ hij1 hij2 (SameIJComp.refl _)
  simp [hP h₁.1 h₂.1 hs]

private theorem exists_min_nat {P : Nat → Prop} (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ m < k, ¬ P m := by
  have aux : ∀ n, P n → ∃ k, P k ∧ ∀ m < k, ¬ P m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hlt : ∃ m, m < n ∧ P m
      · rcases hlt with ⟨m, hm, hpm⟩; exact ih m hm hpm
      · exact ⟨n, hn, fun m hm hpm => hlt ⟨m, hm, hpm⟩⟩
  rcases h with ⟨n, hn⟩
  exact aux n hn

private noncomputable def natFind {P : Nat → Prop} (h : ∃ k, P k) : Nat :=
  Classical.choose (exists_min_nat h)

private theorem natFind_spec {P : Nat → Prop} (h : ∃ k, P k) : P (natFind h) :=
  (Classical.choose_spec (exists_min_nat h)).1

private theorem natFind_min {P : Nat → Prop} (h : ∃ k, P k) {m : Nat} (hm : m < natFind h) :
    ¬ P m :=
  (Classical.choose_spec (exists_min_nat h)).2 m hm

private theorem natFind_min' {P : Nat → Prop} (h : ∃ k, P k) {m : Nat} (hm : P m) :
    natFind h ≤ m :=
  Classical.byContradiction fun hlt => natFind_min h (by omega) hm

private def iterFun {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFun f k x)

/-- **Helper for `{i, j}`-paths**: a maximal non-repeating walk of `{i, j}`-half-edges
    starting at an `{i, j}`-leg `l` has a unique endpoint `l' ≠ l`, and satisfies the
    exact involution property `partner(l') = l`. -/
private theorem ij_partner_involution (MS : MatchingSystem) {V K : Nat} (D : Multipole V K)
    {f : Fin D.numEdges → Nat} (hf : ValidLabelling MS.toLabelSystem D f)
    {i j : Nat} (hi : i < MS.numIndices) (hj : j < MS.numIndices) :
    ∃ (pair : Fin K → Fin K),
      IsIJLegPairing i j (boundaryTuple MS.toLabelSystem D f) pair ∧
      (∀ (L : Fin K → Bool), IsPairUnion pair L →
        ∃ W : Fin D.numEdges → Bool,
          IsKempeClosed D f i j W ∧
          ∀ l : Fin K, isIJEdge i j (boundaryTuple MS.toLabelSystem D f l) = true →
            W (legEdge D l) = L l) := by
  -- Every vertex has degree 0 or 2 in the `{i, j}`-subgraph.
  have hdeg := fun v => ij_deg_zero_or_two MS D hf hi hj v
  -- Define component equivalence on `{i, j}`-legs via `SameIJComp` of their incident edges.
  let legComp (l₁ l₂ : Fin K) : Prop := SameIJComp D f i j (legEdge D l₁) (legEdge D l₂)
  -- Every `{i, j}`-component that contains an `{i, j}`-leg contains exactly two of them. This is
  -- proved by walking from a leg along the other `{i, j}`-edge at each vertex.
  -- At a vertex `v`, an `{i, j}`-half-edge has exactly one other `{i, j}`-half-edge beside it.
  have hother_unique : ∀ (v : Fin V) (h : HalfEdge D.numEdges),
      h ∈ halfEdgesAt D.edges (Port.vert v) → isIJEdge i j (f h.1) = true →
      ∃ h' : HalfEdge D.numEdges,
        (h' ∈ halfEdgesAt D.edges (Port.vert v) ∧ isIJEdge i j (f h'.1) = true ∧ h' ≠ h) ∧
        ∀ y : HalfEdge D.numEdges,
          (y ∈ halfEdgesAt D.edges (Port.vert v) ∧ isIJEdge i j (f y.1) = true ∧ y ≠ h) → y = h' := by
    intro v h hm hij_h
    let xs := (halfEdgesAt D.edges (Port.vert v)).filter fun x => isIJEdge i j (f x.1)
    have hnd : xs.Nodup := nodup_filter_list _ (nodup_filter_list _ (nodup_allHalfEdges D.numEdges))
    have hmem : h ∈ xs := List.mem_filter.mpr ⟨hm, hij_h⟩
    have hlen : xs.length = 2 := by
      rcases hdeg v with h0 | h2
      · have : xs.length = 0 := h0
        have := List.length_pos_of_mem hmem; omega
      · exact h2
    cases hxs : xs with
    | nil => rw [hxs] at hlen; simp at hlen
    | cons a r =>
      cases r with
      | nil => rw [hxs] at hlen; simp at hlen
      | cons b r' =>
        cases r' with
        | cons _ _ => rw [hxs] at hlen; simp at hlen
        | nil =>
          rw [hxs] at hnd hmem
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          have hab : a ≠ b := hnd.1
          rcases hmem with rfl | rfl
          · refine ⟨b, ?_, ?_⟩
            · have hb : b ∈ xs := by rw [hxs]; simp
              simp only [xs, List.mem_filter] at hb
              exact ⟨hb.1, hb.2, hab.symm⟩
            · intro y ⟨hy1, hy2, hy3⟩
              have hy : y ∈ xs := List.mem_filter.mpr ⟨hy1, hy2⟩
              rw [hxs] at hy
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · exact False.elim (hy3 rfl)
              · rfl
          · refine ⟨a, ?_, ?_⟩
            · have ha : a ∈ xs := by rw [hxs]; simp
              simp only [xs, List.mem_filter] at ha
              exact ⟨ha.1, ha.2, hab⟩
            · intro y ⟨hy1, hy2, hy3⟩
              have hy : y ∈ xs := List.mem_filter.mpr ⟨hy1, hy2⟩
              rw [hxs] at hy
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · rfl
              · exact False.elim (hy3 rfl)
  -- Two involutions act on the `{i, j}`-half-edges: `swapEdge` crosses an edge and has no fixed
  -- points, and `swapVert` exchanges the two half-edges at a vertex and fixes exactly the legs.
  -- Alternating them from a leg reaches one other leg, and alternating back returns.
  let IH := { h : HalfEdge D.numEdges // isIJEdge i j (f h.1) = true }
  let swapEdge : IH → IH := fun ⟨h, hh⟩ => ⟨(h.1, !h.2), hh⟩
  have hswap_invol : ∀ x : IH, swapEdge (swapEdge x) = x := by
    intro ⟨⟨e, b⟩, hh⟩; apply Subtype.ext; apply Prod.ext
    · rfl
    · cases b <;> rfl
  have hswap_ne : ∀ x : IH, swapEdge x ≠ x := by
    intro ⟨⟨e, b⟩, _⟩ he
    have h2 : !b = b := by
      have := congrArg (fun (z : IH) => z.val.2) he
      simp [swapEdge] at this
    cases b <;> cases h2
  have hpairV : ∀ x : IH,
      ∃ y : IH,
        (match portOf D.edges x.val with
         | Port.leg _ => y = x
         | Port.vert v =>
           y.val ∈ halfEdgesAt D.edges (Port.vert v) ∧ y ≠ x) := by
    intro x
    cases hp : portOf D.edges x.val with
    | leg l => exact ⟨x, rfl⟩
    | vert v =>
      have hm : x.val ∈ halfEdgesAt D.edges (Port.vert v) :=
        (mem_halfEdgesAt_iff D.edges _ _).mpr hp
      rcases hother_unique v x.val hm x.property with ⟨h', ⟨hh'1, hh'2, hh'3⟩, _⟩
      exact ⟨⟨h', hh'2⟩, hh'1, fun he => hh'3 (congrArg Subtype.val he)⟩
  let swapVert : IH → IH := fun x => Classical.choose (hpairV x)
  have hsv_leg : ∀ x : IH, ∀ l, portOf D.edges x.val = Port.leg l → swapVert x = x := by
    have haux : ∀ (x y : IH) (q : Port V K),
        (match q with | Port.leg _ => y = x | Port.vert v => y.val ∈ halfEdgesAt D.edges (Port.vert v) ∧ y ≠ x) →
        ∀ l, q = Port.leg l → y = x := by
      intro x y q h l he; subst he; exact h
    intro x l hp
    exact haux x (swapVert x) (portOf D.edges x.val) (Classical.choose_spec (hpairV x)) l hp
  have hsv_vert : ∀ x : IH, ∀ v, portOf D.edges x.val = Port.vert v →
      (swapVert x).val ∈ halfEdgesAt D.edges (Port.vert v) ∧ swapVert x ≠ x := by
    have haux : ∀ (x y : IH) (q : Port V K),
        (match q with | Port.leg _ => y = x | Port.vert v => y.val ∈ halfEdgesAt D.edges (Port.vert v) ∧ y ≠ x) →
        ∀ v, q = Port.vert v → y.val ∈ halfEdgesAt D.edges (Port.vert v) ∧ y ≠ x := by
      intro x y q h v he; subst he; exact h
    intro x v hp
    exact haux x (swapVert x) (portOf D.edges x.val) (Classical.choose_spec (hpairV x)) v hp
  have hsv_invol : ∀ x : IH, swapVert (swapVert x) = x := by
    intro x
    cases hp : portOf D.edges x.val with
    | leg l => rw [hsv_leg x l hp, hsv_leg x l hp]
    | vert v =>
      have ⟨hm1, hne1⟩ := hsv_vert x v hp
      have hp1 : portOf D.edges (swapVert x).val = Port.vert v :=
        (mem_halfEdgesAt_iff D.edges _ _).mp hm1
      have ⟨hm2, hne2⟩ := hsv_vert (swapVert x) v hp1
      have hmx : x.val ∈ halfEdgesAt D.edges (Port.vert v) :=
        (mem_halfEdgesAt_iff D.edges _ _).mpr hp
      rcases hother_unique v (swapVert x).val hm1 (swapVert x).property with ⟨w, _, huniq⟩
      have e1 := huniq (swapVert (swapVert x)).val ⟨hm2, (swapVert (swapVert x)).property, fun h => hne2 (Subtype.ext h)⟩
      have e2 := huniq x.val ⟨hmx, x.property, fun h => hne1 (Subtype.ext h.symm)⟩
      exact Subtype.ext (e1.trans e2.symm)
  have hsv_fixed_iff : ∀ x : IH, swapVert x = x ↔ ∃ l, portOf D.edges x.val = Port.leg l := by
    intro x
    cases hp : portOf D.edges x.val with
    | leg l => exact ⟨fun _ => ⟨l, rfl⟩, fun _ => hsv_leg x l hp⟩
    | vert v =>
      constructor
      · intro he; exact False.elim ((hsv_vert x v hp).2 he)
      · rintro ⟨_, hl⟩; cases hl
  -- Build the finite list of all elements of `IH` (no duplicates, complete).
  let allIH : List (HalfEdge D.numEdges) :=
    (allHalfEdges D.numEdges).filter fun h => isIJEdge i j (f h.1)
  have hndIH : allIH.Nodup := nodup_filter_list _ (nodup_allHalfEdges D.numEdges)
  have hmemIH : ∀ x : IH, x.val ∈ allIH := fun x => List.mem_filter.mpr ⟨mem_allHalfEdges x.val, x.property⟩
  -- Define alternating step `step x = swapEdge (swapVert x)` (bijection on `IH`).
  let step : IH → IH := fun x => swapEdge (swapVert x)
  have hstep_inv : ∀ x : IH, swapVert (swapEdge (step x)) = x := by
    intro x; simp [step, hswap_invol, hsv_invol]
  -- Let `u k` be the `k`-th iterate of `step` from `swapEdge b`, where `swapVert b = b`. Some `u k`
  -- is a fixed point of `swapVert`. If none were, finiteness gives `p < q` with `u p = u q` and `p`
  -- minimal. For `p = 0`, cancelling `swapEdge` gives `b = swapVert (u (q-1))`, so `u (q-1) = b` is
  -- a fixed point. For `p ≥ 1`, injectivity of `step` gives `u (p-1) = u (q-1)`, contradicting
  -- minimality.
  let u : IH → Nat → IH := fun b k => iterFun step k (swapEdge b)
  have hstep_inj : ∀ x y, step x = step y → x = y := by
    intro x y h
    have := congrArg (fun z => swapVert (swapEdge z)) h
    simpa [hstep_inv] using this
  have hiter_sub : ∀ b p d, u b (p + d) = iterFun step p (u b d) := by
    intro b p d
    induction p with
    | zero => simp [u, iterFun]
    | succ p ih =>
      have heq : p + 1 + d = (p + d) + 1 := by omega
      change iterFun step (p + 1 + d) (swapEdge b) = step (iterFun step p (u b d))
      rw [heq]
      change step (u b (p + d)) = step (iterFun step p (u b d))
      rw [ih]
  have hiter_inj : ∀ p x y, iterFun step p x = iterFun step p y → x = y := by
    intro p x y h
    induction p with
    | zero => exact h
    | succ p ih =>
      exact ih (hstep_inj _ _ h)
  -- Helper: from any `b` with `swapVert b = b`, there exists `k` such that `swapVert (u b k) = u b k`.
  have hreach_exists : ∀ b : IH, swapVert b = b → ∃ k, swapVert (u b k) = u b k := by
    intro b hbfix
    apply Classical.byContradiction
    intro hno
    have hno' : ∀ k, swapVert (u b k) ≠ u b k := fun k hk => hno ⟨k, hk⟩
    -- Pigeonhole: list `[u b 0, ..., u b allIH.length]` has length `allIH.length + 1`, all in `allIH`.
    have hex_dup : ∃ p q, p < q ∧ u b p = u b q := by
      let vals := (List.range (allIH.length + 1)).map (fun k => (u b k).val)
      have hlen : vals.length = allIH.length + 1 := by simp [vals]
      have hsub : ∀ x ∈ vals, x ∈ allIH := by
        intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨k, _, rfl⟩; exact hmemIH (u b k)
      have hnot_nd : ¬ vals.Nodup := by
        intro hnd
        have hle := hnd.length_le_of_subset hsub
        omega
      have hdup_nd : ∀ (l : List Nat), l.Nodup → ¬ (l.map (fun k => (u b k).val)).Nodup →
          ∃ p ∈ l, ∃ q ∈ l, p ≠ q ∧ (u b p).val = (u b q).val := by
        intro l hlnd
        induction l with
        | nil => intro h; exact False.elim (h List.nodup_nil)
        | cons a t ih =>
          intro h
          rw [List.nodup_cons] at hlnd
          rw [List.map_cons, List.nodup_cons] at h
          by_cases ha : (u b a).val ∈ t.map (fun k => (u b k).val)
          · rw [List.mem_map] at ha; rcases ha with ⟨q, hq, heq⟩
            exact ⟨a, by simp, q, by simp [hq], fun he => hlnd.1 (he ▸ hq), heq.symm⟩
          · have ht : ¬ (t.map (fun k => (u b k).val)).Nodup := fun hnd => h ⟨ha, hnd⟩
            rcases ih hlnd.2 ht with ⟨p, hp, q, hq, hne, heq⟩
            exact ⟨p, by simp [hp], q, by simp [hq], hne, heq⟩
      rcases hdup_nd (List.range (allIH.length + 1)) List.nodup_range hnot_nd with
        ⟨p, _, q, _, hne, heq⟩
      by_cases hlt : p < q
      · exact ⟨p, q, hlt, Subtype.ext heq⟩
      · exact ⟨q, p, by omega, Subtype.ext heq.symm⟩
    rcases hex_dup with ⟨p, q, hlt, hpq⟩
    have h0q : u b 0 = u b (q - p) := by
      have heq_p : u b p = iterFun step p (u b 0) := by
        simpa [Nat.add_zero] using hiter_sub b p 0
      have heq_q : u b q = iterFun step p (u b (q - p)) := by
        have hqeq : q = p + (q - p) := by omega
        calc u b q = u b (p + (q - p)) := congrArg (u b) hqeq
          _ = iterFun step p (u b (q - p)) := hiter_sub b p (q - p)
      rw [heq_p, heq_q] at hpq
      exact hiter_inj p _ _ hpq
    have hqpos : 0 < q - p := by omega
    have hqsucc : q - p = (q - p - 1) + 1 := by omega
    rw [hqsucc] at h0q
    have hstep_eq : swapEdge b = swapEdge (swapVert (u b (q - p - 1))) := h0q
    have hbv : b = swapVert (u b (q - p - 1)) := by
      have h1 := congrArg swapEdge hstep_eq
      change swapEdge (swapEdge b) = swapEdge (swapEdge (swapVert (u b (q - p - 1)))) at h1
      rw [hswap_invol, hswap_invol] at h1
      exact h1
    have hu_eq : u b (q - p - 1) = b := by
      have := congrArg swapVert hbv
      simpa [hbfix, hsv_invol] using this.symm
    exact hno' (q - p - 1) (by rw [hu_eq, hbfix])
  -- Choose the SMALLEST `k` where `swapVert (u b k) = u b k`.
  have hfirst : ∀ b : IH, swapVert b = b →
      ∃ k, swapVert (u b k) = u b k ∧ ∀ m < k, swapVert (u b m) ≠ u b m := by
    intro b hbfix
    have hex := hreach_exists b hbfix
    refine ⟨natFind hex, natFind_spec hex, fun m hm => natFind_min hex hm⟩
  -- Prove the path-reversal identity. If `k` is the first exit from `b` to `c = u b k`:
  -- for every `m ≤ k`, `u c m = swapEdge (u b (k - m))`.
  have hrev : ∀ (b : IH) (k m : Nat), m ≤ k →
      swapVert (u b k) = u b k →
      u (u b k) m = swapEdge (u b (k - m)) := by
    intro b k m hm hcfix
    induction m with
    | zero =>
      rw [Nat.sub_zero]; rfl
    | succ m ih =>
      have hm' : m ≤ k := by omega
      have ih' := ih hm'
      have hkm : k - m = (k - (m + 1)) + 1 := by omega
      have hstep_c : u (u b k) (m + 1) = swapEdge (swapVert (u (u b k) m)) := rfl
      have hstep_b : u b (k - m) = swapEdge (swapVert (u b (k - (m + 1)))) := by
        change iterFun step (k - m) (swapEdge b) = _
        rw [hkm]; rfl
      rw [hstep_c, ih', hstep_b]
      change swapEdge (swapVert (swapEdge (swapEdge (swapVert (u b (k - (m + 1))))))) = _
      rw [hswap_invol, hsv_invol]
  -- Also prove: `u b k ≠ b` for the first exit `k`.
  have hfirst_ne : ∀ (b : IH) (k : Nat),
      swapVert b = b → swapVert (u b k) = u b k →
      (∀ m < k, swapVert (u b m) ≠ u b m) → u b k ≠ b := by
    intro b k hbfix hcfix hmin heq
    cases k with
    | zero =>
      exact hswap_ne b heq
    | succ k' =>
      have h1 : swapEdge (swapVert (u b k')) = b := heq
      have h2 : swapVert (u b k') = swapEdge b := by
        have := congrArg swapEdge h1; simpa [hswap_invol] using this
      -- By `hrev`, `u b m = swapEdge (u b (k - m))` for all `m ≤ k`. Take the middle `r = k / 2`.
      -- If `k` is even, `u b r` is fixed by `swapEdge`, contradicting `hswap_ne`. If `k` is odd,
      -- `u b r` is fixed by `swapVert` although `r < k`, contradicting `hmin`.
      let kk := k' + 1
      have hrv : ∀ m ≤ kk, u b m = swapEdge (u b (kk - m)) := by
        intro m hm
        have := hrev b kk m hm hcfix
        rwa [heq] at this
      by_cases heven : kk % 2 = 0
      · let r := kk / 2
        have h := hrv r (by omega)
        have hr : kk - r = r := by omega
        rw [hr] at h
        exact hswap_ne (u b r) h.symm
      · let r := kk / 2
        have h := hrv r (by omega)
        have hr : kk - r = r + 1 := by omega
        rw [hr] at h
        have hstep : u b (r + 1) = swapEdge (swapVert (u b r)) := rfl
        rw [hstep, hswap_invol] at h
        exact hmin r (by omega) h.symm
  -- Finally, every step keeps `SameIJComp` invariant.
  have hcomp_step : ∀ (x : IH), SameIJComp D f i j x.val.1 (step x).val.1 := by
    intro x
    change SameIJComp D f i j x.val.1 (swapEdge (swapVert x)).val.1
    have hse : (swapEdge (swapVert x)).val.1 = (swapVert x).val.1 := rfl
    rw [hse]
    cases hp : portOf D.edges x.val with
    | leg l => rw [hsv_leg x l hp]; exact SameIJComp.refl _
    | vert v =>
      have ⟨hm, _⟩ := hsv_vert x v hp
      have hmx : x.val ∈ halfEdgesAt D.edges (Port.vert v) := (mem_halfEdgesAt_iff D.edges _ _).mpr hp
      exact SameIJComp.step v ⟨x.val.2, hmx⟩ ⟨(swapVert x).val.2, hm⟩ x.property (swapVert x).property (SameIJComp.refl _)
  have hcomp_u : ∀ (b : IH) (k : Nat), SameIJComp D f i j b.val.1 (u b k).val.1 := by
    intro b k
    induction k with
    | zero => exact SameIJComp.refl _
    | succ k ih =>
      exact sameIJComp_trans D f i j ih (hcomp_step (u b k))
  -- Also prove: if `SameIJComp` holds between two fixed points `b` and `c` of `swapVert`,
  -- then `c = b` OR `c = u b k` (the unique first exit).
  have hcomp_eq_exit : ∀ (b : IH) (k : Nat),
      swapVert b = b → swapVert (u b k) = u b k →
      (∀ m < k, swapVert (u b m) ≠ u b m) →
      ∀ (x : IH), SameIJComp D f i j b.val.1 x.val.1 →
        (∃ m ≤ k, x = u b m ∨ x = swapEdge (u b m)) ∨ x = b := by
    intro b k hbfix hcfix hmin x hcx
    -- Define the path edge set `OnPath e := e = b.val.1 ∨ ∃ m ≤ k, e = (u b m).val.1`.
    -- Show `OnPath` is `IsKempeClosed`.
    let OnPath : Fin D.numEdges → Prop := fun e => ∃ m ≤ k, e = (u b m).val.1
    have hOnPath_closed : ∀ e₁ e₂, e₁ = b.val.1 ∨ OnPath e₁ →
        (∀ v h1 h2, h1 ∈ halfEdgesAt D.edges (Port.vert v) → h2 ∈ halfEdgesAt D.edges (Port.vert v) →
          h1.1 = e₁ → h2.1 = e₂ → isIJEdge i j (f e₁) = true → isIJEdge i j (f e₂) = true →
          e₂ = b.val.1 ∨ OnPath e₂) := by
      intro e₁ e₂ he₁ v h1 h2 hm1 hm2 hh1 hh2 hij1 hij2
      -- Either `h2 = h1` (so `e₂ = e₁`), or `h2 = swapVert h1`.
      let x1 : IH := ⟨h1, by rwa [hh1]⟩
      let x2 : IH := ⟨h2, by rwa [hh2]⟩
      have hx2_cases : x2 = x1 ∨ x2 = swapVert x1 := by
        by_cases heq : h2 = h1
        · exact Or.inl (Subtype.ext heq)
        · rcases hother_unique v h1 hm1 x1.property with ⟨w, _, huniq⟩
          have ⟨hsm, hsne⟩ := hsv_vert x1 v ((mem_halfEdgesAt_iff D.edges _ _).mp hm1)
          have e1 := huniq h2 ⟨hm2, x2.property, heq⟩
          have e2 := huniq (swapVert x1).val ⟨hsm, (swapVert x1).property, fun h => hsne (Subtype.ext h)⟩
          exact Or.inr (Subtype.ext (e1.trans e2.symm))
      rcases hx2_cases with hx_eq | hx_eq
      · have : e₂ = e₁ := by rw [← hh2, ← hh1]; exact congrArg (fun z => z.val.1) hx_eq
        rwa [this]
      · -- `x1` is one of `b`, `swapEdge b`, `u b m`, `swapEdge (u b m)` for `m ≤ k`!
        have hb0 : b.val.1 = (u b 0).val.1 := rfl
        have hOn : OnPath e₁ := by rcases he₁ with rfl | h; exact ⟨0, Nat.zero_le k, rfl⟩; exact h
        rcases hOn with ⟨m, hm, he1_eq⟩
        have hx1_eq : x1 = u b m ∨ x1 = swapEdge (u b m) := by
          have : h1.1 = (u b m).val.1 := by rw [hh1, he1_eq]
          cases hb1 : h1.2 <;> cases hb2 : (u b m).val.2
          · exact Or.inl (Subtype.ext (Prod.ext this (hb1.trans hb2.symm)))
          · exact Or.inr (Subtype.ext (Prod.ext this (show h1.2 = !(u b m).val.2 by rw [hb1, hb2]; rfl)))
          · exact Or.inr (Subtype.ext (Prod.ext this (show h1.2 = !(u b m).val.2 by rw [hb1, hb2]; rfl)))
          · exact Or.inl (Subtype.ext (Prod.ext this (hb1.trans hb2.symm)))
        rcases hx1_eq with hxm | hxm
        · -- `x1 = u b m`. Since `x1` is at vertex `v`, `m < k` (as `u b k` is at a leg!).
          have hmlt : m < k :=
            Classical.byContradiction fun hge => by
              have hmk : m = k := by omega
              subst hmk
              have hp : portOf D.edges (u b m).val = Port.vert v := by
                rw [← hxm]; exact (mem_halfEdgesAt_iff D.edges _ _).mp hm1
              rcases (hsv_fixed_iff (u b m)).mp hcfix with ⟨_, hl⟩
              rw [hp] at hl; cases hl
          have hne_val : (swapVert x1).val.1 = (u b (m + 1)).val.1 := by
            rw [hxm]; rfl
          have he2_eq : e₂ = (u b (m + 1)).val.1 := by
            rw [← hh2]; exact (congrArg (fun z => z.val.1) hx_eq).trans hne_val
          exact Or.inr ⟨m + 1, by omega, he2_eq⟩
        · -- `x1 = swapEdge (u b m)`.
          cases m with
          | zero =>
            have hxb : x1 = b := by
              have h0 : x1 = swapEdge (swapEdge b) := hxm
              rwa [hswap_invol] at h0
            have hp : portOf D.edges b.val = Port.vert v := by
              rw [← hxb]; exact (mem_halfEdgesAt_iff D.edges _ _).mp hm1
            rcases (hsv_fixed_iff b).mp hbfix with ⟨_, hl⟩
            rw [hp] at hl; cases hl
          | succ m' =>
            have hsv : swapVert x1 = u b m' := by
              rw [hxm]; exact hstep_inv (u b m')
            have he2_eq : e₂ = (u b m').val.1 := by
              rw [← hh2]
              exact (congrArg (fun z => z.val.1) hx_eq).trans (congrArg (fun z => z.val.1) hsv)
            exact Or.inr ⟨m', by omega, he2_eq⟩
    -- Prove by induction on `SameIJComp` that every edge in `b`'s component satisfies `OnPath`.
    have hcomp_on_path : ∀ e, SameIJComp D f i j b.val.1 e → OnPath e := by
      intro e hc
      have hc' := sameIJComp_symm D f i j hc
      suffices h : ∀ e₁ e₂, SameIJComp D f i j e₁ e₂ → (e₁ = b.val.1 ∨ OnPath e₁) → OnPath e₂ by
        exact h b.val.1 e hc (Or.inl rfl)
      intro e₁ e₂ h12
      induction h12 with
      | refl e => intro he; rcases he with rfl | h; exact ⟨0, Nat.zero_le k, rfl⟩; exact h
      | step v ha hb hi1 hi2 _ ih =>
        intro he
        rcases ha with ⟨b1, hm1⟩
        rcases hb with ⟨b2, hm2⟩
        exact ih (hOnPath_closed _ _ he v (_, b1) (_, b2) hm1 hm2 rfl rfl hi1 hi2)
    have hx_on := hcomp_on_path x.val.1 hcx
    rcases hx_on with ⟨m, hm, heq⟩
    have : x = u b m ∨ x = swapEdge (u b m) := by
      cases hb1 : x.val.2 <;> cases hb2 : (u b m).val.2
      · exact Or.inl (Subtype.ext (Prod.ext heq (hb1.trans hb2.symm)))
      · exact Or.inr (Subtype.ext (Prod.ext heq (show x.val.2 = !(u b m).val.2 by rw [hb1, hb2]; rfl)))
      · exact Or.inr (Subtype.ext (Prod.ext heq (show x.val.2 = !(u b m).val.2 by rw [hb1, hb2]; rfl)))
      · exact Or.inl (Subtype.ext (Prod.ext heq (hb1.trans hb2.symm)))
    exact Or.inl ⟨m, hm, this⟩
  -- Now define `pair : Fin K → Fin K` using the unique first exit.
  have hleg_to_IH : ∀ l : Fin K, isIJEdge i j (boundaryTuple MS.toLabelSystem D f l) = true →
      isIJEdge i j (f (legHalfEdge D l).1) = true := by
    intro l hl
    have heq : boundaryTuple MS.toLabelSystem D f l = f (legHalfEdge D l).1 := by
      unfold boundaryTuple boundaryLabel
      rcases legHalfEdge D l with ⟨e, b⟩; cases b <;> rfl
    exact heq ▸ hl
  have hex_pair : ∀ (l : Fin K) (hl : isIJEdge i j (boundaryTuple MS.toLabelSystem D f l) = true),
      ∃ l' : Fin K,
        let b : IH := ⟨legHalfEdge D l, hleg_to_IH l hl⟩
        let k := natFind (hreach_exists b ((hsv_fixed_iff b).mpr ⟨l, portOf_legHalfEdge D l⟩))
        portOf D.edges (u b k).val = Port.leg l' ∧ l' ≠ l ∧
        isIJEdge i j (boundaryTuple MS.toLabelSystem D f l') = true := by
    intro l hl
    let b : IH := ⟨legHalfEdge D l, hleg_to_IH l hl⟩
    have hbfix : swapVert b = b := (hsv_fixed_iff b).mpr ⟨l, portOf_legHalfEdge D l⟩
    let k := natFind (hreach_exists b hbfix)
    have hcfix : swapVert (u b k) = u b k := natFind_spec (hreach_exists b hbfix)
    have hmin : ∀ m < k, swapVert (u b m) ≠ u b m := fun m hm => natFind_min (hreach_exists b hbfix) hm
    rcases (hsv_fixed_iff (u b k)).mp hcfix with ⟨l', hl'⟩
    have hne_IH := hfirst_ne b k hbfix hcfix hmin
    have hne_l : l' ≠ l := by
      intro heq; subst heq
      exact hne_IH (Subtype.ext (eq_legHalfEdge_of_portOf D l' (u b k).val hl'))
    have hl'_ij : isIJEdge i j (boundaryTuple MS.toLabelSystem D f l') = true := by
      have heq_lh := eq_legHalfEdge_of_portOf D l' (u b k).val hl'
      unfold boundaryTuple boundaryLabel
      have : halfLabel MS.toLabelSystem f (legHalfEdge D l') = f (legHalfEdge D l').1 := by
        rcases legHalfEdge D l' with ⟨e, b'⟩; cases b' <;> rfl
      rw [this, ← heq_lh]; exact (u b k).property
    exact ⟨l', hl', hne_l, hl'_ij⟩
  let pair : Fin K → Fin K := fun l =>
    if hl : isIJEdge i j (boundaryTuple MS.toLabelSystem D f l) = true
    then Classical.choose (hex_pair l hl)
    else l
  have hpair_comp : ∀ l : Fin K, isIJEdge i j (boundaryTuple MS.toLabelSystem D f l) = true →
      SameIJComp D f i j (legEdge D l) (legEdge D (pair l)) := by
    intro l hl
    dsimp only [pair]; simp only [hl, ↓reduceDIte]
    have hspec := Classical.choose_spec (hex_pair l hl)
    let b : IH := ⟨legHalfEdge D l, hleg_to_IH l hl⟩
    let k := natFind (hreach_exists b ((hsv_fixed_iff b).mpr ⟨l, portOf_legHalfEdge D l⟩))
    have heq := eq_legHalfEdge_of_portOf D (Classical.choose (hex_pair l hl)) (u b k).val hspec.1
    change SameIJComp D f i j b.val.1 (legHalfEdge D (Classical.choose (hex_pair l hl))).1
    have hfst : (legHalfEdge D (Classical.choose (hex_pair l hl))).1 = (u b k).val.1 := (congrArg Prod.fst heq).symm
    rw [hfst]; exact hcomp_u b k
  have hpair_invol : ∀ l : Fin K, isIJEdge i j (boundaryTuple MS.toLabelSystem D f l) = true →
      pair (pair l) = l := by
    intro l hl
    have hspec1 := Classical.choose_spec (hex_pair l hl)
    have hp_eq : pair l = Classical.choose (hex_pair l hl) := by dsimp only [pair]; simp [hl]
    have hl' : isIJEdge i j (boundaryTuple MS.toLabelSystem D f (pair l)) = true := by
      rw [hp_eq]; exact hspec1.2.2
    let b : IH := ⟨legHalfEdge D l, hleg_to_IH l hl⟩
    have hbfix : swapVert b = b := (hsv_fixed_iff b).mpr ⟨l, portOf_legHalfEdge D l⟩
    let k := natFind (hreach_exists b hbfix)
    have hcfix : swapVert (u b k) = u b k := natFind_spec (hreach_exists b hbfix)
    have hmin : ∀ m < k, swapVert (u b m) ≠ u b m := fun m hm => natFind_min (hreach_exists b hbfix) hm
    let l1 := pair l
    have hspec1' : portOf D.edges (u b k).val = Port.leg l1 := by
      dsimp only [l1, pair]; simp only [hl, ↓reduceDIte]; exact hspec1.1
    let c : IH := ⟨legHalfEdge D l1, hleg_to_IH l1 hl'⟩
    have hc_eq : c = u b k := Subtype.ext (eq_legHalfEdge_of_portOf D l1 (u b k).val hspec1').symm
    have hcfix' : swapVert c = c := hc_eq ▸ hcfix
    have hmin_c : ∀ m < k, swapVert (u c m) ≠ u c m := by
      intro m hm hfix
      rw [hc_eq, hrev b k m (by omega) hcfix] at hfix
      cases hm_case : k - m with
      | zero => omega
      | succ r =>
        -- `swapVert (swapEdge (u b (r + 1))) = swapEdge (u b (r + 1))`
        -- `swapEdge (u b (r + 1)) = swapVert (u b r)`. So `u b r = swapVert (u b r)`.
        rw [hm_case] at hfix
        have heq_sv : swapEdge (u b (r + 1)) = swapVert (u b r) := by
          change swapEdge (swapEdge (swapVert (u b r))) = swapVert (u b r)
          exact hswap_invol _
        rw [heq_sv, hsv_invol] at hfix
        exact hmin r (by omega) hfix.symm
    have hreach_c : swapVert (u c k) = u c k := by
      rw [hc_eq, hrev b k k (Nat.le_refl k) hcfix, Nat.sub_self]
      have h0 : swapEdge (u b 0) = b := hswap_invol b
      rw [h0]; exact hbfix
    have hk_eq : natFind (hreach_exists c hcfix') = k := by
      apply Nat.le_antisymm
      · exact natFind_min' (hreach_exists c hcfix') hreach_c
      · exact Classical.byContradiction fun hlt =>
          hmin_c _ (by omega) (natFind_spec (hreach_exists c hcfix'))
    have hspec2 := Classical.choose_spec (hex_pair l1 hl')
    have hck_b : u c k = b := by
      rw [hc_eq, hrev b k k (Nat.le_refl k) hcfix, Nat.sub_self]
      change swapEdge (swapEdge b) = b; exact hswap_invol b
    dsimp only [pair]; rw [dite_eq_left hl']
    have hp2 : portOf D.edges (u c k).val = Port.leg (Classical.choose (hex_pair l1 hl')) := by
      have hstep : ∀ (m : Nat), m = k →
          portOf D.edges (u c m).val = Port.leg (Classical.choose (hex_pair l1 hl')) →
          portOf D.edges (u c k).val = Port.leg (Classical.choose (hex_pair l1 hl')) := by
        intro m hm h; subst hm; exact h
      exact hstep _ hk_eq hspec2.1
    rw [hck_b] at hp2
    have := portOf_legHalfEdge D l
    change portOf D.edges b.val = Port.leg l at this
    rw [this] at hp2
    exact (Port.leg.inj hp2).symm
  refine ⟨pair, ⟨?_, ?_⟩, ?_⟩
  · intro l hl
    have hspec := Classical.choose_spec (hex_pair l hl)
    have hp_eq : pair l = Classical.choose (hex_pair l hl) := by dsimp only [pair]; rw [dite_eq_left hl]
    refine ⟨?_, ?_, hpair_invol l hl⟩
    · rw [hp_eq]; exact hspec.2.2
    · rw [hp_eq]; exact hspec.2.1
  · intro l hl; dsimp only [pair]; rw [dite_eq_right (by rw [hl]; decide)]
  · intro L hL
    -- Define `W e = true` iff `e` is in the `{i, j}`-component of some `{i, j}`-leg `l` with `L l = true`.
    let P : Fin D.numEdges → Prop := fun e =>
      ∃ l : Fin K, isIJEdge i j (boundaryTuple MS.toLabelSystem D f l) = true ∧
        L l = true ∧ SameIJComp D f i j (legEdge D l) e
    have hP_closed : ∀ e₁ e₂, SameIJComp D f i j e₁ e₂ → (P e₁ ↔ P e₂) := by
      intro e₁ e₂ hc
      constructor
      · rintro ⟨l, hl, hLl, h1⟩; exact ⟨l, hl, hLl, sameIJComp_trans D f i j h1 hc⟩
      · rintro ⟨l, hl, hLl, h2⟩; exact ⟨l, hl, hLl, sameIJComp_trans D f i j h2 (sameIJComp_symm D f i j hc)⟩
    classical
    refine ⟨fun e => decide (P e), isKempeClosed_of_comp D f i j P hP_closed, ?_⟩
    intro l hl
    suffices hs : P (legEdge D l) ↔ L l = true by
      dsimp only
      cases hLl : L l
      · exact decide_eq_false (by rw [hs, hLl]; decide)
      · exact decide_eq_true (by rw [hs, hLl])
    constructor
    · rintro ⟨l₀, hl₀, hLl₀, hcomp⟩
      -- Every leg `l` in `l₀`'s component is either `l₀` or `pair l₀`.
      let b : IH := ⟨legHalfEdge D l₀, hleg_to_IH l₀ hl₀⟩
      have hbfix : swapVert b = b := (hsv_fixed_iff b).mpr ⟨l₀, portOf_legHalfEdge D l₀⟩
      let k := natFind (hreach_exists b hbfix)
      have hcfix : swapVert (u b k) = u b k := natFind_spec (hreach_exists b hbfix)
      have hmin : ∀ m < k, swapVert (u b m) ≠ u b m := fun m hm => natFind_min (hreach_exists b hbfix) hm
      let x : IH := ⟨legHalfEdge D l, hleg_to_IH l hl⟩
      have hx_res := hcomp_eq_exit b k hbfix hcfix hmin x hcomp
      have hl_cases : l = l₀ ∨ l = pair l₀ := by
        rcases hx_res with ⟨m, hm, hxm | hxm⟩ | hxb
        · by_cases hmk : m = k
          · subst hmk
            have hspec := Classical.choose_spec (hex_pair l₀ hl₀)
            have hp1 : portOf D.edges (u b k).val = Port.leg (pair l₀) := by
              dsimp only [pair]; simp only [hl₀, ↓reduceDIte]; exact hspec.1
            have hp2 : portOf D.edges (u b k).val = Port.leg l := by
              rw [← hxm]; exact portOf_legHalfEdge D l
            rw [hp1] at hp2; exact Or.inr (Port.leg.inj hp2).symm
          · have hp : portOf D.edges (u b m).val = Port.leg l := by
              rw [← hxm]; exact portOf_legHalfEdge D l
            exact False.elim (hmin m (by omega) ((hsv_fixed_iff (u b m)).mpr ⟨l, hp⟩))
        · cases m with
          | zero =>
            have hxb' : x = b := hxm.trans (hswap_invol b)
            have hp : portOf D.edges x.val = Port.leg l := portOf_legHalfEdge D l
            rw [hxb'] at hp; rw [portOf_legHalfEdge] at hp
            exact Or.inl (Port.leg.inj hp).symm
          | succ m' =>
            -- `x = swapEdge (u b (m' + 1)) = swapVert (u b m')`, so `u b m'` is a fixed point.
            have hx_sv : x = swapVert (u b m') := by
              rw [hxm]
              change swapEdge (swapEdge (swapVert (u b m'))) = swapVert (u b m')
              exact hswap_invol _
            have hx_fix : swapVert x = x := (hsv_fixed_iff x).mpr ⟨l, portOf_legHalfEdge D l⟩
            rw [hx_sv, hsv_invol] at hx_fix
            have hx_ub : u b m' = swapVert (u b m') := hx_fix
            exact False.elim (hmin m' (by omega) hx_ub.symm)
        · have hp : portOf D.edges x.val = Port.leg l := portOf_legHalfEdge D l
          rw [hxb] at hp; rw [portOf_legHalfEdge] at hp
          exact Or.inl (Port.leg.inj hp).symm
      rcases hl_cases with rfl | rfl
      · exact hLl₀
      · rw [hL l₀, hLl₀]
    · intro hLl
      exact ⟨l, hl, hLl, SameIJComp.refl _⟩

/-- **L6: Kempe strengthening theorem**.
    If `G = joinAll C D` (i.e., `GluedHasLabelling MS.toLabelSystem C D`) has NO valid labelling,
    then for EVERY valid labelling `f` of `D`, its boundary tuple `t` lies in the Kempe closure
    `K = KempeClosure MS (fun u => ParityAdmissible MS u ∧ ¬ Rel MS.toLabelSystem C u)`. -/
theorem kempe_sound (MS : MatchingSystem) {V₁ V₂ K : Nat}
    (C : Multipole V₁ K) (D : Multipole V₂ K)
    (hno : ¬ GluedHasLabelling MS.toLabelSystem C D) :
    ∀ (t : Fin K → Nat), Rel MS.toLabelSystem D t →
      KempeClosure MS (fun u => ParityAdmissible MS u ∧ ¬ Rel MS.toLabelSystem C u) t := by
  let S₀ : (Fin K → Nat) → Prop := fun u => ParityAdmissible MS u ∧ ¬ Rel MS.toLabelSystem C u
  have hmem_S0 : ∀ u, Rel MS.toLabelSystem D u → S₀ u := by
    intro u hu
    refine ⟨parityAdmissible_of_rel MS D hu, ?_⟩
    intro hC
    exact hno ⟨u, hC, by simpa [MatchingSystem.toLabelSystem] using hu⟩
  intro t ht m
  induction m generalizing t with
  | zero => exact hmem_S0 t ht
  | succ m ih =>
    refine ⟨ih t ht, ?_⟩
    intro i j hi hj hij
    rcases ht with ⟨f, hf, rfl⟩
    rcases ij_partner_involution MS D hf hi hj with ⟨pair, hpair, hWex⟩
    refine ⟨pair, hpair, ?_⟩
    intro L hL
    rcases hWex L hL with ⟨W, hW, hWleg⟩
    have hf' := kempe_swap_valid MS D hf hi hj hW
    have hbdry : boundaryTuple MS.toLabelSystem D (applyKempeSwap i j W f) =
        swapTupleOn i j L (boundaryTuple MS.toLabelSystem D f) := by
      funext l
      unfold boundaryTuple boundaryLabel swapTupleOn
      have hl : ∀ (g : Fin D.numEdges → Nat),
          halfLabel MS.toLabelSystem g (legHalfEdge D l) = g (legEdge D l) := by
        intro g; unfold legEdge; rcases legHalfEdge D l with ⟨e, b⟩; cases b <;> rfl
      have hbf_eq : boundaryTuple MS.toLabelSystem D f l = f (legEdge D l) := hl f
      rw [hl (applyKempeSwap i j W f)]
      dsimp only [applyKempeSwap]
      change (if W (legEdge D l) = true then swapBits i j (f (legEdge D l)) else f (legEdge D l)) =
             (if L l = true then swapBits i j (boundaryTuple MS.toLabelSystem D f l) else boundaryTuple MS.toLabelSystem D f l)
      rw [hbf_eq]
      have hbf_eq : boundaryTuple MS.toLabelSystem D f l = f (legEdge D l) := hl f
      by_cases hij_l : isIJEdge i j (boundaryTuple MS.toLabelSystem D f l) = true
      · rw [hWleg l hij_l]
      · have hnot : isIJEdge i j (f (legEdge D l)) = false := by
          rw [hbf_eq] at hij_l
          cases h : isIJEdge i j (f (legEdge D l)) <;> simp_all
        rw [swapBits_eq_self_of_not_isIJ hnot]
        split <;> split <;> rfl
    have hrel' : Rel MS.toLabelSystem D (swapTupleOn i j L (boundaryTuple MS.toLabelSystem D f)) :=
      ⟨applyKempeSwap i j W f, hf', hbdry⟩
    exact ih _ hrel'

/-- **L6 Corollary 1**: if `K` is empty, `C` is reducible outright (no `D` has any valid labelling
    when `G = C ∪_K D` has none). -/
theorem kempe_empty_reducible (MS : MatchingSystem) {V₁ V₂ K : Nat}
    (C : Multipole V₁ K) (D : Multipole V₂ K)
    (hno : ¬ GluedHasLabelling MS.toLabelSystem C D)
    (hempty : ∀ t, ¬ KempeClosure MS (fun u => ParityAdmissible MS u ∧ ¬ Rel MS.toLabelSystem C u) t) :
    ¬ HasLabelling MS.toLabelSystem D := by
  rw [hasLabelling_iff_rel_nonempty]
  rintro ⟨t, ht⟩
  exact hempty t (kempe_sound MS C D hno t ht)

/-- **L6 Corollary 2**: if `K` is disjoint from `R(C')`, then `C` reduces to `C'`. -/
theorem kempe_disjoint_reduces (MS : MatchingSystem) {V₁ V₂ V₃ K : Nat}
    (C' : Multipole V₁ K) (C : Multipole V₂ K) (D : Multipole V₃ K)
    (hno : ¬ GluedHasLabelling MS.toLabelSystem C D)
    (hdisj : ∀ t, KempeClosure MS (fun u => ParityAdmissible MS u ∧ ¬ Rel MS.toLabelSystem C u) t →
      ¬ Rel MS.toLabelSystem C' t) :
    ¬ GluedHasLabelling MS.toLabelSystem C' D := by
  rintro ⟨t, htC', htD⟩
  have htD' : Rel MS.toLabelSystem D t := by simpa [MatchingSystem.toLabelSystem] using htD
  exact hdisj t (kempe_sound MS C D hno t htD') htC'

/-! ## L5: Petersen Graph is NOT 4-Coverable (#57) -/

/-- The 15 edges of the Petersen graph on vertices `Fin 10`:
    * `0..4`: outer 5-cycle `0-1, 1-2, 2-3, 3-4, 4-0`
    * `5..9`: spokes `0-5, 1-6, 2-7, 3-8, 4-9`
    * `10..14`: inner pentagram `5-7, 6-8, 7-9, 8-5, 9-6`. -/
def petersenEnds (e : Fin 15) : Fin 10 × Fin 10 :=
  match e.val with
  | 0  => (0, 1) | 1  => (1, 2) | 2  => (2, 3) | 3  => (3, 4) | 4  => (4, 0)
  | 5  => (0, 5) | 6  => (1, 6) | 7  => (2, 7) | 8  => (3, 8) | 9  => (4, 9)
  | 10 => (5, 7) | 11 => (6, 8) | 12 => (7, 9) | 13 => (8, 5) | _  => (9, 6)

/-- Petersen graph as a closed cubic multipole (`V = 10`, `K = 0`, `E = 15`). -/
def petersenMultipole : Multipole 10 0 where
  numEdges := 15
  edges e := (Port.vert (petersenEnds e).1, Port.vert (petersenEnds e).2)
  leg_deg_one l := l.elim0
  vert_deg_three v := by
    have h : (List.finRange 10).all (fun u =>
        (halfEdgesAt (fun e : Fin 15 => (Port.vert (K := 0) (petersenEnds e).1, Port.vert (K := 0) (petersenEnds e).2))
          (Port.vert (K := 0) u)).length == 3) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) v (List.mem_finRange v))

/-- A subset of edges of Petersen (represented as a bitmask `< 2 ^ 15`) is a perfect matching
    if every vertex `v : Fin 10` is incident to exactly 1 edge in the mask. -/
def isPetersenPM (mask : Nat) : Bool :=
  mask < 2 ^ 15 &&
  (List.finRange 10).all fun v =>
    (sumList (List.finRange 15) fun e =>
      if mask.testBit e.val && ((petersenEnds e).1 == v || (petersenEnds e).2 == v)
      then 1 else 0) == 1

/-- The 6 perfect matchings of the Petersen graph as 15-bit masks:
    * `0`: all 5 spokes `{5,6,7,8,9}`
    * `1..5`: spoke `k` (`k = 0..4`) plus the unique PMs of the remaining outer and inner `P₄`s. -/
def petersenPMMask (idx : Fin 6) : Nat :=
  match idx.val with
  | 0 => 992   -- spokes {5,6,7,8,9}
  | 1 => 6186  -- {5,1,3,11,12}
  | 2 => 12372 -- {6,2,4,12,13}
  | 3 => 24713 -- {7,3,0,13,14}
  | 4 => 17682 -- {8,4,1,14,10}
  | _ => 3589  -- {9,0,2,10,11}

def petersenPMs : List Nat := (List.finRange 6).map petersenPMMask

theorem petersenPM_valid (i : Fin 6) : isPetersenPM (petersenPMMask i) = true := by
  have h : (List.finRange 6).all (fun j => isPetersenPM (petersenPMMask j)) = true := by decide
  exact (List.all_eq_true.mp h) i (List.mem_finRange i)

theorem petersenPM_size (i : Fin 6) : bitCount 15 (petersenPMMask i) = 5 := by
  have h : (List.finRange 6).all (fun j => bitCount 15 (petersenPMMask j) == 5) = true := by decide
  exact eq_of_beq ((List.all_eq_true.mp h) i (List.mem_finRange i))

/-- Any two **distinct** perfect matchings of Petersen share **exactly 1 edge**. -/
private def petersenInterRow (a : Fin 6) : Bool :=
  (List.finRange 6).all fun b =>
    (a == b) || (bitCount 15 (petersenPMMask a &&& petersenPMMask b) == 1)

theorem petersenPM_inter_one (i j : Fin 6) (hne : i ≠ j) :
    bitCount 15 (petersenPMMask i &&& petersenPMMask j) = 1 := by
  have hi : petersenInterRow i = true :=
    match i with
    | ⟨0, _⟩ => (by decide : petersenInterRow 0 = true)
    | ⟨1, _⟩ => (by decide : petersenInterRow 1 = true)
    | ⟨2, _⟩ => (by decide : petersenInterRow 2 = true)
    | ⟨3, _⟩ => (by decide : petersenInterRow 3 = true)
    | ⟨4, _⟩ => (by decide : petersenInterRow 4 = true)
    | ⟨5, _⟩ => (by decide : petersenInterRow 5 = true)
  have hj := (List.all_eq_true.mp hi) j (List.mem_finRange j)
  simp only [Bool.or_eq_true, beq_iff_eq] at hj
  exact hj.resolve_left hne

/-- Any two perfect matchings of Petersen (equal or distinct) share at least 1 edge. -/
theorem petersenPM_inter_pos (i j : Fin 6) :
    1 ≤ bitCount 15 (petersenPMMask i &&& petersenPMMask j) := by
  by_cases h : i = j
  · subst h; rw [Nat.and_self, petersenPM_size]; omega
  · rw [petersenPM_inter_one i j h]; exact Nat.le_refl 1

/-- Helper: pure linear-arithmetic classification of the 6 spoke patterns of Petersen PMs
    (takes plain `Nat`s so `omega` never touches `testBit` or `Nat.shiftLeft`). -/
private theorem petersenSpokes_unique
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Nat)
    (h01 : b5 = 0 ∨ b5 = 1) (h02 : b6 = 0 ∨ b6 = 1) (h03 : b7 = 0 ∨ b7 = 1)
    (h04 : b8 = 0 ∨ b8 = 1) (h05 : b9 = 0 ∨ b9 = 1)
    (hv0 : b0 + b4 + b5 = 1) (hv1 : b0 + b1 + b6 = 1) (hv2 : b1 + b2 + b7 = 1)
    (hv3 : b2 + b3 + b8 = 1) (hv4 : b3 + b4 + b9 = 1)
    (hv5 : b5 + b10 + b13 = 1) (hv6 : b6 + b11 + b14 = 1) (hv7 : b7 + b10 + b12 = 1)
    (hv8 : b8 + b11 + b13 = 1) (hv9 : b9 + b12 + b14 = 1) :
    (b5 = 1 ∧ b6 = 1 ∧ b7 = 1 ∧ b8 = 1 ∧ b9 = 1) ∨
    (b5 = 1 ∧ b6 = 0 ∧ b7 = 0 ∧ b8 = 0 ∧ b9 = 0) ∨
    (b5 = 0 ∧ b6 = 1 ∧ b7 = 0 ∧ b8 = 0 ∧ b9 = 0) ∨
    (b5 = 0 ∧ b6 = 0 ∧ b7 = 1 ∧ b8 = 0 ∧ b9 = 0) ∨
    (b5 = 0 ∧ b6 = 0 ∧ b7 = 0 ∧ b8 = 1 ∧ b9 = 0) ∨
    (b5 = 0 ∧ b6 = 0 ∧ b7 = 0 ∧ b8 = 0 ∧ b9 = 1) := by
  rcases h01 with h5 | h5 <;> rcases h02 with h6 | h6 <;> rcases h03 with h7 | h7 <;>
    rcases h04 with h8 | h8 <;> rcases h05 with h9 | h9 <;>
    first
    | exact Or.inl ⟨h5, h6, h7, h8, h9⟩
    | exact Or.inr (Or.inl ⟨h5, h6, h7, h8, h9⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨h5, h6, h7, h8, h9⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, h6, h7, h8, h9⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, h6, h7, h8, h9⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, h6, h7, h8, h9⟩))))
    | omega

/-- Helper: given plain `Nat`s solving Petersen's 10 degree equations and matching a spoke pattern,
    all 10 non-spoke variables are uniquely determined. -/
private theorem petersenNonSpokes_eq
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : Nat)
    (hv0 : b0 + b4 + b5 = 1) (hv1 : b0 + b1 + b6 = 1) (hv2 : b1 + b2 + b7 = 1)
    (hv3 : b2 + b3 + b8 = 1) (hv4 : b3 + b4 + b9 = 1)
    (hv5 : b5 + b10 + b13 = 1) (hv6 : b6 + b11 + b14 = 1) (hv7 : b7 + b10 + b12 = 1)
    (hv8 : b8 + b11 + b13 = 1) (hv9 : b9 + b12 + b14 = 1)
    (cw0 : c0 + c4 + c5 = 1) (cw1 : c0 + c1 + c6 = 1) (cw2 : c1 + c2 + c7 = 1)
    (cw3 : c2 + c3 + c8 = 1) (cw4 : c3 + c4 + c9 = 1)
    (cw5 : c5 + c10 + c13 = 1) (cw6 : c6 + c11 + c14 = 1) (cw7 : c7 + c10 + c12 = 1)
    (cw8 : c8 + c11 + c13 = 1) (cw9 : c9 + c12 + c14 = 1)
    (h5 : b5 = c5) (h6 : b6 = c6) (h7 : b7 = c7) (h8 : b8 = c8) (h9 : b9 = c9) :
    b0 = c0 ∧ b1 = c1 ∧ b2 = c2 ∧ b3 = c3 ∧ b4 = c4 ∧
    b10 = c10 ∧ b11 = c11 ∧ b12 = c12 ∧ b13 = c13 ∧ b14 = c14 := by
  omega

private theorem petersenPMMask_lt (idx : Fin 6) : petersenPMMask idx < 2 ^ 15 := by
  have h : (List.finRange 6).all (fun j => decide (petersenPMMask j < 2 ^ 15)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) idx (List.mem_finRange idx))

private theorem petersenPMMask_bits0 :
    (0 = (if (petersenPMMask 0).testBit 0 then 1 else 0) ∧
     0 = (if (petersenPMMask 0).testBit 1 then 1 else 0) ∧
     0 = (if (petersenPMMask 0).testBit 2 then 1 else 0) ∧
     0 = (if (petersenPMMask 0).testBit 3 then 1 else 0) ∧
     0 = (if (petersenPMMask 0).testBit 4 then 1 else 0) ∧
     1 = (if (petersenPMMask 0).testBit 5 then 1 else 0) ∧
     1 = (if (petersenPMMask 0).testBit 6 then 1 else 0) ∧
     1 = (if (petersenPMMask 0).testBit 7 then 1 else 0) ∧
     1 = (if (petersenPMMask 0).testBit 8 then 1 else 0) ∧
     1 = (if (petersenPMMask 0).testBit 9 then 1 else 0) ∧
     0 = (if (petersenPMMask 0).testBit 10 then 1 else 0) ∧
     0 = (if (petersenPMMask 0).testBit 11 then 1 else 0) ∧
     0 = (if (petersenPMMask 0).testBit 12 then 1 else 0) ∧
     0 = (if (petersenPMMask 0).testBit 13 then 1 else 0) ∧
     0 = (if (petersenPMMask 0).testBit 14 then 1 else 0)) := by decide

private theorem petersenPMMask_bits1 :
    (0 = (if (petersenPMMask 1).testBit 0 then 1 else 0) ∧
     1 = (if (petersenPMMask 1).testBit 1 then 1 else 0) ∧
     0 = (if (petersenPMMask 1).testBit 2 then 1 else 0) ∧
     1 = (if (petersenPMMask 1).testBit 3 then 1 else 0) ∧
     0 = (if (petersenPMMask 1).testBit 4 then 1 else 0) ∧
     1 = (if (petersenPMMask 1).testBit 5 then 1 else 0) ∧
     0 = (if (petersenPMMask 1).testBit 6 then 1 else 0) ∧
     0 = (if (petersenPMMask 1).testBit 7 then 1 else 0) ∧
     0 = (if (petersenPMMask 1).testBit 8 then 1 else 0) ∧
     0 = (if (petersenPMMask 1).testBit 9 then 1 else 0) ∧
     0 = (if (petersenPMMask 1).testBit 10 then 1 else 0) ∧
     1 = (if (petersenPMMask 1).testBit 11 then 1 else 0) ∧
     1 = (if (petersenPMMask 1).testBit 12 then 1 else 0) ∧
     0 = (if (petersenPMMask 1).testBit 13 then 1 else 0) ∧
     0 = (if (petersenPMMask 1).testBit 14 then 1 else 0)) := by decide

private theorem petersenPMMask_bits2 :
    (0 = (if (petersenPMMask 2).testBit 0 then 1 else 0) ∧
     0 = (if (petersenPMMask 2).testBit 1 then 1 else 0) ∧
     1 = (if (petersenPMMask 2).testBit 2 then 1 else 0) ∧
     0 = (if (petersenPMMask 2).testBit 3 then 1 else 0) ∧
     1 = (if (petersenPMMask 2).testBit 4 then 1 else 0) ∧
     0 = (if (petersenPMMask 2).testBit 5 then 1 else 0) ∧
     1 = (if (petersenPMMask 2).testBit 6 then 1 else 0) ∧
     0 = (if (petersenPMMask 2).testBit 7 then 1 else 0) ∧
     0 = (if (petersenPMMask 2).testBit 8 then 1 else 0) ∧
     0 = (if (petersenPMMask 2).testBit 9 then 1 else 0) ∧
     0 = (if (petersenPMMask 2).testBit 10 then 1 else 0) ∧
     0 = (if (petersenPMMask 2).testBit 11 then 1 else 0) ∧
     1 = (if (petersenPMMask 2).testBit 12 then 1 else 0) ∧
     1 = (if (petersenPMMask 2).testBit 13 then 1 else 0) ∧
     0 = (if (petersenPMMask 2).testBit 14 then 1 else 0)) := by decide

private theorem petersenPMMask_bits3 :
    (1 = (if (petersenPMMask 3).testBit 0 then 1 else 0) ∧
     0 = (if (petersenPMMask 3).testBit 1 then 1 else 0) ∧
     0 = (if (petersenPMMask 3).testBit 2 then 1 else 0) ∧
     1 = (if (petersenPMMask 3).testBit 3 then 1 else 0) ∧
     0 = (if (petersenPMMask 3).testBit 4 then 1 else 0) ∧
     0 = (if (petersenPMMask 3).testBit 5 then 1 else 0) ∧
     0 = (if (petersenPMMask 3).testBit 6 then 1 else 0) ∧
     1 = (if (petersenPMMask 3).testBit 7 then 1 else 0) ∧
     0 = (if (petersenPMMask 3).testBit 8 then 1 else 0) ∧
     0 = (if (petersenPMMask 3).testBit 9 then 1 else 0) ∧
     0 = (if (petersenPMMask 3).testBit 10 then 1 else 0) ∧
     0 = (if (petersenPMMask 3).testBit 11 then 1 else 0) ∧
     0 = (if (petersenPMMask 3).testBit 12 then 1 else 0) ∧
     1 = (if (petersenPMMask 3).testBit 13 then 1 else 0) ∧
     1 = (if (petersenPMMask 3).testBit 14 then 1 else 0)) := by decide

private theorem petersenPMMask_bits4 :
    (0 = (if (petersenPMMask 4).testBit 0 then 1 else 0) ∧
     1 = (if (petersenPMMask 4).testBit 1 then 1 else 0) ∧
     0 = (if (petersenPMMask 4).testBit 2 then 1 else 0) ∧
     0 = (if (petersenPMMask 4).testBit 3 then 1 else 0) ∧
     1 = (if (petersenPMMask 4).testBit 4 then 1 else 0) ∧
     0 = (if (petersenPMMask 4).testBit 5 then 1 else 0) ∧
     0 = (if (petersenPMMask 4).testBit 6 then 1 else 0) ∧
     0 = (if (petersenPMMask 4).testBit 7 then 1 else 0) ∧
     1 = (if (petersenPMMask 4).testBit 8 then 1 else 0) ∧
     0 = (if (petersenPMMask 4).testBit 9 then 1 else 0) ∧
     1 = (if (petersenPMMask 4).testBit 10 then 1 else 0) ∧
     0 = (if (petersenPMMask 4).testBit 11 then 1 else 0) ∧
     0 = (if (petersenPMMask 4).testBit 12 then 1 else 0) ∧
     0 = (if (petersenPMMask 4).testBit 13 then 1 else 0) ∧
     1 = (if (petersenPMMask 4).testBit 14 then 1 else 0)) := by decide

private theorem petersenPMMask_bits5 :
    (1 = (if (petersenPMMask 5).testBit 0 then 1 else 0) ∧
     0 = (if (petersenPMMask 5).testBit 1 then 1 else 0) ∧
     1 = (if (petersenPMMask 5).testBit 2 then 1 else 0) ∧
     0 = (if (petersenPMMask 5).testBit 3 then 1 else 0) ∧
     0 = (if (petersenPMMask 5).testBit 4 then 1 else 0) ∧
     0 = (if (petersenPMMask 5).testBit 5 then 1 else 0) ∧
     0 = (if (petersenPMMask 5).testBit 6 then 1 else 0) ∧
     0 = (if (petersenPMMask 5).testBit 7 then 1 else 0) ∧
     0 = (if (petersenPMMask 5).testBit 8 then 1 else 0) ∧
     1 = (if (petersenPMMask 5).testBit 9 then 1 else 0) ∧
     1 = (if (petersenPMMask 5).testBit 10 then 1 else 0) ∧
     1 = (if (petersenPMMask 5).testBit 11 then 1 else 0) ∧
     0 = (if (petersenPMMask 5).testBit 12 then 1 else 0) ∧
     0 = (if (petersenPMMask 5).testBit 13 then 1 else 0) ∧
     0 = (if (petersenPMMask 5).testBit 14 then 1 else 0)) := by decide

private theorem petersen_inc_0 (e : Fin 15) : ((petersenEnds e).1 == 0 || (petersenEnds e).2 == 0) = (e == 0 || e == 4 || e == 5) :=
  eq_of_beq ((List.all_eq_true.mp (by decide : (List.finRange 15).all (fun x => ((petersenEnds x).1 == 0 || (petersenEnds x).2 == 0) == (x == 0 || x == 4 || x == 5)) = true)) e (List.mem_finRange e))
private theorem petersen_inc_1 (e : Fin 15) : ((petersenEnds e).1 == 1 || (petersenEnds e).2 == 1) = (e == 0 || e == 1 || e == 6) :=
  eq_of_beq ((List.all_eq_true.mp (by decide : (List.finRange 15).all (fun x => ((petersenEnds x).1 == 1 || (petersenEnds x).2 == 1) == (x == 0 || x == 1 || x == 6)) = true)) e (List.mem_finRange e))
private theorem petersen_inc_2 (e : Fin 15) : ((petersenEnds e).1 == 2 || (petersenEnds e).2 == 2) = (e == 1 || e == 2 || e == 7) :=
  eq_of_beq ((List.all_eq_true.mp (by decide : (List.finRange 15).all (fun x => ((petersenEnds x).1 == 2 || (petersenEnds x).2 == 2) == (x == 1 || x == 2 || x == 7)) = true)) e (List.mem_finRange e))
private theorem petersen_inc_3 (e : Fin 15) : ((petersenEnds e).1 == 3 || (petersenEnds e).2 == 3) = (e == 2 || e == 3 || e == 8) :=
  eq_of_beq ((List.all_eq_true.mp (by decide : (List.finRange 15).all (fun x => ((petersenEnds x).1 == 3 || (petersenEnds x).2 == 3) == (x == 2 || x == 3 || x == 8)) = true)) e (List.mem_finRange e))
private theorem petersen_inc_4 (e : Fin 15) : ((petersenEnds e).1 == 4 || (petersenEnds e).2 == 4) = (e == 3 || e == 4 || e == 9) :=
  eq_of_beq ((List.all_eq_true.mp (by decide : (List.finRange 15).all (fun x => ((petersenEnds x).1 == 4 || (petersenEnds x).2 == 4) == (x == 3 || x == 4 || x == 9)) = true)) e (List.mem_finRange e))
private theorem petersen_inc_5 (e : Fin 15) : ((petersenEnds e).1 == 5 || (petersenEnds e).2 == 5) = (e == 5 || e == 10 || e == 13) :=
  eq_of_beq ((List.all_eq_true.mp (by decide : (List.finRange 15).all (fun x => ((petersenEnds x).1 == 5 || (petersenEnds x).2 == 5) == (x == 5 || x == 10 || x == 13)) = true)) e (List.mem_finRange e))
private theorem petersen_inc_6 (e : Fin 15) : ((petersenEnds e).1 == 6 || (petersenEnds e).2 == 6) = (e == 6 || e == 11 || e == 14) :=
  eq_of_beq ((List.all_eq_true.mp (by decide : (List.finRange 15).all (fun x => ((petersenEnds x).1 == 6 || (petersenEnds x).2 == 6) == (x == 6 || x == 11 || x == 14)) = true)) e (List.mem_finRange e))
private theorem petersen_inc_7 (e : Fin 15) : ((petersenEnds e).1 == 7 || (petersenEnds e).2 == 7) = (e == 7 || e == 10 || e == 12) :=
  eq_of_beq ((List.all_eq_true.mp (by decide : (List.finRange 15).all (fun x => ((petersenEnds x).1 == 7 || (petersenEnds x).2 == 7) == (x == 7 || x == 10 || x == 12)) = true)) e (List.mem_finRange e))
private theorem petersen_inc_8 (e : Fin 15) : ((petersenEnds e).1 == 8 || (petersenEnds e).2 == 8) = (e == 8 || e == 11 || e == 13) :=
  eq_of_beq ((List.all_eq_true.mp (by decide : (List.finRange 15).all (fun x => ((petersenEnds x).1 == 8 || (petersenEnds x).2 == 8) == (x == 8 || x == 11 || x == 13)) = true)) e (List.mem_finRange e))
private theorem petersen_inc_9 (e : Fin 15) : ((petersenEnds e).1 == 9 || (petersenEnds e).2 == 9) = (e == 9 || e == 12 || e == 14) :=
  eq_of_beq ((List.all_eq_true.mp (by decide : (List.finRange 15).all (fun x => ((petersenEnds x).1 == 9 || (petersenEnds x).2 == 9) == (x == 9 || x == 12 || x == 14)) = true)) e (List.mem_finRange e))

private theorem petersen_hdeg_eq (mask : Nat)
    (hdeg : ∀ v : Fin 10,
      sumList (List.finRange 15) (fun e =>
        if mask.testBit e.val && ((petersenEnds e).1 == v || (petersenEnds e).2 == v)
        then 1 else 0) = 1)
    (v : Fin 10) (e1 e2 e3 : Fin 15)
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (hmatch : ∀ e : Fin 15, ((petersenEnds e).1 == v || (petersenEnds e).2 == v) =
      (e == e1 || e == e2 || e == e3)) :
    (if mask.testBit e1.val then 1 else 0) +
    (if mask.testBit e2.val then 1 else 0) +
    (if mask.testBit e3.val then 1 else 0) = 1 := by
  let b (k : Nat) : Nat := if mask.testBit k then 1 else 0
  have hd := hdeg v
  have heq_f : ∀ e ∈ List.finRange 15,
      (if mask.testBit e.val && ((petersenEnds e).1 == v || (petersenEnds e).2 == v) then 1 else 0) =
      (if e == e1 then b e1.val else 0) + (if e == e2 then b e2.val else 0) +
      (if e == e3 then b e3.val else 0) := by
    intro e _
    rw [hmatch e]
    by_cases c1 : e = e1
    · subst c1; simp [h12, h13, b]
    · by_cases c2 : e = e2
      · subst c2; simp [c1, h23, b]
      · by_cases c3 : e = e3
        · subst c3; simp [c1, c2, b]
        · simp [c1, c2, c3]
  rw [sumList_congr heq_f, sumList_add, sumList_add] at hd
  have hsingle : ∀ (t : Fin 15), sumList (List.finRange 15) (fun e => if e == t then b t.val else 0) = b t.val := by
    intro t
    have h : ∀ (l : List (Fin 15)), l.Nodup →
        sumList l (fun e => if e == t then b t.val else 0) = if t ∈ l then b t.val else 0 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        simp only [sumList_cons, List.mem_cons]
        by_cases hx : x = t
        · subst hx
          have hnot : x ∉ xs := hnd.1
          have hrest : sumList xs (fun e => if e == x then b x.val else 0) = 0 := by
            rw [ih hnd.2, ite_eq_right hnot]
          simp only [beq_self_eq_true, ↓reduceIte, hrest, Nat.add_zero, true_or]
        · have hbx : (x == t) = false := beq_false_of_ne hx
          have h0 : (if (x == t) = true then b t.val else 0) = 0 := by rw [hbx]; simp
          rw [h0, Nat.zero_add, ih hnd.2]
          by_cases ht : t ∈ xs <;> simp [ht, Ne.symm hx]
    rw [h (List.finRange 15) (List.nodup_finRange 15)]
    simp [List.mem_finRange]
  rw [hsingle e1, hsingle e2, hsingle e3] at hd
  exact hd

/-- **Classification theorem**: Petersen has **exactly** these 6 perfect matchings. -/
theorem petersenPM_classify (mask : Nat) (hpm : isPetersenPM mask = true) :
    ∃ i : Fin 6, mask = petersenPMMask i := by
  unfold isPetersenPM at hpm
  have hpm := Bool.and_eq_true_iff.mp hpm
  have hlt : mask < 2 ^ 15 := of_decide_eq_true hpm.1
  have hdeg : ∀ v : Fin 10,
      sumList (List.finRange 15) (fun e =>
        if mask.testBit e.val && ((petersenEnds e).1 == v || (petersenEnds e).2 == v)
        then 1 else 0) = 1 :=
    fun v => eq_of_beq (List.all_eq_true.mp hpm.2 v (List.mem_finRange v))
  let b (k : Nat) : Nat := if mask.testBit k then 1 else 0
  have hb01 : ∀ k, b k = 0 ∨ b k = 1 := fun k => by dsimp [b]; cases mask.testBit k <;> simp
  have hv0 : b 0 + b 4 + b 5 = 1 := petersen_hdeg_eq mask hdeg 0 0 4 5 (by decide) (by decide) (by decide) petersen_inc_0
  have hv1 : b 0 + b 1 + b 6 = 1 := petersen_hdeg_eq mask hdeg 1 0 1 6 (by decide) (by decide) (by decide) petersen_inc_1
  have hv2 : b 1 + b 2 + b 7 = 1 := petersen_hdeg_eq mask hdeg 2 1 2 7 (by decide) (by decide) (by decide) petersen_inc_2
  have hv3 : b 2 + b 3 + b 8 = 1 := petersen_hdeg_eq mask hdeg 3 2 3 8 (by decide) (by decide) (by decide) petersen_inc_3
  have hv4 : b 3 + b 4 + b 9 = 1 := petersen_hdeg_eq mask hdeg 4 3 4 9 (by decide) (by decide) (by decide) petersen_inc_4
  have hv5 : b 5 + b 10 + b 13 = 1 := petersen_hdeg_eq mask hdeg 5 5 10 13 (by decide) (by decide) (by decide) petersen_inc_5
  have hv6 : b 6 + b 11 + b 14 = 1 := petersen_hdeg_eq mask hdeg 6 6 11 14 (by decide) (by decide) (by decide) petersen_inc_6
  have hv7 : b 7 + b 10 + b 12 = 1 := petersen_hdeg_eq mask hdeg 7 7 10 12 (by decide) (by decide) (by decide) petersen_inc_7
  have hv8 : b 8 + b 11 + b 13 = 1 := petersen_hdeg_eq mask hdeg 8 8 11 13 (by decide) (by decide) (by decide) petersen_inc_8
  have hv9 : b 9 + b 12 + b 14 = 1 := petersen_hdeg_eq mask hdeg 9 9 12 14 (by decide) (by decide) (by decide) petersen_inc_9
  have hmask_eq : ∀ (idx : Fin 6),
      (∀ k < 15, mask.testBit k = (petersenPMMask idx).testBit k) → mask = petersenPMMask idx := by
    intro idx hk
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases h15 : k < 15
    · exact hk k h15
    · rw [testBit_false_of_lt_two_pow hlt (by omega)]
      exact (testBit_false_of_lt_two_pow (petersenPMMask_lt idx) (by omega)).symm
  have hcheck : ∀ (idx : Fin 6) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : Nat),
      (c0 = (if (petersenPMMask idx).testBit 0 then 1 else 0) ∧
       c1 = (if (petersenPMMask idx).testBit 1 then 1 else 0) ∧
       c2 = (if (petersenPMMask idx).testBit 2 then 1 else 0) ∧
       c3 = (if (petersenPMMask idx).testBit 3 then 1 else 0) ∧
       c4 = (if (petersenPMMask idx).testBit 4 then 1 else 0) ∧
       c5 = (if (petersenPMMask idx).testBit 5 then 1 else 0) ∧
       c6 = (if (petersenPMMask idx).testBit 6 then 1 else 0) ∧
       c7 = (if (petersenPMMask idx).testBit 7 then 1 else 0) ∧
       c8 = (if (petersenPMMask idx).testBit 8 then 1 else 0) ∧
       c9 = (if (petersenPMMask idx).testBit 9 then 1 else 0) ∧
       c10 = (if (petersenPMMask idx).testBit 10 then 1 else 0) ∧
       c11 = (if (petersenPMMask idx).testBit 11 then 1 else 0) ∧
       c12 = (if (petersenPMMask idx).testBit 12 then 1 else 0) ∧
       c13 = (if (petersenPMMask idx).testBit 13 then 1 else 0) ∧
       c14 = (if (petersenPMMask idx).testBit 14 then 1 else 0)) →
      (c0 + c4 + c5 = 1) → (c0 + c1 + c6 = 1) → (c1 + c2 + c7 = 1) →
      (c2 + c3 + c8 = 1) → (c3 + c4 + c9 = 1) → (c5 + c10 + c13 = 1) →
      (c6 + c11 + c14 = 1) → (c7 + c10 + c12 = 1) → (c8 + c11 + c13 = 1) →
      (c9 + c12 + c14 = 1) →
      b 5 = c5 → b 6 = c6 → b 7 = c7 → b 8 = c8 → b 9 = c9 →
      mask = petersenPMMask idx := by
    intro idx c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 hc
      cw0 cw1 cw2 cw3 cw4 cw5 cw6 cw7 cw8 cw9 h5 h6 h7 h8 h9
    have hfin := petersenNonSpokes_eq
      (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (b 12) (b 13) (b 14)
      c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
      hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9
      cw0 cw1 cw2 cw3 cw4 cw5 cw6 cw7 cw8 cw9 h5 h6 h7 h8 h9
    have hbit : ∀ m, b m = (if (petersenPMMask idx).testBit m then 1 else 0) →
        mask.testBit m = (petersenPMMask idx).testBit m := by
      intro m hm; dsimp only [b] at hm
      cases h1 : mask.testBit m <;> cases h2 : (petersenPMMask idx).testBit m <;>
        simp [h1, h2] at hm ⊢
    apply hmask_eq idx; intro k hk
    match k with
    | 0  => exact hbit 0  (hfin.1.trans hc.1)
    | 1  => exact hbit 1  (hfin.2.1.trans hc.2.1)
    | 2  => exact hbit 2  (hfin.2.2.1.trans hc.2.2.1)
    | 3  => exact hbit 3  (hfin.2.2.2.1.trans hc.2.2.2.1)
    | 4  => exact hbit 4  (hfin.2.2.2.2.1.trans hc.2.2.2.2.1)
    | 5  => exact hbit 5  (h5.trans hc.2.2.2.2.2.1)
    | 6  => exact hbit 6  (h6.trans hc.2.2.2.2.2.2.1)
    | 7  => exact hbit 7  (h7.trans hc.2.2.2.2.2.2.2.1)
    | 8  => exact hbit 8  (h8.trans hc.2.2.2.2.2.2.2.2.1)
    | 9  => exact hbit 9  (h9.trans hc.2.2.2.2.2.2.2.2.2.1)
    | 10 => exact hbit 10 (hfin.2.2.2.2.2.1.trans hc.2.2.2.2.2.2.2.2.2.2.1)
    | 11 => exact hbit 11 (hfin.2.2.2.2.2.2.1.trans hc.2.2.2.2.2.2.2.2.2.2.2.1)
    | 12 => exact hbit 12 (hfin.2.2.2.2.2.2.2.1.trans hc.2.2.2.2.2.2.2.2.2.2.2.2.1)
    | 13 => exact hbit 13 (hfin.2.2.2.2.2.2.2.2.1.trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    | 14 => exact hbit 14 (hfin.2.2.2.2.2.2.2.2.2.trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    | k + 15 => omega
  have hspokes := petersenSpokes_unique
    (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (b 12) (b 13) (b 14)
    (hb01 5) (hb01 6) (hb01 7) (hb01 8) (hb01 9)
    hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9
  rcases hspokes with ⟨h5, h6, h7, h8, h9⟩ | ⟨h5, h6, h7, h8, h9⟩ |
    ⟨h5, h6, h7, h8, h9⟩ | ⟨h5, h6, h7, h8, h9⟩ |
    ⟨h5, h6, h7, h8, h9⟩ | ⟨h5, h6, h7, h8, h9⟩
  · exact ⟨0, hcheck 0 0 0 0 0 0 1 1 1 1 1 0 0 0 0 0 petersenPMMask_bits0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h5 h6 h7 h8 h9⟩
  · exact ⟨1, hcheck 1 0 1 0 1 0 1 0 0 0 0 0 1 1 0 0 petersenPMMask_bits1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h5 h6 h7 h8 h9⟩
  · exact ⟨2, hcheck 2 0 0 1 0 1 0 1 0 0 0 0 0 1 1 0 petersenPMMask_bits2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h5 h6 h7 h8 h9⟩
  · exact ⟨3, hcheck 3 1 0 0 1 0 0 0 1 0 0 0 0 0 1 1 petersenPMMask_bits3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h5 h6 h7 h8 h9⟩
  · exact ⟨4, hcheck 4 0 1 0 0 1 0 0 0 1 0 1 0 0 0 1 petersenPMMask_bits4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h5 h6 h7 h8 h9⟩
  · exact ⟨5, hcheck 5 1 0 1 0 0 0 0 0 0 1 1 1 0 0 0 petersenPMMask_bits5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h5 h6 h7 h8 h9⟩

/-- **L5 (Direct 4-PM-cover version)**: no 4 perfect matchings of Petersen (with repeats allowed)
    cover every edge with multiplicity 1 or 2. -/
theorem petersen_no_four_pm_cover (m : Fin 4 → Fin 6) :
    ¬ (∀ e : Fin 15,
        let cnt := countFin 4 (fun c => (petersenPMMask (m c)).testBit e.val)
        cnt = 1 ∨ cnt = 2) := by
  intro hcov
  -- Total incidences: each PM has 5 edges, so ∑_{c,e} = 20.
  -- Number of doubly-covered edges `d`: 15 + d = 20, so `d = 5`.
  have hsum_pm : sumList (List.finRange 4) (fun c => bitCount 15 (petersenPMMask (m c))) = 20 := by
    rw [sumList_congr (g := fun _ => 5) (fun c _ => petersenPM_size (m c))]
    decide
  have hsum_edge : sumList (List.finRange 15) (fun e => countFin 4 (fun c => (petersenPMMask (m c)).testBit e.val)) = 20 := by
    unfold countFin
    rw [sumList_swap]
    exact hsum_pm
  -- Count pairs `(c₁, c₂)` with `c₁ < c₂` that both contain edge `e`.
  let pairHit (e : Fin 15) : Nat :=
    sumList (List.finRange 4) fun c₁ =>
      sumList (List.finRange 4) fun c₂ =>
        if c₁.val < c₂.val && (petersenPMMask (m c₁)).testBit e.val && (petersenPMMask (m c₂)).testBit e.val
        then 1 else 0
  -- For EVERY edge `e`, since `cnt e ∈ {1, 2}`: `pairHit e = cnt e - 1`.
  have hpair_eq_cnt : ∀ e : Fin 15,
      pairHit e = countFin 4 (fun c => (petersenPMMask (m c)).testBit e.val) - 1 := by
    intro e
    have hc := hcov e
    dsimp only [pairHit, countFin] at hc ⊢
    simp only [List.finRange_succ, List.finRange_zero, sumList_cons] at hc ⊢
    by_cases h0 : (petersenPMMask (m 0)).testBit e.val = true <;>
    by_cases h1 : (petersenPMMask (m 1)).testBit e.val = true <;>
    by_cases h2 : (petersenPMMask (m 2)).testBit e.val = true <;>
    by_cases h3 : (petersenPMMask (m 3)).testBit e.val = true <;>
    simp_all [Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    (try decide) <;>
    (try omega)
  -- Sum `pairHit e` over all 15 edges: RHS = 20 - 15 = 5.
  have hsum_rhs : sumList (List.finRange 15) pairHit = 5 := by
    have hsplit : ∀ e ∈ List.finRange 15,
        countFin 4 (fun c => (petersenPMMask (m c)).testBit e.val) = pairHit e + 1 := by
      intro e _
      have h1 := hpair_eq_cnt e
      have h2 := hcov e
      omega
    rw [sumList_congr hsplit, sumList_add] at hsum_edge
    have hconst : sumList (List.finRange 15) (fun _ => 1) = 15 := by simp [sumList_const, List.length_finRange]
    omega
  -- Sum `pairHit e` by swapping the sum: LHS = ∑_{c₁ < c₂} |PM(m c₁) ∩ PM(m c₂)| ≥ 6 * 1 = 6.
  have hsum_lhs : 6 ≤ sumList (List.finRange 15) pairHit := by
    dsimp only [pairHit]
    rw [sumList_swap]
    have hinner : ∀ c₁ ∈ List.finRange 4,
        sumList (List.finRange 15) (fun e =>
          sumList (List.finRange 4) fun c₂ =>
            if (decide (c₁.val < c₂.val) && (petersenPMMask (m c₁)).testBit e.val &&
                (petersenPMMask (m c₂)).testBit e.val) = true then 1 else 0) =
        sumList (List.finRange 4) fun c₂ =>
          if c₁.val < c₂.val then bitCount 15 (petersenPMMask (m c₁) &&& petersenPMMask (m c₂)) else 0 := by
      intro c₁ _
      rw [sumList_swap]
      apply sumList_congr; intro c₂ _
      by_cases hlt : c₁.val < c₂.val
      · simp only [hlt, decide_true, Bool.true_and, ↓reduceIte, bitCount]
        apply sumList_congr; intro e _
        simp [Nat.testBit_and]
      · simp only [hlt, decide_false, Bool.false_and, ↓reduceIte]
        simp [sumList_const]
    rw [sumList_congr hinner]
    have hge : sumList (List.finRange 4) (fun c₁ => sumList (List.finRange 4) fun c₂ =>
        if c₁.val < c₂.val then 1 else 0) ≤
        sumList (List.finRange 4) (fun c₁ => sumList (List.finRange 4) fun c₂ =>
          if c₁.val < c₂.val then bitCount 15 (petersenPMMask (m c₁) &&& petersenPMMask (m c₂)) else 0) := by
      apply sumList_le_sumList; intro c₁ _
      apply sumList_le_sumList; intro c₂ _
      by_cases hlt : c₁.val < c₂.val
      · simp only [hlt, ↓reduceIte]; exact petersenPM_inter_pos (m c₁) (m c₂)
      · simp [hlt]
    have h6 : sumList (List.finRange 4) (fun c₁ => sumList (List.finRange 4) fun c₂ =>
        if c₁.val < c₂.val then 1 else 0) = 6 := by decide
    omega
  omega

/-- Helper: bitmask encoding of a Boolean predicate on `Fin n`. -/
def bitsOfFin (n : Nat) (p : Fin n → Bool) : Nat :=
  (List.finRange n).foldr (fun e acc => if p e then (1 <<< e.val) ||| acc else acc) 0

theorem testBit_bitsOfFin_aux {n : Nat} (p : Fin n → Bool) (l : List (Fin n)) (k : Nat) :
    (l.foldr (fun e acc => if p e then (1 <<< e.val) ||| acc else acc) 0).testBit k =
      l.any (fun e => p e && decide (k = e.val)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.any_cons]
    by_cases hp : p a = true
    · simp only [hp, ↓reduceIte, Bool.true_and, Nat.testBit_or, testBit_one_shiftLeft, ih]
    · have hf : p a = false := by cases h : p a <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or, ih]

theorem testBit_bitsOfFin {n : Nat} (p : Fin n → Bool) (e : Fin n) :
    (bitsOfFin n p).testBit e.val = p e := by
  unfold bitsOfFin
  rw [testBit_bitsOfFin_aux]
  by_cases hp : p e = true
  · rw [hp]
    apply List.any_eq_true.mpr
    exact ⟨e, List.mem_finRange e, by simp [hp]⟩
  · have hf : p e = false := by cases h : p e <;> simp_all
    rw [hf]
    apply List.any_eq_false.mpr
    intro x _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro hpx heq
    have hxe : x = e := Fin.ext heq.symm
    subst hxe; simp [hf] at hpx

theorem bitsOfFin_lt_two_pow {n : Nat} (p : Fin n → Bool) : bitsOfFin n p < 2 ^ n := by
  apply lt_two_pow_of_testBit_false
  intro k hk
  unfold bitsOfFin
  rw [testBit_bitsOfFin_aux, List.any_eq_false]
  intro e _
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro _ he
  have := e.isLt; omega

/-- **L5 (Main Theorem)**: The Petersen graph has NO valid labelling in `FourCover` (#57). -/
theorem petersen_not_fourCoverable : ¬ HasLabelling FourCover.toLabelSystem petersenMultipole := by
  rintro ⟨f, hf⟩
  let mask (c : Fin 4) : Nat := bitsOfFin 15 (fun e => (f e).testBit c.val)
  -- Each colour class `mask c` is a perfect matching of Petersen.
  have hpm : ∀ c : Fin 4, isPetersenPM (mask c) = true := by
    intro c
    unfold isPetersenPM
    refine Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (bitsOfFin_lt_two_pow _), List.all_eq_true.mpr fun v _ => beq_iff_eq.mpr ?_⟩
    rcases hf.vert_ok v with ⟨h₁, h₂, h₃, heq, hval⟩
    have hl : ∀ x : HalfEdge petersenMultipole.numEdges, halfLabel FourCover.toLabelSystem f x = f x.1 :=
      fun ⟨_, b⟩ => by cases b <;> rfl
    simp only [hl] at hval
    have ⟨hlt, _⟩ := isMatchingPartition_iff_exactOne.mp (FourCover.isMatchingPartition_of_validTriple hval)
    have hci := hlt c.val c.isLt
    -- Relate the sum over edges incident to `v` to the sum over `halfEdgesAt` (Petersen has no self-loops).
    have hnoself : ∀ e : Fin 15, (petersenEnds e).1 ≠ (petersenEnds e).2 := by
      intro e
      have h : (List.finRange 15).all (fun x => (petersenEnds x).1 != (petersenEnds x).2) = true := by decide
      exact bne_iff_ne.mp ((List.all_eq_true.mp h) e (List.mem_finRange e))
    have hsum_eq :
        sumList (List.finRange 15) (fun e =>
          if (mask c).testBit e.val && ((petersenEnds e).1 == v || (petersenEnds e).2 == v)
          then 1 else 0) =
        sumList (halfEdgesAt petersenMultipole.edges (Port.vert v)) (fun h =>
          if (f h.1).testBit c.val then 1 else 0) := by
      have hpart :
          sumList (halfEdgesAt petersenMultipole.edges (Port.vert v)) (fun h =>
            if (f h.1).testBit c.val then 1 else 0) =
          sumList (allHalfEdges 15) (fun h =>
            if portOf petersenMultipole.edges h = Port.vert v then
              (if (f h.1).testBit c.val then 1 else 0) else 0) := by
        let pred : HalfEdge 15 → Bool := fun h => decide (portOf petersenMultipole.edges h = Port.vert v)
        let wt : HalfEdge 15 → Nat := fun h => if (f h.1).testBit c.val then 1 else 0
        have hgen : ∀ (l : List (HalfEdge 15)),
            sumList (l.filter pred) wt = sumList l (fun h => if pred h = true then wt h else 0) := by
          intro l; induction l with
          | nil => rfl
          | cons x t ih =>
            by_cases hp : pred x = true
            · simp only [List.filter_cons, hp, ↓reduceIte, sumList_cons, ih]
            · have hf' : pred x = false := by cases h' : pred x <;> simp_all
              simp only [List.filter_cons, hf', Bool.false_eq_true, ↓reduceIte, sumList_cons, ih, Nat.zero_add]
        have h1 := hgen (allHalfEdges 15)
        refine h1.trans (sumList_congr fun h _ => ?_)
        by_cases hh : portOf petersenMultipole.edges h = Port.vert v
        · simp only [pred, wt, hh, decide_true, ↓reduceIte]
        · simp only [pred, hh, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hpart, sum_allHalfEdges_eq_edges]
      apply sumList_congr
      intro e _
      have hne := hnoself e
      have hmb : (mask c).testBit e.val = (f e).testBit c.val := testBit_bitsOfFin _ e
      have hite_t : ∀ (p : Prop) [Decidable p] (a : Nat), p → (if p then a else 0) = a := by
        intro p _ a hp; split
        · rfl
        · contradiction
      have hite_f : ∀ (p : Prop) [Decidable p] (a : Nat), ¬ p → (if p then a else 0) = 0 := by
        intro p _ a hp; split
        · contradiction
        · rfl
      by_cases h1 : (petersenEnds e).1 = v
      · have h2 : (petersenEnds e).2 ≠ v := fun h2' => hne (h1.trans h2'.symm)
        have hb1 : ((petersenEnds e).1 == v) = true := beq_iff_eq.mpr h1
        have hp1 : portOf petersenMultipole.edges (e, true) = Port.vert v := by
          change Port.vert (petersenEnds e).1 = Port.vert v; rw [h1]
        have hp2 : portOf petersenMultipole.edges (e, false) ≠ Port.vert v := by
          intro he; exact h2 (Port.vert.inj he)
        have hLHS : (if ((mask c).testBit e.val && ((petersenEnds e).1 == v || (petersenEnds e).2 == v)) = true then 1 else 0) =
                    (if (f e).testBit c.val = true then 1 else 0) := by
          simp only [hb1, Bool.true_or, Bool.and_true, hmb]
        have hRHS : (if portOf petersenMultipole.edges (e, true) = Port.vert v then (if (f (e, true).1).testBit c.val = true then 1 else 0) else 0) +
                    (if portOf petersenMultipole.edges (e, false) = Port.vert v then (if (f (e, false).1).testBit c.val = true then 1 else 0) else 0) =
                    (if (f e).testBit c.val = true then 1 else 0) := by
          have ht1 := hite_t (portOf petersenMultipole.edges (e, true) = Port.vert v) (if (f (e, true).1).testBit c.val = true then 1 else 0) hp1
          have hf2 := hite_f (portOf petersenMultipole.edges (e, false) = Port.vert v) (if (f (e, false).1).testBit c.val = true then 1 else 0) hp2
          exact (congr (congrArg Nat.add ht1) hf2).trans (Nat.add_zero _)
        exact hLHS.trans hRHS.symm
      · by_cases h2 : (petersenEnds e).2 = v
        · have hb2 : ((petersenEnds e).2 == v) = true := beq_iff_eq.mpr h2
          have hp1 : portOf petersenMultipole.edges (e, true) ≠ Port.vert v := by
            intro he; exact h1 (Port.vert.inj he)
          have hp2 : portOf petersenMultipole.edges (e, false) = Port.vert v := by
            change Port.vert (petersenEnds e).2 = Port.vert v; rw [h2]
          have hLHS : (if ((mask c).testBit e.val && ((petersenEnds e).1 == v || (petersenEnds e).2 == v)) = true then 1 else 0) =
                      (if (f e).testBit c.val = true then 1 else 0) := by
            simp only [hb2, Bool.or_true, Bool.and_true, hmb]
          have hRHS : (if portOf petersenMultipole.edges (e, true) = Port.vert v then (if (f (e, true).1).testBit c.val = true then 1 else 0) else 0) +
                      (if portOf petersenMultipole.edges (e, false) = Port.vert v then (if (f (e, false).1).testBit c.val = true then 1 else 0) else 0) =
                      (if (f e).testBit c.val = true then 1 else 0) := by
            have hf1 := hite_f (portOf petersenMultipole.edges (e, true) = Port.vert v) (if (f (e, true).1).testBit c.val = true then 1 else 0) hp1
            have ht2 := hite_t (portOf petersenMultipole.edges (e, false) = Port.vert v) (if (f (e, false).1).testBit c.val = true then 1 else 0) hp2
            exact (congr (congrArg Nat.add hf1) ht2).trans (Nat.zero_add _)
          exact hLHS.trans hRHS.symm
        · have hb1 : ((petersenEnds e).1 == v) = false := beq_false_of_ne h1
          have hb2 : ((petersenEnds e).2 == v) = false := beq_false_of_ne h2
          have hp1 : portOf petersenMultipole.edges (e, true) ≠ Port.vert v := by
            intro he; exact h1 (Port.vert.inj he)
          have hp2 : portOf petersenMultipole.edges (e, false) ≠ Port.vert v := by
            intro he; exact h2 (Port.vert.inj he)
          have hLHS : (if ((mask c).testBit e.val && ((petersenEnds e).1 == v || (petersenEnds e).2 == v)) = true then 1 else 0) = 0 := by
            simp only [hb1, hb2, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          have hRHS : (if portOf petersenMultipole.edges (e, true) = Port.vert v then (if (f (e, true).1).testBit c.val = true then 1 else 0) else 0) +
                      (if portOf petersenMultipole.edges (e, false) = Port.vert v then (if (f (e, false).1).testBit c.val = true then 1 else 0) else 0) = 0 := by
            have hf1 := hite_f (portOf petersenMultipole.edges (e, true) = Port.vert v) (if (f (e, true).1).testBit c.val = true then 1 else 0) hp1
            have hf2 := hite_f (portOf petersenMultipole.edges (e, false) = Port.vert v) (if (f (e, false).1).testBit c.val = true then 1 else 0) hp2
            exact (congr (congrArg Nat.add hf1) hf2).trans (Nat.add_zero 0)
          exact hLHS.trans hRHS.symm
    have hci_list : sumList [h₁, h₂, h₃] (fun h => if (f h.1).testBit c.val = true then 1 else 0) = 1 := by
      simp only [sumList_cons, sumList_nil, Nat.add_zero, ← Nat.add_assoc]; exact hci
    have hsum_heq : sumList (halfEdgesAt petersenMultipole.edges (Port.vert v))
        (fun h => if (f h.1).testBit c.val = true then 1 else 0) =
        sumList [h₁, h₂, h₃] (fun h => if (f h.1).testBit c.val = true then 1 else 0) :=
      congrArg (fun l => sumList l (fun h => if (f h.1).testBit c.val = true then 1 else 0)) heq
    exact hsum_eq.trans (hsum_heq.trans hci_list)
  -- Classify each `mask c` as one of the 6 Petersen PMs.
  let m : Fin 4 → Fin 6 := fun c => Classical.choose (petersenPM_classify (mask c) (hpm c))
  have hm_eq : ∀ c : Fin 4, petersenPMMask (m c) = mask c :=
    fun c => (Classical.choose_spec (petersenPM_classify (mask c) (hpm c))).symm
  -- Apply `petersen_no_four_pm_cover`.
  apply petersen_no_four_pm_cover m
  intro e
  have hcnt_eq : countFin 4 (fun c => (petersenPMMask (m c)).testBit e.val) = bitCount 4 (f e) := by
    unfold countFin bitCount
    apply sumList_congr; intro c _
    have hbit_eq : (petersenPMMask (m c)).testBit e.val = (f e).testBit c.val := by
      rw [hm_eq c]; exact testBit_bitsOfFin _ e
    exact congrArg (fun b => if b = true then 1 else 0) hbit_eq
  rw [hcnt_eq]
  have hmem := hf.edge_mem e
  rw [FourCover.mem_labels_iff] at hmem
  have hallow := hmem.2
  dsimp only [FourCover] at hallow
  simp only [Bool.or_eq_true, beq_iff_eq] at hallow
  exact hallow

/-! ## L7 (Finite Part): Digon, Triangle, and 4-Cycle Containments -/

private theorem halfLabel_selfDual (S : LabelSystem) (hdual : ∀ x, S.dual x = x)
    {n : Nat} (g : Fin n → Nat) (x : HalfEdge n) : halfLabel S g x = g x.1 := by
  rcases x with ⟨_, s⟩; cases s <;> simp [halfLabel, hdual]

private def digonEdges (e : Fin 4) : Port 2 2 × Port 2 2 :=
  match e.val with
  | 0 => (Port.vert 0, Port.leg 0)
  | 1 => (Port.vert 1, Port.leg 1)
  | 2 => (Port.vert 0, Port.vert 1)
  | _ => (Port.vert 0, Port.vert 1)

/-- Digon: 2 vertices joined by 2 parallel edges, with legs `0` at vertex `0` and `1` at vertex `1`. -/
def digonMultipole : Multipole 2 2 where
  numEdges := 4
  edges := digonEdges
  leg_deg_one l := by
    have h : (List.finRange 2).all (fun u => (halfEdgesAt digonEdges (Port.leg u)).length == 1) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) l (List.mem_finRange l))
  vert_deg_three v := by
    have h : (List.finRange 2).all (fun u => (halfEdgesAt digonEdges (Port.vert u)).length == 3) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) v (List.mem_finRange v))

private def straightEdges (_ : Fin 1) : Port 0 2 × Port 0 2 :=
  (Port.leg 0, Port.leg 1)

/-- Single straight edge joining leg `0` to leg `1`. -/
def straightEdgeMultipole : Multipole 0 2 where
  numEdges := 1
  edges := straightEdges
  leg_deg_one l := by
    have h : (List.finRange 2).all (fun u => (halfEdgesAt straightEdges (Port.leg u)).length == 1) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) l (List.mem_finRange l))
  vert_deg_three v := v.elim0

/-- Helper: digon contains straight edge whenever every valid label sits in some valid triple. -/
theorem digon_contains_straightEdge_of_exists (S : LabelSystem)
    (hdual : ∀ x, S.dual x = x)
    (hex : ∀ a ∈ S.labels, ∃ b c, S.validTriple a b c = true) :
    RelSubset S straightEdgeMultipole digonMultipole := by
  intro t ht
  rcases ht with ⟨f, hf, rfl⟩
  let f0 : Nat := f ⟨0, by decide⟩
  have hf0 : f0 ∈ S.labels := hf.edge_mem ⟨0, by decide⟩
  rcases hex f0 hf0 with ⟨b, c, hval⟩
  let g : Fin 4 → Nat := fun e => match e.val with
    | 0 => f0 | 1 => f0 | 2 => b | _ => c
  have hhl : ∀ x : HalfEdge 4, halfLabel S g x = g x.1 := fun ⟨_, s⟩ => by cases s <;> simp [halfLabel, hdual]
  have hd0 : halfEdgesAt digonEdges (Port.vert 0) = [((0 : Fin 4), true), ((2 : Fin 4), true), ((3 : Fin 4), true)] := by decide
  have hd1 : halfEdgesAt digonEdges (Port.vert 1) = [((1 : Fin 4), true), ((2 : Fin 4), false), ((3 : Fin 4), false)] := by decide
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro e; match e with
    | ⟨0, _⟩ => exact hf0
    | ⟨1, _⟩ => exact hf0
    | ⟨2, _⟩ => exact S.validTriple_mem2 hval
    | ⟨3, _⟩ => exact S.validTriple_mem3 hval
  · intro v; match v with
    | ⟨0, _⟩ => exact ⟨((0 : Fin 4), true), ((2 : Fin 4), true), ((3 : Fin 4), true), hd0, by
        dsimp only [halfLabel]; simp only [↓reduceIte]; exact hval⟩
    | ⟨1, _⟩ => exact ⟨((1 : Fin 4), true), ((2 : Fin 4), false), ((3 : Fin 4), false), hd1, by
        dsimp only [halfLabel]; simp only [hdual, Bool.false_eq_true, ↓reduceIte]; exact hval⟩
  · funext l; match l with
    | ⟨0, _⟩ =>
      have hlD : legHalfEdge digonMultipole 0 = ((0 : Fin 4), false) :=
        (eq_legHalfEdge_of_portOf digonMultipole 0 ((0 : Fin 4), false) rfl).symm
      have hlS : legHalfEdge straightEdgeMultipole 0 = (⟨0, by decide⟩, true) :=
        (eq_legHalfEdge_of_portOf straightEdgeMultipole 0 (⟨0, by decide⟩, true) rfl).symm
      change halfLabel S g (legHalfEdge digonMultipole 0) = halfLabel S f (legHalfEdge straightEdgeMultipole 0)
      rw [hlD, hlS]; simp [halfLabel, hdual, g, f0]
    | ⟨1, _⟩ =>
      have hlD : legHalfEdge digonMultipole 1 = ((1 : Fin 4), false) :=
        (eq_legHalfEdge_of_portOf digonMultipole 1 ((1 : Fin 4), false) rfl).symm
      have hlS : legHalfEdge straightEdgeMultipole 1 = (⟨0, by decide⟩, false) :=
        (eq_legHalfEdge_of_portOf straightEdgeMultipole 1 (⟨0, by decide⟩, false) rfl).symm
      change halfLabel S g (legHalfEdge digonMultipole 1) = halfLabel S f (legHalfEdge straightEdgeMultipole 1)
      rw [hlD, hlS]; simp [halfLabel, hdual, g, f0]

theorem fourCover_label_in_triple : ∀ a ∈ FourCover.toLabelSystem.labels,
    ∃ b c, FourCover.toLabelSystem.validTriple a b c = true := by
  rw [fourCover_labels_eq]; intro a ha
  simp only [fcLabels, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, 12, by decide⟩
  · exact ⟨1, 12, by decide⟩
  · exact ⟨4, 8, by decide⟩
  · exact ⟨1, 10, by decide⟩
  · exact ⟨2, 8, by decide⟩
  · exact ⟨1, 8, by decide⟩
  · exact ⟨1, 6, by decide⟩
  · exact ⟨2, 4, by decide⟩
  · exact ⟨1, 4, by decide⟩
  · exact ⟨1, 2, by decide⟩

theorem fanRaspaud_label_in_triple : ∀ a ∈ FanRaspaud.toLabelSystem.labels,
    ∃ b c, FanRaspaud.toLabelSystem.validTriple a b c = true := by
  rw [fanRaspaud_labels_eq]; intro a ha
  simp only [frLabels, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 6, by decide⟩
  · exact ⟨2, 4, by decide⟩
  · exact ⟨1, 4, by decide⟩
  · exact ⟨0, 4, by decide⟩
  · exact ⟨1, 2, by decide⟩
  · exact ⟨0, 2, by decide⟩
  · exact ⟨0, 1, by decide⟩

theorem bergeFulkerson_label_in_triple : ∀ a ∈ BergeFulkerson.toLabelSystem.labels,
    ∃ b c, BergeFulkerson.toLabelSystem.validTriple a b c = true := by
  rw [bergeFulkerson_labels_eq]; intro a ha
  simp only [bfLabels, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨12, 48, by decide⟩
  · exact ⟨10, 48, by decide⟩
  · exact ⟨9, 48, by decide⟩
  · exact ⟨6, 48, by decide⟩
  · exact ⟨5, 48, by decide⟩
  · exact ⟨3, 48, by decide⟩
  · exact ⟨6, 40, by decide⟩
  · exact ⟨5, 40, by decide⟩
  · exact ⟨3, 40, by decide⟩
  · exact ⟨3, 36, by decide⟩
  · exact ⟨6, 24, by decide⟩
  · exact ⟨5, 24, by decide⟩
  · exact ⟨3, 24, by decide⟩
  · exact ⟨3, 20, by decide⟩
  · exact ⟨3, 12, by decide⟩

theorem digon_contains_straightEdge_fourCover :
    RelSubset FourCover.toLabelSystem straightEdgeMultipole digonMultipole :=
  digon_contains_straightEdge_of_exists _ (fun _ => rfl) fourCover_label_in_triple

theorem digon_contains_straightEdge_fanRaspaud :
    RelSubset FanRaspaud.toLabelSystem straightEdgeMultipole digonMultipole :=
  digon_contains_straightEdge_of_exists _ (fun _ => rfl) fanRaspaud_label_in_triple

theorem digon_contains_straightEdge_bergeFulkerson :
    RelSubset BergeFulkerson.toLabelSystem straightEdgeMultipole digonMultipole :=
  digon_contains_straightEdge_of_exists _ (fun _ => rfl) bergeFulkerson_label_in_triple

private def triangleEdges (e : Fin 6) : Port 3 3 × Port 3 3 :=
  match e.val with
  | 0 => (Port.vert 0, Port.leg 0)
  | 1 => (Port.vert 1, Port.leg 1)
  | 2 => (Port.vert 2, Port.leg 2)
  | 3 => (Port.vert 0, Port.vert 1)
  | 4 => (Port.vert 1, Port.vert 2)
  | _ => (Port.vert 2, Port.vert 0)

/-- Triangle: 3 vertices `0, 1, 2` with edges `0-1, 1-2, 2-0` and legs `0, 1, 2`. -/
def triangleMultipole : Multipole 3 3 where
  numEdges := 6
  edges := triangleEdges
  leg_deg_one l := by
    have h : (List.finRange 3).all (fun u => (halfEdgesAt triangleEdges (Port.leg u)).length == 1) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) l (List.mem_finRange l))
  vert_deg_three v := by
    have h : (List.finRange 3).all (fun u => (halfEdgesAt triangleEdges (Port.vert u)).length == 3) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) v (List.mem_finRange v))

private def singleVertexEdges (e : Fin 3) : Port 1 3 × Port 1 3 :=
  match e.val with
  | 0 => (Port.vert 0, Port.leg 0)
  | 1 => (Port.vert 0, Port.leg 1)
  | _ => (Port.vert 0, Port.leg 2)

/-- Single vertex: 1 vertex with legs `0, 1, 2`. -/
def singleVertexMultipole : Multipole 1 3 where
  numEdges := 3
  edges := singleVertexEdges
  leg_deg_one l := by
    have h : (List.finRange 3).all (fun u => (halfEdgesAt singleVertexEdges (Port.leg u)).length == 1) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) l (List.mem_finRange l))
  vert_deg_three v := by
    have h : (List.finRange 1).all (fun u => (halfEdgesAt singleVertexEdges (Port.vert u)).length == 3) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) v (List.mem_finRange v))

/-- **L7-finite (Triangle ⊇ single vertex)**: universal for ANY self-dual `LabelSystem`
    (hence holds for all three: `FourCover`, `FanRaspaud`, `BergeFulkerson`). -/
theorem triangle_contains_singleVertex (S : LabelSystem) (hdual : ∀ x, S.dual x = x) :
    RelSubset S singleVertexMultipole triangleMultipole := by
  intro t ht
  rcases ht with ⟨f', hf, rfl⟩
  let f : Fin 3 → Nat := f'
  have hv0 : S.validTriple (f 0) (f 1) (f 2) = true := by
    have hhl : ∀ x : HalfEdge 3, halfLabel S f x = f x.1 := fun ⟨_, s⟩ => by cases s <;> simp [halfLabel, hdual]
    rcases hf.vert_ok 0 with ⟨h₁, h₂, h₃, heq, hval⟩
    have hs : halfEdgesAt singleVertexEdges (Port.vert 0) = [((0 : Fin 3), true), ((1 : Fin 3), true), ((2 : Fin 3), true)] := by decide
    change halfEdgesAt singleVertexEdges (Port.vert 0) = [h₁, h₂, h₃] at heq
    rw [hs] at heq
    cases heq
    dsimp only [halfLabel] at hval; simp only [↓reduceIte] at hval; exact hval
  let g : Fin 6 → Nat := fun e => match e.val with
    | 0 => f 0 | 1 => f 1 | 2 => f 2
    | 3 => f 2 | 4 => f 0 | _ => f 1
  have ht0 : halfEdgesAt triangleEdges (Port.vert 0) = [((0 : Fin 6), true), ((3 : Fin 6), true), ((5 : Fin 6), false)] := by decide
  have ht1 : halfEdgesAt triangleEdges (Port.vert 1) = [((1 : Fin 6), true), ((3 : Fin 6), false), ((4 : Fin 6), true)] := by decide
  have ht2 : halfEdgesAt triangleEdges (Port.vert 2) = [((2 : Fin 6), true), ((4 : Fin 6), false), ((5 : Fin 6), true)] := by decide
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro e; match e with
    | ⟨0, _⟩ => exact hf.edge_mem (0 : Fin 3)
    | ⟨1, _⟩ => exact hf.edge_mem (1 : Fin 3)
    | ⟨2, _⟩ => exact hf.edge_mem (2 : Fin 3)
    | ⟨3, _⟩ => exact hf.edge_mem (2 : Fin 3)
    | ⟨4, _⟩ => exact hf.edge_mem (0 : Fin 3)
    | ⟨5, _⟩ => exact hf.edge_mem (1 : Fin 3)
  · intro v; match v with
    | ⟨0, _⟩ => exact ⟨((0 : Fin 6), true), ((3 : Fin 6), true), ((5 : Fin 6), false), ht0, by
        dsimp only [halfLabel]; simp only [hdual, Bool.false_eq_true, ↓reduceIte]
        change S.validTriple (f 0) (f 2) (f 1) = true
        rw [S.validTriple_comm23]; exact hv0⟩
    | ⟨1, _⟩ => exact ⟨((1 : Fin 6), true), ((3 : Fin 6), false), ((4 : Fin 6), true), ht1, by
        dsimp only [halfLabel]; simp only [hdual, Bool.false_eq_true, ↓reduceIte]
        change S.validTriple (f 1) (f 2) (f 0) = true
        rw [← S.validTriple_rotL]; exact hv0⟩
    | ⟨2, _⟩ => exact ⟨((2 : Fin 6), true), ((4 : Fin 6), false), ((5 : Fin 6), true), ht2, by
        dsimp only [halfLabel]; simp only [hdual, Bool.false_eq_true, ↓reduceIte]
        change S.validTriple (f 2) (f 0) (f 1) = true
        rw [← S.validTriple_rotR]; exact hv0⟩
  · funext l; match l with
    | ⟨0, _⟩ =>
      have hlT : legHalfEdge triangleMultipole 0 = ((0 : Fin 6), false) :=
        (eq_legHalfEdge_of_portOf triangleMultipole 0 ((0 : Fin 6), false) rfl).symm
      have hlS : legHalfEdge singleVertexMultipole 0 = ((0 : Fin 3), false) :=
        (eq_legHalfEdge_of_portOf singleVertexMultipole 0 ((0 : Fin 3), false) rfl).symm
      change halfLabel S g (legHalfEdge triangleMultipole 0) = halfLabel S f (legHalfEdge singleVertexMultipole 0)
      rw [hlT, hlS]; simp [halfLabel, hdual, g]
    | ⟨1, _⟩ =>
      have hlT : legHalfEdge triangleMultipole 1 = ((1 : Fin 6), false) :=
        (eq_legHalfEdge_of_portOf triangleMultipole 1 ((1 : Fin 6), false) rfl).symm
      have hlS : legHalfEdge singleVertexMultipole 1 = ((1 : Fin 3), false) :=
        (eq_legHalfEdge_of_portOf singleVertexMultipole 1 ((1 : Fin 3), false) rfl).symm
      change halfLabel S g (legHalfEdge triangleMultipole 1) = halfLabel S f (legHalfEdge singleVertexMultipole 1)
      rw [hlT, hlS]; simp [halfLabel, hdual, g]
    | ⟨2, _⟩ =>
      have hlT : legHalfEdge triangleMultipole 2 = ((2 : Fin 6), false) :=
        (eq_legHalfEdge_of_portOf triangleMultipole 2 ((2 : Fin 6), false) rfl).symm
      have hlS : legHalfEdge singleVertexMultipole 2 = ((2 : Fin 3), false) :=
        (eq_legHalfEdge_of_portOf singleVertexMultipole 2 ((2 : Fin 3), false) rfl).symm
      change halfLabel S g (legHalfEdge triangleMultipole 2) = halfLabel S f (legHalfEdge singleVertexMultipole 2)
      rw [hlT, hlS]; simp [halfLabel, hdual, g]

theorem triangle_contains_singleVertex_fanRaspaud :
    RelSubset FanRaspaud.toLabelSystem singleVertexMultipole triangleMultipole :=
  triangle_contains_singleVertex _ (fun _ => rfl)

private def c4Edges (e : Fin 8) : Port 4 4 × Port 4 4 :=
  match e.val with
  | 0 => (Port.vert 0, Port.leg 0)
  | 1 => (Port.vert 1, Port.leg 1)
  | 2 => (Port.vert 2, Port.leg 2)
  | 3 => (Port.vert 3, Port.leg 3)
  | 4 => (Port.vert 0, Port.vert 1)
  | 5 => (Port.vert 1, Port.vert 2)
  | 6 => (Port.vert 2, Port.vert 3)
  | _ => (Port.vert 3, Port.vert 0)

/-- 4-cycle: 4 vertices `0, 1, 2, 3` with cycle edges `0-1, 1-2, 2-3, 3-0` and legs `0, 1, 2, 3`. -/
def c4Multipole : Multipole 4 4 where
  numEdges := 8
  edges := c4Edges
  leg_deg_one l := by
    have h : (List.finRange 4).all (fun u => (halfEdgesAt c4Edges (Port.leg u)).length == 1) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) l (List.mem_finRange l))
  vert_deg_three v := by
    have h : (List.finRange 4).all (fun u => (halfEdgesAt c4Edges (Port.vert u)).length == 3) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) v (List.mem_finRange v))

private def straight01_23Edges (e : Fin 2) : Port 0 4 × Port 0 4 :=
  match e.val with
  | 0 => (Port.leg 0, Port.leg 1)
  | _ => (Port.leg 2, Port.leg 3)

/-- Straight pair `01|23`: two straight edges joining `0-1` and `2-3`. -/
def straight01_23 : Multipole 0 4 where
  numEdges := 2
  edges := straight01_23Edges
  leg_deg_one l := by
    have h : (List.finRange 4).all (fun u => (halfEdgesAt straight01_23Edges (Port.leg u)).length == 1) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) l (List.mem_finRange l))
  vert_deg_three v := v.elim0

private def straight03_12Edges (e : Fin 2) : Port 0 4 × Port 0 4 :=
  match e.val with
  | 0 => (Port.leg 0, Port.leg 3)
  | _ => (Port.leg 1, Port.leg 2)

/-- Straight pair `03|12`: two straight edges joining `0-3` and `1-2`. -/
def straight03_12 : Multipole 0 4 where
  numEdges := 2
  edges := straight03_12Edges
  leg_deg_one l := by
    have h : (List.finRange 4).all (fun u => (halfEdgesAt straight03_12Edges (Port.leg u)).length == 1) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) l (List.mem_finRange l))
  vert_deg_three v := v.elim0

private def tree02_13Edges (e : Fin 5) : Port 2 4 × Port 2 4 :=
  match e.val with
  | 0 => (Port.vert 0, Port.leg 0)
  | 1 => (Port.vert 1, Port.leg 1)
  | 2 => (Port.vert 0, Port.leg 2)
  | 3 => (Port.vert 1, Port.leg 3)
  | _ => (Port.vert 0, Port.vert 1)

/-- 2-vertex tree `02|13`: vertex `0` has legs `0, 2`, vertex `1` has legs `1, 3`, joined by edge `4`. -/
def tree02_13 : Multipole 2 4 where
  numEdges := 5
  edges := tree02_13Edges
  leg_deg_one l := by
    have h : (List.finRange 4).all (fun u => (halfEdgesAt tree02_13Edges (Port.leg u)).length == 1) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) l (List.mem_finRange l))
  vert_deg_three v := by
    have h : (List.finRange 2).all (fun u => (halfEdgesAt tree02_13Edges (Port.vert u)).length == 3) = true := by decide
    exact eq_of_beq ((List.all_eq_true.mp h) v (List.mem_finRange v))

/-- Helper: check if `(e4, e5, e6, e7)` is a valid internal labelling of `C4` for boundary `(t0,t1,t2,t3)`. -/
private def c4ValidFR (t0 t1 t2 t3 e4 e5 e6 e7 : Nat) : Bool :=
  FanRaspaud.toLabelSystem.validTriple t0 e4 e7 &&
  FanRaspaud.toLabelSystem.validTriple t1 e4 e5 &&
  FanRaspaud.toLabelSystem.validTriple t2 e5 e6 &&
  FanRaspaud.toLabelSystem.validTriple t3 e6 e7

/-- Explicit witness for `01|23` inside `C4` in `FanRaspaud` (#99).
    Given boundary `(a, a, b, b)`: search `frLabels` for `x` (`e5 = e7 = x`, `e4 = 7^^^a^^^x`, `e6 = 7^^^b^^^x`)
    giving a valid `C4` labelling. -/
private def frWitness01_23 (a b : Nat) : Nat × Nat × Nat × Nat :=
  match frLabels.find? (fun e7 =>
    let e4 := 7 ^^^ a ^^^ e7
    let e6 := 7 ^^^ b ^^^ e7
    frLabels.any fun e5 => c4ValidFR a a b b e4 e5 e6 e7) with
  | some e7 =>
    let e4 := 7 ^^^ a ^^^ e7
    let e6 := 7 ^^^ b ^^^ e7
    match frLabels.find? (fun e5 => c4ValidFR a a b b e4 e5 e6 e7) with
    | some e5 => (e4, e5, e6, e7)
    | none => (0, 0, 0, 0)
  | none => (0, 0, 0, 0)

private theorem frWitness01_23_ok :
    ∀ a ∈ frLabels, ∀ b ∈ frLabels,
      let w := frWitness01_23 a b
      c4ValidFR a a b b w.1 w.2.1 w.2.2.1 w.2.2.2 = true := by
  have hrow : ∀ a ∈ frLabels,
      (frLabels.all fun b =>
        let w := frWitness01_23 a b
        c4ValidFR a a b b w.1 w.2.1 w.2.2.1 w.2.2.2) = true := by
    intro a ha
    simp only [frLabels, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro a ha b hb
  exact (List.all_eq_true.mp (hrow a ha)) b hb

/-- **L7-finite (C4 ⊇ straight pair 01|23 in #99 FanRaspaud)**. -/
theorem c4_contains_straight01_23_fanRaspaud :
    RelSubset FanRaspaud.toLabelSystem straight01_23 c4Multipole := by
  intro t ht
  rcases ht with ⟨f', hf, rfl⟩
  let f : Fin 2 → Nat := f'
  let a := f 0
  let b := f 1
  have ha : a ∈ frLabels := fanRaspaud_labels_eq ▸ hf.edge_mem (0 : Fin 2)
  have hb : b ∈ frLabels := fanRaspaud_labels_eq ▸ hf.edge_mem (1 : Fin 2)
  have hw := frWitness01_23_ok a ha b hb
  generalize frWitness01_23 a b = w at hw
  rcases w with ⟨w4, w5, w6, w7⟩
  simp only [c4ValidFR, Bool.and_eq_true] at hw
  rcases hw with ⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩
  let g : Fin 8 → Nat := fun e => match e.val with
    | 0 => a | 1 => a | 2 => b | 3 => b
    | 4 => w4 | 5 => w5 | 6 => w6 | _ => w7
  have hc0 : halfEdgesAt c4Edges (Port.vert 0) = [((0 : Fin 8), true), ((4 : Fin 8), true), ((7 : Fin 8), false)] := by decide
  have hc1 : halfEdgesAt c4Edges (Port.vert 1) = [((1 : Fin 8), true), ((4 : Fin 8), false), ((5 : Fin 8), true)] := by decide
  have hc2 : halfEdgesAt c4Edges (Port.vert 2) = [((2 : Fin 8), true), ((5 : Fin 8), false), ((6 : Fin 8), true)] := by decide
  have hc3 : halfEdgesAt c4Edges (Port.vert 3) = [((3 : Fin 8), true), ((6 : Fin 8), false), ((7 : Fin 8), true)] := by decide
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro e; match e with
    | ⟨0, _⟩ => exact hf.edge_mem (0 : Fin 2)
    | ⟨1, _⟩ => exact hf.edge_mem (0 : Fin 2)
    | ⟨2, _⟩ => exact hf.edge_mem (1 : Fin 2)
    | ⟨3, _⟩ => exact hf.edge_mem (1 : Fin 2)
    | ⟨4, _⟩ => exact FanRaspaud.toLabelSystem.validTriple_mem2 hv0
    | ⟨5, _⟩ => exact FanRaspaud.toLabelSystem.validTriple_mem3 hv1
    | ⟨6, _⟩ => exact FanRaspaud.toLabelSystem.validTriple_mem3 hv2
    | ⟨7, _⟩ => exact FanRaspaud.toLabelSystem.validTriple_mem3 hv0
  · intro v; match v with
    | ⟨0, _⟩ => exact ⟨((0 : Fin 8), true), ((4 : Fin 8), true), ((7 : Fin 8), false), hc0, hv0⟩
    | ⟨1, _⟩ => exact ⟨((1 : Fin 8), true), ((4 : Fin 8), false), ((5 : Fin 8), true), hc1, hv1⟩
    | ⟨2, _⟩ => exact ⟨((2 : Fin 8), true), ((5 : Fin 8), false), ((6 : Fin 8), true), hc2, hv2⟩
    | ⟨3, _⟩ => exact ⟨((3 : Fin 8), true), ((6 : Fin 8), false), ((7 : Fin 8), true), hc3, hv3⟩
  · funext l; match l with
    | ⟨0, _⟩ =>
      have hlC : legHalfEdge c4Multipole 0 = ((0 : Fin 8), false) :=
        (eq_legHalfEdge_of_portOf c4Multipole 0 ((0 : Fin 8), false) rfl).symm
      have hlS : legHalfEdge straight01_23 0 = ((0 : Fin 2), true) :=
        (eq_legHalfEdge_of_portOf straight01_23 0 ((0 : Fin 2), true) rfl).symm
      change halfLabel FanRaspaud.toLabelSystem g (legHalfEdge c4Multipole 0) =
             halfLabel FanRaspaud.toLabelSystem f (legHalfEdge straight01_23 0)
      rw [hlC, hlS]; rfl
    | ⟨1, _⟩ =>
      have hlC : legHalfEdge c4Multipole 1 = ((1 : Fin 8), false) :=
        (eq_legHalfEdge_of_portOf c4Multipole 1 ((1 : Fin 8), false) rfl).symm
      have hlS : legHalfEdge straight01_23 1 = ((0 : Fin 2), false) :=
        (eq_legHalfEdge_of_portOf straight01_23 1 ((0 : Fin 2), false) rfl).symm
      change halfLabel FanRaspaud.toLabelSystem g (legHalfEdge c4Multipole 1) =
             halfLabel FanRaspaud.toLabelSystem f (legHalfEdge straight01_23 1)
      rw [hlC, hlS]; rfl
    | ⟨2, _⟩ =>
      have hlC : legHalfEdge c4Multipole 2 = ((2 : Fin 8), false) :=
        (eq_legHalfEdge_of_portOf c4Multipole 2 ((2 : Fin 8), false) rfl).symm
      have hlS : legHalfEdge straight01_23 2 = ((1 : Fin 2), true) :=
        (eq_legHalfEdge_of_portOf straight01_23 2 ((1 : Fin 2), true) rfl).symm
      change halfLabel FanRaspaud.toLabelSystem g (legHalfEdge c4Multipole 2) =
             halfLabel FanRaspaud.toLabelSystem f (legHalfEdge straight01_23 2)
      rw [hlC, hlS]; rfl
    | ⟨3, _⟩ =>
      have hlC : legHalfEdge c4Multipole 3 = ((3 : Fin 8), false) :=
        (eq_legHalfEdge_of_portOf c4Multipole 3 ((3 : Fin 8), false) rfl).symm
      have hlS : legHalfEdge straight01_23 3 = ((1 : Fin 2), false) :=
        (eq_legHalfEdge_of_portOf straight01_23 3 ((1 : Fin 2), false) rfl).symm
      change halfLabel FanRaspaud.toLabelSystem g (legHalfEdge c4Multipole 3) =
             halfLabel FanRaspaud.toLabelSystem f (legHalfEdge straight01_23 3)
      rw [hlC, hlS]; rfl

/-- **L7-finite (C4 ⊇ straight pair 03|12 in #99 FanRaspaud)**.
    Uses the same witness `frWitness01_23` rotated by 1 step. -/
theorem c4_contains_straight03_12_fanRaspaud :
    RelSubset FanRaspaud.toLabelSystem straight03_12 c4Multipole := by
  intro t ht
  rcases ht with ⟨f', hf, rfl⟩
  let f : Fin 2 → Nat := f'
  let a := f 0 -- legs 0, 3
  let b := f 1 -- legs 1, 2
  have ha : a ∈ frLabels := fanRaspaud_labels_eq ▸ hf.edge_mem (0 : Fin 2)
  have hb : b ∈ frLabels := fanRaspaud_labels_eq ▸ hf.edge_mem (1 : Fin 2)
  have hw := frWitness01_23_ok a ha b hb
  generalize frWitness01_23 a b = w at hw
  rcases w with ⟨w4, w5, w6, w7⟩
  simp only [c4ValidFR, Bool.and_eq_true] at hw
  rcases hw with ⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩
  -- Rotate: e7=w4, e4=w5, e5=w6, e6=w7
  let g : Fin 8 → Nat := fun e => match e.val with
    | 0 => a | 1 => b | 2 => b | 3 => a
    | 4 => w5 | 5 => w6 | 6 => w7 | _ => w4
  have hc0 : halfEdgesAt c4Edges (Port.vert 0) = [((0 : Fin 8), true), ((4 : Fin 8), true), ((7 : Fin 8), false)] := by decide
  have hc1 : halfEdgesAt c4Edges (Port.vert 1) = [((1 : Fin 8), true), ((4 : Fin 8), false), ((5 : Fin 8), true)] := by decide
  have hc2 : halfEdgesAt c4Edges (Port.vert 2) = [((2 : Fin 8), true), ((5 : Fin 8), false), ((6 : Fin 8), true)] := by decide
  have hc3 : halfEdgesAt c4Edges (Port.vert 3) = [((3 : Fin 8), true), ((6 : Fin 8), false), ((7 : Fin 8), true)] := by decide
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro e; match e with
    | ⟨0, _⟩ => exact hf.edge_mem (0 : Fin 2)
    | ⟨1, _⟩ => exact hf.edge_mem (1 : Fin 2)
    | ⟨2, _⟩ => exact hf.edge_mem (1 : Fin 2)
    | ⟨3, _⟩ => exact hf.edge_mem (0 : Fin 2)
    | ⟨4, _⟩ => exact FanRaspaud.toLabelSystem.validTriple_mem3 hv1
    | ⟨5, _⟩ => exact FanRaspaud.toLabelSystem.validTriple_mem3 hv2
    | ⟨6, _⟩ => exact FanRaspaud.toLabelSystem.validTriple_mem3 hv0
    | ⟨7, _⟩ => exact FanRaspaud.toLabelSystem.validTriple_mem2 hv0
  · intro v; match v with
    | ⟨0, _⟩ => exact ⟨((0 : Fin 8), true), ((4 : Fin 8), true), ((7 : Fin 8), false), hc0, by
        change FanRaspaud.toLabelSystem.validTriple a w5 w4 = true
        rw [FanRaspaud.toLabelSystem.validTriple_comm23]; exact hv1⟩
    | ⟨1, _⟩ => exact ⟨((1 : Fin 8), true), ((4 : Fin 8), false), ((5 : Fin 8), true), hc1, by
        change FanRaspaud.toLabelSystem.validTriple b w5 w6 = true
        exact hv2⟩
    | ⟨2, _⟩ => exact ⟨((2 : Fin 8), true), ((5 : Fin 8), false), ((6 : Fin 8), true), hc2, by
        change FanRaspaud.toLabelSystem.validTriple b w6 w7 = true
        exact hv3⟩
    | ⟨3, _⟩ => exact ⟨((3 : Fin 8), true), ((6 : Fin 8), false), ((7 : Fin 8), true), hc3, by
        change FanRaspaud.toLabelSystem.validTriple a w7 w4 = true
        rw [FanRaspaud.toLabelSystem.validTriple_comm23]; exact hv0⟩
  · funext l; match l with
    | ⟨0, _⟩ =>
      have hlC : legHalfEdge c4Multipole 0 = ((0 : Fin 8), false) :=
        (eq_legHalfEdge_of_portOf c4Multipole 0 ((0 : Fin 8), false) rfl).symm
      have hlS : legHalfEdge straight03_12 0 = ((0 : Fin 2), true) :=
        (eq_legHalfEdge_of_portOf straight03_12 0 ((0 : Fin 2), true) rfl).symm
      change halfLabel FanRaspaud.toLabelSystem g (legHalfEdge c4Multipole 0) =
             halfLabel FanRaspaud.toLabelSystem f (legHalfEdge straight03_12 0)
      rw [hlC, hlS]; rfl
    | ⟨1, _⟩ =>
      have hlC : legHalfEdge c4Multipole 1 = ((1 : Fin 8), false) :=
        (eq_legHalfEdge_of_portOf c4Multipole 1 ((1 : Fin 8), false) rfl).symm
      have hlS : legHalfEdge straight03_12 1 = ((1 : Fin 2), true) :=
        (eq_legHalfEdge_of_portOf straight03_12 1 ((1 : Fin 2), true) rfl).symm
      change halfLabel FanRaspaud.toLabelSystem g (legHalfEdge c4Multipole 1) =
             halfLabel FanRaspaud.toLabelSystem f (legHalfEdge straight03_12 1)
      rw [hlC, hlS]; rfl
    | ⟨2, _⟩ =>
      have hlC : legHalfEdge c4Multipole 2 = ((2 : Fin 8), false) :=
        (eq_legHalfEdge_of_portOf c4Multipole 2 ((2 : Fin 8), false) rfl).symm
      have hlS : legHalfEdge straight03_12 2 = ((1 : Fin 2), false) :=
        (eq_legHalfEdge_of_portOf straight03_12 2 ((1 : Fin 2), false) rfl).symm
      change halfLabel FanRaspaud.toLabelSystem g (legHalfEdge c4Multipole 2) =
             halfLabel FanRaspaud.toLabelSystem f (legHalfEdge straight03_12 2)
      rw [hlC, hlS]; rfl
    | ⟨3, _⟩ =>
      have hlC : legHalfEdge c4Multipole 3 = ((3 : Fin 8), false) :=
        (eq_legHalfEdge_of_portOf c4Multipole 3 ((3 : Fin 8), false) rfl).symm
      have hlS : legHalfEdge straight03_12 3 = ((0 : Fin 2), false) :=
        (eq_legHalfEdge_of_portOf straight03_12 3 ((0 : Fin 2), false) rfl).symm
      change halfLabel FanRaspaud.toLabelSystem g (legHalfEdge c4Multipole 3) =
             halfLabel FanRaspaud.toLabelSystem f (legHalfEdge straight03_12 3)
      rw [hlC, hlS]; rfl

/-- Explicit witness for 2-vertex tree `02|13` inside `C4` in `FanRaspaud` (#99).
    Given boundary `(t0, t1, t2, t3)` with `t0 ⊔ t2 = t1 ⊔ t3 = 7 \ e`:
    pick `e4` such that `c4ValidFR t0 t1 t2 t3 e4 (7^^^t1^^^e4) (7^^^t2^^^(7^^^t1^^^e4)) (7^^^t0^^^e4) = true`. -/
private def frWitness02_13 (t0 t1 t2 t3 : Nat) : Nat × Nat × Nat × Nat :=
  match frLabels.find? (fun e4 =>
    let e5 := 7 ^^^ t1 ^^^ e4
    let e6 := 7 ^^^ t2 ^^^ e5
    let e7 := 7 ^^^ t0 ^^^ e4
    c4ValidFR t0 t1 t2 t3 e4 e5 e6 e7) with
  | some e4 =>
    let e5 := 7 ^^^ t1 ^^^ e4
    let e6 := 7 ^^^ t2 ^^^ e5
    let e7 := 7 ^^^ t0 ^^^ e4
    (e4, e5, e6, e7)
  | none => (0, 0, 0, 0)

private theorem frWitness02_13_ok :
    ∀ t0 ∈ frLabels, ∀ t2 ∈ frLabels, ∀ e ∈ frLabels,
      FanRaspaud.toLabelSystem.validTriple t0 t2 e = true →
      ∀ t1 ∈ frLabels, ∀ t3 ∈ frLabels,
        FanRaspaud.toLabelSystem.validTriple t1 t3 e = true →
        let w := frWitness02_13 t0 t1 t2 t3
        c4ValidFR t0 t1 t2 t3 w.1 w.2.1 w.2.2.1 w.2.2.2 = true := by
  have hcheck : ∀ e ∈ frLabels,
      ((frLabels.filter fun t0 => true).all fun t0 =>
        let t2 := 7 ^^^ t0 ^^^ e
        if FanRaspaud.toLabelSystem.validTriple t0 t2 e then
          frLabels.all fun t1 =>
            let t3 := 7 ^^^ t1 ^^^ e
            if FanRaspaud.toLabelSystem.validTriple t1 t3 e then
              let w := frWitness02_13 t0 t1 t2 t3
              c4ValidFR t0 t1 t2 t3 w.1 w.2.1 w.2.2.1 w.2.2.2
            else true
        else true) = true := by
    intro e he
    simp only [frLabels, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro t0 ht0 t2 ht2 e he hvA t1 ht1 t3 ht3 hvB
  have h2eq : t2 = 7 ^^^ t0 ^^^ e := by
    have := isMatchingPartition_third_eq (FanRaspaud.isMatchingPartition_of_validTriple (by
      rw [← FanRaspaud.toLabelSystem.validTriple_comm23]; exact hvA))
    simpa [fullMask, FanRaspaud] using this
  have h3eq : t3 = 7 ^^^ t1 ^^^ e := by
    have := isMatchingPartition_third_eq (FanRaspaud.isMatchingPartition_of_validTriple (by
      rw [← FanRaspaud.toLabelSystem.validTriple_comm23]; exact hvB))
    simpa [fullMask, FanRaspaud] using this
  subst h2eq; subst h3eq
  have h1 := List.all_eq_true.mp (hcheck e he) t0 (by simpa using ht0)
  simp only [hvA, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp h1 t1 ht1
  simpa only [hvB, ↓reduceIte] using h2

/-- **L7-finite (C4 ⊇ 2-vertex tree 02|13 in #99 FanRaspaud)**. -/
theorem c4_contains_tree02_13_fanRaspaud :
    RelSubset FanRaspaud.toLabelSystem tree02_13 c4Multipole := by
  intro t ht
  rcases ht with ⟨f', hf, rfl⟩
  let f : Fin 5 → Nat := f'
  have hv0 : FanRaspaud.toLabelSystem.validTriple (f 0) (f 2) (f 4) = true := by
    rcases hf.vert_ok 0 with ⟨h₁, h₂, h₃, heq, hval⟩
    have hs : halfEdgesAt tree02_13Edges (Port.vert 0) = [((0 : Fin 5), true), ((2 : Fin 5), true), ((4 : Fin 5), true)] := by decide
    change halfEdgesAt tree02_13Edges (Port.vert 0) = [h₁, h₂, h₃] at heq
    rw [hs] at heq; cases heq; exact hval
  have hv1 : FanRaspaud.toLabelSystem.validTriple (f 1) (f 3) (f 4) = true := by
    rcases hf.vert_ok 1 with ⟨h₁, h₂, h₃, heq, hval⟩
    have hs : halfEdgesAt tree02_13Edges (Port.vert 1) = [((1 : Fin 5), true), ((3 : Fin 5), true), ((4 : Fin 5), false)] := by decide
    change halfEdgesAt tree02_13Edges (Port.vert 1) = [h₁, h₂, h₃] at heq
    rw [hs] at heq; cases heq; exact hval
  have hw := frWitness02_13_ok
    (f 0) (fanRaspaud_labels_eq ▸ hf.edge_mem (0 : Fin 5))
    (f 2) (fanRaspaud_labels_eq ▸ hf.edge_mem (2 : Fin 5))
    (f 4) (fanRaspaud_labels_eq ▸ hf.edge_mem (4 : Fin 5)) hv0
    (f 1) (fanRaspaud_labels_eq ▸ hf.edge_mem (1 : Fin 5))
    (f 3) (fanRaspaud_labels_eq ▸ hf.edge_mem (3 : Fin 5)) hv1
  generalize frWitness02_13 (f 0) (f 1) (f 2) (f 3) = w at hw
  rcases w with ⟨w4, w5, w6, w7⟩
  simp only [c4ValidFR, Bool.and_eq_true] at hw
  rcases hw with ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩
  let g : Fin 8 → Nat := fun e => match e.val with
    | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3
    | 4 => w4 | 5 => w5 | 6 => w6 | _ => w7
  have hce0 : halfEdgesAt c4Edges (Port.vert 0) = [((0 : Fin 8), true), ((4 : Fin 8), true), ((7 : Fin 8), false)] := by decide
  have hce1 : halfEdgesAt c4Edges (Port.vert 1) = [((1 : Fin 8), true), ((4 : Fin 8), false), ((5 : Fin 8), true)] := by decide
  have hce2 : halfEdgesAt c4Edges (Port.vert 2) = [((2 : Fin 8), true), ((5 : Fin 8), false), ((6 : Fin 8), true)] := by decide
  have hce3 : halfEdgesAt c4Edges (Port.vert 3) = [((3 : Fin 8), true), ((6 : Fin 8), false), ((7 : Fin 8), true)] := by decide
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro e; match e with
    | ⟨0, _⟩ => exact hf.edge_mem (0 : Fin 5)
    | ⟨1, _⟩ => exact hf.edge_mem (1 : Fin 5)
    | ⟨2, _⟩ => exact hf.edge_mem (2 : Fin 5)
    | ⟨3, _⟩ => exact hf.edge_mem (3 : Fin 5)
    | ⟨4, _⟩ => exact FanRaspaud.toLabelSystem.validTriple_mem2 hc0
    | ⟨5, _⟩ => exact FanRaspaud.toLabelSystem.validTriple_mem3 hc1
    | ⟨6, _⟩ => exact FanRaspaud.toLabelSystem.validTriple_mem3 hc2
    | ⟨7, _⟩ => exact FanRaspaud.toLabelSystem.validTriple_mem3 hc0
  · intro v; match v with
    | ⟨0, _⟩ => exact ⟨((0 : Fin 8), true), ((4 : Fin 8), true), ((7 : Fin 8), false), hce0, hc0⟩
    | ⟨1, _⟩ => exact ⟨((1 : Fin 8), true), ((4 : Fin 8), false), ((5 : Fin 8), true), hce1, hc1⟩
    | ⟨2, _⟩ => exact ⟨((2 : Fin 8), true), ((5 : Fin 8), false), ((6 : Fin 8), true), hce2, hc2⟩
    | ⟨3, _⟩ => exact ⟨((3 : Fin 8), true), ((6 : Fin 8), false), ((7 : Fin 8), true), hce3, hc3⟩
  · funext l; match l with
    | ⟨0, _⟩ =>
      have hlC : legHalfEdge c4Multipole 0 = ((0 : Fin 8), false) :=
        (eq_legHalfEdge_of_portOf c4Multipole 0 ((0 : Fin 8), false) rfl).symm
      have hlT : legHalfEdge tree02_13 0 = ((0 : Fin 5), false) :=
        (eq_legHalfEdge_of_portOf tree02_13 0 ((0 : Fin 5), false) rfl).symm
      change halfLabel FanRaspaud.toLabelSystem g (legHalfEdge c4Multipole 0) =
             halfLabel FanRaspaud.toLabelSystem f (legHalfEdge tree02_13 0)
      rw [hlC, hlT]; rfl
    | ⟨1, _⟩ =>
      have hlC : legHalfEdge c4Multipole 1 = ((1 : Fin 8), false) :=
        (eq_legHalfEdge_of_portOf c4Multipole 1 ((1 : Fin 8), false) rfl).symm
      have hlT : legHalfEdge tree02_13 1 = ((1 : Fin 5), false) :=
        (eq_legHalfEdge_of_portOf tree02_13 1 ((1 : Fin 5), false) rfl).symm
      change halfLabel FanRaspaud.toLabelSystem g (legHalfEdge c4Multipole 1) =
             halfLabel FanRaspaud.toLabelSystem f (legHalfEdge tree02_13 1)
      rw [hlC, hlT]; rfl
    | ⟨2, _⟩ =>
      have hlC : legHalfEdge c4Multipole 2 = ((2 : Fin 8), false) :=
        (eq_legHalfEdge_of_portOf c4Multipole 2 ((2 : Fin 8), false) rfl).symm
      have hlT : legHalfEdge tree02_13 2 = ((2 : Fin 5), false) :=
        (eq_legHalfEdge_of_portOf tree02_13 2 ((2 : Fin 5), false) rfl).symm
      change halfLabel FanRaspaud.toLabelSystem g (legHalfEdge c4Multipole 2) =
             halfLabel FanRaspaud.toLabelSystem f (legHalfEdge tree02_13 2)
      rw [hlC, hlT]; rfl
    | ⟨3, _⟩ =>
      have hlC : legHalfEdge c4Multipole 3 = ((3 : Fin 8), false) :=
        (eq_legHalfEdge_of_portOf c4Multipole 3 ((3 : Fin 8), false) rfl).symm
      have hlT : legHalfEdge tree02_13 3 = ((3 : Fin 5), false) :=
        (eq_legHalfEdge_of_portOf tree02_13 3 ((3 : Fin 5), false) rfl).symm
      change halfLabel FanRaspaud.toLabelSystem g (legHalfEdge c4Multipole 3) =
             halfLabel FanRaspaud.toLabelSystem f (legHalfEdge tree02_13 3)
      rw [hlC, hlT]; rfl

/-! ## Axiom Checks (all main theorems must only use standard Lean axioms) -/

/-- info: 'Findagraph.Multipole.fourCover_labels_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fourCover_labels_count
/-- info: 'Findagraph.Multipole.fanRaspaud_labels_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fanRaspaud_labels_count
/-- info: 'Findagraph.Multipole.bergeFulkerson_labels_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bergeFulkerson_labels_count
/-- info: 'Findagraph.Multipole.fourCover_ordered_triples_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fourCover_ordered_triples_count
/-- info: 'Findagraph.Multipole.fanRaspaud_ordered_triples_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fanRaspaud_ordered_triples_count
/-- info: 'Findagraph.Multipole.bergeFulkerson_ordered_triples_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bergeFulkerson_ordered_triples_count
/-- info: 'Findagraph.Multipole.fourCover_unordered_triples_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fourCover_unordered_triples_count
/-- info: 'Findagraph.Multipole.fanRaspaud_unordered_triples_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fanRaspaud_unordered_triples_count
/-- info: 'Findagraph.Multipole.bergeFulkerson_unordered_triples_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bergeFulkerson_unordered_triples_count
/-- info: 'Findagraph.Multipole.parity_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms parity_lemma
/-- info: 'Findagraph.Multipole.one_pole_empty_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms one_pole_empty_rel
/-- info: 'Findagraph.Multipole.petersenPM_classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms petersenPM_classify
/-- info: 'Findagraph.Multipole.petersen_no_four_pm_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms petersen_no_four_pm_cover
/-- info: 'Findagraph.Multipole.petersen_not_fourCoverable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms petersen_not_fourCoverable
/-- info: 'Findagraph.Multipole.join_sound_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms join_sound_complete
/-- info: 'Findagraph.Multipole.selfGlueLast_sound_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selfGlueLast_sound_complete
/-- info: 'Findagraph.Multipole.containment_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms containment_join
/-- info: 'Findagraph.Multipole.kempe_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kempe_sound
/-- info: 'Findagraph.Multipole.kempe_empty_reducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kempe_empty_reducible
/-- info: 'Findagraph.Multipole.kempe_disjoint_reduces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kempe_disjoint_reduces
/-- info: 'Findagraph.Multipole.digon_contains_straightEdge_fanRaspaud' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms digon_contains_straightEdge_fanRaspaud
/-- info: 'Findagraph.Multipole.triangle_contains_singleVertex_fanRaspaud' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms triangle_contains_singleVertex_fanRaspaud
/-- info: 'Findagraph.Multipole.c4_contains_straight01_23_fanRaspaud' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms c4_contains_straight01_23_fanRaspaud
/-- info: 'Findagraph.Multipole.c4_contains_straight03_12_fanRaspaud' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms c4_contains_straight03_12_fanRaspaud
/-- info: 'Findagraph.Multipole.c4_contains_tree02_13_fanRaspaud' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms c4_contains_tree02_13_fanRaspaud

end Findagraph.Multipole
