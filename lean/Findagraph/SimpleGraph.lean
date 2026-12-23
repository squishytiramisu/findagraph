namespace Findagraph

/-!
# Simple Undirected Graphs & 2-Switch Invariance

Models `findagraph::graph::BitGraph` as a decidable, symmetric, irreflexive
adjacency relation on `Fin n`. All sums are computed over `List.finRange n`
so proofs stay self-contained in pure Lean 4 core (zero external dependencies).
-/

/-- Sum of `f` over a list of elements. -/
def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x acc => f x + acc) 0

@[simp] theorem sumList_nil {α : Type} (f : α → Nat) : sumList ([] : List α) f = 0 := rfl

@[simp] theorem sumList_cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    sumList (a :: l) f = f a + sumList l f := rfl

theorem sumList_congr {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [sumList_cons, ih]
    omega

theorem sumList_le_sumList {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    sumList l f ≤ sumList l g := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [sumList_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [sumList_cons, List.length_cons, ih]
    rw [Nat.succ_mul]
    omega

theorem sumList_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    sumList l₁ (fun a => sumList l₂ (fun b => f a b)) =
    sumList l₂ (fun b => sumList l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [sumList_nil]
    induction l₂ with
    | nil => rfl
    | cons _ t ih2 =>
      rw [sumList_cons, Nat.zero_add]
      exact ih2
  | cons a t ih =>
    simp only [sumList_cons, ih]
    rw [← sumList_add]

theorem sumList_ite_eq {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (c : Nat) :
    sumList l (fun x => if x = a then c else 0) = c := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    have ⟨hbt, htnd⟩ := List.nodup_cons.mp hnd
    simp only [sumList_cons]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      have hz : sumList t (fun x => if x = b then c else 0) = 0 := by
        rw [sumList_congr (g := fun _ => 0)]
        · simp [sumList_const]
        · intro x hx
          have : x ≠ b := fun h => hbt (h ▸ hx)
          simp [this]
      omega
    · simp only [hba, ↓reduceIte, Nat.zero_add]
      have hat : a ∈ t := by
        rcases List.mem_cons.mp ha with rfl | h
        · contradiction
        · exact h
      exact ih htnd hat

theorem sumList_ite_eq_not_mem {α : Type} [DecidableEq α] (l : List α)
    (a : α) (ha : a ∉ l) (c : Nat) :
    sumList l (fun x => if x = a then c else 0) = 0 := by
  rw [sumList_congr (g := fun _ => 0)]
  · simp [sumList_const]
  · intro x hx
    have : x ≠ a := fun h => ha (h ▸ hx)
    simp [this]

/-- Count of elements in `Fin n` satisfying a boolean predicate `p`. -/
def countFin (n : Nat) (p : Fin n → Bool) : Nat :=
  sumList (List.finRange n) (fun v => if p v then 1 else 0)

theorem countFin_le (n : Nat) (p q : Fin n → Bool)
    (h : ∀ v, p v = true → q v = true) :
    countFin n p ≤ countFin n q := by
  unfold countFin
  apply sumList_le_sumList
  intro v _
  cases hp : p v <;> cases hq : q v <;> simp_all

theorem countFin_add_disjoint (n : Nat) (p q : Fin n → Bool)
    (hdisj : ∀ v, ¬(p v = true ∧ q v = true)) :
    countFin n p + countFin n q = countFin n (fun v => p v || q v) := by
  unfold countFin
  rw [← sumList_add]
  apply sumList_congr
  intro v _
  cases hp : p v <;> cases hq : q v <;> simp_all

theorem countFin_true (n : Nat) : countFin n (fun _ => true) = n := by
  unfold countFin
  simp [sumList_const, List.length_finRange]

theorem countFin_false (n : Nat) : countFin n (fun _ => false) = 0 := by
  unfold countFin
  simp [sumList_const]

theorem countFin_eq_one (n : Nat) (a : Fin n) :
    countFin n (fun v => decide (v = a)) = 1 := by
  unfold countFin
  have := sumList_ite_eq (List.finRange n) (List.nodup_finRange n) a (List.mem_finRange a) 1
  rw [sumList_congr (g := fun x => if x = a then 1 else 0)]
  · exact this
  · intro x _
    by_cases h : x = a <;> simp [h]

theorem countFin_not (n : Nat) (p : Fin n → Bool) :
    countFin n p + countFin n (fun v => !p v) = n := by
  have h := countFin_add_disjoint n p (fun v => !p v) (by intro v ⟨h1, h2⟩; simp [h1] at h2)
  rw [h]
  have h2 : (fun v => p v || !p v) = (fun _ => true) := by
    funext v; cases p v <;> rfl
  rw [h2, countFin_true]

theorem countFin_pos_of_exists (n : Nat) (p : Fin n → Bool) (v : Fin n) (hv : p v = true) :
    1 ≤ countFin n p := by
  have h := countFin_le n (fun x => decide (x = v)) p (by
    intro x hx
    have : x = v := of_decide_eq_true hx
    exact this ▸ hv)
  rw [countFin_eq_one] at h
  exact h

/-- Simple undirected graph on `n` vertices (symmetric, irreflexive). -/
structure SGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

namespace SGraph

variable {n : Nat}

/-- Degree of vertex `v`. -/
def deg (G : SGraph n) (v : Fin n) : Nat :=
  countFin n (G.adj v)

/-- Sum of degrees over all vertices. -/
def degSum (G : SGraph n) : Nat :=
  sumList (List.finRange n) G.deg

/-- Number of ordered adjacent pairs `2 * |E|`. -/
def orderedEdges (G : SGraph n) : Nat :=
  sumList (List.finRange n) (fun u => sumList (List.finRange n) (fun v => if G.adj u v then 1 else 0))

/-- Number of unordered edges `|E| = degSum G / 2`. -/
def numEdges (G : SGraph n) : Nat :=
  degSum G / 2

/-- Every vertex degree is strictly less than `n` when `n > 0`. -/
theorem deg_lt_n (G : SGraph n) (v : Fin n) : G.deg v < n := by
  have hle : G.deg v + countFin n (fun u => decide (u = v)) ≤ n := by
    have hdisj : ∀ u, ¬(G.adj v u = true ∧ decide (u = v) = true) := by
      intro u ⟨ha, he⟩
      have : u = v := of_decide_eq_true he
      subst this
      simp [G.irrefl] at ha
    rw [deg, countFin_add_disjoint n _ _ hdisj]
    have := countFin_le n (fun u => G.adj v u || decide (u = v)) (fun _ => true) (by intro _ _; rfl)
    rw [countFin_true] at this
    exact this
  rw [countFin_eq_one] at hle
  omega

/-- Number of edges in the upper triangle `u < v`. -/
def upperEdges (G : SGraph n) : Nat :=
  sumList (List.finRange n) (fun u =>
    sumList (List.finRange n) (fun v => if u.val < v.val && G.adj u v then 1 else 0))

/-- Number of edges in the lower triangle `v < u`. -/
def lowerEdges (G : SGraph n) : Nat :=
  sumList (List.finRange n) (fun u =>
    sumList (List.finRange n) (fun v => if v.val < u.val && G.adj u v then 1 else 0))

theorem upperEdges_eq_lowerEdges (G : SGraph n) : G.upperEdges = G.lowerEdges := by
  unfold upperEdges lowerEdges
  rw [sumList_swap]
  apply sumList_congr
  intro u _
  apply sumList_congr
  intro v _
  rw [G.symm v u]

/-- Handshaking Lemma (exact parity form): `degSum G = 2 * upperEdges G`. -/
theorem handshaking_upper (G : SGraph n) : G.degSum = 2 * G.upperEdges := by
  have hsplit : G.degSum = G.upperEdges + G.lowerEdges := by
    unfold degSum deg countFin upperEdges lowerEdges
    rw [← sumList_add]
    apply sumList_congr
    intro u _
    rw [← sumList_add]
    apply sumList_congr
    intro v _
    by_cases hlt : u.val < v.val
    · have hgt : ¬ v.val < u.val := by omega
      cases G.adj u v <;> simp [hlt, hgt]
    · by_cases hgt : v.val < u.val
      · cases G.adj u v <;> simp [hlt, hgt]
      · have heq : u = v := Fin.ext (by omega)
        subst heq
        simp [G.irrefl]
  rw [hsplit, upperEdges_eq_lowerEdges]
  omega

/-- Handshaking Lemma: `degSum G = 2 * numEdges G`. -/
theorem handshaking (G : SGraph n) : G.degSum = 2 * G.numEdges := by
  unfold numEdges
  rw [G.handshaking_upper]
  omega

/-- `numEdges G` equals the exact count of unordered pairs `{u, v}` with `u < v`. -/
theorem numEdges_eq_upperEdges (G : SGraph n) : G.numEdges = G.upperEdges := by
  unfold numEdges
  rw [G.handshaking_upper]
  omega

/-- Handshaking parity: the sum of degrees of any simple graph is always even. -/
theorem degSum_even (G : SGraph n) : G.degSum % 2 = 0 := by
  rw [G.handshaking_upper]
  omega

/-- `k`-regularity predicate. -/
def IsRegular (G : SGraph n) (k : Nat) : Prop :=
  ∀ v : Fin n, G.deg v = k

theorem regular_degSum (G : SGraph n) (k : Nat) (hreg : G.IsRegular k) :
    G.degSum = n * k := by
  unfold degSum
  rw [sumList_congr (g := fun _ => k) (fun v _ => hreg v)]
  simp [sumList_const, List.length_finRange]

/-- In a `k`-regular simple graph, `n * k` is always even (propagator rule 2). -/
theorem regular_handshaking_parity (G : SGraph n) (k : Nat) (hreg : G.IsRegular k) :
    (n * k) % 2 = 0 := by
  rw [← G.regular_degSum k hreg]
  exact G.degSum_even

/-- In a `k`-regular simple graph on `n > 0` vertices, `k < n` (propagator rule 2). -/
theorem regular_lt_n (G : SGraph n) (k : Nat) (hn : 0 < n) (hreg : G.IsRegular k) :
    k < n := by
  have v0 : Fin n := ⟨0, hn⟩
  rw [← hreg v0]
  exact G.deg_lt_n v0

/-- Maximum degree edge bound: `(∀ v, G.deg v ≤ Δ) → 2 * G.numEdges ≤ n * Δ` (propagator rule 11). -/
theorem max_degree_edge_bound (G : SGraph n) (Δ : Nat) (hmax : ∀ v, G.deg v ≤ Δ) :
    2 * G.numEdges ≤ n * Δ := by
  rw [← G.handshaking]
  unfold degSum
  calc sumList (List.finRange n) G.deg
      ≤ sumList (List.finRange n) (fun _ => Δ) := sumList_le_sumList (fun v _ => hmax v)
    _ = n * Δ := by simp [sumList_const, List.length_finRange]

/-- Maximum simple graph edge bound: `2 * G.numEdges ≤ n * (n - 1)` (propagator rule 4). -/
theorem max_edges_bound (G : SGraph n) : 2 * G.numEdges ≤ n * (n - 1) := by
  apply G.max_degree_edge_bound (n - 1)
  intro v
  have := G.deg_lt_n v
  omega

theorem max_edges_div_two (G : SGraph n) : G.numEdges ≤ n * (n - 1) / 2 := by
  have := G.max_edges_bound
  omega

/-!
## Degree-Preserving 2-Switch (`BitGraph::two_switch`)

Replaces edges `{u, v}` and `{x, y}` with `{u, y}` and `{x, v}` when
`u, v, x, y` are pairwise distinct, `u ~ v`, `x ~ y`, `u ≁ y`, and `x ≁ v`.
-/

/-- Indicator for an undirected edge `{a, b}`. -/
def isEdgePair (a b p q : Fin n) : Bool :=
  (decide (p = a) && decide (q = b)) || (decide (p = b) && decide (q = a))

theorem isEdgePair_symm (a b p q : Fin n) :
    isEdgePair a b p q = isEdgePair a b q p := by
  unfold isEdgePair
  cases decide (p = a) <;> cases decide (q = b) <;>
  cases decide (p = b) <;> cases decide (q = a) <;> simp_all

theorem isEdgePair_irrefl (a b : Fin n) (hab : a ≠ b) (p : Fin n) :
    isEdgePair a b p p = false := by
  unfold isEdgePair
  by_cases h1 : p = a
  · subst h1; simp [hab]
  · simp [h1]

/-- Perform a 2-switch replacing `{u, v}, {x, y}` with `{u, y}, {x, v}`. -/
def twoSwitch (G : SGraph n) (u v x y : Fin n)
    (huv : u ≠ v) (_hux : u ≠ x) (huy : u ≠ y)
    (hvx : v ≠ x) (_hvy : v ≠ y) (hxy : x ≠ y) : SGraph n where
  adj a b :=
    if isEdgePair u v a b || isEdgePair x y a b then false
    else if isEdgePair u y a b || isEdgePair x v a b then true
    else G.adj a b
  symm a b := by
    rw [isEdgePair_symm u v a b, isEdgePair_symm x y a b,
        isEdgePair_symm u y a b, isEdgePair_symm x v a b, G.symm a b]
  irrefl a := by
    rw [isEdgePair_irrefl u v huv a, isEdgePair_irrefl x y hxy a,
        isEdgePair_irrefl u y huy a, isEdgePair_irrefl x v hvx.symm a, G.irrefl a]
    rfl

private theorem twoSwitch_deg_helper (n : Nat) (p : Fin n → Bool) (a b : Fin n)
    (hab : a ≠ b) (ha : p a = true) (hb : p b = false) :
    countFin n (fun w => if w = a then false else if w = b then true else p w) = countFin n p := by
  have h1 : countFin n p =
      countFin n (fun w => if w = a then false else p w) + 1 := by
    unfold countFin
    have hsplit : ∀ w ∈ List.finRange n,
        (if p w then 1 else 0) =
        (if (if w = a then false else p w) then 1 else 0) + (if w = a then 1 else 0) := by
      intro w _
      by_cases h : w = a
      · subst h; simp [ha]
      · simp [h]
    rw [sumList_congr hsplit, sumList_add,
        sumList_ite_eq (List.finRange n) (List.nodup_finRange n) a (List.mem_finRange a) 1]
  have h2 : countFin n (fun w => if w = a then false else if w = b then true else p w) =
      countFin n (fun w => if w = a then false else p w) + 1 := by
    unfold countFin
    have hsplit : ∀ w ∈ List.finRange n,
        (if (if w = a then false else if w = b then true else p w) then 1 else 0) =
        (if (if w = a then false else p w) then 1 else 0) + (if w = b then 1 else 0) := by
      intro w _
      by_cases hwa : w = a
      · subst hwa; simp [hab]
      · by_cases hwb : w = b
        · subst hwb; simp [hwa, hb]
        · simp [hwa, hwb]
    rw [sumList_congr hsplit, sumList_add,
        sumList_ite_eq (List.finRange n) (List.nodup_finRange n) b (List.mem_finRange b) 1]
  omega

/-- Every vertex keeps its exact degree after a valid 2-switch. -/
theorem twoSwitch_deg_eq (G : SGraph n) (u v x y : Fin n)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (e1 : G.adj u v = true) (e2 : G.adj x y = true)
    (ne1 : G.adj u y = false) (ne2 : G.adj x v = false)
    (w : Fin n) :
    (G.twoSwitch u v x y huv hux huy hvx hvy hxy).deg w = G.deg w := by
  have e1' : G.adj v u = true := by rw [G.symm]; exact e1
  have e2' : G.adj y x = true := by rw [G.symm]; exact e2
  have ne1' : G.adj y u = false := by rw [G.symm]; exact ne1
  have ne2' : G.adj v x = false := by rw [G.symm]; exact ne2
  by_cases hwu : w = u
  · subst hwu
    unfold deg twoSwitch
    dsimp only
    have hfun : (fun b =>
        if (isEdgePair w v w b || isEdgePair x y w b) = true then false
        else if (isEdgePair w y w b || isEdgePair x v w b) = true then true
        else G.adj w b) = (fun b => if b = v then false else if b = y then true else G.adj w b) := by
      funext b; unfold isEdgePair
      by_cases hbv : b = v
      · subst hbv; simp [huv, hux, huy]
      · by_cases hby : b = y
        · subst hby; simp [huv, hux, huy, hbv]
        · simp [huv, hux, huy, hbv, hby]
    rw [hfun]
    exact twoSwitch_deg_helper n (G.adj w) v y hvy e1 ne1
  · by_cases hwv : w = v
    · subst hwv
      unfold deg twoSwitch
      dsimp only
      have hfun : (fun b =>
          if (isEdgePair u w w b || isEdgePair x y w b) = true then false
          else if (isEdgePair u y w b || isEdgePair x w w b) = true then true
          else G.adj w b) = (fun b => if b = u then false else if b = x then true else G.adj w b) := by
        funext b; unfold isEdgePair
        by_cases hbu : b = u
        · subst hbu; simp [huv.symm, hvx, hvy]
        · by_cases hbx : b = x
          · subst hbx; simp [huv.symm, hvx, hvy, hbu]
          · simp [huv.symm, hvx, hvy, hbu, hbx]
      rw [hfun]
      exact twoSwitch_deg_helper n (G.adj w) u x hux e1' ne2'
    · by_cases hwx : w = x
      · subst hwx
        unfold deg twoSwitch
        dsimp only
        have hfun : (fun b =>
            if (isEdgePair u v w b || isEdgePair w y w b) = true then false
            else if (isEdgePair u y w b || isEdgePair w v w b) = true then true
            else G.adj w b) = (fun b => if b = y then false else if b = v then true else G.adj w b) := by
          funext b; unfold isEdgePair
          by_cases hby : b = y
          · subst hby; simp [hux.symm, hvx.symm]
          · by_cases hbv : b = v
            · subst hbv; simp [hux.symm, hvx.symm, hxy, hby]
            · simp [hux.symm, hvx.symm, hxy, hby, hbv]
        rw [hfun]
        exact twoSwitch_deg_helper n (G.adj w) y v hvy.symm e2 ne2
      · by_cases hwy : w = y
        · subst hwy
          unfold deg twoSwitch
          dsimp only
          have hfun : (fun b =>
              if (isEdgePair u v w b || isEdgePair x w w b) = true then false
              else if (isEdgePair u w w b || isEdgePair x v w b) = true then true
              else G.adj w b) = (fun b => if b = x then false else if b = u then true else G.adj w b) := by
            funext b; unfold isEdgePair
            by_cases hbx : b = x
            · subst hbx; simp [huy.symm, hvy.symm, hxy.symm]
            · by_cases hbu : b = u
              · subst hbu; simp [huy.symm, hvy.symm, hxy.symm, hbx]
              · simp [huy.symm, hvy.symm, hxy.symm, hbx, hbu]
          rw [hfun]
          exact twoSwitch_deg_helper n (G.adj w) x u hux.symm e2' ne1'
        · unfold deg twoSwitch countFin
          dsimp only
          apply sumList_congr
          intro b _
          unfold isEdgePair
          simp [hwu, hwv, hwx, hwy]

theorem twoSwitch_degSum_eq (G : SGraph n) (u v x y : Fin n)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (e1 : G.adj u v = true) (e2 : G.adj x y = true)
    (ne1 : G.adj u y = false) (ne2 : G.adj x v = false) :
    (G.twoSwitch u v x y huv hux huy hvx hvy hxy).degSum = G.degSum := by
  unfold degSum
  apply sumList_congr
  intro w _
  exact G.twoSwitch_deg_eq u v x y huv hux huy hvx hvy hxy e1 e2 ne1 ne2 w

theorem twoSwitch_numEdges_eq (G : SGraph n) (u v x y : Fin n)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (e1 : G.adj u v = true) (e2 : G.adj x y = true)
    (ne1 : G.adj u y = false) (ne2 : G.adj x v = false) :
    (G.twoSwitch u v x y huv hux huy hvx hvy hxy).numEdges = G.numEdges := by
  unfold numEdges
  rw [G.twoSwitch_degSum_eq u v x y huv hux huy hvx hvy hxy e1 e2 ne1 ne2]

theorem twoSwitch_regular_preserved (G : SGraph n) (u v x y : Fin n) (k : Nat)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (e1 : G.adj u v = true) (e2 : G.adj x y = true)
    (ne1 : G.adj u y = false) (ne2 : G.adj x v = false)
    (hreg : G.IsRegular k) :
    (G.twoSwitch u v x y huv hux huy hvx hvy hxy).IsRegular k := by
  intro w
  rw [G.twoSwitch_deg_eq u v x y huv hux huy hvx hvy hxy e1 e2 ne1 ne2 w]
  exact hreg w

end SGraph

end Findagraph
