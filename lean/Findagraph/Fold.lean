/-!
# The fold: one algebra, every question

Models `findagraph::cat::fold`. A graph is a list of operations (open a vertex, attach a cell, close
a vertex). A `Machine` gives each operation a finite list of outcomes, each with a choice that was
made, and a commutative semiring says what is asked of the solutions. The theorems are the reasons
why the engine may work the way it does:

* `value_eq_sum_solutions`: the fold is the sum over all solutions, although it never lists them;
* `fold_counts`, `fold_decides`: so in the natural numbers it counts them, and in the Booleans it
  says whether there is one;
* `value_change`: homomorphisms of semirings commute with the fold (one algebra, every question);
* `total_advance`, `total_merge`, `total_perm`: the table of states can be computed forwards, and
  equal states can be merged by adding their weights;
* `value_reorder`: operations that commute can be done in any order;
* `value_symmetry`: states that differ by a symmetry of the remaining operations can be merged.
-/

namespace Findagraph.Fold

/-- A commutative semiring. -/
structure Semi (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_zero : ∀ a, mul a zero = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace Semi

variable {R : Type} (K : Semi R)

def sum (l : List R) : R := l.foldr K.add K.zero

def prod (l : List R) : R := l.foldr K.mul K.one

theorem sum_nil : K.sum [] = K.zero := rfl

theorem sum_cons (a : R) (l : List R) : K.sum (a :: l) = K.add a (K.sum l) := rfl

theorem zero_add (a : R) : K.add K.zero a = a := by
  rw [K.add_comm, K.add_zero]

theorem add_mul (a b c : R) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]

theorem add_left_comm (a b c : R) : K.add a (K.add b c) = K.add b (K.add a c) := by
  rw [← K.add_assoc, K.add_comm a b, K.add_assoc]

theorem sum_append (l m : List R) : K.sum (l ++ m) = K.add (K.sum l) (K.sum m) := by
  induction l with
  | nil => rw [List.nil_append, K.sum_nil, K.zero_add]
  | cons a l ih => rw [List.cons_append, K.sum_cons, K.sum_cons, ih, K.add_assoc]

theorem sum_perm {l m : List R} (h : l.Perm m) : K.sum l = K.sum m := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [K.sum_cons, K.sum_cons, ih]
  | swap a b l => rw [K.sum_cons, K.sum_cons, K.sum_cons, K.sum_cons, K.add_left_comm]
  | trans _ _ h₁ h₂ => rw [h₁, h₂]

theorem mul_sum (a : R) (l : List R) : K.mul a (K.sum l) = K.sum (l.map (K.mul a)) := by
  induction l with
  | nil => exact K.mul_zero a
  | cons b l ih => rw [K.sum_cons, K.mul_add, ih, List.map_cons, K.sum_cons]

/-- Sum over a union of lists, one list for each element of `l`. -/
theorem sum_flatMap {α β : Type} (l : List α) (f : α → List β) (w : β → R) :
    K.sum ((l.flatMap f).map w) = K.sum (l.map fun a => K.sum ((f a).map w)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, K.sum_append, ih, List.map_cons, K.sum_cons]

end Semi

/-- What an algebra does with each operation: the possible next states, each with the choice that
leads to it. `accept` says which states may end the run. -/
structure Machine (Op State Choice : Type) where
  step : Op → State → List (State × Choice)
  accept : State → Bool

section

variable {Op State Choice R : Type}

/-- All solutions: the lists of choices of the runs that end in an accepted state. -/
def solutions (M : Machine Op State Choice) : List Op → State → List (List Choice)
  | [], s => if M.accept s then [[]] else []
  | o :: os, s => (M.step o s).flatMap fun p => (solutions M os p.1).map fun l => p.2 :: l

/-- One operation as a linear map on functions of the state. -/
def act (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice) (o : Op) (f : State → R) :
    State → R :=
  fun s => K.sum ((M.step o s).map fun p => K.mul (atom p.2) (f p.1))

/-- The fold: the composite of all operations, applied to the accepted states. -/
def value (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice) : List Op → State → R
  | [], s => if M.accept s then K.one else K.zero
  | o :: os, s => act K atom M o (value K atom M os) s

/-- The weight of a solution. -/
def weight (K : Semi R) (atom : Choice → R) (l : List Choice) : R := K.prod (l.map atom)

/-- **The fold is the sum over all solutions of the product of their choices.** -/
theorem value_eq_sum_solutions (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice)
    (os : List Op) (s : State) :
    value K atom M os s = K.sum ((solutions M os s).map (weight K atom)) := by
  induction os generalizing s with
  | nil =>
    cases h : M.accept s with
    | true => simp [value, solutions, h, weight, Semi.prod, Semi.sum, K.add_zero]
    | false => simp [value, solutions, h, Semi.sum]
  | cons o os ih =>
    have h : ∀ p : State × Choice,
        K.mul (atom p.2) (value K atom M os p.1) =
          K.sum (((solutions M os p.1).map fun l => p.2 :: l).map (weight K atom)) := by
      intro p
      rw [ih, K.mul_sum, List.map_map, List.map_map]
      rfl
    show K.sum ((M.step o s).map fun p => K.mul (atom p.2) (value K atom M os p.1)) = _
    rw [funext h]
    exact (K.sum_flatMap (M.step o s) _ (weight K atom)).symm

/-- The natural numbers. -/
def counting : Semi Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_zero := Nat.add_zero
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  mul_one := Nat.mul_one
  mul_comm := Nat.mul_comm
  mul_assoc := Nat.mul_assoc
  mul_zero := Nat.mul_zero
  mul_add := Nat.mul_add

/-- The Booleans with "or" and "and". -/
def deciding : Semi Bool where
  zero := false
  one := true
  add := or
  mul := and
  add_zero := by decide
  add_comm := by decide
  add_assoc := by decide
  mul_one := by decide
  mul_comm := by decide
  mul_assoc := by decide
  mul_zero := by decide
  mul_add := by decide

/-- With every choice worth 1, the fold counts the solutions. -/
theorem fold_counts (M : Machine Op State Choice) (os : List Op) (s : State) :
    value counting (fun _ => 1) M os s = (solutions M os s).length := by
  rw [value_eq_sum_solutions]
  have hw : ∀ l : List Choice, weight counting (fun _ => 1) l = 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      show 1 * weight counting (fun _ => 1) l = 1
      rw [ih]
  generalize solutions M os s = sols
  induction sols with
  | nil => rfl
  | cons l sols ih =>
    rw [List.map_cons, Semi.sum_cons, ih, hw, List.length_cons]
    exact Nat.add_comm 1 _

/-- With every choice worth `true`, the fold says whether there is a solution. -/
theorem fold_decides (M : Machine Op State Choice) (os : List Op) (s : State) :
    value deciding (fun _ => true) M os s = true ↔ solutions M os s ≠ [] := by
  rw [value_eq_sum_solutions]
  have hw : ∀ l : List Choice, weight deciding (fun _ => true) l = true := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      show (true && weight deciding (fun _ => true) l) = true
      rw [ih]
      rfl
  cases solutions M os s with
  | nil => simp [Semi.sum, deciding]
  | cons l sols =>
    rw [List.map_cons, Semi.sum_cons, hw]
    exact ⟨fun _ => List.cons_ne_nil l sols, fun _ => rfl⟩

/-- A homomorphism of semirings. -/
structure Hom {S : Type} (K : Semi R) (L : Semi S) where
  map : R → S
  map_zero : map K.zero = L.zero
  map_one : map K.one = L.one
  map_add : ∀ a b, map (K.add a b) = L.add (map a) (map b)
  map_mul : ∀ a b, map (K.mul a b) = L.mul (map a) (map b)

theorem Hom.map_sum {S : Type} {K : Semi R} {L : Semi S} (h : Hom K L) (l : List R) :
    h.map (K.sum l) = L.sum (l.map h.map) := by
  induction l with
  | nil => exact h.map_zero
  | cons a l ih => rw [K.sum_cons, h.map_add, ih, List.map_cons, L.sum_cons]

/-- **Change of semiring.** Answering in `K` and translating the answer to `L` is the same as
answering in `L`. With polynomials for `K`, one fold gives every count, sum and optimum that a
homomorphism can read off. -/
theorem value_change {S : Type} {K : Semi R} {L : Semi S} (h : Hom K L) (atom : Choice → R)
    (M : Machine Op State Choice) (os : List Op) (s : State) :
    h.map (value K atom M os s) = value L (fun c => h.map (atom c)) M os s := by
  induction os generalizing s with
  | nil =>
    cases ha : M.accept s with
    | true => simp [value, ha, h.map_one]
    | false => simp [value, ha, h.map_zero]
  | cons o os ih =>
    have hp : ∀ p : State × Choice,
        h.map (K.mul (atom p.2) (value K atom M os p.1)) =
          L.mul (h.map (atom p.2)) (value L (fun c => h.map (atom c)) M os p.1) := by
      intro p
      rw [h.map_mul, ih]
    show h.map (K.sum ((M.step o s).map fun p => K.mul (atom p.2) (value K atom M os p.1))) = _
    rw [h.map_sum, List.map_map]
    exact congrArg (fun f => L.sum ((M.step o s).map f)) (funext hp)

/-! ## The table of states -/

/-- What a table of weighted states is worth if the operations `os` are still to come. -/
def total (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice) (os : List Op)
    (table : List (State × R)) : R :=
  K.sum (table.map fun e => K.mul e.2 (value K atom M os e.1))

/-- The next table: every state moves to all its outcomes. -/
def advance (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice) (o : Op)
    (table : List (State × R)) : List (State × R) :=
  table.flatMap fun e => (M.step o e.1).map fun p => (p.1, K.mul e.2 (atom p.2))

/-- Working forwards from the table gives the same as the definition, which works backwards. -/
theorem total_advance (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice) (o : Op)
    (os : List Op) (table : List (State × R)) :
    total K atom M os (advance K atom M o table) = total K atom M (o :: os) table := by
  have h : ∀ e : State × R,
      K.sum (((M.step o e.1).map fun p => (p.1, K.mul e.2 (atom p.2))).map
        fun e => K.mul e.2 (value K atom M os e.1)) =
      K.mul e.2 (value K atom M (o :: os) e.1) := by
    intro e
    show _ = K.mul e.2 (K.sum ((M.step o e.1).map fun p => K.mul (atom p.2) (value K atom M os p.1)))
    rw [K.mul_sum, List.map_map, List.map_map]
    exact congrArg (fun f => K.sum ((M.step o e.1).map f)) (funext fun p => K.mul_assoc _ _ _)
  unfold total advance
  rw [K.sum_flatMap]
  exact congrArg (fun f => K.sum (table.map f)) (funext h)

/-- Two entries with the same state can be merged by adding their weights. -/
theorem total_merge (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice) (os : List Op)
    (s : State) (a b : R) (table : List (State × R)) :
    total K atom M os ((s, a) :: (s, b) :: table) = total K atom M os ((s, K.add a b) :: table) := by
  simp only [total, List.map_cons, Semi.sum_cons]
  rw [K.add_mul, K.add_assoc]

/-- The order of the entries does not matter, as for a hash table. -/
theorem total_perm (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice) (os : List Op)
    {t u : List (State × R)} (h : t.Perm u) : total K atom M os t = total K atom M os u :=
  K.sum_perm (h.map _)

/-- A state can be replaced by one of the same value. -/
theorem total_replace (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice) (os : List Op)
    {s t : State} (h : value K atom M os s = value K atom M os t) (a : R)
    (table : List (State × R)) :
    total K atom M os ((s, a) :: table) = total K atom M os ((t, a) :: table) := by
  simp only [total, List.map_cons, Semi.sum_cons, h]

/-! ## Order and symmetry -/

/-- Two operations commute as linear maps. -/
def Commute (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice) (a b : Op) : Prop :=
  ∀ f : State → R, act K atom M a (act K atom M b f) = act K atom M b (act K atom M a f)

/-- Lists of operations that differ by exchanging neighbors that commute. -/
inductive Reorder (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice) :
    List Op → List Op → Prop
  | refl (os : List Op) : Reorder K atom M os os
  | swap (a b : Op) (os : List Op) (h : Commute K atom M a b) :
      Reorder K atom M (a :: b :: os) (b :: a :: os)
  | cons (o : Op) {os os' : List Op} (h : Reorder K atom M os os') :
      Reorder K atom M (o :: os) (o :: os')
  | trans {x y z : List Op} (h₁ : Reorder K atom M x y) (h₂ : Reorder K atom M y z) :
      Reorder K atom M x z

theorem value_cons (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice) (o : Op)
    (os : List Op) : value K atom M (o :: os) = act K atom M o (value K atom M os) := rfl

/-- **The value does not depend on the order** in which commuting operations are done, so any
order of the vertices of a graph may be used, and the best one is chosen for speed only. -/
theorem value_reorder (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice)
    {x y : List Op} (h : Reorder K atom M x y) : value K atom M x = value K atom M y := by
  induction h with
  | refl => rfl
  | swap a b os h => simp only [value_cons]; exact h _
  | cons o _ ih => simp only [value_cons, ih]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- A renaming `op` of the operations and `state` of the states that the machine respects, such as
exchanging two vertices everywhere. -/
structure Symmetry (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice) where
  op : Op → Op
  state : State → State
  accept : ∀ s, M.accept (state s) = M.accept s
  act : ∀ o (f : State → R) s, act K atom M (op o) f (state s) = act K atom M o (fun t => f (state t)) s

theorem value_rename (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice)
    (r : Symmetry K atom M) (os : List Op) (s : State) :
    value K atom M (os.map r.op) (r.state s) = value K atom M os s := by
  induction os generalizing s with
  | nil => simp only [List.map_nil, value, r.accept]
  | cons o os ih =>
    rw [List.map_cons, value_cons, value_cons, r.act]
    exact congrArg (fun f => Fold.act K atom M o f s) (funext ih)

/-- **Merging symmetric states is sound.** If renaming only reorders the operations still to come,
then a state and its renaming have the same value. With `total_replace` and `total_merge`, the
fold may keep one of them and add up the weights. This is why it stays small on graphs with many
vertices that have the same neighbors. -/
theorem value_symmetry (K : Semi R) (atom : Choice → R) (M : Machine Op State Choice)
    (r : Symmetry K atom M) (os : List Op) (h : Reorder K atom M (os.map r.op) os) (s : State) :
    value K atom M os (r.state s) = value K atom M os s :=
  (congrFun (value_reorder K atom M h) (r.state s)).symm.trans (value_rename K atom M r os s)

end

end Findagraph.Fold
