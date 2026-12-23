import Findagraph.SimpleGraph

namespace Findagraph

/-!
# Feasibility Bounds & Pruning Soundness

Formalizes the core graph-theoretic inequalities enforced by
`findagraph::propagator::check_feasibility`:
- Bipartite parity (`bipartite_regular_even_n`), triangle-freeness, and 2-colorability
- Triangle-free degree-pair bound and Mantel's theorem (`4 * |E| ≤ n^2`)
- Coloring & clique bounds (`clique_le_colors`, `greedy_coloring_bound`)
- Planar Euler edge bounds (`m ≤ 3n - 6`, `m ≤ 2n - 4`) and benchmark #2 impossibility
- Moore bounds for diameter `≤ 2` (`n ≤ 1 + Δ^2`) and girth `≥ 5` (`n ≥ 1 + k^2`)
-/

namespace SGraph

variable {n : Nat}

/-- `G` is bipartite with side assignment `side : Fin n → Bool`. -/
def IsBipartiteWith (G : SGraph n) (side : Fin n → Bool) : Prop :=
  ∀ u v, G.adj u v = true → side u ≠ side v

/-- `G` is triangle-free (no 3 mutually adjacent vertices). -/
def IsTriangleFree (G : SGraph n) : Prop :=
  ∀ u v w, G.adj u v = true → G.adj v w = true → G.adj u w = false

/-- `G` has a proper `c`-coloring. -/
def IsProperColoring (G : SGraph n) (c : Nat) (col : Fin n → Fin c) : Prop :=
  ∀ u v, G.adj u v = true → col u ≠ col v

/-- `C` is a clique (list of distinct pairwise-adjacent vertices). -/
def IsClique (G : SGraph n) (C : List (Fin n)) : Prop :=
  C.Nodup ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.adj u v = true

/-! ## Bipartite Bounds (Propagator Rules 8, 15, 16) -/

/-- Every bipartite graph is triangle-free. -/
theorem bipartite_triangle_free (G : SGraph n) (side : Fin n → Bool)
    (hb : G.IsBipartiteWith side) : G.IsTriangleFree := by
  intro u v w huv hvw
  have h1 := hb u v huv
  have h2 := hb v w hvw
  have heq : side u = side w := by
    cases hu : side u <;> cases hv : side v <;> cases hw : side w <;> simp_all
  cases huw : G.adj u w
  · rfl
  · exact absurd heq (hb u w huw)

/-- Every bipartite graph admits a proper 2-coloring (hence `χ ≤ 2`). -/
theorem bipartite_two_colorable (G : SGraph n) (side : Fin n → Bool)
    (hb : G.IsBipartiteWith side) :
    ∃ col : Fin n → Fin 2, G.IsProperColoring 2 col := by
  refine ⟨fun v => if side v then 1 else 0, ?_⟩
  intro u v huv
  have h := hb u v huv
  cases hu : side u <;> cases hv : side v <;> simp_all

/-- Every edge between `A = {v | side v = true}` and `B = {v | side v = false}`
is counted once on each side: `∑_{u ∈ A} deg u = ∑_{v ∈ B} deg v`. -/
theorem bipartite_degSum_eq (G : SGraph n) (side : Fin n → Bool)
    (hb : G.IsBipartiteWith side) :
    sumList (List.finRange n) (fun u => if side u then G.deg u else 0) =
    sumList (List.finRange n) (fun v => if !side v then G.deg v else 0) := by
  have hL :
      sumList (List.finRange n) (fun u => if side u then G.deg u else 0) =
      sumList (List.finRange n) (fun u =>
        sumList (List.finRange n) (fun v => if side u && !side v && G.adj u v then 1 else 0)) := by
    apply sumList_congr
    intro u _
    cases hu : side u
    · simp [sumList_const]
    · simp only [↓reduceIte, deg, countFin, Bool.true_and]
      apply sumList_congr
      intro v _
      cases ha : G.adj u v
      · simp
      · have hne := hb u v ha
        cases hv : side v <;> simp_all
  have hR :
      sumList (List.finRange n) (fun v => if !side v then G.deg v else 0) =
      sumList (List.finRange n) (fun v =>
        sumList (List.finRange n) (fun u => if side u && !side v && G.adj u v then 1 else 0)) := by
    apply sumList_congr
    intro v _
    cases hv : side v
    · simp only [Bool.not_false, ↓reduceIte, deg, countFin, Bool.and_true]
      apply sumList_congr
      intro u _
      rw [G.symm v u]
      cases ha : G.adj u v
      · simp
      · have hne := hb u v ha
        cases hu : side u <;> simp_all
    · simp [sumList_const]
  rw [hL, hR, sumList_swap]

/-- Bipartite `k`-regular graph with `k ≥ 1` has even `n` (propagator rule 8). -/
theorem bipartite_regular_even_n (G : SGraph n) (side : Fin n → Bool) (k : Nat)
    (hb : G.IsBipartiteWith side) (hreg : G.IsRegular k) (hk : 1 ≤ k) :
    n % 2 = 0 := by
  have hdeg := G.bipartite_degSum_eq side hb
  have hside : ∀ (p : Fin n → Bool),
      sumList (List.finRange n) (fun u => if p u then G.deg u else 0) = k * countFin n p := by
    intro p
    unfold countFin
    have hmul : ∀ (l : List (Fin n)),
        sumList l (fun u => if p u then k else 0) = k * sumList l (fun u => if p u then 1 else 0) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [sumList_cons, ih]
        cases p a <;> simp [Nat.mul_add]
    rw [sumList_congr (g := fun u => if p u then k else 0) (fun u _ => by
      cases p u <;> simp [hreg u])]
    exact hmul (List.finRange n)
  rw [hside side, hside (fun v => !side v)] at hdeg
  have hcard : countFin n side = countFin n (fun v => !side v) :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hdeg
  have htot := countFin_not n side
  omega

/-! ## Triangle-Free Bounds & Mantel's Theorem (Propagator Rules 9, 15) -/

/-- In a triangle-free graph, adjacent vertices have disjoint neighborhoods,
so `deg u + deg v ≤ n`. -/
theorem triangle_free_deg_add_le_n (G : SGraph n) (htf : G.IsTriangleFree)
    (u v : Fin n) (huv : G.adj u v = true) :
    G.deg u + G.deg v ≤ n := by
  have hdisj : ∀ w, ¬(G.adj u w = true ∧ G.adj v w = true) := by
    intro w ⟨huw, hvw⟩
    have := htf u v w huv hvw
    rw [huw] at this
    cases this
  rw [deg, deg, countFin_add_disjoint n (G.adj u) (G.adj v) hdisj]
  have := countFin_le n (fun w => G.adj u w || G.adj v w) (fun _ => true) (by intro _ _; rfl)
  rw [countFin_true] at this
  exact this

/-- In a triangle-free graph, no clique has size `> 2` (propagator rule 15). -/
theorem triangle_free_clique_le_two (G : SGraph n) (htf : G.IsTriangleFree)
    (C : List (Fin n)) (hc : G.IsClique C) :
    C.length ≤ 2 := by
  match C with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | a :: b :: c :: _ =>
    have ⟨hnd, hadj⟩ := hc
    have ⟨ha, hnd1⟩ := List.nodup_cons.mp hnd
    have ⟨hb, _⟩ := List.nodup_cons.mp hnd1
    have hab : a ≠ b := fun h => ha (by simp [h])
    have hbc : b ≠ c := fun h => hb (by simp [h])
    have hac : a ≠ c := fun h => ha (by simp [h])
    have e1 := hadj a (by simp) b (by simp) hab
    have e2 := hadj b (by simp) c (by simp) hbc
    have e3 := hadj a (by simp) c (by simp) hac
    have hfalse := htf a b c e1 e2
    rw [e3] at hfalse
    cases hfalse

/-- Reindex a graph by an embedding `emb : Fin m → Fin n`. -/
def induce {m : Nat} (G : SGraph n) (emb : Fin m → Fin n) : SGraph m where
  adj i j := G.adj (emb i) (emb j)
  symm i j := G.symm (emb i) (emb j)
  irrefl i := G.irrefl (emb i)

theorem induce_triangle_free {m : Nat} (G : SGraph n) (htf : G.IsTriangleFree)
    (emb : Fin m → Fin n) : (G.induce emb).IsTriangleFree := by
  intro i j k hij hjk
  exact htf (emb i) (emb j) (emb k) hij hjk

/-- Skip embedding `Fin k → Fin (k + 1)` omitting `a`. -/
private def skipFin {k : Nat} (a : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  if i.val < a.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private theorem skipFin_ne {k : Nat} (a : Fin (k + 1)) (i : Fin k) : skipFin a i ≠ a := by
  unfold skipFin
  split
  · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega

private theorem skipFin_inj {k : Nat} (a : Fin (k + 1)) {i j : Fin k}
    (h : skipFin a i = skipFin a j) : i = j := by
  unfold skipFin at h
  have hv := congrArg Fin.val h
  split at hv <;> split at hv <;> (dsimp at hv; exact Fin.ext (by omega))

private theorem exists_skipFin_eq {k : Nat} {a b : Fin (k + 1)} (h : b ≠ a) :
    ∃ i : Fin k, skipFin a i = b := by
  have hval : b.val ≠ a.val := fun hv => h (Fin.ext hv)
  by_cases hlt : b.val < a.val
  · refine ⟨⟨b.val, by omega⟩, ?_⟩
    unfold skipFin; simp [hlt]
  · refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
    unfold skipFin
    have hnot : ¬(b.val - 1 < a.val) := by omega
    simp only [hnot, ↓reduceIte]
    exact Fin.ext (by dsimp; omega)

private theorem sum_fin_split {k : Nat} (a : Fin (k + 1)) (f : Fin (k + 1) → Nat) :
    sumList (List.finRange (k + 1)) f = f a + sumList (List.finRange k) (fun i => f (skipFin a i)) := by
  have h1 : ∀ (g : Fin (k + 1) → Nat),
      sumList (List.finRange (k + 1)) g = g a + sumList (List.finRange (k + 1)) (fun x => if x = a then 0 else g x) := by
    intro g
    have heq : ∀ x ∈ List.finRange (k + 1),
        g x = (if x = a then g a else 0) + (if x = a then 0 else g x) := by
      intro x _; by_cases h : x = a <;> simp [h]
    rw [sumList_congr heq, sumList_add,
        sumList_ite_eq (List.finRange (k + 1)) (List.nodup_finRange (k + 1)) a (List.mem_finRange a) (g a)]
  have hsum_skip :
      sumList (List.finRange (k + 1)) (fun x => if x = a then 0 else f x) =
      sumList (List.finRange k) (fun i => f (skipFin a i)) := by
    have heq_list : ∀ (s : List (Fin (k + 1))), s.Nodup →
        sumList s (fun x => if x = a then 0 else f x) =
        sumList (List.finRange k) (fun i => if skipFin a i ∈ s then f (skipFin a i) else 0) := by
      intro s hnd
      induction s with
      | nil => simp [sumList_const]
      | cons b t ih =>
        have ⟨hbt, htnd⟩ := List.nodup_cons.mp hnd
        simp only [sumList_cons, ih htnd]
        by_cases hba : b = a
        · subst hba
          simp only [↓reduceIte, Nat.zero_add]
          apply sumList_congr
          intro i _
          have hne : skipFin b i ≠ b := skipFin_ne b i
          simp [hne]
        · simp only [hba, ↓reduceIte]
          obtain ⟨j, hj⟩ := exists_skipFin_eq hba
          have hsplit : ∀ i ∈ List.finRange k,
              (if skipFin a i ∈ b :: t then f (skipFin a i) else 0) =
              (if i = j then f b else 0) + (if skipFin a i ∈ t then f (skipFin a i) else 0) := by
            intro i _
            by_cases hij : i = j
            · subst hij
              simp [hj, hbt]
            · have hne : skipFin a i ≠ b := fun heq => hij (skipFin_inj a (heq.trans hj.symm))
              simp [hij, hne]
          rw [sumList_congr hsplit, sumList_add,
              sumList_ite_eq (List.finRange k) (List.nodup_finRange k) j (List.mem_finRange j) (f b)]
    rw [heq_list (List.finRange (k + 1)) (List.nodup_finRange (k + 1))]
    apply sumList_congr
    intro i _
    simp [List.mem_finRange]
  rw [h1 f, hsum_skip]

/-- Removing one vertex `a` drops `degSum` by exactly `2 * deg a`. -/
theorem degSum_delete_one {k : Nat} (G : SGraph (k + 1)) (a : Fin (k + 1)) :
    G.degSum = (G.induce (skipFin a)).degSum + 2 * G.deg a := by
  have hdeg_split : ∀ (u : Fin k),
      G.deg (skipFin a u) = (G.induce (skipFin a)).deg u + (if G.adj (skipFin a u) a then 1 else 0) := by
    intro u
    change sumList (List.finRange (k + 1)) (fun v => if G.adj (skipFin a u) v then 1 else 0) =
      sumList (List.finRange k) (fun v => if G.adj (skipFin a u) (skipFin a v) then 1 else 0) +
      (if G.adj (skipFin a u) a then 1 else 0)
    rw [sum_fin_split a (fun v => if G.adj (skipFin a u) v then 1 else 0)]
    omega
  unfold degSum
  rw [sum_fin_split a G.deg]
  rw [sumList_congr (fun u _ => hdeg_split u), sumList_add]
  have hsym : sumList (List.finRange k) (fun u => if G.adj (skipFin a u) a then 1 else 0) = G.deg a := by
    unfold deg countFin
    rw [sum_fin_split a (fun v => if G.adj a v then 1 else 0)]
    simp only [G.irrefl a, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    apply sumList_congr
    intro u _
    rw [G.symm (skipFin a u) a]
  rw [hsym]
  omega

/-- **Mantel's Theorem** (propagator rule 9):
Every triangle-free simple graph on `n` vertices satisfies `4 * |E| ≤ n^2`. -/
theorem mantel_theorem : ∀ (n : Nat) (G : SGraph n), G.IsTriangleFree →
    4 * G.numEdges ≤ n * n
  | 0, G, _ => by
    have : G.degSum = 0 := by unfold degSum; simp
    have : G.numEdges = 0 := by unfold numEdges; omega
    omega
  | 1, G, _ => by
    have h := G.max_edges_bound
    omega
  | k + 2, G, htf => by
    by_cases he : ∃ (u v : Fin (k + 2)), G.adj u v = true
    · obtain ⟨u, v, huv⟩ := he
      have hne_vu : v ≠ u := fun h => by subst h; simp [G.irrefl] at huv
      obtain ⟨v', hv'⟩ := exists_skipFin_eq hne_vu
      let G1 : SGraph (k + 1) := G.induce (skipFin u)
      let G2 : SGraph k := G1.induce (skipFin v')
      have htf2 : G2.IsTriangleFree :=
        induce_triangle_free G1 (induce_triangle_free G htf (skipFin u)) (skipFin v')
      have hih : 4 * G2.numEdges ≤ k * k := mantel_theorem k G2 htf2
      have h1 := degSum_delete_one G u
      have h2 := degSum_delete_one G1 v'
      have hdeg1 : G1.deg v' + 1 = G.deg v := by
        have hsum : G.deg v =
            (if G.adj (skipFin u v') u then 1 else 0) + G1.deg v' := by
          change sumList (List.finRange (k + 2)) (fun w => if G.adj v w then 1 else 0) =
            (if G.adj (skipFin u v') u then 1 else 0) +
            sumList (List.finRange (k + 1)) (fun w => if G.adj (skipFin u v') (skipFin u w) then 1 else 0)
          rw [show G.adj v = G.adj (skipFin u v') by rw [hv']]
          exact sum_fin_split u (fun w => if G.adj (skipFin u v') w then 1 else 0)
        have htrue : G.adj (skipFin u v') u = true := by
          rw [hv', G.symm]; exact huv
        rw [htrue] at hsum
        simp only [↓reduceIte] at hsum
        omega
      have hpair : G.deg u + G.deg v ≤ k + 2 :=
        G.triangle_free_deg_add_le_n htf u v huv
      have hhsG := G.handshaking
      have hhs2 := G2.handshaking
      have hsum : G.degSum = G2.degSum + 2 * (G.deg u + G.deg v - 1) := by
        have h1' : G.degSum = G1.degSum + 2 * G.deg u := h1
        have h2' : G1.degSum = G2.degSum + 2 * G1.deg v' := h2
        omega
      have hnum : G.numEdges = G2.numEdges + (G.deg u + G.deg v - 1) := by omega
      have hle : G.deg u + G.deg v - 1 ≤ k + 1 := by omega
      have hmul : (k + 2) * (k + 2) = k * k + 4 * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega
    · have hz : G.degSum = 0 := by
        unfold degSum
        rw [sumList_congr (g := fun _ => 0)]
        · simp [sumList_const]
        · intro u _
          unfold deg countFin
          rw [sumList_congr (g := fun _ => 0)]
          · simp [sumList_const]
          · intro v _
            cases ha : G.adj u v
            · rfl
            · exact absurd ⟨u, v, ha⟩ he
      have : G.numEdges = 0 := by unfold numEdges; omega
      omega

theorem mantel_div_four (G : SGraph n) (htf : G.IsTriangleFree) :
    G.numEdges ≤ (n * n) / 4 := by
  have := mantel_theorem n G htf
  omega

/-! ## Clique & Coloring Bounds (Propagator Rules 15, 16) -/

private theorem nodup_map_of_injOn {α β : Type} (f : α → β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih ht (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    have : a = b := hinj a (by simp) b (List.mem_cons_of_mem a hb) hfb.symm
    exact ha (this ▸ hb)

private theorem nodup_length_le_countFin {c : Nat} (l : List (Fin c)) (hnd : l.Nodup) :
    l.length ≤ countFin c (fun x => decide (x ∈ l)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨hat, htnd⟩ := List.nodup_cons.mp hnd
    have hsplit : countFin c (fun x => decide (x ∈ a :: t)) =
        countFin c (fun x => decide (x = a)) + countFin c (fun x => decide (x ∈ t)) := by
      have hdisj : ∀ x, ¬(decide (x = a) = true ∧ decide (x ∈ t) = true) := by
        intro x ⟨he, hm⟩
        have hxa : x = a := of_decide_eq_true he
        have hxt : x ∈ t := of_decide_eq_true hm
        exact hat (hxa ▸ hxt)
      rw [countFin_add_disjoint c _ _ hdisj]
      unfold countFin
      apply sumList_congr
      intro x _
      by_cases h1 : x = a <;> by_cases h2 : x ∈ t <;> simp [h1, h2]
    rw [hsplit, countFin_eq_one, List.length_cons]
    have := ih htnd
    omega

/-- **Clique–Coloring Bound** (propagator rule 15):
If `G` has a proper `c`-coloring and a clique `C`, then `|C| ≤ c` (i.e. `ω ≤ χ`). -/
theorem clique_le_colors (G : SGraph n) (c : Nat) (col : Fin n → Fin c)
    (hcol : G.IsProperColoring c col) (C : List (Fin n)) (hc : G.IsClique C) :
    C.length ≤ c := by
  have hnd_map : (C.map col).Nodup := by
    apply nodup_map_of_injOn col C hc.1
    intro x hx y hy hxy
    exact Classical.byContradiction (fun hne => hcol x y (hc.2 x hx y hy hne) hxy)
  have hle := nodup_length_le_countFin (C.map col) hnd_map
  have hmax := countFin_le c (fun x => decide (x ∈ C.map col)) (fun _ => true) (by intro _ _; rfl)
  rw [countFin_true] at hmax
  simp only [List.length_map] at hle
  omega

/-- Auxiliary: if `S` is a list of colors in `Fin c` with `S.length < c`,
there exists a color in `Fin c` not in `S`. -/
private theorem exists_unused_color {c : Nat} (S : List (Fin c)) (hlt : S.length < c) :
    ∃ col : Fin c, col ∉ S := by
  have hcnt : ∀ (L : List (Fin c)), countFin c (fun x => decide (x ∈ L)) ≤ L.length := by
    intro L
    induction L with
    | nil => simp [countFin_false]
    | cons a t ih =>
      unfold countFin at ih ⊢
      have hle : sumList (List.finRange c) (fun x => if decide (x ∈ a :: t) then 1 else 0) ≤
          sumList (List.finRange c) (fun x => if decide (x = a) then 1 else 0) +
          sumList (List.finRange c) (fun x => if decide (x ∈ t) then 1 else 0) := by
        rw [← sumList_add]
        apply sumList_le_sumList
        intro x _
        by_cases h1 : x = a <;> by_cases h2 : x ∈ t <;> simp [h1, h2]
      have h1' : sumList (List.finRange c) (fun x => if decide (x = a) then 1 else 0) = 1 :=
        countFin_eq_one c a
      have ih' : sumList (List.finRange c) (fun x => if decide (x ∈ t) then 1 else 0) ≤ t.length := ih
      rw [h1'] at hle
      simp only [List.length_cons]
      omega
  have hcntS := hcnt S
  have hnot := countFin_not c (fun x => decide (x ∈ S))
  have hpos : 0 < countFin c (fun x => !decide (x ∈ S)) := by omega
  exact Classical.byContradiction fun hall => by
    have hzero : countFin c (fun x => !decide (x ∈ S)) = 0 := by
      unfold countFin
      rw [sumList_congr (g := fun _ => 0)]
      · simp [sumList_const]
      · intro x _
        by_cases hx : x ∈ S
        · simp [hx]
        · exact absurd ⟨x, hx⟩ hall
    omega

/-- **Greedy Coloring Bound** (propagator rule 16):
Every simple graph with maximum degree `≤ Δ` admits a proper `(Δ + 1)`-coloring. -/
theorem greedy_coloring_bound : ∀ (n : Nat) (G : SGraph n) (Δ : Nat),
    (∀ v, G.deg v ≤ Δ) → ∃ col : Fin n → Fin (Δ + 1), G.IsProperColoring (Δ + 1) col
  | 0, _, Δ, _ => ⟨fun v => Fin.elim0 v, fun u => Fin.elim0 u⟩
  | k + 1, G, Δ, hmax => by
    let last : Fin (k + 1) := ⟨k, by omega⟩
    let G' : SGraph k := G.induce (skipFin last)
    have hmax' : ∀ u : Fin k, G'.deg u ≤ Δ := by
      intro u
      have h1 := hmax (skipFin last u)
      have hle : G'.deg u ≤ G.deg (skipFin last u) := by
        change sumList (List.finRange k) (fun v => if G.adj (skipFin last u) (skipFin last v) then 1 else 0) ≤
          sumList (List.finRange (k + 1)) (fun v => if G.adj (skipFin last u) v then 1 else 0)
        rw [sum_fin_split last (fun v => if G.adj (skipFin last u) v then 1 else 0)]
        omega
      omega
    obtain ⟨col', hcol'⟩ := greedy_coloring_bound k G' Δ hmax'
    let nbrs : List (Fin k) := (List.finRange k).filter (fun u => G.adj last (skipFin last u))
    let usedColors : List (Fin (Δ + 1)) := nbrs.map col'
    have hnbrs_len : nbrs.length = G.deg last := by
      have hfilt : ∀ (l : List (Fin k)) (p : Fin k → Bool),
          (l.filter p).length = sumList l (fun x => if p x then 1 else 0) := by
        intro l p
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons, sumList_cons]
          cases p a <;> simp [ih] <;> omega
      unfold nbrs
      rw [hfilt]
      unfold deg countFin
      rw [sum_fin_split last (fun v => if G.adj last v then 1 else 0)]
      simp [G.irrefl]
    have hlt : usedColors.length < Δ + 1 := by
      simp only [usedColors, List.length_map, hnbrs_len]
      have := hmax last
      omega
    obtain ⟨c0, hc0⟩ := exists_unused_color usedColors hlt
    refine ⟨fun v =>
      if h : v = last then c0
      else col' (Classical.choose (exists_skipFin_eq h)), ?_⟩
    intro u v huv
    by_cases hu : u = last
    · by_cases hv : v = last
      · rw [hu, hv, G.irrefl] at huv; cases huv
      · simp only [hu, hv, ↓reduceDIte]
        let j := Classical.choose (exists_skipFin_eq hv)
        have hj : skipFin last j = v := Classical.choose_spec (exists_skipFin_eq hv)
        intro heq
        apply hc0
        apply List.mem_map.mpr
        refine ⟨j, ?_, heq.symm⟩
        apply List.mem_filter.mpr
        exact ⟨List.mem_finRange j, by rw [hj, ← hu]; exact huv⟩
    · by_cases hv : v = last
      · simp only [hu, hv, ↓reduceDIte]
        let i := Classical.choose (exists_skipFin_eq hu)
        have hi : skipFin last i = u := Classical.choose_spec (exists_skipFin_eq hu)
        intro heq
        apply hc0
        apply List.mem_map.mpr
        refine ⟨i, ?_, heq⟩
        apply List.mem_filter.mpr
        refine ⟨List.mem_finRange i, ?_⟩
        rw [hi, ← hv, G.symm]; exact huv
      · simp only [hu, hv, ↓reduceDIte]
        let i := Classical.choose (exists_skipFin_eq hu)
        let j := Classical.choose (exists_skipFin_eq hv)
        have hi : skipFin last i = u := Classical.choose_spec (exists_skipFin_eq hu)
        have hj : skipFin last j = v := Classical.choose_spec (exists_skipFin_eq hv)
        apply hcol' i j
        show G.adj (skipFin last i) (skipFin last j) = true
        rw [hi, hj]
        exact huv

/-! ## Planar Euler Bounds (Propagator Rules 6, 7 & Benchmark #2) -/

/-- Euler's formula bound for planar simple graphs:
if `n + f = m + 2`, `3 * f ≤ 2 * m`, and `3 ≤ n`, then `m ≤ 3 * n - 6`. -/
theorem euler_planar_bound (n m f : Nat)
    (hn : 3 ≤ n) (heuler : n + f = m + 2) (hface : 3 * f ≤ 2 * m) :
    m ≤ 3 * n - 6 := by
  omega

/-- Euler's formula bound for triangle-free / bipartite planar simple graphs:
if `n + f = m + 2`, `4 * f ≤ 2 * m`, and `3 ≤ n`, then `m ≤ 2 * n - 4`. -/
theorem euler_planar_triangle_free_bound (n m f : Nat)
    (hn : 3 ≤ n) (heuler : n + f = m + 2) (hface : 4 * f ≤ 2 * m) :
    m ≤ 2 * n - 4 := by
  omega

/-- **Benchmark #2 impossibility certificate**:
no planar bipartite graph has `n = 10` vertices and `m = 17` edges. -/
theorem benchmark2_unsat (f : Nat) (heuler : 10 + f = 17 + 2) (hface : 4 * f ≤ 2 * 17) :
    False := by
  have h := euler_planar_triangle_free_bound 10 17 f (by omega) heuler hface
  omega

/-! ## Moore Bounds (Propagator Rules 10, 11) -/

/-- Predicate: `G` has no 4-cycles (every pair of distinct vertices has at most 1 common neighbor). -/
def IsC4Free (G : SGraph n) : Prop :=
  ∀ u v w₁ w₂, u ≠ v →
    G.adj u w₁ = true → G.adj v w₁ = true →
    G.adj u w₂ = true → G.adj v w₂ = true →
    w₁ = w₂

/-- Predicate: every vertex in `G` is at distance `≤ 2` from root `r`. -/
def WithinDistTwo (G : SGraph n) (r : Fin n) : Prop :=
  ∀ v : Fin n, v = r ∨ G.adj r v = true ∨ ∃ u : Fin n, G.adj r u = true ∧ G.adj u v = true

/-- Helper: counting pairs `(u, w)` with `u ∈ N(r)` and `w ∈ N(u) \ {r}` equals
`sumList (List.finRange n) (fun u => if G.adj r u then G.deg u - 1 else 0)`. -/
private theorem deg_minus_one_sum (G : SGraph n) (r : Fin n) :
    sumList (List.finRange n) (fun u => if G.adj r u then G.deg u - 1 else 0) =
    sumList (List.finRange n) (fun u =>
      sumList (List.finRange n) (fun w => if G.adj r u && G.adj u w && !decide (w = r) then 1 else 0)) := by
  apply sumList_congr
  intro u _
  cases hru : G.adj r u
  · simp [sumList_const]
  · simp only [↓reduceIte, Bool.true_and]
    have hsplit : G.deg u =
        countFin n (fun w => G.adj u w && !decide (w = r)) + 1 := by
      have hur : G.adj u r = true := by rw [G.symm]; exact hru
      have hdisj : ∀ w, ¬((G.adj u w && !decide (w = r)) = true ∧ decide (w = r) = true) := by
        intro w ⟨h1, h2⟩; simp [h2] at h1
      have h := countFin_add_disjoint n (fun w => G.adj u w && !decide (w = r)) (fun w => decide (w = r)) hdisj
      have heq : (fun w => (G.adj u w && !decide (w = r)) || decide (w = r)) = G.adj u := by
        funext w
        by_cases hw : w = r
        · subst hw; simp [hur]
        · simp [hw]
      rw [heq, countFin_eq_one] at h
      exact h.symm
    have hsplit' : G.deg u =
        sumList (List.finRange n) (fun w => if G.adj u w && !decide (w = r) then 1 else 0) + 1 := hsplit
    omega

private theorem sumList_ite_const_mul {α : Type} (l : List α) (p : α → Bool) (m : Nat) :
    sumList l (fun x => if p x then m else 0) =
    sumList l (fun x => if p x then 1 else 0) * m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [sumList_cons, ih]
    cases p a <;> simp [Nat.add_mul]

/-- **Moore Bound for Diameter `≤ 2`** (propagator rule 11):
If `G` has maximum degree `≤ d` and every vertex is within distance 2 of some root `r`,
then `n ≤ 1 + d * d`. -/
theorem moore_diam_two_bound (G : SGraph n) (r : Fin n) (d : Nat)
    (hmax : ∀ v, G.deg v ≤ d) (hdiam : G.WithinDistTwo r) :
    n ≤ 1 + d * d := by
  have hcover : n ≤
      1 + G.deg r + sumList (List.finRange n) (fun u => if G.adj r u then G.deg u - 1 else 0) := by
    have hrhs :
        1 + G.deg r + sumList (List.finRange n) (fun u => if G.adj r u then G.deg u - 1 else 0) =
        sumList (List.finRange n) (fun w =>
          (if decide (w = r) then 1 else 0) +
          (if G.adj r w then 1 else 0) +
          sumList (List.finRange n) (fun u => if G.adj r u && G.adj u w && !decide (w = r) then 1 else 0)) := by
      rw [G.deg_minus_one_sum r, sumList_swap]
      rw [sumList_add, sumList_add]
      have h1 : sumList (List.finRange n) (fun w => if decide (w = r) then 1 else 0) = 1 :=
        countFin_eq_one n r
      rw [h1]
      rfl
    rw [hrhs]
    calc n = countFin n (fun _ => true) := (countFin_true n).symm
      _ ≤ _ := by
          unfold countFin
          apply sumList_le_sumList
          intro w _
          rcases hdiam w with rfl | h1 | ⟨u, hru, huw⟩
          · simp only [decide_true, ↓reduceIte]; omega
          · simp only [h1, ↓reduceIte]; omega
          · by_cases hwr : w = r
            · subst hwr; simp only [decide_true, ↓reduceIte]; omega
            · have hinner : 1 ≤ sumList (List.finRange n) (fun u => if G.adj r u && G.adj u w && !decide (w = r) then 1 else 0) :=
                countFin_pos_of_exists n (fun u => G.adj r u && G.adj u w && !decide (w = r)) u (by simp [hru, huw, hwr])
              exact Nat.le_trans hinner (Nat.le_add_left _ _)
  have hsum_le : sumList (List.finRange n) (fun u => if G.adj r u then G.deg u - 1 else 0) ≤
      G.deg r * (d - 1) := by
    calc sumList (List.finRange n) (fun u => if G.adj r u then G.deg u - 1 else 0)
        ≤ sumList (List.finRange n) (fun u => if G.adj r u then d - 1 else 0) :=
          sumList_le_sumList (fun u _ => by cases G.adj r u <;> simp; have := hmax u; omega)
      _ = G.deg r * (d - 1) := sumList_ite_const_mul (List.finRange n) (G.adj r) (d - 1)
  have hdr := hmax r
  have hcalc : G.deg r + G.deg r * (d - 1) ≤ d * d := by
    cases d with
    | zero => simp at hdr; simp [hdr]
    | succ d' =>
      simp only [Nat.add_sub_cancel]
      have : G.deg r + G.deg r * d' = G.deg r * (d' + 1) := by rw [Nat.mul_succ]; omega
      rw [this]
      exact Nat.mul_le_mul_right (d' + 1) hdr
  omega

/-- **Moore Bound for Girth `≥ 5`** (propagator rule 10):
If `G` is `k`-regular, triangle-free, and `C_4`-free with `n > 0`,
then `1 + k * k ≤ n`. -/
theorem moore_girth5_bound (G : SGraph n) (k : Nat) (hn : 0 < n)
    (hreg : G.IsRegular k) (htf : G.IsTriangleFree) (hc4 : G.IsC4Free) :
    1 + k * k ≤ n := by
  let r : Fin n := ⟨0, hn⟩
  have hsum_le :
      1 + G.deg r + sumList (List.finRange n) (fun u => if G.adj r u then G.deg u - 1 else 0) ≤ n := by
    have hlhs :
        1 + G.deg r + sumList (List.finRange n) (fun u => if G.adj r u then G.deg u - 1 else 0) =
        sumList (List.finRange n) (fun w =>
          (if decide (w = r) then 1 else 0) +
          (if G.adj r w then 1 else 0) +
          sumList (List.finRange n) (fun u => if G.adj r u && G.adj u w && !decide (w = r) then 1 else 0)) := by
      rw [G.deg_minus_one_sum r, sumList_swap]
      rw [sumList_add, sumList_add]
      have h1 : sumList (List.finRange n) (fun w => if decide (w = r) then 1 else 0) = 1 :=
        countFin_eq_one n r
      rw [h1]
      rfl
    rw [hlhs]
    calc _ ≤ countFin n (fun _ => true) := by
          unfold countFin
          apply sumList_le_sumList
          intro w _
          by_cases hwr : w = r
          · have hz : sumList (List.finRange n) (fun u => if G.adj r u && G.adj u w && !decide (w = r) then 1 else 0) = 0 := by
              rw [sumList_congr (g := fun _ => 0)]
              · simp [sumList_const]
              · intro u _; simp [hwr]
            rw [hz, hwr]
            simp [G.irrefl]
          · by_cases hrw : G.adj r w = true
            · have hz : sumList (List.finRange n) (fun u => if G.adj r u && G.adj u w && !decide (w = r) then 1 else 0) = 0 := by
                rw [sumList_congr (g := fun _ => 0)]
                · simp [sumList_const]
                · intro u _
                  cases hru : G.adj r u
                  · simp
                  · have hno : G.adj u w = false := by
                      have := htf r u w hru
                      cases huw : G.adj u w
                      · rfl
                      · have hfl := this huw; rw [hrw] at hfl; cases hfl
                    simp [hno]
              rw [hz]
              simp [hwr, hrw]
            · have hle1 : sumList (List.finRange n) (fun u => if G.adj r u && G.adj u w && !decide (w = r) then 1 else 0) ≤ 1 := by
                by_cases hex : ∃ u : Fin n, G.adj r u = true ∧ G.adj u w = true
                · obtain ⟨u0, hru0, hu0w⟩ := hex
                  calc sumList (List.finRange n) (fun u => if G.adj r u && G.adj u w && !decide (w = r) then 1 else 0)
                      ≤ sumList (List.finRange n) (fun u => if u = u0 then 1 else 0) := by
                        apply sumList_le_sumList
                        intro u _
                        by_cases huu : u = u0
                        · subst huu; simp [hru0, hu0w, hwr]
                        · cases hru : G.adj r u <;> cases huw : G.adj u w
                          · simp [huu]
                          · simp [huu]
                          · simp [huu]
                          · exfalso
                            have h1 := hc4 r w u u0 (Ne.symm hwr) hru (by rw [G.symm]; exact huw) hru0 (by rw [G.symm]; exact hu0w)
                            exact huu h1
                    _ = 1 := sumList_ite_eq (List.finRange n) (List.nodup_finRange n) u0 (List.mem_finRange u0) 1
                · rw [sumList_congr (g := fun _ => 0)]
                  · simp [sumList_const]
                  · intro u _
                    cases hru : G.adj r u <;> cases huw : G.adj u w
                    · simp
                    · simp
                    · simp
                    · exact absurd ⟨u, hru, huw⟩ hex
              have hdec : decide (w = r) = false := decide_eq_false hwr
              have hrb : G.adj r w = false := by cases h : G.adj r w <;> simp_all
              rw [hdec, hrb]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.not_false, Bool.and_true]
              have hle1' : sumList (List.finRange n) (fun u => if G.adj r u && G.adj u w then 1 else 0) ≤ 1 := by
                rw [hdec] at hle1
                simp only [Bool.not_false, Bool.and_true] at hle1
                exact hle1
              exact hle1'
      _ = n := countFin_true n
  have hsum_eq : sumList (List.finRange n) (fun u => if G.adj r u then G.deg u - 1 else 0) = k * (k - 1) := by
    rw [sumList_congr (g := fun u => if G.adj r u then k - 1 else 0) (fun u _ => by
      cases G.adj r u <;> simp [hreg u])]
    rw [sumList_ite_const_mul (List.finRange n) (G.adj r) (k - 1)]
    have : sumList (List.finRange n) (fun x => if G.adj r x then 1 else 0) = k := hreg r
    rw [this]
  rw [hreg r, hsum_eq] at hsum_le
  have hcalc : k + k * (k - 1) = k * k := by
    cases k with
    | zero => simp
    | succ k' => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ]; omega
  omega

end SGraph

end Findagraph

