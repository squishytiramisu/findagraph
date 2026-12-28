module

public import Impossible.Joint.Union

/-!
# Three families of graphs and their nine parameters

* `multi a b c`: the complete multipartite graph with `a` parts of one vertex, one part of `b` and
  one of `c ≥ b` vertices. It contains the complete, complete bipartite and star graphs.
* `split p q b`: a clique of `p` vertices, and `b` more vertices joined to the same `q` of them.
* `pend p h b`: a clique of `p` vertices, `b` pendant vertices at one of them and one pendant vertex
  at each of `h - 1` others.

`Has n c δ Δ ω χ α γ ν` says that some graph has these nine values.
-/

@[expose] public section

namespace Impossible

open Finset

/-- Some finite graph has these values of the nine parameters. -/
def Has (n c δ Δ ω χ α γ ν : ℕ) : Prop :=
  ∃ G : FinGraph, G.n = n ∧ G.c = c ∧ G.δ = δ ∧ G.Δ = Δ ∧ G.ω = ω ∧ G.χ = χ ∧ G.α = α ∧ G.γ = γ ∧
    G.ν = ν

theorem Has.add {n c δ Δ ω χ α γ ν n' c' δ' Δ' ω' χ' α' γ' ν' : ℕ}
    (h : Has n c δ Δ ω χ α γ ν) (h' : Has n' c' δ' Δ' ω' χ' α' γ' ν') :
    Has (n + n') (c + c') (min δ δ') (max Δ Δ') (max ω ω') (max χ χ') (α + α') (γ + γ')
      (ν + ν') := by
  obtain ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨H, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
  exact ⟨G.union H, G.union_n H, G.union_c H, G.union_δ H, G.union_Δ H, G.union_ω H, G.union_χ H,
    G.union_α H, G.union_γ H, G.union_ν H⟩

namespace FinGraph

/-- `ω = χ = k` follows from a clique and a coloring. -/
theorem ω_χ_eq {G : FinGraph} {k : ℕ} (h1 : k ≤ G.ω) (h2 : G.χ ≤ k) : G.ω = k ∧ G.χ = k := by
  have := G.ω_le_χ
  omega

section multi

/-- Adjacency in `multi`: the part of `b` vertices comes first, then the `a` single ones. -/
def multiAdj (a b : ℕ) (i j : ℕ) : Prop := ¬j < b ∧ ¬b + a ≤ i

/-- The complete multipartite graph with parts `1, …, 1, b, c`. -/
abbrev multi (a b c : ℕ) (hb : 1 ≤ b) : FinGraph := onFin (a + b + c) (by omega) (multiAdj a b)

variable {a b c : ℕ} (hb : 1 ≤ b) (hc : b ≤ c)

include hc

theorem multi_c : (multi a b c hb).c = 1 := by
  refine c_eq_one (vtx 0 (by omega)) fun v => ?_
  have hv := num_lt v
  by_cases h0 : num v = 0
  · exact Or.inl (num_inj h0)
  by_cases h1 : num v < b
  · refine Or.inr (Or.inr ⟨vtx (a + b) (by omega), ?_, ?_⟩) <;>
      simp only [onFin_adj, num_vtx, NumAdj, multiAdj] <;> omega
  · refine Or.inr (Or.inl ?_)
    simp only [onFin_adj, num_vtx, NumAdj, multiAdj]
    omega

theorem multi_δ : (multi a b c hb).δ = a + b := by
  apply le_antisymm
  · refine (onFin_δ_le (a + b) (by omega) (range (a + b)) fun j hj h => ?_).trans (by simp)
    simp only [NumAdj, multiAdj] at h
    rw [mem_range]
    omega
  · refine onFin_le_δ (fun v => if v < b then Ico b (a + b + c) else if v < a + b then
      (range (a + b + c)).erase v else range (a + b)) (fun v hv => ?_) fun v hv j hj => ?_
    · split_ifs
      · rw [Nat.card_Ico]; omega
      · rw [card_erase_of_mem (mem_range.2 hv), card_range]; omega
      · rw [card_range]
    · simp only [NumAdj, multiAdj]
      split_ifs at hj <;> simp only [mem_Ico, mem_erase, mem_range] at hj <;> omega

theorem multi_ω_χ : (multi a b c hb).ω = a + 2 ∧ (multi a b c hb).χ = a + 2 := by
  refine ω_χ_eq (le_ω (fun i => vtx (if i.1 < a then b + i.1 else if i.1 = a then 0 else a + b)
    (by split_ifs <;> omega)) fun i j hij => ?_)
    (χ_le_of (fun v => if num v < b then a else if num v < a + b then num v - b else a + 1)
      (fun v => by split_ifs <;> omega) fun u v h => ?_)
  · have := j.2
    simp only [onFin_adj, num_vtx, NumAdj, multiAdj]
    split_ifs <;> omega
  · have := num_lt u
    have := num_lt v
    simp only [onFin_adj, NumAdj, multiAdj] at h
    split_ifs <;> omega

theorem multi_α : (multi a b c hb).α = c := by
  apply le_antisymm
  · refine α_le (fun v => if num v < b then num v else if num v < a + b then 0
      else num v - (a + b)) (fun v => ?_) fun u v h huv => ?_
    · have := num_lt v
      split_ifs <;> omega
    · have h' : num u ≠ num v := fun h => huv (num_inj h)
      have := num_lt u
      have := num_lt v
      simp only [onFin_adj, NumAdj, multiAdj]
      split_ifs at h <;> omega
  · refine le_α (fun i => vtx (a + b + i.1) (by omega)) (fun i j h => ?_) fun i j h => ?_
    · have := congrArg num h
      simp only [num_vtx] at this
      exact Fin.ext (by omega)
    · simp only [onFin_adj, num_vtx, NumAdj, multiAdj] at h
      omega

theorem multi_ν : (multi a b c hb).ν = min ((a + b + c) / 2) (a + b) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · have := (multi a b c hb).two_mul_ν_le
      have h : (multi a b c hb).n = a + b + c := onFin_n
      omega
    · refine (onFin_ν_le (range (a + b)) ∅ fun i j h1 h2 h3 => ?_).trans (by simp)
      simp only [multiAdj, mem_range] at *
      omega
  · by_cases h : a + b ≤ c
    · refine le_onFin_ν (fun i => i) (fun i => a + b + i) ?_ ?_ ?_ fun i hi => ?_ <;>
        intros <;> (try simp only [NumAdj, multiAdj]) <;> omega
    · refine le_onFin_ν (fun i => i) (fun i => a + b + c - 1 - i) ?_ ?_ ?_ fun i hi => ?_ <;>
        intros <;> (try simp only [NumAdj, multiAdj]) <;> omega

include hb in
theorem has_multi (h : 1 ≤ a ∨ b = 1) :
    Has (a + b + c) 1 (a + b) (a + b + c - 1) (a + 2) (a + 2) c 1
      (min ((a + b + c) / 2) (a + b)) := by
  have huniv : ∀ j, j < a + b + c → j ≠ (if 1 ≤ a then b else 0) →
      NumAdj (multiAdj a b) (if 1 ≤ a then b else 0) j := by
    intro j hj hne
    simp only [NumAdj, multiAdj]
    split_ifs at * <;> omega
  have h0 : (if 1 ≤ a then b else 0) < a + b + c := by split_ifs <;> omega
  refine ⟨multi a b c hb, onFin_n, multi_c hb hc, multi_δ hb hc, le_antisymm ?_ ?_,
    (multi_ω_χ hb hc).1, (multi_ω_χ hb hc).2, multi_α hb hc, ?_, multi_ν hb hc⟩
  · have := (multi a b c hb).Δ_lt_n
    have h : (multi a b c hb).n = a + b + c := onFin_n
    omega
  · refine le_trans (le_of_eq ?_) (onFin_le_Δ _ h0
      ((range (a + b + c)).erase (if 1 ≤ a then b else 0)) fun j hj => ?_)
    · rw [card_erase_of_mem (mem_range.2 h0), card_range]
    · simp only [mem_erase, mem_range] at hj
      exact ⟨hj.2, huniv j hj.2 hj.1⟩
  · refine γ_eq_one (vtx _ h0) fun v => ?_
    by_cases hv : num v = (if 1 ≤ a then b else 0)
    · exact Or.inl (num_inj hv)
    · exact Or.inr (onFin_adj.2 (huniv _ (num_lt v) hv))

include hb in
/-- The complete bipartite graph with parts of `b ≥ 2` and `c ≥ b` vertices. -/
theorem has_bipartite (h : 2 ≤ b) : Has (b + c) 1 b c 2 2 c 2 b := by
  refine ⟨multi 0 b c hb, by rw [multi, onFin_n]; omega, multi_c hb hc,
    by rw [multi_δ hb hc]; omega, le_antisymm ?_ ?_,
    (multi_ω_χ hb hc).1, (multi_ω_χ hb hc).2, multi_α hb hc, le_antisymm ?_ ?_,
    by rw [multi_ν hb hc]; omega⟩
  · refine onFin_Δ_le (fun v => if v < b then Ico b (0 + b + c) else range b)
      (fun v hv => ?_) fun v hv j hj h => ?_
    · split_ifs
      · rw [Nat.card_Ico]; omega
      · rw [card_range]; omega
    · simp only [NumAdj, multiAdj] at h
      split_ifs <;> simp only [mem_Ico, mem_range] <;> omega
  · refine le_trans (le_of_eq ?_)
      (onFin_le_Δ 0 (by omega) (Ico b (0 + b + c)) fun j hj => ?_)
    · rw [Nat.card_Ico]; omega
    · simp only [mem_Ico, NumAdj, multiAdj] at *
      omega
  · refine (γ_le (G := multi 0 b c hb) (univ.filter fun v => num v ∈ ({0, b} : Finset ℕ))
      fun v => ?_).trans ((card_le_card_of_injOn num (t := {0, b})
        (fun v hv => (mem_filter.1 hv).2) fun _ _ _ _ h => num_inj h).trans card_le_two)
    have := num_lt v
    by_cases h0 : num v < b
    · refine Or.inr ⟨vtx b (by omega), by simp, ?_⟩
      simp only [multi, onFin_adj, num_vtx, NumAdj, multiAdj]
      omega
    · refine Or.inr ⟨vtx 0 (by omega), by simp, ?_⟩
      simp only [multi, onFin_adj, num_vtx, NumAdj, multiAdj]
      omega
  · obtain ⟨S, hS, hc'⟩ := exists_domNum (multi 0 b c hb).graph
    by_contra hlt
    have h1 := (multi 0 b c hb).one_le_c
    have h2 := (multi 0 b c hb).c_le_γ
    have h3 : S.card = 1 := by
      have : S.card = (multi 0 b c hb).γ := hc'
      omega
    obtain ⟨x, rfl⟩ := card_eq_one.1 h3
    have key : ∀ j (hj : j < 0 + b + c), j = num x ∨ NumAdj (multiAdj 0 b) (num x) j := by
      intro j hj
      rcases hS (vtx j hj) with h | ⟨u, hu, huv⟩
      · exact Or.inl (congrArg num (mem_singleton.1 h))
      · rw [mem_singleton.1 hu] at huv
        exact Or.inr (onFin_adj.1 huv)
    have k0 := key 0 (by omega)
    have k1 := key 1 (by omega)
    have k2 := key b (by omega)
    have k3 := key (b + 1) (by omega)
    simp only [NumAdj, multiAdj] at k0 k1 k2 k3
    omega

end multi

/-- One vertex. -/
theorem has_one : Has 1 1 0 0 1 1 1 1 0 := by
  let G := onFin 1 one_pos fun _ _ => False
  have h0 : G.n = 1 := onFin_n
  have h1 := G.Δ_lt_n
  have h2 := G.δ_le_Δ
  have h3 := G.one_le_ω
  have h4 := G.ω_le_χ
  have h5 := G.χ_le
  have h6 := G.one_le_c
  have h7 := G.c_le_γ
  have h8 := G.γ_le_α
  have h9 := G.α_add_ν_le
  exact ⟨G, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

/-- A clique of `p` vertices, and `b` more vertices joined to the same `q` of them. -/
theorem has_split {p q b : ℕ} (hq : 1 ≤ q) (hqp : q < p) (hb : 1 ≤ b) :
    Has (p + b) 1 q (p + b - 1) p p (b + 1) 1 (min ((p + b) / 2) (q + (p - q) / 2)) := by
  let r : ℕ → ℕ → Prop := fun i j => j < p ∨ i < q
  let G := onFin (p + b) (by omega) r
  have hn : G.n = p + b := onFin_n
  have huniv : ∀ j, j < p + b → j ≠ 0 → NumAdj r 0 j := by
    intro j hj hne
    simp only [NumAdj, r]
    omega
  have hγ : G.γ = 1 := γ_eq_one (vtx 0 (by omega)) fun v => by
    by_cases hv : num v = 0
    · exact Or.inl (num_inj hv)
    · exact Or.inr (onFin_adj.2 (huniv _ (num_lt v) hv))
  have hωχ : G.ω = p ∧ G.χ = p := by
    refine ω_χ_eq (le_ω (fun i => vtx i.1 (by omega)) fun i j hij => ?_)
      (χ_le_of (fun v => if num v < p then num v else p - 1)
        (fun v => by split_ifs <;> omega) fun u v h => ?_)
    · have := j.2
      simp only [G, onFin_adj, num_vtx, NumAdj, r]
      omega
    · simp only [G, onFin_adj, NumAdj, r] at h
      split_ifs <;> omega
  refine ⟨G, hn, ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_, hωχ.1, hωχ.2, le_antisymm ?_ ?_, hγ,
    le_antisymm (le_min ?_ ?_) ?_⟩
  · have := G.one_le_c
    have := G.c_le_γ
    omega
  · refine (onFin_δ_le p (by omega) (range q) fun j hj h => ?_).trans (by simp)
    simp only [NumAdj, r] at h
    rw [mem_range]
    omega
  · refine onFin_le_δ (fun v => if v < p then (range p).erase v else range q)
      (fun v hv => ?_) fun v hv j hj => ?_
    · split_ifs with h
      · rw [card_erase_of_mem (mem_range.2 h), card_range]; omega
      · rw [card_range]
    · simp only [NumAdj, r]
      split_ifs at hj <;> simp only [mem_erase, mem_range] at hj <;> omega
  · have := G.Δ_lt_n
    omega
  · refine le_trans (le_of_eq ?_)
      (onFin_le_Δ 0 (by omega) ((range (p + b)).erase 0) fun j hj => ?_)
    · rw [card_erase_of_mem (mem_range.2 (by omega)), card_range]
    · simp only [mem_erase, mem_range] at hj
      exact ⟨hj.2, huniv j hj.2 hj.1⟩
  · refine α_le (fun v => if num v < p then 0 else num v - p + 1) (fun v => ?_) fun u v h huv => ?_
    · have := num_lt v
      split_ifs <;> omega
    · have h' : num u ≠ num v := fun h => huv (num_inj h)
      simp only [G, onFin_adj, NumAdj, r]
      split_ifs at h <;> omega
  · refine le_α (fun i => vtx (p - 1 + i.1) (by omega)) (fun i j h => ?_) fun i j h => ?_
    · have := congrArg num h
      simp only [num_vtx] at this
      exact Fin.ext (by omega)
    · simp only [G, onFin_adj, num_vtx, NumAdj, r] at h
      omega
  · have := G.two_mul_ν_le
    omega
  · refine (onFin_ν_le (range q) (Ico q p) fun i j h1 h2 h3 => ?_).trans (by simp)
    simp only [r, mem_range, mem_Ico] at *
    omega
  · refine le_onFin_ν (fun i => if i < min b q then i else min b q + 2 * (i - min b q))
      (fun i => if i < min b q then p + i else min b q + 2 * (i - min b q) + 1) ?_ ?_ ?_
      fun i hi => ?_
    · intro i j hi hj h
      split_ifs at h <;> omega
    · intro i j hi hj h
      split_ifs at h <;> omega
    · intro i j hi hj h
      split_ifs at h <;> omega
    · simp only [NumAdj, r]
      split_ifs <;> omega

/-- A clique of `p` vertices, `b` pendant vertices at one of them and one pendant vertex at each of
`h - 1` others. -/
theorem has_pend {p h b : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h) (hhp : h ≤ p) (hb : 1 ≤ b) :
    Has (p + h - 1 + b) 1 1 (p - 1 + b) p p (h - 1 + b + min 1 (p - h)) h (h + (p - h) / 2) := by
  let r : ℕ → ℕ → Prop := fun i j =>
    j < p ∨ (j < p + h - 1 ∧ i + p = j + 1) ∨ (p + h - 1 ≤ j ∧ i = 0)
  let G := onFin (p + h - 1 + b) (by omega) r
  have hn : G.n = p + h - 1 + b := onFin_n
  have hωχ : G.ω = p ∧ G.χ = p := by
    refine ω_χ_eq (le_ω (fun i => vtx i.1 (by omega)) fun i j hij => ?_)
      (χ_le_of (fun v => if num v < p then num v else if num v < p + h - 1 then 0 else 1)
        (fun v => by split_ifs <;> omega) fun u v h => ?_)
    · have := j.2
      simp only [G, onFin_adj, num_vtx, NumAdj, r]
      omega
    · simp only [G, onFin_adj, NumAdj, r] at h
      split_ifs <;> omega
  refine ⟨G, hn, ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_, hωχ.1, hωχ.2, le_antisymm ?_ ?_,
    le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine c_eq_one (vtx 0 (by omega)) fun v => ?_
    have hv := num_lt v
    by_cases h0 : num v = 0
    · exact Or.inl (num_inj h0)
    by_cases h1 : p ≤ num v ∧ num v < p + h - 1
    · refine Or.inr (Or.inr ⟨vtx (num v - p + 1) (by omega), ?_, ?_⟩) <;>
        simp only [G, onFin_adj, num_vtx, NumAdj, r] <;> omega
    · refine Or.inr (Or.inl ?_)
      simp only [G, onFin_adj, num_vtx, NumAdj, r, and_true]
      omega
  · refine (onFin_δ_le (p + h - 1) (by omega) {0} fun j hj h => ?_).trans (by simp)
    simp only [NumAdj, r] at h
    rw [mem_singleton]
    omega
  · refine onFin_le_δ (fun v => {if v = 0 then 1 else if v < p then 0 else if v < p + h - 1 then
      v - p + 1 else 0}) (fun v hv => by simp) fun v hv j hj => ?_
    rw [mem_singleton] at hj
    simp only [NumAdj, r]
    split_ifs at hj <;> omega
  · refine onFin_Δ_le (fun v => if v = 0 then Ico 1 p ∪ Ico (p + h - 1) (p + h - 1 + b)
      else if v < p then insert (v + p - 1) ((range p).erase v)
      else {if v < p + h - 1 then v - p + 1 else 0}) (fun v hv => ?_) fun v hv j hj h => ?_
    · split_ifs with h1 h2
      · refine (card_union_le _ _).trans ?_
        rw [Nat.card_Ico, Nat.card_Ico]; omega
      · refine (card_insert_le _ _).trans ?_
        rw [card_erase_of_mem (mem_range.2 h2), card_range]; omega
      · rw [card_singleton]; omega
      · rw [card_singleton]; omega
    · simp only [NumAdj, r] at h
      split_ifs <;> simp only [mem_union, mem_Ico, mem_insert, mem_erase, mem_range,
        mem_singleton] <;> omega
  · refine le_trans (le_of_eq ?_) (onFin_le_Δ 0 (by omega)
      (Ico 1 p ∪ Ico (p + h - 1) (p + h - 1 + b)) fun j hj => ?_)
    · rw [card_union_of_disjoint, Nat.card_Ico, Nat.card_Ico]
      · omega
      · rw [disjoint_left]
        intro x hx
        simp only [mem_Ico] at *
        omega
    · simp only [mem_union, mem_Ico] at hj
      simp only [NumAdj, r, and_true]
      omega
  · refine α_le (fun v => if p ≤ num v then num v - p else if num v = 0 then h - 1 else
      if num v < h then num v - 1 else h - 1 + b) (fun v => ?_) fun u v h huv => ?_
    · have := num_lt v
      split_ifs <;> omega
    · have h' : num u ≠ num v := fun h => huv (num_inj h)
      have := num_lt u
      have := num_lt v
      simp only [G, onFin_adj, NumAdj, r]
      split_ifs at h <;> omega
  · refine le_α (fun i => vtx (if i.1 < h - 1 + b then p + i.1 else h)
      (by split_ifs <;> omega)) (fun i j h => ?_) fun i j h => ?_
    · have h1 := congrArg num h
      have h2 := i.2
      have h3 := j.2
      simp only [num_vtx] at h1
      refine Fin.ext ?_
      split_ifs at h1 <;> omega
    · have := i.2
      have := j.2
      simp only [G, onFin_adj, num_vtx, NumAdj, r] at h
      split_ifs at h <;> omega
  · refine (γ_le (G := G) (univ.filter fun v => num v ∈ range h) fun v => ?_).trans
      ((card_le_card_of_injOn num (t := range h) (fun v hv => (mem_filter.1 hv).2)
        fun _ _ _ _ h => num_inj h).trans (by simp))
    have := num_lt v
    by_cases h0 : num v < h
    · exact Or.inl (by simpa using h0)
    · refine Or.inr ⟨vtx (if p ≤ num v ∧ num v < p + h - 1 then num v - p + 1 else 0)
        (by split_ifs <;> omega), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, num_vtx, mem_range, true_and]
        split_ifs <;> omega
      · simp only [G, onFin_adj, num_vtx, NumAdj, r]
        split_ifs <;> omega
  · refine le_γ (fun i => vtx (if i.1 = 0 then p + h - 1 else p + i.1 - 1)
      (by split_ifs <;> omega)) (fun v => if num v < p then num v else if num v < p + h - 1 then
        num v - p + 1 else 0) fun i u hu => ?_
    have := i.2
    have := num_lt u
    have hu' : num u = (if i.1 = 0 then p + h - 1 else p + i.1 - 1) ∨
        NumAdj r (num u) (if i.1 = 0 then p + h - 1 else p + i.1 - 1) :=
      hu.imp (fun h => congrArg num h) fun h => onFin_adj.1 h
    simp only [NumAdj, r] at hu'
    split_ifs at * <;> omega
  · refine (onFin_ν_le (range h) (Ico h p) fun i j h1 h2 h3 => ?_).trans (by simp)
    simp only [r, mem_range, mem_Ico] at *
    omega
  · refine le_onFin_ν (fun i => if i < h then i else h + 2 * (i - h))
      (fun i => if i = 0 then p + h - 1 else if i < h then p + i - 1 else h + 2 * (i - h) + 1)
      ?_ ?_ ?_ fun i hi => ?_
    · intro i j hi hj h
      split_ifs at h <;> omega
    · intro i j hi hj h
      split_ifs at h <;> omega
    · intro i j hi hj h
      split_ifs at h <;> omega
    · simp only [NumAdj, r]
      split_ifs <;> omega

end FinGraph

end Impossible
