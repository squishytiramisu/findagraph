module

public import Impossible.Joint.Families

/-!
# Two tactics for exact rules

`by_laws G` proves a linear statement about the parameters of `G` from the laws of `Joint/Facts.lean`
and `Joint/MoreFacts.lean`. `found h` finishes the search for a graph with a proof `h` of `Has …`.
The lemmas in between add isolated vertices, separate edges and cliques to a graph.
-/

@[expose] public section

namespace Impossible

/-- All linear laws about the parameters of `G`, then arithmetic. -/
macro "by_laws " G:term : tactic => `(tactic| (
  have := FinGraph.one_le_n $G
  have := FinGraph.one_le_c $G
  have := FinGraph.one_le_ω $G
  have := FinGraph.δ_le_Δ $G
  have := FinGraph.Δ_lt_n $G
  have := FinGraph.ω_le_χ $G
  have := FinGraph.χ_le $G
  have := FinGraph.c_le_γ $G
  have := FinGraph.γ_le_α $G
  have := FinGraph.two_mul_ν_le $G
  have := FinGraph.α_add_χ_le $G
  have := FinGraph.α_add_δ_le $G
  have := FinGraph.γ_add_Δ_le $G
  have := FinGraph.α_add_ν_le $G
  have := FinGraph.n_le_α_add $G
  have := FinGraph.χ_le_two_mul_ν $G
  have := FinGraph.ω_eq_one $G
  have := FinGraph.ν_eq_zero $G
  have := FinGraph.c_eq_n $G
  have := FinGraph.δ_le_ν_or $G
  have := FinGraph.α_add_γ_lt $G
  have := FinGraph.γ_lt_c_add_ν $G
  have := FinGraph.eq_one_of_c $G
  have := FinGraph.ν_le_one $G
  have := FinGraph.Δ_eq_of_ω $G
  have := FinGraph.eq_of_α $G
  have := FinGraph.δ_of_α $G
  have := FinGraph.two_mul_ν_lt $G
  omega))

/-- Finish the search for a graph with a proof of `Has …`. -/
macro "found " h:term : tactic => `(tactic| (
  obtain ⟨G, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := $h
  refine ⟨G, ?_⟩
  first | omega | (split_ifs at * <;> omega)))

variable {n c δ Δ ω χ α γ ν : ℕ}

/-- `t` isolated vertices. -/
theorem has_ones {t : ℕ} (ht : 1 ≤ t) : Has t t 0 0 1 1 t t 0 := by
  induction t, ht using Nat.le_induction with
  | base => exact FinGraph.has_one
  | succ t _ ih => exact ih.add FinGraph.has_one

/-- The complete graph. -/
theorem has_complete {s : ℕ} (hs : 1 ≤ s) :
    Has s 1 (s - 1) (s - 1) s s 1 1 (s / 2) := by
  rcases Nat.lt_or_ge s 2 with h | h
  · obtain rfl : s = 1 := by omega
    exact FinGraph.has_one
  · obtain ⟨G, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      FinGraph.has_multi (a := s - 2) (b := 1) (c := 1) le_rfl le_rfl (Or.inr rfl)
    exact ⟨G, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩

/-- `has_multi` and `has_bipartite` in one statement. -/
theorem has_parts {a b c : ℕ} (hb : 1 ≤ b) (hc : b ≤ c) :
    Has (a + b + c) 1 (a + b) (if a = 0 then c else a + b + c - 1) (a + 2) (a + 2) c
      (if a = 0 then min b 2 else 1) (min ((a + b + c) / 2) (a + b)) := by
  by_cases h : 1 ≤ a ∨ b = 1
  · found FinGraph.has_multi hb hc h
  · obtain rfl : a = 0 := by omega
    found FinGraph.has_bipartite hb hc (by omega)

/-- Add `t` isolated vertices. -/
theorem Has.ones (h : Has n c δ Δ ω χ α γ ν) (t : ℕ) :
    Has (n + t) (c + t) (if t = 0 then δ else 0) Δ ω χ (α + t) (γ + t) ν := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa using h
  · have hω : 1 ≤ ω ∧ 1 ≤ χ := by
      obtain ⟨G, -, -, -, -, rfl, rfl, -, -, -⟩ := h
      exact ⟨G.one_le_ω, G.one_le_ω.trans G.ω_le_χ⟩
    obtain ⟨G, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.add (has_ones ht)
    rw [ite_eq_right (by omega)]
    exact ⟨G, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩

/-- Add `t` copies of the complete graph on `s` vertices. -/
theorem Has.cliques (h : Has n c δ Δ ω χ α γ ν) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    Has (n + t * s) (c + t) (if t = 0 then δ else min δ (s - 1)) (if t = 0 then Δ else max Δ (s - 1))
      (if t = 0 then ω else max ω s) (if t = 0 then χ else max χ s) (α + t) (γ + t)
      (ν + t * (s / 2)) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    obtain ⟨G, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih.add (has_complete hs)
    refine ⟨G, by rw [h1]; ring, by omega, ?_, ?_, ?_, ?_, by omega, by omega, by rw [h9]; ring⟩ <;>
      rw [ite_eq_right (by omega)] <;> split_ifs at * <;> omega

/-- Add `t` separate edges to a graph that has an edge. -/
theorem Has.edges (h : Has n c δ Δ ω χ α γ ν) (hω : 2 ≤ ω) (t : ℕ) :
    Has (n + 2 * t) (c + t) (if t = 0 then δ else min δ 1) Δ ω χ (α + t) (γ + t) (ν + t) := by
  have hΔ : 1 ≤ Δ ∧ ω ≤ χ := by
    obtain ⟨G, -, -, -, rfl, rfl, rfl, -, -, -⟩ := h
    have := G.ω_le_χ
    have := G.χ_le
    omega
  obtain ⟨G, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.cliques (s := 2) (by omega) t
  refine ⟨G, by omega, by omega, by simpa using h3, ?_, ?_, ?_, by omega, by omega, by omega⟩ <;>
    split_ifs at * <;> omega

/-- Take `t` more copies of a connected graph. The order, `α`, `γ` and `ν` are left open. -/
theorem Has.copies (h : Has n 1 δ Δ ω χ α γ ν) (t : ℕ) :
    ∃ n' α' γ' ν', Has n' (1 + t) δ Δ ω χ α' γ' ν' := by
  induction t with
  | zero => exact ⟨_, _, _, _, h⟩
  | succ t ih =>
    obtain ⟨_, _, _, _, h'⟩ := ih
    obtain ⟨G, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h'.add h
    exact ⟨_, _, _, _, G, h1, by omega, by omega, by omega, by omega, by omega, h7, h8, h9⟩

end Impossible
