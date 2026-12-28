module

public import Impossible.Joint.Parts
public import Impossible.Joint.Zykov

/-!
# Exact rules for triples of parameters

Each theorem lists, for three of the nine parameters, exactly the values that some finite graph with at
least one vertex has. Every other combination is impossible.
-/

@[expose] public section

namespace Impossible

variable {n c δ Δ ω χ α γ ν : ℕ}

theorem n_c_δ : (∃ G : FinGraph, G.n = n ∧ G.c = c ∧ G.δ = δ) ↔
    1 ≤ c ∧ c * (δ + 1) ≤ n ∧ (c = 1 ∧ δ = 0 → n = 1) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    refine ⟨G.one_le_c, G.c_mul_le, ?_⟩
    by_laws G
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have h4 : (t + 1) * (δ + 1) = t * (δ + 1) + δ + 1 := by ring
    by_cases h0 : δ = 0
    · subst h0
      by_cases h5 : n = t + 1
      · found (has_ones (t := n) (by omega))
      · found ((has_parts (a := 0) (b := 1) (c := n - t - 1) (by omega) (by omega)).ones t)
    generalize hx : t * (δ + 1) = x at *
    obtain ⟨G, g1, g2, g3, -⟩ := (has_parts (a := δ - 1) (b := 1) (c := n - x - δ) (by omega)
      (by omega)).cliques (s := δ + 1) (by omega) t
    rw [hx] at g1
    refine ⟨G, by omega, by omega, ?_⟩
    split_ifs at g3 <;> omega

theorem n_c_ω : (∃ G : FinGraph, G.n = n ∧ G.c = c ∧ G.ω = ω) ↔
    1 ≤ c ∧ 1 ≤ ω ∧ c + ω ≤ n + 1 ∧ (ω = 1 → c = n) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := n) (by omega))
    found ((has_parts (a := ω - 2) (b := 1) (c := n + 2 - c - ω) (by omega) (by omega)).ones
        (c - 1))

theorem n_c_χ : (∃ G : FinGraph, G.n = n ∧ G.c = c ∧ G.χ = χ) ↔
    1 ≤ c ∧ 1 ≤ χ ∧ c + χ ≤ n + 1 ∧ (χ = 1 → c = n) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := n) (by omega))
    found ((has_parts (a := χ - 2) (b := 1) (c := n + 2 - c - χ) (by omega) (by omega)).ones
        (c - 1))

theorem n_c_α : (∃ G : FinGraph, G.n = n ∧ G.c = c ∧ G.α = α) ↔
    1 ≤ c ∧ c ≤ α ∧ α ≤ n ∧ (α = n → c = n) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : α = n
    · found (has_ones (t := n) (by omega))
    found ((has_parts (a := n - α - 1) (b := 1) (c := α - c + 1) (by omega) (by omega)).ones
        (c - 1))

theorem n_c_γ : (∃ G : FinGraph, G.n = n ∧ G.c = c ∧ G.γ = γ) ↔
    1 ≤ c ∧ c ≤ γ ∧ γ ≤ n ∧ (c = n ∨ 2 * γ < n + c) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : c = n
    · found (has_ones (t := n) (by omega))
    by_cases h1 : γ = c
    · found ((has_parts (a := 0) (b := 1) (c := n - c) (by omega) (by omega)).ones (c - 1))
    found ((FinGraph.has_pend (p := γ - c + 1) (h := γ - c + 1) (b := n + c - 2 * γ) (by omega)
        (by omega) (by omega) (by omega)).ones (c - 1))

theorem n_c_ν : (∃ G : FinGraph, G.n = n ∧ G.c = c ∧ G.ν = ν) ↔
    1 ≤ c ∧ 2 * ν ≤ n ∧ c + ν ≤ n ∧ (ν = 0 → c = n) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ν = 0
    · found (has_ones (t := n) (by omega))
    by_cases h1 : c ≤ ν
    · found ((has_parts (a := 0) (b := ν - c + 1) (c := n - c + 1 - ν) (by omega)
          (by omega)).edges (by omega) (c - 1))
    found (((has_parts (a := 0) (b := 1) (c := n - ν - c + 1) (by omega) (by omega)).edges
        (by omega) (ν - 1)).ones (c - ν))

theorem n_δ_α : (∃ G : FinGraph, G.n = n ∧ G.δ = δ ∧ G.α = α) ↔
    1 ≤ α ∧ α + δ ≤ n ∧ (α = 1 → n = δ + 1) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : α = 1
    · found (has_complete (s := n) (by omega))
    by_cases h1 : α = n
    · found (has_ones (t := n) (by omega))
    by_cases h2 : δ = 0
    · found ((has_parts (a := n - α - 1) (b := 1) (c := α - 1) (by omega) (by omega)).ones (1))
    found (FinGraph.has_split (p := n - α + 1) (q := δ) (b := α - 1) (by omega) (by omega)
        (by omega))

theorem n_δ_ν : (∃ G : FinGraph, G.n = n ∧ G.δ = δ ∧ G.ν = ν) ↔
    δ < n ∧ 2 * ν ≤ n ∧ (δ ≤ ν ∨ n ≤ 2 * ν + 1) ∧ (δ = 0 → 2 * ν < n) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ν = 0
    · found (has_ones (t := n) (by omega))
    by_cases h1 : δ = 0
    · found ((has_complete (s := 2 * ν) (by omega)).ones (n - 2 * ν))
    by_cases h2 : δ < ν
    · found (FinGraph.has_split (p := 2 * ν - δ) (q := δ) (b := n + δ - 2 * ν) (by omega)
          (by omega) (by omega))
    by_cases h3 : δ = ν
    · found (has_parts (a := 0) (b := δ) (c := n - δ) (by omega) (by omega))
    by_cases h4 : δ = n - 1
    · found (has_complete (s := n) (by omega))
    found (FinGraph.has_split (p := n - 1) (q := δ) (b := 1) (by omega) (by omega) (by omega))

theorem n_Δ_ω : (∃ G : FinGraph, G.n = n ∧ G.Δ = Δ ∧ G.ω = ω) ↔
    1 ≤ ω ∧ ω ≤ Δ + 1 ∧ Δ < n ∧ (ω = 1 → Δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := n) (by omega))
    found ((has_parts (a := ω - 2) (b := 1) (c := Δ + 2 - ω) (by omega) (by omega)).ones
        (n - Δ - 1))

theorem n_Δ_χ : (∃ G : FinGraph, G.n = n ∧ G.Δ = Δ ∧ G.χ = χ) ↔
    1 ≤ χ ∧ χ ≤ Δ + 1 ∧ Δ < n ∧ (χ = 1 → Δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := n) (by omega))
    found ((has_parts (a := χ - 2) (b := 1) (c := Δ + 2 - χ) (by omega) (by omega)).ones
        (n - Δ - 1))

theorem n_Δ_α : (∃ G : FinGraph, G.n = n ∧ G.Δ = Δ ∧ G.α = α) ↔
    n ≤ α * (Δ + 1) ∧ Δ < n ∧ α ≤ n ∧ (α = n → Δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    refine ⟨G.n_le_γ_mul.trans (Nat.mul_le_mul_right _ G.γ_le_α), ?_⟩
    by_laws G
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 : 1 ≤ α := by
      rcases Nat.eq_zero_or_pos α with rfl | h
      · omega
      · exact h
    by_cases h6 : α + Δ ≤ n
    · obtain ⟨_, _, h⟩ := has_clique_union (s := Δ + 1) (by omega) h5 (by omega) h1
      found h
    · found ((has_parts (a := n - α - 1) (b := 1) (c := α + Δ + 1 - n) (by omega)
        (by omega)).ones (n - Δ - 1))

theorem n_Δ_γ : (∃ G : FinGraph, G.n = n ∧ G.Δ = Δ ∧ G.γ = γ) ↔
    1 ≤ n ∧ n ≤ γ * (Δ + 1) ∧ γ + Δ ≤ n := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    exact ⟨G.one_le_n, G.n_le_γ_mul, G.γ_add_Δ_le⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 : 1 ≤ γ := by
      rcases Nat.eq_zero_or_pos γ with rfl | h
      · omega
      · exact h
    obtain ⟨_, _, h⟩ := has_clique_union (s := Δ + 1) (by omega) h4 (by omega) h2
    found h

theorem n_Δ_ν : (∃ G : FinGraph, G.n = n ∧ G.Δ = Δ ∧ G.ν = ν) ↔
    Δ < n ∧ 2 * ν ≤ n ∧ (Δ = 0 ↔ ν = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : Δ = 0
    · found (has_ones (t := n) (by omega))
    by_cases h1 : Δ + 2 * ν ≤ n + 1
    · found (((has_parts (a := 0) (b := 1) (c := Δ) (by omega) (by omega)).edges (by omega)
          (ν - 1)).ones (n + 1 - Δ - 2 * ν))
    by_cases h2 : Δ + ν ≤ n
    · found ((has_parts (a := 0) (b := 2 * ν + Δ - n) (c := Δ) (by omega) (by omega)).edges
          (by omega) (n - Δ - ν))
    found (FinGraph.has_pend (p := 2 * ν - (n - Δ)) (h := n - Δ) (b := n + 1 - 2 * ν) (by omega)
        (by omega) (by omega) (by omega))

theorem n_ω_γ : (∃ G : FinGraph, G.n = n ∧ G.ω = ω ∧ G.γ = γ) ↔
    1 ≤ ω ∧ 1 ≤ γ ∧ ω + γ ≤ n + 1 ∧ (ω = 1 → γ = n) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := n) (by omega))
    found ((has_parts (a := ω - 2) (b := 1) (c := n + 2 - γ - ω) (by omega) (by omega)).ones
        (γ - 1))

theorem n_ω_ν : (∃ G : FinGraph, G.n = n ∧ G.ω = ω ∧ G.ν = ν) ↔
    1 ≤ ω ∧ ω ≤ n ∧ 2 * ν ≤ n ∧ ω ≤ 2 * ν + 1 ∧ (ω = 1 → ν = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := n) (by omega))
    by_cases h1 : 2 * (ν - ω / 2) + ω ≤ n
    · found (((has_complete (s := ω) (by omega)).edges (by omega) (ν - ω / 2)).ones (n - ω - 2 *
          (ν - ω / 2)))
    found ((FinGraph.has_split (p := ω) (q := 1) (b := 1) (by omega) (by omega) (by omega)).edges
        (by omega) (ν - (ω + 1) / 2))

theorem n_χ_α : (∃ G : FinGraph, G.n = n ∧ G.χ = χ ∧ G.α = α) ↔
    1 ≤ n ∧ n ≤ α * χ ∧ α + χ ≤ n + 1 := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    exact ⟨G.one_le_n, G.n_le_α_mul_χ, G.α_add_χ_le⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 : 0 < α * χ := by omega
    obtain ⟨_, _, h⟩ := has_clique_union (Nat.pos_of_mul_pos_left h4)
      (Nat.pos_of_mul_pos_right h4) (by omega) h2
    found h

theorem n_χ_γ : (∃ G : FinGraph, G.n = n ∧ G.χ = χ ∧ G.γ = γ) ↔
    1 ≤ χ ∧ 1 ≤ γ ∧ χ + γ ≤ n + 1 ∧ (χ = 1 → γ = n) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := n) (by omega))
    found ((has_parts (a := χ - 2) (b := 1) (c := n + 2 - γ - χ) (by omega) (by omega)).ones
        (γ - 1))

theorem n_χ_ν : (∃ G : FinGraph, G.n = n ∧ G.χ = χ ∧ G.ν = ν) ↔
    1 ≤ χ ∧ χ ≤ n ∧ 2 * ν ≤ n ∧ χ ≤ 2 * ν + 1 ∧ (χ = 1 → ν = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := n) (by omega))
    by_cases h1 : 2 * (ν - χ / 2) + χ ≤ n
    · found (((has_complete (s := χ) (by omega)).edges (by omega) (ν - χ / 2)).ones (n - χ - 2 *
          (ν - χ / 2)))
    found ((FinGraph.has_split (p := χ) (q := 1) (b := 1) (by omega) (by omega) (by omega)).edges
        (by omega) (ν - (χ + 1) / 2))

theorem n_α_γ : (∃ G : FinGraph, G.n = n ∧ G.α = α ∧ G.γ = γ) ↔
    1 ≤ γ ∧ γ ≤ α ∧ α ≤ n ∧ (α = n → γ = n) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : α = n
    · found (has_ones (t := n) (by omega))
    found ((has_parts (a := n - α - 1) (b := 1) (c := α - γ + 1) (by omega) (by omega)).ones
        (γ - 1))

theorem n_α_ν : (∃ G : FinGraph, G.n = n ∧ G.α = α ∧ G.ν = ν) ↔
    1 ≤ α ∧ 2 * ν ≤ n ∧ α + ν ≤ n ∧ n ≤ α + 2 * ν := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : 2 * ν ≤ n - α + 1
    · found ((has_complete (s := n - α + 1) (by omega)).ones (α - 1))
    found (FinGraph.has_split (p := n - α + 1) (q := 2 * ν - (n - α) - 1) (b := α - 1) (by omega)
        (by omega) (by omega))

theorem n_γ_ν : (∃ G : FinGraph, G.n = n ∧ G.γ = γ ∧ G.ν = ν) ↔
    1 ≤ γ ∧ 2 * ν ≤ n ∧ γ + ν ≤ n ∧ (ν = 0 → γ = n) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ν = 0
    · found (has_ones (t := n) (by omega))
    by_cases h1 : γ ≤ ν
    · found ((has_parts (a := ν - γ) (b := 1) (c := n - γ + 1 - ν) (by omega) (by omega)).edges
          (by omega) (γ - 1))
    found (((has_parts (a := 0) (b := 1) (c := n - ν - γ + 1) (by omega) (by omega)).edges
        (by omega) (ν - 1)).ones (γ - ν))

theorem c_δ_Δ : (∃ G : FinGraph, G.c = c ∧ G.δ = δ ∧ G.Δ = Δ) ↔
    1 ≤ c ∧ δ ≤ Δ ∧ (c = 1 ∧ δ = 0 → Δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : Δ = 0
    · found (has_ones (t := c) (by omega))
    by_cases h1 : δ = 0
    · found ((has_complete (s := Δ + 1) (by omega)).ones (c - 1))
    found ((has_parts (a := 0) (b := δ) (c := Δ) (by omega) (by omega)).cliques (s := (δ + 1))
        (by omega) (c - 1))

theorem c_δ_ω : (∃ G : FinGraph, G.c = c ∧ G.δ = δ ∧ G.ω = ω) ↔
    1 ≤ c ∧ 1 ≤ ω ∧ (ω = 1 → δ = 0) ∧ (c = 1 ∧ δ = 0 → ω = 1) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := c) (by omega))
    by_cases h1 : δ = 0
    · found ((has_complete (s := ω) (by omega)).ones (c - 1))
    by_cases h2 : δ + 1 < ω
    · found ((FinGraph.has_split (p := ω) (q := δ) (b := 1) (by omega) (by omega)
          (by omega)).cliques (s := (δ + 1)) (by omega) (c - 1))
    obtain ⟨_, _, _, _, h'⟩ := (has_parts (a := ω - 2) (b := δ + 2 - ω) (c := δ + 2 - ω)
        (by omega) (by omega)).copies (c - 1)
    found h'

theorem c_δ_χ : (∃ G : FinGraph, G.c = c ∧ G.δ = δ ∧ G.χ = χ) ↔
    1 ≤ c ∧ 1 ≤ χ ∧ (χ = 1 → δ = 0) ∧ (c = 1 ∧ δ = 0 → χ = 1) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := c) (by omega))
    by_cases h1 : δ = 0
    · found ((has_complete (s := χ) (by omega)).ones (c - 1))
    by_cases h2 : δ + 1 < χ
    · found ((FinGraph.has_split (p := χ) (q := δ) (b := 1) (by omega) (by omega)
          (by omega)).cliques (s := (δ + 1)) (by omega) (c - 1))
    obtain ⟨_, _, _, _, h'⟩ := (has_parts (a := χ - 2) (b := δ + 2 - χ) (c := δ + 2 - χ)
        (by omega) (by omega)).copies (c - 1)
    found h'

theorem c_δ_α : (∃ G : FinGraph, G.c = c ∧ G.δ = δ ∧ G.α = α) ↔
    1 ≤ c ∧ c ≤ α ∧ (c = 1 ∧ δ = 0 → α = 1) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : δ = 0 ∧ c = 1
    · found (has_ones (t := 1) (by omega))
    by_cases h1 : δ = 0
    · found ((has_parts (a := 0) (b := 1) (c := α - c + 1) (by omega) (by omega)).ones (c - 1))
    found ((has_parts (a := δ - 1) (b := 1) (c := α - c + 1) (by omega) (by omega)).cliques (s :=
        (δ + 1)) (by omega) (c - 1))

theorem c_Δ_ω : (∃ G : FinGraph, G.c = c ∧ G.Δ = Δ ∧ G.ω = ω) ↔
    1 ≤ c ∧ 1 ≤ ω ∧ ω ≤ Δ + 1 ∧ (ω = 1 → Δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := c) (by omega))
    found ((has_parts (a := ω - 2) (b := 1) (c := Δ + 2 - ω) (by omega) (by omega)).ones (c - 1))

theorem c_Δ_χ : (∃ G : FinGraph, G.c = c ∧ G.Δ = Δ ∧ G.χ = χ) ↔
    1 ≤ c ∧ 1 ≤ χ ∧ χ ≤ Δ + 1 ∧ (χ = 1 → Δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := c) (by omega))
    found ((has_parts (a := χ - 2) (b := 1) (c := Δ + 2 - χ) (by omega) (by omega)).ones (c - 1))

theorem c_ω_χ : (∃ G : FinGraph, G.c = c ∧ G.ω = ω ∧ G.χ = χ) ↔
    1 ≤ c ∧ 1 ≤ ω ∧ ω ≤ χ ∧ (ω = 1 → χ = 1) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := c) (by omega))
    obtain ⟨H, h1, h2, h3⟩ := FinGraph.exists_ω_χ (ω := ω) (χ := χ) (by omega) (by omega)
    found (Has.ones ⟨H, rfl, h1, rfl, rfl, h2, h3, rfl, rfl, rfl⟩ (c - 1))

theorem c_ω_α : (∃ G : FinGraph, G.c = c ∧ G.ω = ω ∧ G.α = α) ↔
    1 ≤ c ∧ c ≤ α ∧ 1 ≤ ω ∧ (ω = 1 → c = α) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := c) (by omega))
    found ((has_parts (a := ω - 2) (b := 1) (c := α - c + 1) (by omega) (by omega)).ones (c - 1))

theorem c_ω_ν : (∃ G : FinGraph, G.c = c ∧ G.ω = ω ∧ G.ν = ν) ↔
    1 ≤ c ∧ 1 ≤ ω ∧ ω ≤ 2 * ν + 1 ∧ (ω = 1 → ν = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := c) (by omega))
    by_cases h1 : 2 * ν ≤ ω
    · found ((has_complete (s := ω) (by omega)).ones (c - 1))
    by_cases h2 : ω ≤ ν + 1
    · found ((has_parts (a := ω - 2) (b := ν + 2 - ω) (c := ν) (by omega) (by omega)).ones (c - 1))
    found ((FinGraph.has_split (p := ω) (q := 2 * ν - ω) (b := ω) (by omega) (by omega)
        (by omega)).ones (c - 1))

theorem c_χ_α : (∃ G : FinGraph, G.c = c ∧ G.χ = χ ∧ G.α = α) ↔
    1 ≤ c ∧ c ≤ α ∧ 1 ≤ χ ∧ (χ = 1 → c = α) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := c) (by omega))
    found ((has_parts (a := χ - 2) (b := 1) (c := α - c + 1) (by omega) (by omega)).ones (c - 1))

theorem c_χ_ν : (∃ G : FinGraph, G.c = c ∧ G.χ = χ ∧ G.ν = ν) ↔
    1 ≤ c ∧ 1 ≤ χ ∧ χ ≤ 2 * ν + 1 ∧ (χ = 1 → ν = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := c) (by omega))
    by_cases h1 : 2 * ν ≤ χ
    · found ((has_complete (s := χ) (by omega)).ones (c - 1))
    by_cases h2 : χ ≤ ν + 1
    · found ((has_parts (a := χ - 2) (b := ν + 2 - χ) (c := ν) (by omega) (by omega)).ones (c - 1))
    found ((FinGraph.has_split (p := χ) (q := 2 * ν - χ) (b := χ) (by omega) (by omega)
        (by omega)).ones (c - 1))

theorem c_α_γ : (∃ G : FinGraph, G.c = c ∧ G.α = α ∧ G.γ = γ) ↔
    1 ≤ c ∧ c ≤ γ ∧ γ ≤ α := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : γ = c
    · found ((has_parts (a := 0) (b := 1) (c := α - c + 1) (by omega) (by omega)).ones (c - 1))
    found ((FinGraph.has_pend (p := γ - c + 1) (h := γ - c + 1) (b := α - γ + 1) (by omega)
        (by omega) (by omega) (by omega)).ones (c - 1))

theorem c_α_ν : (∃ G : FinGraph, G.c = c ∧ G.α = α ∧ G.ν = ν) ↔
    1 ≤ c ∧ c ≤ α ∧ (ν = 0 → c = α) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ν = 0
    · found (has_ones (t := c) (by omega))
    by_cases h1 : ν ≤ α - c + 1
    · found ((has_parts (a := ν - 1) (b := 1) (c := α - c + 1) (by omega) (by omega)).ones (c - 1))
    found ((has_parts (a := 2 * ν - 2 - (α - c)) (b := 1) (c := α - c + 1) (by omega)
        (by omega)).ones (c - 1))

theorem c_γ_ν : (∃ G : FinGraph, G.c = c ∧ G.γ = γ ∧ G.ν = ν) ↔
    1 ≤ c ∧ c ≤ γ ∧ (ν = 0 → c = γ) ∧ (ν ≠ 0 → γ < c + ν) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : γ = c
    · found ((has_complete (s := 2 * ν + 1) (by omega)).ones (c - 1))
    found ((FinGraph.has_pend (p := 2 * ν - (γ - c + 1)) (h := γ - c + 1) (b := 1) (by omega)
        (by omega) (by omega) (by omega)).ones (c - 1))

theorem δ_Δ_α : (∃ G : FinGraph, G.δ = δ ∧ G.Δ = Δ ∧ G.α = α) ↔
    1 ≤ α ∧ δ ≤ Δ ∧ (α = 1 → δ = Δ) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : δ = Δ
    · found ((has_complete (s := δ + 1) (by omega)).cliques (s := (δ + 1)) (by omega) (α - 1))
    by_cases h1 : 1 ≤ δ
    · found ((FinGraph.has_split (p := Δ) (q := δ) (b := 1) (by omega) (by omega)
          (by omega)).cliques (s := (δ + 1)) (by omega) (α - 2))
    by_cases h2 : α ≤ Δ + 1
    · found ((has_parts (a := Δ + 1 - α) (b := 1) (c := α - 1) (by omega) (by omega)).ones (1))
    found ((has_parts (a := 0) (b := 1) (c := Δ) (by omega) (by omega)).ones (α - Δ))

theorem δ_Δ_γ : (∃ G : FinGraph, G.δ = δ ∧ G.Δ = Δ ∧ G.γ = γ) ↔
    1 ≤ γ ∧ δ ≤ Δ ∧ (γ = 1 ∧ δ = 0 → Δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : δ = 0
    · found ((has_complete (s := Δ + 1) (by omega)).ones (γ - 1))
    found ((has_parts (a := δ - 1) (b := 1) (c := Δ - δ + 1) (by omega) (by omega)).cliques (s :=
        (δ + 1)) (by omega) (γ - 1))

theorem δ_α_γ : (∃ G : FinGraph, G.δ = δ ∧ G.α = α ∧ G.γ = γ) ↔
    1 ≤ γ ∧ γ ≤ α ∧ (γ = 1 ∧ δ = 0 → α = 1) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : δ = 0 ∧ γ = 1
    · found (has_ones (t := 1) (by omega))
    by_cases h1 : δ = 0
    · found ((has_parts (a := 0) (b := 1) (c := α - γ + 1) (by omega) (by omega)).ones (γ - 1))
    found ((has_parts (a := δ - 1) (b := 1) (c := α - γ + 1) (by omega) (by omega)).cliques (s :=
        (δ + 1)) (by omega) (γ - 1))

theorem δ_α_ν : (∃ G : FinGraph, G.δ = δ ∧ G.α = α ∧ G.ν = ν) ↔
    1 ≤ α ∧ (δ ≤ ν ∨ α + δ ≤ 2 * ν + 1) ∧ (α = 1 → δ = 2 * ν ∨ δ + 1 = 2 * ν) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : α = 1
    · found (has_complete (s := δ + 1) (by omega))
    by_cases h1 : δ = 0
    · found ((has_complete (s := 2 * ν + 1) (by omega)).ones (α - 1))
    by_cases h2 : δ < α ∧ δ < ν
    · found (FinGraph.has_split (p := 2 * ν - δ) (q := δ) (b := α - 1) (by omega) (by omega)
          (by omega))
    by_cases h3 : δ < α
    · found (has_parts (a := 0) (b := δ) (c := α) (by omega) (by omega))
    by_cases h4 : α + δ = 2 * ν + 1
    · found (has_parts (a := δ - 1) (b := 1) (c := α) (by omega) (by omega))
    found (FinGraph.has_split (p := 2 * ν - α + 1) (q := δ) (b := α - 1) (by omega) (by omega)
        (by omega))

theorem Δ_ω_γ : (∃ G : FinGraph, G.Δ = Δ ∧ G.ω = ω ∧ G.γ = γ) ↔
    1 ≤ γ ∧ 1 ≤ ω ∧ ω ≤ Δ + 1 ∧ (ω = 1 → Δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := γ) (by omega))
    found ((has_parts (a := ω - 2) (b := 1) (c := Δ + 2 - ω) (by omega) (by omega)).ones (γ - 1))

theorem Δ_ω_ν : (∃ G : FinGraph, G.Δ = Δ ∧ G.ω = ω ∧ G.ν = ν) ↔
    1 ≤ ω ∧ ω ≤ Δ + 1 ∧ ω ≤ 2 * ν + 1 ∧ (ω = 1 ↔ ν = 0) ∧ (ω = 1 → Δ = 0) ∧
        (ω = 2 * ν + 1 → Δ = 2 * ν) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := 1) (by omega))
    by_cases h1 : ω = Δ + 1
    · found ((has_complete (s := ω) (by omega)).edges (by omega) (ν - ω / 2))
    found ((FinGraph.has_pend (p := ω) (h := 1) (b := Δ + 1 - ω) (by omega) (by omega) (by omega)
        (by omega)).edges (by omega) (ν - (ω + 1) / 2))

theorem Δ_χ_α : (∃ G : FinGraph, G.Δ = Δ ∧ G.χ = χ ∧ G.α = α) ↔
    1 ≤ χ ∧ χ ≤ Δ + 1 ∧ 1 ≤ α ∧ Δ ≤ α * (χ - 1) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    refine ⟨G.one_le_ω.trans G.ω_le_χ, G.χ_le, ?_, G.Δ_le_α_mul⟩
    by_laws G
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases h0 : Δ = 0
    · found (has_ones (t := α) h3)
    have h5 : 1 ≤ χ - 1 := by
      rcases Nat.eq_zero_or_pos (χ - 1) with h | h
      · rw [h, mul_zero] at h4
        omega
      · exact h
    obtain ⟨G, g1, g2, g3⟩ := has_fan (m := Δ) h5 (by omega)
    have h6 : (Δ - 1) / (χ - 1) < α := (Nat.div_lt_iff_lt_mul h5).2 (by omega)
    found (Has.ones ⟨G, rfl, rfl, rfl, g1, rfl, g2, g3, rfl, rfl⟩ (α - ((Δ - 1) / (χ - 1) + 1)))

theorem Δ_χ_γ : (∃ G : FinGraph, G.Δ = Δ ∧ G.χ = χ ∧ G.γ = γ) ↔
    1 ≤ γ ∧ 1 ≤ χ ∧ χ ≤ Δ + 1 ∧ (χ = 1 → Δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := γ) (by omega))
    found ((has_parts (a := χ - 2) (b := 1) (c := Δ + 2 - χ) (by omega) (by omega)).ones (γ - 1))

theorem Δ_α_γ : (∃ G : FinGraph, G.Δ = Δ ∧ G.α = α ∧ G.γ = γ) ↔
    1 ≤ γ ∧ γ ≤ α ∧ (Δ = 0 → γ = α) ∧ (Δ ≠ 0 → α ≤ γ * Δ) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    refine ⟨G.one_le_c.trans G.c_le_γ, G.γ_le_α, ?_, G.α_le_γ_mul⟩
    by_laws G
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases h0 : Δ = 0
    · found (has_ones (t := α) (by omega))
    by_cases h5 : Δ + γ - 1 ≤ α
    · obtain ⟨_, _, _, _, _, _, h⟩ := has_star_union (by omega) h1 h5 (h4 h0)
      found h
    · found ((has_parts (a := Δ + γ - 1 - α) (b := 1) (c := α + 1 - γ) (by omega)
        (by omega)).ones (γ - 1))

theorem ω_α_γ : (∃ G : FinGraph, G.ω = ω ∧ G.α = α ∧ G.γ = γ) ↔
    1 ≤ ω ∧ 1 ≤ γ ∧ γ ≤ α ∧ (ω = 1 → γ = α) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := α) (by omega))
    found ((has_parts (a := ω - 2) (b := 1) (c := α - γ + 1) (by omega) (by omega)).ones (γ - 1))

theorem ω_γ_ν : (∃ G : FinGraph, G.ω = ω ∧ G.γ = γ ∧ G.ν = ν) ↔
    1 ≤ ω ∧ 1 ≤ γ ∧ ω ≤ 2 * ν + 1 ∧ (ω = 1 → ν = 0) ∧ (ω = 2 ∧ γ = 1 → ν = 1) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := γ) (by omega))
    by_cases h1 : ω = 2 * ν + 1
    · found ((has_complete (s := ω) (by omega)).ones (γ - 1))
    by_cases h2 : ν < ω
    · found ((has_parts (a := ω - 2) (b := 1) (c := 2 * ν + 1 - ω) (by omega) (by omega)).ones
          (γ - 1))
    by_cases h3 : ω = 2
    · found ((has_parts (a := 0) (b := ν) (c := ν) (by omega) (by omega)).ones (γ - 2))
    found ((FinGraph.has_multi (a := ω - 2) (b := ν + 2 - ω) (c := ν) (by omega) (by omega)
        (by omega)).ones (γ - 1))

theorem χ_α_γ : (∃ G : FinGraph, G.χ = χ ∧ G.α = α ∧ G.γ = γ) ↔
    1 ≤ χ ∧ 1 ≤ γ ∧ γ ≤ α ∧ (χ = 1 → γ = α) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := α) (by omega))
    found ((has_parts (a := χ - 2) (b := 1) (c := α - γ + 1) (by omega) (by omega)).ones (γ - 1))

theorem χ_γ_ν : (∃ G : FinGraph, G.χ = χ ∧ G.γ = γ ∧ G.ν = ν) ↔
    1 ≤ χ ∧ 1 ≤ γ ∧ χ ≤ 2 * ν + 1 ∧ (χ = 1 → ν = 0) ∧ (χ = 2 ∧ γ = 1 → ν = 1) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := γ) (by omega))
    by_cases h1 : χ = 2 * ν + 1
    · found ((has_complete (s := χ) (by omega)).ones (γ - 1))
    by_cases h2 : ν < χ
    · found ((has_parts (a := χ - 2) (b := 1) (c := 2 * ν + 1 - χ) (by omega) (by omega)).ones
          (γ - 1))
    by_cases h3 : χ = 2
    · found ((has_parts (a := 0) (b := ν) (c := ν) (by omega) (by omega)).ones (γ - 2))
    found ((FinGraph.has_multi (a := χ - 2) (b := ν + 2 - χ) (c := ν) (by omega) (by omega)
        (by omega)).ones (γ - 1))

theorem α_γ_ν : (∃ G : FinGraph, G.α = α ∧ G.γ = γ ∧ G.ν = ν) ↔
    1 ≤ γ ∧ γ ≤ α ∧ (ν = 0 → γ = α) := by
  constructor
  · rintro ⟨G, rfl, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ν = 0
    · found (has_ones (t := α) (by omega))
    by_cases h1 : ν ≤ α - γ + 1
    · found ((has_parts (a := ν - 1) (b := 1) (c := α - γ + 1) (by omega) (by omega)).ones (γ - 1))
    found ((has_parts (a := 2 * ν - 2 - (α - γ)) (b := 1) (c := α - γ + 1) (by omega)
        (by omega)).ones (γ - 1))

end Impossible
