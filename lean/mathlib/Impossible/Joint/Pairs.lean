module

public import Impossible.Joint.Parts
public import Impossible.Joint.Zykov

/-!
# Exact rules for pairs of parameters

Each theorem lists, for two of the nine parameters, exactly the values that some finite graph with at
least one vertex has. Every other combination is impossible.
-/

@[expose] public section

namespace Impossible

variable {n c δ Δ ω χ α γ ν : ℕ}

theorem n_c : (∃ G : FinGraph, G.n = n ∧ G.c = c) ↔
    1 ≤ c ∧ c ≤ n := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : c = n
    · found (has_ones (t := n) (by omega))
    found ((has_parts (a := 0) (b := 1) (c := n - c) (by omega) (by omega)).ones (c - 1))

theorem n_δ : (∃ G : FinGraph, G.n = n ∧ G.δ = δ) ↔
    δ < n := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : δ = 0
    · found (has_ones (t := n) (by omega))
    found (has_parts (a := δ - 1) (b := 1) (c := n - δ) (by omega) (by omega))

theorem n_Δ : (∃ G : FinGraph, G.n = n ∧ G.Δ = Δ) ↔
    Δ < n := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : Δ = 0
    · found (has_ones (t := n) (by omega))
    found ((has_parts (a := 0) (b := 1) (c := Δ) (by omega) (by omega)).ones (n - Δ - 1))

theorem n_ω : (∃ G : FinGraph, G.n = n ∧ G.ω = ω) ↔
    1 ≤ ω ∧ ω ≤ n := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := ω) (by omega)).ones (n - ω))

theorem n_χ : (∃ G : FinGraph, G.n = n ∧ G.χ = χ) ↔
    1 ≤ χ ∧ χ ≤ n := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := χ) (by omega)).ones (n - χ))

theorem n_α : (∃ G : FinGraph, G.n = n ∧ G.α = α) ↔
    1 ≤ α ∧ α ≤ n := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : α = n
    · found (has_ones (t := n) (by omega))
    found (has_parts (a := n - α - 1) (b := 1) (c := α) (by omega) (by omega))

theorem n_γ : (∃ G : FinGraph, G.n = n ∧ G.γ = γ) ↔
    1 ≤ γ ∧ γ ≤ n := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := n - γ + 1) (by omega)).ones (γ - 1))

theorem n_ν : (∃ G : FinGraph, G.n = n ∧ G.ν = ν) ↔
    1 ≤ n ∧ 2 * ν ≤ n := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ν = 0
    · found (has_ones (t := n) (by omega))
    found ((has_complete (s := 2 * ν) (by omega)).ones (n - 2 * ν))

theorem c_δ : (∃ G : FinGraph, G.c = c ∧ G.δ = δ) ↔
    1 ≤ c := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := δ + 1) (by omega)).cliques (s := (δ + 1)) (by omega) (c - 1))

theorem c_Δ : (∃ G : FinGraph, G.c = c ∧ G.Δ = Δ) ↔
    1 ≤ c := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := Δ + 1) (by omega)).ones (c - 1))

theorem c_ω : (∃ G : FinGraph, G.c = c ∧ G.ω = ω) ↔
    1 ≤ c ∧ 1 ≤ ω := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := ω) (by omega)).ones (c - 1))

theorem c_χ : (∃ G : FinGraph, G.c = c ∧ G.χ = χ) ↔
    1 ≤ c ∧ 1 ≤ χ := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := χ) (by omega)).ones (c - 1))

theorem c_α : (∃ G : FinGraph, G.c = c ∧ G.α = α) ↔
    1 ≤ c ∧ c ≤ α := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_parts (a := 0) (b := 1) (c := α - c + 1) (by omega) (by omega)).ones (c - 1))

theorem c_γ : (∃ G : FinGraph, G.c = c ∧ G.γ = γ) ↔
    1 ≤ c ∧ c ≤ γ := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : c = γ
    · found (has_ones (t := c) (by omega))
    found ((FinGraph.has_pend (p := γ - c + 1) (h := γ - c + 1) (b := 1) (by omega) (by omega)
        (by omega) (by omega)).ones (c - 1))

theorem c_ν : (∃ G : FinGraph, G.c = c ∧ G.ν = ν) ↔
    1 ≤ c := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := 2 * ν + 1) (by omega)).ones (c - 1))

theorem δ_Δ : (∃ G : FinGraph, G.δ = δ ∧ G.Δ = Δ) ↔
    δ ≤ Δ := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : Δ = 0
    · found (has_ones (t := 1) (by omega))
    by_cases h1 : δ = 0
    · found ((has_complete (s := Δ + 1) (by omega)).ones (1))
    found (has_parts (a := 0) (b := δ) (c := Δ) (by omega) (by omega))

theorem δ_ω : (∃ G : FinGraph, G.δ = δ ∧ G.ω = ω) ↔
    1 ≤ ω ∧ (ω = 1 → δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := 1) (by omega))
    by_cases h1 : δ = 0
    · found ((has_complete (s := ω) (by omega)).ones (1))
    by_cases h2 : ω ≤ δ + 1
    · found (has_parts (a := ω - 2) (b := δ + 2 - ω) (c := δ + 2 - ω) (by omega) (by omega))
    found (FinGraph.has_split (p := ω) (q := δ) (b := 1) (by omega) (by omega) (by omega))

theorem δ_χ : (∃ G : FinGraph, G.δ = δ ∧ G.χ = χ) ↔
    1 ≤ χ ∧ (χ = 1 → δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := 1) (by omega))
    by_cases h1 : δ = 0
    · found ((has_complete (s := χ) (by omega)).ones (1))
    by_cases h2 : χ ≤ δ + 1
    · found (has_parts (a := χ - 2) (b := δ + 2 - χ) (c := δ + 2 - χ) (by omega) (by omega))
    found (FinGraph.has_split (p := χ) (q := δ) (b := 1) (by omega) (by omega) (by omega))

theorem δ_α : (∃ G : FinGraph, G.δ = δ ∧ G.α = α) ↔
    1 ≤ α := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : δ = 0
    · found (has_ones (t := α) (by omega))
    found (has_parts (a := δ - 1) (b := 1) (c := α) (by omega) (by omega))

theorem δ_γ : (∃ G : FinGraph, G.δ = δ ∧ G.γ = γ) ↔
    1 ≤ γ := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := δ + 1) (by omega)).cliques (s := (δ + 1)) (by omega) (γ - 1))

theorem δ_ν : (∃ G : FinGraph, G.δ = δ ∧ G.ν = ν) ↔
    δ ≤ 2 * ν := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : δ = 0
    · found ((has_complete (s := 2 * ν + 1) (by omega)).ones (1))
    by_cases h1 : δ = 2 * ν
    · found (has_complete (s := δ + 1) (by omega))
    found (FinGraph.has_split (p := 2 * ν) (q := δ) (b := 1) (by omega) (by omega) (by omega))

theorem Δ_ω : (∃ G : FinGraph, G.Δ = Δ ∧ G.ω = ω) ↔
    1 ≤ ω ∧ ω ≤ Δ + 1 ∧ (ω = 1 → Δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := 1) (by omega))
    found (has_parts (a := ω - 2) (b := 1) (c := Δ + 2 - ω) (by omega) (by omega))

theorem Δ_χ : (∃ G : FinGraph, G.Δ = Δ ∧ G.χ = χ) ↔
    1 ≤ χ ∧ χ ≤ Δ + 1 ∧ (χ = 1 → Δ = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := 1) (by omega))
    found (has_parts (a := χ - 2) (b := 1) (c := Δ + 2 - χ) (by omega) (by omega))

theorem Δ_α : (∃ G : FinGraph, G.Δ = Δ ∧ G.α = α) ↔
    1 ≤ α := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : α ≤ Δ
    · found (has_parts (a := Δ - α) (b := 1) (c := α) (by omega) (by omega))
    by_cases h1 : Δ = 0
    · found (has_ones (t := α) (by omega))
    found ((has_parts (a := 0) (b := 1) (c := Δ) (by omega) (by omega)).ones (α - Δ))

theorem Δ_γ : (∃ G : FinGraph, G.Δ = Δ ∧ G.γ = γ) ↔
    1 ≤ γ := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := Δ + 1) (by omega)).ones (γ - 1))

theorem Δ_ν : (∃ G : FinGraph, G.Δ = Δ ∧ G.ν = ν) ↔
    (Δ = 0 ↔ ν = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : Δ = 0
    · found (has_ones (t := 1) (by omega))
    found ((has_parts (a := 0) (b := 1) (c := Δ) (by omega) (by omega)).edges (by omega) (ν - 1))

theorem ω_χ : (∃ G : FinGraph, G.ω = ω ∧ G.χ = χ) ↔ 1 ≤ ω ∧ ω ≤ χ ∧ (ω = 1 → χ = 1) := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := 1) (by omega))
    obtain ⟨G, -, h1, h2⟩ := FinGraph.exists_ω_χ (ω := ω) (χ := χ) (by omega) (by omega)
    exact ⟨G, h1, h2⟩

theorem ω_α : (∃ G : FinGraph, G.ω = ω ∧ G.α = α) ↔
    1 ≤ ω ∧ 1 ≤ α := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := α) (by omega))
    found (has_parts (a := ω - 2) (b := 1) (c := α) (by omega) (by omega))

theorem ω_γ : (∃ G : FinGraph, G.ω = ω ∧ G.γ = γ) ↔
    1 ≤ ω ∧ 1 ≤ γ := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := ω) (by omega)).ones (γ - 1))

theorem ω_ν : (∃ G : FinGraph, G.ω = ω ∧ G.ν = ν) ↔
    1 ≤ ω ∧ ω ≤ 2 * ν + 1 ∧ (ω = 1 → ν = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : ω = 1
    · found (has_ones (t := 1) (by omega))
    found ((has_complete (s := ω) (by omega)).edges (by omega) (ν - ω / 2))

theorem χ_α : (∃ G : FinGraph, G.χ = χ ∧ G.α = α) ↔
    1 ≤ χ ∧ 1 ≤ α := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := α) (by omega))
    found (has_parts (a := χ - 2) (b := 1) (c := α) (by omega) (by omega))

theorem χ_γ : (∃ G : FinGraph, G.χ = χ ∧ G.γ = γ) ↔
    1 ≤ χ ∧ 1 ≤ γ := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := χ) (by omega)).ones (γ - 1))

theorem χ_ν : (∃ G : FinGraph, G.χ = χ ∧ G.ν = ν) ↔
    1 ≤ χ ∧ χ ≤ 2 * ν + 1 ∧ (χ = 1 → ν = 0) := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    by_cases h0 : χ = 1
    · found (has_ones (t := 1) (by omega))
    found ((has_complete (s := χ) (by omega)).edges (by omega) (ν - χ / 2))

theorem α_γ : (∃ G : FinGraph, G.α = α ∧ G.γ = γ) ↔
    1 ≤ γ ∧ γ ≤ α := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_parts (a := 0) (b := 1) (c := α - γ + 1) (by omega) (by omega)).ones (γ - 1))

theorem α_ν : (∃ G : FinGraph, G.α = α ∧ G.ν = ν) ↔
    1 ≤ α := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := 2 * ν + 1) (by omega)).ones (α - 1))

theorem γ_ν : (∃ G : FinGraph, G.γ = γ ∧ G.ν = ν) ↔
    1 ≤ γ := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    by_laws G
  · intro h
    found ((has_complete (s := 2 * ν + 1) (by omega)).ones (γ - 1))

end Impossible
