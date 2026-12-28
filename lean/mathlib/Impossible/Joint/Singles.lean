module

public import Impossible.Joint.Parts
public import Impossible.Joint.Zykov

/-!
# Exact rules for single parameters

Each theorem lists, for one of the nine parameters, exactly the values that some finite graph with at
least one vertex has. Every other combination is impossible.
-/

@[expose] public section

namespace Impossible

variable {n c δ Δ ω χ α γ ν : ℕ}

theorem n_alone : (∃ G : FinGraph, G.n = n) ↔
    1 ≤ n := by
  constructor
  · rintro ⟨G, rfl⟩
    by_laws G
  · intro h
    found (has_ones (t := n) (by omega))

theorem c_alone : (∃ G : FinGraph, G.c = c) ↔
    1 ≤ c := by
  constructor
  · rintro ⟨G, rfl⟩
    by_laws G
  · intro h
    found (has_ones (t := c) (by omega))

theorem δ_alone : (∃ G : FinGraph, G.δ = δ) ↔
    0 ≤ δ := by
  constructor
  · rintro ⟨G, rfl⟩
    by_laws G
  · intro h
    found (has_complete (s := δ + 1) (by omega))

theorem Δ_alone : (∃ G : FinGraph, G.Δ = Δ) ↔
    0 ≤ Δ := by
  constructor
  · rintro ⟨G, rfl⟩
    by_laws G
  · intro h
    found (has_complete (s := Δ + 1) (by omega))

theorem ω_alone : (∃ G : FinGraph, G.ω = ω) ↔
    1 ≤ ω := by
  constructor
  · rintro ⟨G, rfl⟩
    by_laws G
  · intro h
    found (has_complete (s := ω) (by omega))

theorem χ_alone : (∃ G : FinGraph, G.χ = χ) ↔
    1 ≤ χ := by
  constructor
  · rintro ⟨G, rfl⟩
    by_laws G
  · intro h
    found (has_complete (s := χ) (by omega))

theorem α_alone : (∃ G : FinGraph, G.α = α) ↔
    1 ≤ α := by
  constructor
  · rintro ⟨G, rfl⟩
    by_laws G
  · intro h
    found (has_ones (t := α) (by omega))

theorem γ_alone : (∃ G : FinGraph, G.γ = γ) ↔
    1 ≤ γ := by
  constructor
  · rintro ⟨G, rfl⟩
    by_laws G
  · intro h
    found (has_ones (t := γ) (by omega))

theorem ν_alone : (∃ G : FinGraph, G.ν = ν) ↔
    0 ≤ ν := by
  constructor
  · rintro ⟨G, rfl⟩
    by_laws G
  · intro h
    found (has_complete (s := 2 * ν + 1) (by omega))

end Impossible
