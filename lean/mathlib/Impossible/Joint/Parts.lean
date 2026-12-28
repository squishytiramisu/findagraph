module

public import Impossible.Joint.Search

/-!
# Unions of cliques, unions of stars and fans of cliques

These graphs reach the limits that involve a product, such as `n = γ (Δ + 1)`.
-/

@[expose] public section

open Finset

namespace Impossible

/-- `k` disjoint cliques with `m` vertices in total, the largest with `s` vertices. -/
theorem has_clique_union {k s : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) : ∀ {m : ℕ}, s + k - 1 ≤ m →
    m ≤ k * s → ∃ δ ν, Has m k δ (s - 1) s s k k ν := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro m h1 h2
    obtain rfl : m = s := by omega
    exact ⟨_, _, has_complete hs⟩
  | succ k hk ih =>
    intro m h1 h2
    have h3 : (k + 1) * s = k * s + s := by ring
    have h4 : s + k - 1 ≤ k * s := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
      have : (k + 1) * (s + 1) = k * s + k + s + 1 := by ring
      omega
    obtain ⟨δ, ν, h⟩ := ih (m := m - min s (m - (s + k - 1))) (by omega) (by omega)
    obtain ⟨G, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
      h.add (has_complete (s := min s (m - (s + k - 1))) (by omega))
    exact ⟨_, _, G, by omega, g2, g3, by omega, by omega, by omega, g7, g8, g9⟩

/-- `k` disjoint stars with `m` leaves in total, the largest with `s` leaves. -/
theorem has_star_union {k s : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) : ∀ {m : ℕ}, s + k - 1 ≤ m →
    m ≤ k * s → ∃ n c δ ω χ ν, Has n c δ s ω χ m k ν := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro m h1 h2
    obtain rfl : m = s := by omega
    exact ⟨_, _, _, _, _, _, by simpa using has_parts (a := 0) (b := 1) (c := m) le_rfl hs⟩
  | succ k hk ih =>
    intro m h1 h2
    have h3 : (k + 1) * s = k * s + s := by ring
    have h4 : s + k - 1 ≤ k * s := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
      have : (k + 1) * (s + 1) = k * s + k + s + 1 := by ring
      omega
    obtain ⟨_, _, _, _, _, _, h⟩ := ih (m := m - min s (m - (s + k - 1))) (by omega) (by omega)
    obtain ⟨G, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
      h.add (has_parts (a := 0) (b := 1) (c := min s (m - (s + k - 1))) le_rfl (by omega))
    rw [ite_eq_left rfl] at g4 g8
    exact ⟨_, _, _, _, _, _, G, g1, g2, g3, by omega, g5, g6, by omega, by omega, g9⟩

/-- One vertex joined to disjoint cliques of `s` vertices, the last one possibly smaller, with `m`
vertices in total. -/
theorem has_fan {m s : ℕ} (hs : 1 ≤ s) (hm : s ≤ m) :
    ∃ G : FinGraph, G.Δ = m ∧ G.χ = s + 1 ∧ G.α = (m - 1) / s + 1 := by
  let r : ℕ → ℕ → Prop := fun i j => i = 0 ∨ (i - 1) / s = (j - 1) / s
  let G := onFin (m + 1) (by omega) r
  have hdiv : ∀ i, s * (i / s) + i % s = i := fun i => Nat.div_add_mod i s
  refine ⟨G, le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · have := G.Δ_lt_n
    have h : G.n = m + 1 := FinGraph.onFin_n
    omega
  · refine le_trans (le_of_eq ?_) (FinGraph.onFin_le_Δ 0 (by omega) (Ico 1 (m + 1)) fun j hj => ?_)
    · rw [Nat.card_Ico]; omega
    · rw [mem_Ico] at hj
      exact ⟨hj.2, Or.inl ⟨by omega, Or.inl rfl⟩⟩
  · refine FinGraph.χ_le_of (fun v => if FinGraph.num v = 0 then s else (FinGraph.num v - 1) % s)
      (fun v => ?_) fun u v h => ?_
    · have := Nat.mod_lt (FinGraph.num v - 1) hs
      split_ifs <;> omega
    · have h1 := Nat.mod_lt (FinGraph.num u - 1) hs
      have h2 := Nat.mod_lt (FinGraph.num v - 1) hs
      have h3 := hdiv (FinGraph.num u - 1)
      have h4 := hdiv (FinGraph.num v - 1)
      simp only [G, r, FinGraph.onFin_adj, FinGraph.NumAdj] at h
      rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ <;> split_ifs <;> try omega
      all_goals first | (rw [h'] at h3; omega) | (rw [h'] at h4; omega)
  · refine le_trans (FinGraph.le_ω (G := G) (k := s + 1)
      (fun i => FinGraph.vtx i.1 (by omega)) fun i j h => ?_) G.ω_le_χ
    refine FinGraph.onFin_adj.2 (Or.inl ⟨h, ?_⟩)
    simp only [r, FinGraph.num_vtx]
    by_cases h0 : i.1 = 0
    · exact Or.inl h0
    · rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      exact Or.inr rfl
  · refine FinGraph.α_le (fun v => (FinGraph.num v - 1) / s) (fun v => ?_) fun u v h huv => ?_
    · have := FinGraph.num_lt v
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · have h' : FinGraph.num u ≠ FinGraph.num v := fun h => huv (FinGraph.num_inj h)
      simp only [G, r, FinGraph.onFin_adj, FinGraph.NumAdj]
      omega
  · have hb : ∀ i, i < (m - 1) / s + 1 → i * s + 1 < m + 1 := by
      intro i hi
      have := (Nat.le_div_iff_mul_le hs).1 (Nat.lt_succ_iff.1 hi)
      omega
    refine FinGraph.le_α (G := G) (fun i => FinGraph.vtx (i.1 * s + 1) (hb i.1 i.2))
      (fun i j h => ?_) fun i j h => ?_
    · have := congrArg FinGraph.num h
      simp only [FinGraph.num_vtx] at this
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hs (by omega))
    · simp only [G, r, FinGraph.onFin_adj, FinGraph.num_vtx, FinGraph.NumAdj, Nat.add_sub_cancel,
        Nat.mul_div_cancel _ hs] at h
      rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
      · omega
      · rw [h'] at h; omega
      · omega
      · rw [h'] at h; omega

end Impossible
