module

public import Impossible.RomanNormal

/-!
# Domination plus power domination is at most Roman domination

In a finite graph without isolated vertices, γ + γ_P ≤ γ_R.

Proof: take a minimum Roman dominating function in the normal form of `exists_normal_roman`, and
let `V1`, `V2` be the sets of vertices of value 1 and 2. `V1 ∪ V2` is dominating. `V2` is power
dominating: it observes every vertex of value 0 or 2 at once. A vertex `w` of value 1 has a
neighbor `x`; it has value 0 and no neighbor of value 1 except `w`, so `x` forces `w`. The sizes
of the two sets add up to |V1| + 2|V2|, which is the weight of the function.
-/

@[expose] public section

namespace Impossible

open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In a graph without isolated vertices, γ + γ_P ≤ γ_R. -/
theorem domNum_add_powerDomNum_le_romanNum (h : ∀ v, ∃ w, G.Adj v w) :
    domNum G + powerDomNum G ≤ romanNum G := by
  classical
  obtain ⟨f, hf, hs, h1, h0⟩ := exists_normal_roman G
  have hdom : IsDominating G {v | f v ≠ 0} := by
    intro v
    by_cases hv : f v = 0
    · obtain ⟨u, hu, h2⟩ := hf.defended v hv
      exact .inr ⟨u, by simp [h2], hu⟩
    · exact .inl (by simpa using hv)
  have hobs : ∀ v, f v ≠ 1 → Observed G {v | f v = 2} v := by
    intro v hv
    by_cases hv0 : f v = 0
    · obtain ⟨u, hu, h2⟩ := hf.defended v hv0
      exact .adj (by simpa using h2) hu
    · have := hf.le_two v
      exact .mem (by simp; omega)
  have hpow : ∀ v, Observed G {v | f v = 2} v := by
    intro v
    by_cases hv : f v = 1
    · obtain ⟨x, hx⟩ := h v
      have hx0 := h1 v x hv hx
      exact .force (hobs x (by omega)) hx.symm fun w hw hne =>
        hobs w fun hw1 => hne (h0 x w v hx0 hw hx.symm hw1 hv)
    · exact hobs v hv
  calc domNum G + powerDomNum G
      ≤ #{v | f v ≠ 0} + #{v | f v = 2} := add_le_add (domNum_le hdom) (powerDomNum_le hpow)
    _ ≤ ∑ v, f v := by
        rw [card_filter, card_filter, ← sum_add_distrib]
        exact sum_le_sum fun v _ => by split_ifs <;> omega
    _ = romanNum G := hs

end Impossible
