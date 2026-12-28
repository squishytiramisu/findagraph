module

public import Impossible.Defs

/-!
# A normal form for minimum Roman dominating functions

In some minimum Roman dominating function, a vertex of value 1 only has neighbors of value 0, and
a vertex of value 0 has at most one neighbor of value 1.

Proof: among the Roman dominating functions of minimum weight take one with the fewest vertices of
value 1. If a vertex of value 1 had a neighbor of value 2, lowering it to 0 would reduce the
weight. If two vertices of value 1 were adjacent, replacing their values by 2 and 0 would keep the
weight and leave fewer ones. If a vertex `u` of value 0 had two neighbors of value 1, giving `u`
the value 2 and both neighbors the value 0 would do the same. No vertex of value 2 is ever lowered,
so every other vertex of value 0 stays defended.
-/

@[expose] public section

namespace Impossible

open Finset Function

variable {V : Type*} {G : SimpleGraph V}

/-- A function that keeps every value 2 of a Roman dominating function, and defends each vertex
that newly has value 0, is again a Roman dominating function. -/
theorem IsRoman.modify {f g : V → ℕ} (hf : IsRoman G f) (hle : ∀ x, g x ≤ 2)
    (htwo : ∀ x, f x = 2 → g x = 2)
    (hzero : ∀ x, g x = 0 → f x = 0 ∨ ∃ u, G.Adj u x ∧ g u = 2) : IsRoman G g := by
  refine ⟨hle, fun x hx => (hzero x hx).elim (fun h => ?_) id⟩
  obtain ⟨u, hu, h2⟩ := hf.defended x h
  exact ⟨u, hu, htwo u h2⟩

/-- The effect of changing one value of `f` on a sum of `φ (f v)`. -/
theorem sum_comp_update [Fintype V] [DecidableEq V] (φ : ℕ → ℕ) (f : V → ℕ) (a : V) (b : ℕ) :
    ∑ v, φ (update f a b v) + φ (f a) = ∑ v, φ (f v) + φ b := by
  rw [← add_sum_erase _ (fun v => φ (update f a b v)) (mem_univ a),
    ← add_sum_erase _ (fun v => φ (f v)) (mem_univ a),
    sum_congr rfl fun v hv => by rw [update_of_ne (ne_of_mem_erase hv)]]
  simp only [update_self]
  omega

variable [Fintype V] (G)

/-- Some minimum Roman dominating function has these two properties: a vertex of value 1 only has
neighbors of value 0, and a vertex of value 0 has at most one neighbor of value 1. -/
theorem exists_normal_roman :
    ∃ f : V → ℕ, IsRoman G f ∧ ∑ v, f v = romanNum G ∧
      (∀ v w, f v = 1 → G.Adj v w → f w = 0) ∧
      (∀ u v w, f u = 0 → G.Adj u v → G.Adj u w → f v = 1 → f w = 1 → v = w) := by
  classical
  let φ : ℕ → ℕ := fun n => if n = 1 then 1 else 0
  have φ0 : φ 0 = 0 := rfl
  have φ1 : φ 1 = 1 := rfl
  have φ2 : φ 2 = 0 := rfl
  obtain ⟨f, ⟨hf, hs⟩, hmin⟩ := (measure fun f : V → ℕ => ∑ v, φ (f v)).wf.has_min
    {f | IsRoman G f ∧ ∑ v, f v = romanNum G} (exists_romanNum G)
  have hmin' : ∀ g, IsRoman G g → ∑ v, g v = romanNum G → ∑ v, φ (f v) ≤ ∑ v, φ (g v) :=
    fun g h1 h2 => not_lt.1 (hmin g ⟨h1, h2⟩)
  refine ⟨f, hf, hs, fun v w hv hvw => ?_, fun u v w hu huv huw hv hw => ?_⟩
  · by_contra h0
    have hle := hf.le_two w
    have hne := hvw.ne
    obtain hw | hw : f w = 2 ∨ f w = 1 := by omega
    · have hg : IsRoman G (update f v 0) := by
        refine hf.modify (fun x => ?_) (fun x hx => ?_) fun x hx => ?_
        · have := hf.le_two x
          grind
        · grind
        · by_cases hxv : x = v
          · exact .inr ⟨w, hxv ▸ hvw.symm, by grind⟩
          · grind
      have h1 := sum_comp_update id f v 0
      have h2 := romanNum_le hg
      simp only [id] at h1
      omega
    · have hg : IsRoman G (update (update f v 2) w 0) := by
        refine hf.modify (fun x => ?_) (fun x hx => ?_) fun x hx => ?_
        · have := hf.le_two x
          grind
        · grind
        · by_cases hxw : x = w
          · exact .inr ⟨v, hxw ▸ hvw, by grind⟩
          · grind
      have e : update f v 2 w = 1 := by grind
      have h1 := sum_comp_update id f v 2
      have h2 := sum_comp_update id (update f v 2) w 0
      have h3 := sum_comp_update φ f v 2
      have h4 := sum_comp_update φ (update f v 2) w 0
      simp only [id, e, hv, φ0, φ1, φ2] at h1 h2 h3 h4
      have h5 := hmin' _ hg (by omega)
      omega
  · by_contra hvw
    have huv' := huv.ne
    have huw' := huw.ne
    have hg : IsRoman G (update (update (update f u 2) v 0) w 0) := by
      have gu : update (update (update f u 2) v 0) w 0 u = 2 := by
        rw [update_of_ne huw', update_of_ne huv', update_self]
      refine hf.modify (fun x => ?_) (fun x hx => ?_) fun x hx => ?_
      · have := hf.le_two x
        simp only [update_apply]
        split_ifs <;> omega
      · have hxv : x ≠ v := by rintro rfl; omega
        have hxw : x ≠ w := by rintro rfl; omega
        rw [update_of_ne hxw, update_of_ne hxv, update_apply, hx, ite_self]
      · by_cases hxv : x = v
        · exact .inr ⟨u, hxv ▸ huv, gu⟩
        · by_cases hxw : x = w
          · exact .inr ⟨u, hxw ▸ huw, gu⟩
          · rw [update_of_ne hxw, update_of_ne hxv, update_apply] at hx
            split_ifs at hx
            exact .inl hx
    have e1 : update f u 2 v = 1 := by rw [update_of_ne huv'.symm, hv]
    have e2 : update (update f u 2) v 0 w = 1 := by
      rw [update_of_ne (Ne.symm hvw), update_of_ne huw'.symm, hw]
    have h1 := sum_comp_update id f u 2
    have h2 := sum_comp_update id (update f u 2) v 0
    have h3 := sum_comp_update id (update (update f u 2) v 0) w 0
    have h4 := sum_comp_update φ f u 2
    have h5 := sum_comp_update φ (update f u 2) v 0
    have h6 := sum_comp_update φ (update (update f u 2) v 0) w 0
    simp only [id, e1, e2, hu, φ0, φ1, φ2] at h1 h2 h3 h4 h5 h6
    have h7 := hmin' _ hg (by omega)
    omega

end Impossible
