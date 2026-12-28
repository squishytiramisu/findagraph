module

public import Impossible.Joint.Params
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Tactic.Linarith

/-!
# Facts about largest matchings
-/

@[expose] public section

namespace Impossible

open Finset

variable {V : Type*} {G : SimpleGraph V}

/-- A matching given by its edges `f i — g i`. -/
theorem le_matchNum_of_injective [Fintype V] {ι : Type*} [Fintype ι] (f g : ι → V)
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j)
    (h : ∀ i, G.Adj (f i) (g i)) : Fintype.card ι ≤ matchNum G := by
  classical
  have hinj : Function.Injective fun i => s(f i, g i) := by
    intro i j hij
    rcases Sym2.eq_iff.1 hij with ⟨h, -⟩ | ⟨h, -⟩
    · exact hf h
    · exact absurd h (hfg i j)
  have hM : IsMatchingSet G (univ.image fun i => s(f i, g i)) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at he
      obtain ⟨i, rfl⟩ := he
      exact h i
    · intro e he e' he' hne v hv hv'
      simp only [mem_image, mem_univ, true_and] at he he'
      obtain ⟨i, rfl⟩ := he
      obtain ⟨j, rfl⟩ := he'
      have hij : i ≠ j := fun h => hne (by rw [h])
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hv' with h1 | h1
      · exact hij (hf h1)
      · exact hfg _ _ h1
      · exact hfg _ _ h1.symm
      · exact hij (hg h1)
  simpa [card_image_of_injective _ hinj] using hM.card_le

variable [Fintype V] [DecidableEq V]

/-- The vertices covered by a set of edges. -/
def covered (F : Finset (Sym2 V)) : Finset V := F.biUnion Sym2.toFinset

omit [Fintype V] in
theorem mem_covered {F : Finset (Sym2 V)} {v : V} : v ∈ covered F ↔ ∃ e ∈ F, v ∈ e := by
  simp [covered]

omit [Fintype V] in
theorem IsMatchingSet.pairwise {F : Finset (Sym2 V)} (h : IsMatchingSet G F) :
    (F : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
  intro e he f hf hne
  rw [Function.onFun, disjoint_left]
  intro v hv hv'
  exact h.2 e he f hf hne v (by simpa using hv) (by simpa using hv')

omit [Fintype V] in
theorem IsMatchingSet.card_covered {F : Finset (Sym2 V)} (h : IsMatchingSet G F) :
    (covered F).card = 2 * F.card := by
  rw [covered, card_biUnion h.pairwise, sum_const_nat (m := 2), mul_comm]
  intro e he
  exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (h.1 he))

theorem two_mul_matchNum_le (G : SimpleGraph V) : 2 * matchNum G ≤ Fintype.card V := by
  obtain ⟨F, hF, hc⟩ := exists_matchNum G
  rw [← hc, ← hF.card_covered]
  exact card_le_univ _

/-- The vertices outside a largest matching are independent. -/
theorem IsMatchingSet.not_adj_of_max {F : Finset (Sym2 V)} (h : IsMatchingSet G F)
    (hc : F.card = matchNum G) {u v : V} (hu : u ∉ covered F) (hv : v ∉ covered F) :
    ¬G.Adj u v := by
  intro huv
  have hne : s(u, v) ∉ F := fun h' => hu (mem_covered.2 ⟨_, h', by simp⟩)
  have : IsMatchingSet G (insert s(u, v) F) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases mem_insert.1 (mem_coe.1 he) with rfl | he
      · exact huv
      · exact h.1 he
    · intro e he f hf hef w hw hw'
      rcases mem_insert.1 he with rfl | he₁ <;> rcases mem_insert.1 hf with rfl | hf₁
      · exact hef rfl
      · rcases Sym2.mem_iff.1 hw with rfl | rfl
        · exact hu (mem_covered.2 ⟨_, hf₁, hw'⟩)
        · exact hv (mem_covered.2 ⟨_, hf₁, hw'⟩)
      · rcases Sym2.mem_iff.1 hw' with rfl | rfl
        · exact hu (mem_covered.2 ⟨_, he₁, hw⟩)
        · exact hv (mem_covered.2 ⟨_, he₁, hw⟩)
      · exact h.2 e he₁ f hf₁ hef w hw hw'
  have := this.card_le
  rw [card_insert_of_notMem hne] at this
  omega

/-- A largest matching has no augmenting path with three edges. -/
theorem IsMatchingSet.no_augment {F : Finset (Sym2 V)} (h : IsMatchingSet G F)
    (hc : F.card = matchNum G) {u v x y : V} (hu : u ∉ covered F) (hv : v ∉ covered F)
    (huv : u ≠ v) (hxy : s(x, y) ∈ F) (hux : G.Adj u x) (hvy : G.Adj v y) : False := by
  have hxyG : G.Adj x y := h.1 hxy
  have hx : x ∈ covered F := mem_covered.2 ⟨_, hxy, by simp⟩
  have hy : y ∈ covered F := mem_covered.2 ⟨_, hxy, by simp⟩
  have old : ∀ e ∈ F.erase s(x, y), u ∉ e ∧ v ∉ e ∧ x ∉ e ∧ y ∉ e := by
    intro e he
    obtain ⟨hne, he⟩ := mem_erase.1 he
    exact ⟨fun h' => hu (mem_covered.2 ⟨_, he, h'⟩), fun h' => hv (mem_covered.2 ⟨_, he, h'⟩),
      fun h' => h.2 _ he _ hxy hne x h' (by simp), fun h' => h.2 _ he _ hxy hne y h' (by simp)⟩
  have hux' : u ≠ x := fun h' => hu (h' ▸ hx)
  have huy' : u ≠ y := fun h' => hu (h' ▸ hy)
  have hvx' : v ≠ x := fun h' => hv (h' ▸ hx)
  have hvy' : v ≠ y := fun h' => hv (h' ▸ hy)
  have hxy' : x ≠ y := hxyG.ne
  have key : ∀ w, w ∈ s(u, x) → w ∉ s(v, y) := by
    intro w hw hw'
    rcases Sym2.mem_iff.1 hw with rfl | rfl <;> rcases Sym2.mem_iff.1 hw' with h1 | h1
    · exact huv h1
    · exact huy' h1
    · exact hvx' h1.symm
    · exact hxy' h1
  have h1 : s(v, y) ∉ F.erase s(x, y) := fun h' => (old _ h').2.1 (by simp)
  have h2 : s(u, x) ∉ insert s(v, y) (F.erase s(x, y)) := by
    intro h'
    rcases mem_insert.1 h' with h' | h'
    · exact key u (by simp) (h' ▸ by simp)
    · exact (old _ h').1 (by simp)
  have : IsMatchingSet G (insert s(u, x) (insert s(v, y) (F.erase s(x, y)))) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases mem_insert.1 (mem_coe.1 he) with rfl | he
      · exact hux
      rcases mem_insert.1 he with rfl | he
      · exact hvy
      · exact h.1 (mem_of_mem_erase he)
    · intro e he f hf hef w hw hw'
      rcases mem_insert.1 he with rfl | he₁
      · rcases mem_insert.1 hf with rfl | hf₁
        · exact hef rfl
        rcases mem_insert.1 hf₁ with rfl | hf₂
        · exact key w hw hw'
        · rcases Sym2.mem_iff.1 hw with rfl | rfl
          · exact (old _ hf₂).1 hw'
          · exact (old _ hf₂).2.2.1 hw'
      rcases mem_insert.1 he₁ with rfl | he₂
      · rcases mem_insert.1 hf with rfl | hf₁
        · exact key w hw' hw
        rcases mem_insert.1 hf₁ with rfl | hf₂
        · exact hef rfl
        · rcases Sym2.mem_iff.1 hw with rfl | rfl
          · exact (old _ hf₂).2.1 hw'
          · exact (old _ hf₂).2.2.2 hw'
      · rcases mem_insert.1 hf with rfl | hf₁
        · rcases Sym2.mem_iff.1 hw' with rfl | rfl
          · exact (old _ he₂).1 hw
          · exact (old _ he₂).2.2.1 hw
        rcases mem_insert.1 hf₁ with rfl | hf₂
        · rcases Sym2.mem_iff.1 hw' with rfl | rfl
          · exact (old _ he₂).2.1 hw
          · exact (old _ he₂).2.2.2 hw
        · exact h.2 e (mem_of_mem_erase he₂) f (mem_of_mem_erase hf₂) hef w hw hw'
  have := this.card_le
  rw [card_insert_of_notMem h2, card_insert_of_notMem h1, card_erase_of_mem hxy] at this
  have := card_pos.2 ⟨_, hxy⟩
  omega

/-- If every edge has an end in `A` or both ends in `B`, then `ν ≤ |A| + |B| / 2`. -/
theorem matchNum_le_of_cover (A B : Finset V)
    (h : ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A ∨ (u ∈ B ∧ v ∈ B)) :
    matchNum G ≤ A.card + B.card / 2 := by
  obtain ⟨F, hF, hc⟩ := exists_matchNum G
  rw [← hc]
  set F₁ := F.filter fun e => ∃ v ∈ A, v ∈ e
  set F₂ := F.filter fun e => ¬∃ v ∈ A, v ∈ e
  have h1 : F₁.card ≤ A.card := by
    have hch : ∀ e : Sym2 V, ∃ v, e ∈ F₁ → v ∈ A ∧ v ∈ e := by
      intro e
      by_cases he : e ∈ F₁
      · obtain ⟨v, hv⟩ := (mem_filter.1 he).2
        exact ⟨v, fun _ => hv⟩
      · induction e with | _ x y => exact ⟨x, fun h => absurd h he⟩
    choose φ hφ using hch
    refine card_le_card_of_injOn φ (fun e he => (hφ e he).1) ?_
    intro e he f hf hef
    by_contra hne
    exact hF.2 e (mem_filter.1 he).1 f (mem_filter.1 hf).1 hne _ (hφ e he).2 (hef ▸ (hφ f hf).2)
  have h2 : 2 * F₂.card ≤ B.card := by
    have hF₂ : IsMatchingSet G F₂ :=
      ⟨fun e he => hF.1 (mem_filter.1 (mem_coe.1 he)).1, fun e he f hf =>
        hF.2 e (mem_filter.1 he).1 f (mem_filter.1 hf).1⟩
    rw [← hF₂.card_covered]
    refine card_le_card fun v hv => ?_
    obtain ⟨e, he, hve⟩ := mem_covered.1 hv
    obtain ⟨heF, hA⟩ := mem_filter.1 he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    rcases h v w (hF.1 heF) with h' | h' | h'
    · exact absurd ⟨v, h', by simp⟩ hA
    · exact absurd ⟨w, h', by simp⟩ hA
    · exact h'.1
  have : F₁.card + F₂.card = F.card := card_filter_add_card_filter_not _
  omega

end Impossible
