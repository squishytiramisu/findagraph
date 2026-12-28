module

public import Mathlib.Combinatorics.Hall.Basic

/-!
# A matching and a cover from Hall's theorem

Let `r` be a relation between finite sets `E` and `J`. Then there are a set `C ⊆ J`, a set
`E₁ ⊆ E` and an injective choice of an `r`-partner in `J ∖ C` for each member of `E₁`, such that
all partners of the remaining members of `E` lie in `C`, and `|C| + |E₁| ≤ |E|`. This is a form of
Kőnig's theorem.

Proof by induction on `|E|`. If Hall's condition holds, take `C = ∅` and `E₁ = E`. Otherwise some
`S ⊆ E` has fewer than `|S|` partners in `J`. Let `N` be the set of these partners, apply the
statement to `E ∖ S` and `J ∖ N`, and add `N` to `C`.
-/

@[expose] public section

namespace Impossible

open Finset

/-- Part of `E` is matched into `J` outside `C`, the set `C` contains all partners of the rest of
`E`, and `C` and the matched part together have at most `|E|` members. -/
theorem exists_matching_cover {α β : Type*} [Nonempty β] (r : α → β → Prop) (E : Finset α)
    (J : Finset β) :
    ∃ C ⊆ J, ∃ E₁ ⊆ E, ∃ φ : α → β, Set.InjOn φ E₁ ∧
      (∀ e ∈ E₁, φ e ∈ J ∧ φ e ∉ C ∧ r e (φ e)) ∧
      (∀ e ∈ E, e ∉ E₁ → ∀ x ∈ J, r e x → x ∈ C) ∧ C.card + E₁.card ≤ E.card := by
  classical
  induction hn : E.card using Nat.strong_induction_on generalizing E J with
  | _ n ih =>
  subst hn
  let t : E → Finset β := fun e => J.filter (r e)
  by_cases hall : ∀ S : Finset E, S.card ≤ (S.biUnion t).card
  · obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
    let φ : α → β := fun e => if h : e ∈ E then g ⟨e, h⟩ else Classical.arbitrary β
    have hφ : ∀ e (h : e ∈ E), φ e = g ⟨e, h⟩ := fun e h => dite_eq_left h
    refine ⟨∅, empty_subset _, E, Subset.refl _, φ, ?_, ?_, fun e he h => absurd he h, by simp⟩
    · intro a ha b hb hab
      rw [hφ a ha, hφ b hb] at hab
      exact congrArg Subtype.val (hg hab)
    · intro e he
      have := mem_filter.1 (hgt ⟨e, he⟩)
      rw [hφ e he]
      exact ⟨this.1, notMem_empty _, this.2⟩
  · push Not at hall
    obtain ⟨S, hS⟩ := hall
    let S' : Finset α := S.map (Function.Embedding.subtype _)
    have hS'E : S' ⊆ E := fun e he => by
      obtain ⟨a, -, rfl⟩ := mem_map.1 he
      exact a.2
    have hS' : S'.card = S.card := card_map _
    have hsplit : (E \ S').card + S'.card = E.card := card_sdiff_add_card_eq_card hS'E
    obtain ⟨C, hC, E₁, hE₁, φ, hinj, hφ, hrest, hcard⟩ :=
      ih _ (by omega) (E \ S') (J \ S.biUnion t) rfl
    refine ⟨C ∪ S.biUnion t, union_subset (hC.trans sdiff_subset) ?_, E₁,
      hE₁.trans sdiff_subset, φ, hinj, fun e he => ?_, fun e he hne x hx hr => ?_, ?_⟩
    · exact biUnion_subset.2 fun e _ => filter_subset _ _
    · obtain ⟨h1, h2, h3⟩ := hφ e he
      obtain ⟨h4, h5⟩ := mem_sdiff.1 h1
      exact ⟨h4, fun h => (mem_union.1 h).elim h2 h5, h3⟩
    · by_cases hxN : x ∈ S.biUnion t
      · exact mem_union_right _ hxN
      · refine mem_union_left _ (hrest e (mem_sdiff.2 ⟨he, fun h => hxN ?_⟩) hne x
          (mem_sdiff.2 ⟨hx, hxN⟩) hr)
        obtain ⟨a, ha, rfl⟩ := mem_map.1 h
        exact mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨hx, hr⟩⟩
    · have := card_union_le C (S.biUnion t)
      omega

end Impossible
