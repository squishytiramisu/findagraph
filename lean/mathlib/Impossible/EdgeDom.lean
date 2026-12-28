module

public import Impossible.Defs

/-!
# A minimum edge dominating set that is a matching

Every finite graph has an edge dominating set of least size `γ′` that is also a matching
(Yannakakis and Gavril, 1980).

Proof. Among the edge dominating sets of size `γ′` take one, `F`, whose edges cover the most
vertices. Suppose two edges `uv` and `vw` of `F` share `v`, and let `F' = F ∖ {vw}`. If `F'` covers
every neighbor of `w`, then `F'` is still edge dominating, because the edges at `v` meet `uv` and
the edges at `w` have their other end covered; this contradicts the minimality of `F`. Otherwise
`w` has a neighbor `x` that `F'` does not cover. Then `F' ∪ {wx}` is edge dominating, has the same
size as `F`, and covers `x` in addition to all vertices covered by `F`, a contradiction.
-/

@[expose] public section

namespace Impossible

open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Some edge dominating set of least size is a matching. -/
theorem exists_matching_edgeDomNum :
    ∃ F : Finset (Sym2 V), IsEdgeDominating G F ∧ IsMatchingSet G F ∧ F.card = edgeDomNum G := by
  classical
  obtain ⟨F₀, hF₀, hc₀⟩ := exists_edgeDomNum G
  let cov : Finset (Sym2 V) → Finset V := fun F => univ.filter fun v => ∃ e ∈ F, v ∈ e
  obtain ⟨F, hF, hmax⟩ := exists_max_image
    (univ.filter fun F : Finset (Sym2 V) => IsEdgeDominating G F ∧ F.card = edgeDomNum G)
    (fun F => (cov F).card) ⟨F₀, by simp [hF₀, hc₀]⟩
  obtain ⟨hdom, hcard⟩ := (mem_filter.1 hF).2
  refine ⟨F, hdom, ⟨hdom.1, fun e he f hf hef v hve hvf => ?_⟩, hcard⟩
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hvf
  have heF : e ∈ F.erase s(v, w) := mem_erase.2 ⟨hef, he⟩
  -- A set containing `F ∖ {vw}` dominates all edges once it dominates the edges at `w`.
  have key : ∀ F' : Finset (Sym2 V), F.erase s(v, w) ⊆ F' → (F' : Set (Sym2 V)) ⊆ G.edgeSet →
      (∀ y, G.Adj w y → ∃ f ∈ F', w ∈ f ∨ y ∈ f) → IsEdgeDominating G F' := by
    refine fun F' hsub hE hw => ⟨hE, fun g hg => ?_⟩
    obtain ⟨f, hf, x, hxg, hxf⟩ := hdom.2 g hg
    by_cases hfe : f = s(v, w)
    · subst hfe
      rcases Sym2.mem_iff.1 hxf with rfl | rfl
      · exact ⟨e, hsub heF, x, hxg, hve⟩
      · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxg
        obtain ⟨f, hf, h | h⟩ := hw y hg
        · exact ⟨f, hf, x, hxg, h⟩
        · exact ⟨f, hf, y, Sym2.mem_mk_right _ _, h⟩
    · exact ⟨f, hsub (mem_erase.2 ⟨hfe, hf⟩), x, hxg, hxf⟩
  have hsubE : ∀ f ∈ F.erase s(v, w), f ∈ G.edgeSet := fun f hf => hdom.1 (mem_of_mem_erase hf)
  by_cases hall : ∀ y, G.Adj w y → ∃ f ∈ F.erase s(v, w), y ∈ f
  · have h := edgeDomNum_le (key _ (Subset.refl _) hsubE fun y hy =>
      (hall y hy).imp fun f hf => ⟨hf.1, Or.inr hf.2⟩)
    have := card_erase_lt_of_mem hf
    omega
  · push Not at hall
    obtain ⟨x, hwx, hx⟩ := hall
    have hnot : s(w, x) ∉ F.erase s(v, w) := fun h => hx _ h (Sym2.mem_mk_right _ _)
    have hnew : IsEdgeDominating G (insert s(w, x) (F.erase s(v, w))) := by
      refine key _ (subset_insert _ _) (fun f hf => ?_) fun y _ =>
        ⟨_, mem_insert_self _ _, Or.inl (Sym2.mem_mk_left _ _)⟩
      rcases mem_insert.1 (mem_coe.1 hf) with rfl | hf
      · exact hwx
      · exact hsubE f hf
    have hle := hmax _ (mem_filter.2 ⟨mem_univ _, hnew, by
      rw [card_insert_of_notMem hnot, card_erase_add_one hf, hcard]⟩)
    refine absurd hle (not_le.2 (card_lt_card (ssubset_iff_of_subset ?_ |>.2 ⟨x, ?_, ?_⟩)))
    · intro z hz
      obtain ⟨f, hf, hzf⟩ := (mem_filter.1 hz).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      by_cases hfe : f = s(v, w)
      · subst hfe
        rcases Sym2.mem_iff.1 hzf with rfl | rfl
        · exact ⟨e, mem_insert_of_mem heF, hve⟩
        · exact ⟨_, mem_insert_self _ _, Sym2.mem_mk_left _ _⟩
      · exact ⟨f, mem_insert_of_mem (mem_erase.2 ⟨hfe, hf⟩), hzf⟩
    · exact mem_filter.2 ⟨mem_univ _, _, mem_insert_self _ _, Sym2.mem_mk_right _ _⟩
    · intro h
      obtain ⟨f, hf, hxf⟩ := (mem_filter.1 h).2
      by_cases hfe : f = s(v, w)
      · subst hfe
        rcases Sym2.mem_iff.1 hxf with rfl | rfl
        · exact hx e heF hve
        · exact G.irrefl hwx
      · exact hx f (mem_erase.2 ⟨hfe, hf⟩) hxf

end Impossible
