module

public import Impossible.Cover
public import Impossible.Defs

/-!
# Roman domination is at most independent domination plus edge domination

For every finite graph, `γ_R ≤ i + γ′`.

Proof. Let `I` be a minimum independent dominating set and `M` a minimum edge dominating set. Let
`A` be the set of vertices of `I` covered by `M`, and `J = I ∖ A`. An edge of `M` is hit if one of
its ends is in `I`, and missed otherwise. Since `I` is independent, an edge has at most one end in
`I`, so `|A|` is at most the number of hit edges. Apply `exists_matching_cover` to the missed edges
and `J`, where an edge is related to the vertices of `J` adjacent to one of its ends. This gives
`C ⊆ J`, a set `E₁` of missed edges and distinct vertices `φ e ∈ J ∖ C` for `e ∈ E₁`; let `u e` be
an end of `e` adjacent to `φ e`.

Give value 2 to `A`, to `C` and to all `u e`, value 1 to the other vertices of `J` except the
`φ e`, and value 0 to the rest. The weight is at most
`2|A| + |J| + |C| + |E₁| ≤ |I| + |hit| + |missed| = |I| + |M|`.

Every vertex `v` of value 0 has a neighbor of value 2. For `v = φ e` it is `u e`. Otherwise `v` is
not in `I` and has a neighbor `x ∈ I`. If `x ∈ A`, it has value 2. If `x ∈ J`, then the edge `xv`
meets `M`, so `v` is an end of some `e ∈ M`. If `e` is hit, its other end is in `A`; if `e ∈ E₁`,
its other end is `u e`; in the remaining case `x ∈ C`.
-/

@[expose] public section

namespace Impossible

open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Every finite graph has an independent dominating set: a largest independent set. -/
theorem exists_isDominating_isIndepSet :
    ∃ S : Finset V, IsDominating G S ∧ G.IsIndepSet (S : Set V) := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_max_image
    (univ.filter fun S : Finset V => G.IsIndepSet (S : Set V)) card
    ⟨∅, by simp [SimpleGraph.IsIndepSet]⟩
  have hind := (mem_filter.1 hS).2
  refine ⟨S, fun v => ?_, hind⟩
  by_contra h
  push Not at h
  obtain ⟨hv, hadj⟩ := h
  have hle := hmax (insert v S) (mem_filter.2 ⟨mem_univ _, by
    rw [coe_insert]
    exact hind.insert fun b hb _ => ⟨fun h => hadj b hb h.symm, hadj b hb⟩⟩)
  rw [card_insert_of_notMem hv] at hle
  omega

/-- The independent domination number is attained. -/
theorem exists_indepDomNum :
    ∃ S : Finset V, IsDominating G S ∧ G.IsIndepSet (S : Set V) ∧ S.card = indepDomNum G := by
  obtain ⟨S, hS, hi⟩ := exists_isDominating_isIndepSet G
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, IsDominating G S ∧ G.IsIndepSet (S : Set V) ∧ S.card = k})
    ⟨_, S, hS, hi, rfl⟩

variable {G} in
omit [Fintype V] in
/-- Two different ends of an edge are adjacent. -/
private theorem adj_of_mem_edge {e : Sym2 V} (he : e ∈ G.edgeSet) {x y : V}
    (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) : G.Adj x y := by
  rw [(Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩] at he
  exact he

/-- The Roman domination number is at most the sum of the independent domination number and the
edge domination number. -/
theorem romanNum_le_indepDomNum_add_edgeDomNum :
    romanNum G ≤ indepDomNum G + edgeDomNum G := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · exact (romanNum_le (f := fun _ => 1) ⟨fun _ => by omega, fun _ h => by omega⟩).trans (by simp)
  obtain ⟨I, hI, hind, hIc⟩ := exists_indepDomNum G
  obtain ⟨M, hM, hMc⟩ := exists_edgeDomNum G
  rw [← hIc, ← hMc]
  let A := I.filter fun v => ∃ e ∈ M, v ∈ e
  let J := I.filter fun v => ¬∃ e ∈ M, v ∈ e
  let hit := M.filter fun e => ∃ v ∈ I, v ∈ e
  let missed := M.filter fun e => ¬∃ v ∈ I, v ∈ e
  have hAJ : A.card + J.card = I.card := card_filter_add_card_filter_not _
  have hhm : hit.card + missed.card = M.card := card_filter_add_card_filter_not _
  -- Each vertex of `A` has its own hit edge.
  have hA : A.card ≤ hit.card := by
    have hex : ∀ v ∈ A, ∃ e ∈ M, v ∈ e := fun v hv => (mem_filter.1 hv).2
    have : Nonempty (Sym2 V) := .map Sym2.diag inferInstance
    choose! m hm hvm using hex
    refine card_le_card_of_injOn m (fun v hv => mem_filter.2
      ⟨hm v hv, v, (mem_filter.1 hv).1, hvm v hv⟩) fun v hv w hw hvw => ?_
    by_contra hne
    exact hind (mem_filter.1 hv).1 (mem_filter.1 hw).1 hne
      (adj_of_mem_edge (hM.1 (hm v hv)) (hvm v hv) (hvw ▸ hvm w hw) hne)
  obtain ⟨C, hCJ, E₁, hE₁, φ, hinj, hφ, hrest, hcard⟩ :=
    exists_matching_cover (fun (e : Sym2 V) x => ∃ z ∈ e, G.Adj z x) missed J
  have hex : ∀ e ∈ E₁, ∃ z ∈ e, G.Adj z (φ e) := fun e he => (hφ e he).2.2
  choose! u hue hadj using hex
  let T := A ∪ C ∪ E₁.image u
  let P := E₁.image φ
  let R := J \ (C ∪ P)
  have hAT : A ⊆ T := subset_union_left.trans subset_union_left
  have hCT : C ⊆ T := subset_union_right.trans subset_union_left
  have huT : ∀ e ∈ E₁, u e ∈ T := fun e he => mem_union_right _ (mem_image_of_mem u he)
  have hT : T.card ≤ A.card + C.card + E₁.card :=
    (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le)
  have hR : R.card + (C.card + E₁.card) = J.card := by
    have hP : P.card = E₁.card := card_image_of_injOn hinj
    have hdis : Disjoint C P := disjoint_right.2 fun x hx => by
      obtain ⟨e, he, rfl⟩ := mem_image.1 hx
      exact (hφ e he).2.1
    rw [← hP, ← card_union_of_disjoint hdis]
    exact card_sdiff_add_card_eq_card
      (union_subset hCJ (image_subset_iff.2 fun e he => (hφ e he).1))
  let f : V → ℕ := fun v => if v ∈ T then 2 else if v ∈ R then 1 else 0
  have hf2 : ∀ v ∈ T, f v = 2 := fun v hv => ite_eq_left hv
  have hroman : IsRoman G f := by
    refine ⟨fun v => by dsimp only [f]; split_ifs <;> omega, fun v hv => ?_⟩
    have hvT : v ∉ T := fun h => by simp [hf2 v h] at hv
    have hvR : v ∉ R := fun h => by simp [f, hvT, h] at hv
    by_cases hvP : v ∈ P
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hvP
      exact ⟨u e, hadj e he, hf2 _ (huT e he)⟩
    have hvI : v ∉ I := fun h => by
      by_cases hc : ∃ e ∈ M, v ∈ e
      · exact hvT (hAT (mem_filter.2 ⟨h, hc⟩))
      · exact hvR (mem_sdiff.2 ⟨mem_filter.2 ⟨h, hc⟩, fun h' =>
          (mem_union.1 h').elim (fun h'' => hvT (hCT h'')) hvP⟩)
    obtain ⟨x, hxI, hxv⟩ := (hI v).resolve_left hvI
    by_cases hxc : ∃ e ∈ M, x ∈ e
    · exact ⟨x, hxv, hf2 _ (hAT (mem_filter.2 ⟨hxI, hxc⟩))⟩
    obtain ⟨e, he, y, hy, hye⟩ := hM.2 s(x, v) hxv
    have hve : v ∈ e := by
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact absurd ⟨e, he, hye⟩ hxc
      · exact hye
    by_cases hh : ∃ z ∈ I, z ∈ e
    · obtain ⟨z, hzI, hze⟩ := hh
      exact ⟨z, adj_of_mem_edge (hM.1 he) hze hve fun h => hvI (h ▸ hzI),
        hf2 _ (hAT (mem_filter.2 ⟨hzI, e, he, hze⟩))⟩
    by_cases heE : e ∈ E₁
    · exact ⟨u e, adj_of_mem_edge (hM.1 he) (hue e heE) hve fun h => hvT (h ▸ huT e heE),
        hf2 _ (huT e heE)⟩
    · exact ⟨x, hxv, hf2 _ (hCT (hrest e (mem_filter.2 ⟨he, hh⟩) heE x
        (mem_filter.2 ⟨hxI, hxc⟩) ⟨v, hve, hxv.symm⟩))⟩
  have hsum : ∑ v, f v ≤ 2 * T.card + R.card := by
    calc ∑ v, f v ≤ ∑ v, ((if v ∈ T then 2 else 0) + if v ∈ R then 1 else 0) :=
          sum_le_sum fun v _ => by dsimp only [f]; split_ifs <;> omega
      _ = 2 * T.card + R.card := by simp [sum_add_distrib, mul_comm]
  have := romanNum_le hroman
  omega

end Impossible
