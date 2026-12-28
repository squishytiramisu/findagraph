module

public import Impossible.Defs

/-!
# Edge domination, induced matchings and feedback vertex sets

For every finite graph, `im ≤ γ′ ≤ im + fvs`: the edge domination number is at least the induced
matching number, and exceeds it by at most the feedback vertex set number. In particular the two
numbers agree on forests.

**Lower bound.** An edge that shares an end with two edges of an induced matching would join them,
so each edge of a dominating set takes care of at most one edge of the matching.

**Forests.** Take a longest path `l, u, p, …`. Maximality and acyclicity show that every neighbor
of `u` other than `p` has `u` as its only neighbor. (If the path is the single edge `lu`, put
`p = l`.) Delete all edges at `u` and `p`, and solve the smaller forest by induction. Adding `up`
to the edge dominating set dominates the deleted edges. Adding `ul` to the induced matching keeps
it induced, because no neighbor of `u` or `l` has an edge left.

**Upper bound.** Let `S` be a minimum feedback vertex set. Deleting the edges at `S` leaves a
forest, which has an edge dominating set and an induced matching of the same size. The matching is
still induced in the whole graph, and one edge at each non-isolated vertex of `S` dominates the
deleted edges.
-/

@[expose] public section

namespace Impossible

open Finset SimpleGraph

variable {V : Type*}

/-! ## The lower bound -/

/-- An induced matching is at most as large as any edge dominating set. -/
theorem IsInducedMatching.card_le_card {G : SimpleGraph V} {M D : Finset (Sym2 V)}
    (hM : IsInducedMatching G M) (hD : IsEdgeDominating G D) : M.card ≤ D.card := by
  classical
  choose! f hfD hf using fun e (he : e ∈ M) => hD.2 e (hM.1 he)
  refine card_le_card_of_injOn f hfD fun e he e' he' hee' => ?_
  by_contra hne
  obtain ⟨v, hve, hvf⟩ := hf e he
  obtain ⟨w, hwe, hwf⟩ := hf e' he'
  obtain ⟨hvw, hadj⟩ := hM.2 e he e' he' hne v hve w hwe
  have hedge : f e = s(v, w) := (Sym2.mem_and_mem_iff hvw).1 ⟨hvf, hee' ▸ hwf⟩
  exact hadj (by simpa [hedge] using hD.1 (hfD e he))

/-- The induced matching number is at most the edge domination number. -/
theorem inducedMatchingNum_le_edgeDomNum [Fintype V] (G : SimpleGraph V) :
    inducedMatchingNum G ≤ edgeDomNum G := by
  obtain ⟨M, hM, hMc⟩ := exists_inducedMatchingNum G
  obtain ⟨D, hD, hDc⟩ := exists_edgeDomNum G
  exact hMc ▸ hDc ▸ hM.card_le_card hD

/-! ## Deleting the edges at a set of vertices -/

/-- The graph `G` without the edges that have an end in `S`. -/
def deleteEdgesAt (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ S ∧ b ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

variable {G : SimpleGraph V} {S : Finset V}

theorem deleteEdgesAt_le : deleteEdgesAt G S ≤ G := fun _ _ h => h.1

/-- Every end of an edge that is left has a neighbor that is left, and is not in `S`. -/
theorem exists_adj_of_mem_edge {e : Sym2 V} (he : e ∈ (deleteEdgesAt G S).edgeSet) {v : V}
    (hv : v ∈ e) : v ∉ S ∧ ∃ w ∉ S, G.Adj v w := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨he.2.1, w, he.2.2, he.1⟩

/-- An induced matching of what is left is an induced matching of the whole graph. -/
theorem IsInducedMatching.of_deleteEdgesAt {M : Finset (Sym2 V)}
    (hM : IsInducedMatching (deleteEdgesAt G S) M) : IsInducedMatching G M := by
  refine ⟨hM.1.trans (edgeSet_mono deleteEdgesAt_le), fun e he f hf hne u hu v hv => ?_⟩
  have h := hM.2 e he f hf hne u hu v hv
  exact ⟨h.1, fun hadj => h.2 ⟨hadj, (exists_adj_of_mem_edge (hM.1 he) hu).1,
    (exists_adj_of_mem_edge (hM.1 hf) hv).1⟩⟩

/-- An edge dominating set of what is left, with edges that cover all non-isolated vertices of `S`,
dominates the whole graph. -/
theorem IsEdgeDominating.union_of_deleteEdgesAt [DecidableEq V] {D C : Finset (Sym2 V)}
    (hD : IsEdgeDominating (deleteEdgesAt G S) D) (hC : (C : Set (Sym2 V)) ⊆ G.edgeSet)
    (hcover : ∀ s ∈ S, ∀ w, G.Adj s w → ∃ e ∈ C, s ∈ e) : IsEdgeDominating G (D ∪ C) := by
  refine ⟨by simpa using ⟨hD.1.trans (edgeSet_mono deleteEdgesAt_le), hC⟩, fun e he => ?_⟩
  induction e with
  | _ a b =>
    by_cases ha : a ∈ S
    · obtain ⟨f, hf, haf⟩ := hcover a ha b he
      exact ⟨f, mem_union_right _ hf, a, by simp, haf⟩
    by_cases hb : b ∈ S
    · obtain ⟨f, hf, hbf⟩ := hcover b hb a (G.adj_symm he)
      exact ⟨f, mem_union_right _ hf, b, by simp, hbf⟩
    obtain ⟨f, hf, h⟩ := hD.2 s(a, b) ⟨he, ha, hb⟩
    exact ⟨f, mem_union_left _ hf, h⟩

/-- If removing the vertices of `S` leaves a forest, so does deleting the edges at `S`. -/
theorem isAcyclic_deleteEdgesAt (h : (G.induce ((S : Set V)ᶜ)).IsAcyclic) :
    (deleteEdgesAt G S).IsAcyclic := by
  intro v c hc
  have hS : ∀ x ∈ (c.mapLe deleteEdgesAt_le).support, x ∈ (S : Set V)ᶜ := by
    intro x hx
    rw [Walk.support_mapLe_eq_support] at hx
    obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).1 hx
    exact (exists_adj_of_mem_edge (c.edges_subset_edgeSet he) hxe).1
  exact h _ ((Walk.isCycle_induce (hc := hS)).2 (hc.mapLe deleteEdgesAt_le))

/-! ## Forests -/

/-- In a forest, the first vertex of a longest path has no neighbor other than the second. -/
theorem eq_snd_of_longest (hG : G.IsAcyclic) {a b w : V} {p : G.Walk a b} (hp : p.IsPath)
    (hmax : ∀ (a' b' : V) (p' : G.Walk a' b'), p'.IsPath → p'.length ≤ p.length)
    (hw : G.Adj a w) : w = p.snd := by
  refine hG.eq_snd_of_adj_start hp hw (by_contra fun hs => ?_)
  have := hmax _ _ _ (hp.cons (h := hw.symm) hs)
  simp at this

/-- A forest with an edge has a vertex `u` with a neighbor `p` and a leaf neighbor `l`, such that
all neighbors of `u` other than `p` are leaves. -/
theorem exists_leaf_cluster [Fintype V] (hG : G.IsAcyclic) (hne : G ≠ ⊥) :
    ∃ u l p, G.Adj u l ∧ G.Adj u p ∧ (∀ x, G.Adj l x → x = u) ∧
      ∀ w, G.Adj u w → w ≠ p → ∀ x, G.Adj w x → x = u := by
  obtain ⟨x, y, hxy⟩ := ne_bot_iff_exists_adj.1 hne
  have : Nonempty V := ⟨x⟩
  obtain ⟨l, b, P, hP, hmax⟩ :=
    Walk.exists_isPath_forall_isPath_length_le_length G
  match P, hP, hmax with
  | .nil, _, hmax => simpa using hmax _ _ _ (Path.singleton hxy).2
  | .cons (v := u) hlu .nil, hP, hmax =>
    refine ⟨u, l, l, hlu.symm, hlu.symm, fun x hx => eq_snd_of_longest hG hP hmax hx, ?_⟩
    intro w hw hwl
    have := hmax _ _ (.cons hw.symm (.cons hlu.symm .nil)) (by
      simp [hw.ne', hwl, hlu.ne'])
    simp at this
  | .cons (v := u) hlu (.cons (v := p) hup q), hP, hmax =>
    refine ⟨u, l, p, hlu.symm, hup, fun x hx => eq_snd_of_longest hG hP hmax hx, ?_⟩
    intro w hw hwp x hx
    have hup' := ((Walk.cons_isPath_iff _ _).1 hP).1
    have hwq : w ∉ (Walk.cons hup q).support := fun h =>
      hwp (by simpa using hG.eq_snd_of_adj_start hup' hw h)
    exact eq_snd_of_longest hG (hup'.cons (h := hw.symm) hwq) hmax hx

/-- A forest has an edge dominating set and an induced matching of which the second is at least as
large as the first. -/
theorem exists_card_le_of_isAcyclic [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ D M, IsEdgeDominating G D ∧ IsInducedMatching G M ∧ D.card ≤ M.card := by
  classical
  induction G using WellFoundedLT.induction with
  | ind G ih =>
  by_cases hne : G = ⊥
  · subst hne
    exact ⟨∅, ∅, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, le_rfl⟩
  obtain ⟨u, l, p, hul, hup, hl, hleaf⟩ := exists_leaf_cluster hG hne
  have hlt : deleteEdgesAt G {u, p} < G := by
    refine deleteEdgesAt_le.lt_of_ne fun h => ?_
    have h' : (deleteEdgesAt G {u, p}).Adj u p := h.ge hup
    exact h'.2.1 (by simp)
  obtain ⟨D, M, hD, hM, hcard⟩ := ih _ hlt (hG.anti deleteEdgesAt_le)
  -- The ends of an edge that is left are neither equal nor adjacent to `u` or `l`.
  have hfar : ∀ e ∈ M, ∀ v ∈ e, ∀ x ∈ s(u, l), x ≠ v ∧ ¬G.Adj x v := by
    intro e he v hv x hx
    obtain ⟨hvS, w, hwS, hvw⟩ := exists_adj_of_mem_edge (hM.1 he) hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvS hwS
    obtain rfl | rfl := Sym2.mem_iff.1 hx
    · exact ⟨Ne.symm hvS.1, fun h => hwS.1 (hleaf v h hvS.2 w hvw)⟩
    · exact ⟨fun h => hwS.1 (hl w (h ▸ hvw)), fun h => hvS.1 (hl v h)⟩
  have hnew : s(u, l) ∉ M := fun h => (hfar _ h u (by simp) u (by simp)).1 rfl
  refine ⟨D ∪ {s(u, p)}, insert s(u, l) M, hD.union_of_deleteEdgesAt (by simpa using hup) ?_,
    ⟨?_, ?_⟩, ?_⟩
  · intro s hs _ _
    exact ⟨_, mem_singleton_self _, by simpa using hs⟩
  · rw [coe_insert, Set.insert_subset_iff]
    exact ⟨hul, hM.of_deleteEdgesAt.1⟩
  · intro e he f hf hef x hx v hv
    obtain rfl | he := mem_insert.1 he <;> obtain rfl | hf := mem_insert.1 hf
    · exact absurd rfl hef
    · exact hfar f hf v hv x hx
    · have h := hfar e he x hx v hv
      exact ⟨h.1.symm, fun hadj => h.2 hadj.symm⟩
    · exact hM.of_deleteEdgesAt.2 e he f hf hef x hx v hv
  · rw [card_insert_of_notMem hnew]
    exact (card_union_le _ _).trans (by simpa using hcard)

/-- On a forest the edge domination number equals the induced matching number. -/
theorem edgeDomNum_eq_inducedMatchingNum_of_isAcyclic [Fintype V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) : edgeDomNum G = inducedMatchingNum G := by
  obtain ⟨D, M, hD, hM, h⟩ := exists_card_le_of_isAcyclic G hG
  exact le_antisymm ((edgeDomNum_le hD).trans (h.trans (le_inducedMatchingNum hM)))
    (inducedMatchingNum_le_edgeDomNum G)

/-! ## The upper bound -/

/-- The edge domination number is at most the induced matching number plus the feedback vertex set
number. -/
theorem edgeDomNum_le_inducedMatchingNum_add_feedbackNum [Fintype V] (G : SimpleGraph V) :
    edgeDomNum G ≤ inducedMatchingNum G + feedbackNum G := by
  classical
  obtain ⟨S, hS, hSc⟩ := exists_feedbackNum G
  obtain ⟨D, M, hD, hM, hcard⟩ := exists_card_le_of_isAcyclic _ (isAcyclic_deleteEdgesAt hS)
  choose! g hg using fun (s : V) (h : ∃ w, G.Adj s w) => h
  let C := (S.filter fun s => ∃ w, G.Adj s w).image fun s => s(s, g s)
  have hC : C.card ≤ S.card := card_image_le.trans (card_filter_le _ _)
  have hdom : IsEdgeDominating G (D ∪ C) := by
    refine hD.union_of_deleteEdgesAt ?_ fun s hs w hw => ?_
    · intro e he
      obtain ⟨s, hs, rfl⟩ := mem_image.1 he
      exact hg s (mem_filter.1 hs).2
    · exact ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨hs, w, hw⟩), by simp⟩
  have h1 := edgeDomNum_le hdom
  have h2 := card_union_le D C
  have h3 := le_inducedMatchingNum hM.of_deleteEdgesAt
  omega

end Impossible
