module

public import Impossible.ConnectedRoman

/-!
# Connected domination, Roman domination and induced matchings

For a connected graph with at least two vertices, `γ_c + 2 ≤ γ_R + im`. With `γ_R ≤ 2 γ` this
gives `γ_c + 2 ≤ 2 γ + im`, which improves the theorem of Duchet and Meyniel, `γ_c + 2 ≤ 3 γ`,
whenever `im < γ`.

Proof. Take a minimum Roman dominating function such that a vertex of value 1 only has neighbors
of value 0, with `a` vertices of value 1 and `b` of value 2. Start with the `b` single vertices of
value 2. As long as the closed neighborhoods of two of the sets share a vertex, replace the two
sets by their union with that vertex. This ends with `c` connected sets, the *clusters*, with
pairwise disjoint closed neighborhoods and at most `2b - c` vertices in total. Let `U` be the set
of vertices outside these neighborhoods. They have value 1, so `|U| ≤ a` and `U` is independent.

Call two clusters linked if a path `x y` or `x u y` with `u ∈ U` joins their neighborhoods. This
gives a connected graph on the clusters. If `c ≥ 2`, let `ρ` be a cluster whose removal leaves it
connected. Join the clusters one at a time, starting at `ρ` with a link `x₁ … y₁` and never using
a link at `ρ` again. Let `W` be the set of vertices added so far. If a neighbor `y` of a cluster
not yet joined is adjacent to `W`, add `y`. Otherwise add the inner vertices of a link, and put its
last vertex `y` into a set `I`; then `y` has no neighbor in `W`. So `I` is independent, and its
members are neighbors of different clusters, none of them `ρ`. Counting the vertices of `U` that
have no neighbor in `W` and are not in `W`, each step costs 1, or costs 2 and enlarges `I`. In the
end `|W|` and the number of these vertices of `U` add up to at most `a + c - 1 + |I|`. For each of
them add one neighbor. This gives a connected dominating set of size at most
`a + 2b - 1 + |I| = γ_R - 1 + |I|`.

Joining each member of `I` to its cluster gives an induced matching. If some edge `pq` with
`p ∈ ρ` has no neighbor of `I` at `q`, it extends this matching, so `|I| + 1 ≤ im`. Otherwise every
neighbor of a vertex of `ρ` is adjacent to `I`, and `ρ` can be left out of the connected dominating
set. Both cases give the bound.
-/

@[expose] public section

namespace Impossible

open Finset

variable {V : Type*} {G : SimpleGraph V}

/-- `x` is in the closed neighborhood of `C`. -/
def Near (G : SimpleGraph V) (C : Finset V) (x : V) : Prop :=
  x ∈ C ∨ ∃ u ∈ C, G.Adj u x

/-- Closed neighborhoods grow with the set. -/
theorem Near.mono {C D : Finset V} {x : V} (h : Near G C x) (hCD : C ⊆ D) : Near G D x :=
  h.imp (fun h => hCD h) fun ⟨u, hu, hux⟩ => ⟨u, hCD hu, hux⟩

/-- Two connected sets induce a connected subgraph together if one contains a vertex of the closed
neighborhood of the other. -/
theorem connected_union_of_near [DecidableEq V] {C D : Finset V} {x : V}
    (hC : (G.induce (C : Set V)).Connected) (hD : (G.induce (D : Set V)).Connected)
    (hx : x ∈ D) (h : Near G C x) : (G.induce ((C ∪ D : Finset V) : Set V)).Connected := by
  rw [coe_union]
  rcases h with h | ⟨u, hu, hux⟩
  · exact SimpleGraph.induce_union_connected hC.preconnected hD.preconnected ⟨x, h, hx⟩
  · exact SimpleGraph.connected_induce_union hC.preconnected hD.preconnected
      (mem_coe.2 hu) (mem_coe.2 hx) hux

/-- Connected sets with pairwise disjoint closed neighborhoods, and the independent set `U` of the
vertices outside these neighborhoods. -/
structure IsClustering (G : SimpleGraph V) (𝒞 : Finset (Finset V)) (U : Finset V) : Prop where
  conn : ∀ C ∈ 𝒞, (G.induce (C : Set V)).Connected
  sep : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, ∀ x, Near G C x → Near G D x → C = D
  cover : ∀ v, v ∈ U ∨ ∃ C ∈ 𝒞, Near G C v
  far : ∀ u ∈ U, ∀ C ∈ 𝒞, ¬Near G C u
  indep : ∀ u ∈ U, ∀ v ∈ U, ¬G.Adj u v

/-- An edge, or a path with its inner vertex in `U`, joins the neighborhoods of `C` and `D`. -/
def Linked (G : SimpleGraph V) (U C D : Finset V) : Prop :=
  ∃ x y, Near G C x ∧ Near G D y ∧ (G.Adj x y ∨ ∃ u ∈ U, G.Adj x u ∧ G.Adj u y)

/-- Links have no direction. -/
theorem Linked.symm {U C D : Finset V} (h : Linked G U C D) : Linked G U D C := by
  obtain ⟨x, y, hx, hy, h⟩ := h
  exact ⟨y, x, hy, hx, h.imp (·.symm) fun ⟨u, hu, h1, h2⟩ => ⟨u, hu, h2.symm, h1.symm⟩⟩

/-- The graph of links between clusters. -/
def linkGraph (G : SimpleGraph V) (𝒞 : Finset (Finset V)) (U : Finset V) : SimpleGraph 𝒞 where
  Adj C D := C ≠ D ∧ Linked G U C D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph of links is connected. -/
theorem IsClustering.linkGraph_connected {𝒞 : Finset (Finset V)} {U : Finset V}
    (h : IsClustering G 𝒞 U) (hc : G.Connected) (hne : 𝒞.Nonempty) :
    (linkGraph G 𝒞 U).Connected := by
  have := hne.to_subtype
  refine ⟨fun C D => by_contra fun hCD => ?_⟩
  obtain ⟨c, hcC⟩ := (h.conn C C.2).nonempty
  obtain ⟨d, hdD⟩ := (h.conn D D.2).nonempty
  let X (v : V) : Prop := ∃ E, (linkGraph G 𝒞 U).Reachable C E ∧ Near G E v
  have step {E F : 𝒞} (hE : (linkGraph G 𝒞 U).Reachable C E) (hl : Linked G U E F) :
      (linkGraph G 𝒞 U).Reachable C F := by
    by_cases hEF : E = F
    · exact hEF ▸ hE
    · exact hE.trans (SimpleGraph.Adj.reachable ⟨hEF, hl⟩)
  obtain ⟨w⟩ := hc.preconnected c d
  obtain ⟨⟨⟨p, q⟩, hpq⟩, -, hp, hq⟩ := w.exists_boundary_dart
    {v | X v ∨ v ∈ U ∧ ∃ x, X x ∧ G.Adj x v} (.inl ⟨C, .refl _, .inl hcC⟩) (by
      rintro (⟨E, hE, hd⟩ | ⟨hd, -⟩)
      · exact hCD (Subtype.ext (h.sep E E.2 D D.2 d hd (.inl hdD)) ▸ hE)
      · exact h.far d hd D D.2 (.inl hdD))
  simp only [Set.mem_ofPred_eq, not_or, not_and, not_exists] at hp hq hpq
  obtain ⟨hqX, hqU⟩ := hq
  rcases hp with hp | ⟨hpU, x, hx, hxp⟩
  · rcases h.cover q with hU | ⟨F, hF, hqF⟩
    · exact hqU hU p hp hpq
    · obtain ⟨E, hE, hpE⟩ := hp
      exact hqX ⟨⟨F, hF⟩, step hE ⟨p, q, hpE, hqF, .inl hpq⟩, hqF⟩
  · rcases h.cover q with hU | ⟨F, hF, hqF⟩
    · exact h.indep p hpU q hU hpq
    · obtain ⟨E, hE, hxE⟩ := hx
      exact hqX ⟨⟨F, hF⟩, step hE ⟨x, q, hxE, hqF, .inr ⟨p, hpU, hxp, hpq⟩⟩, hqF⟩

open Classical in
/-- The vertices of `U` outside the closed neighborhood of `W`. -/
noncomputable def rest (G : SimpleGraph V) (U W : Finset V) : Finset V :=
  {u ∈ U | ¬Near G W u}

/-- The rest is part of `U`. -/
theorem card_rest_le_card (G : SimpleGraph V) (U W : Finset V) : #(rest G U W) ≤ #U := by
  classical
  exact card_filter_le _ _

/-- A larger set leaves a smaller rest. -/
theorem card_rest_le (G : SimpleGraph V) (U : Finset V) {W P : Finset V} (h : W ⊆ P) :
    #(rest G U P) ≤ #(rest G U W) := by
  classical
  exact card_le_card fun u hu => by
    simp only [rest, mem_filter] at hu ⊢
    exact ⟨hu.1, fun hn => hu.2 (hn.mono h)⟩

/-- A larger set that reaches a new vertex of `U` leaves a strictly smaller rest. -/
theorem card_rest_lt {U W P : Finset V} (h : W ⊆ P) {u : V} (hu : u ∈ U) (hW : ¬Near G W u)
    (hP : Near G P u) : #(rest G U P) < #(rest G U W) := by
  classical
  refine card_lt_card ⟨fun v hv => ?_, fun hs => ?_⟩
  · simp only [rest, mem_filter] at hv ⊢
    exact ⟨hv.1, fun hn => hv.2 (hn.mono h)⟩
  · have := hs (mem_filter.2 ⟨hu, hW⟩)
    exact (mem_filter.1 this).2 hP

/-- Every vertex of `I` is adjacent to a cluster in `𝒯`, no two to the same cluster, and `I` is
independent. -/
structure IsSpread (G : SimpleGraph V) (𝒞 𝒯 : Finset (Finset V)) (I : Finset V) : Prop where
  mem : ∀ y ∈ I, ∃ C ∈ 𝒯, ∃ c ∈ C, G.Adj c y
  inj : ∀ C ∈ 𝒞, ∀ y ∈ I, ∀ z ∈ I, Near G C y → Near G C z → y = z
  indep : ∀ y ∈ I, ∀ z ∈ I, ¬G.Adj y z

/-- A spread set stays spread when a neighbor of a new cluster is added that is not adjacent to
the set. -/
theorem IsSpread.insert [DecidableEq V] {𝒞 𝒯 : Finset (Finset V)} {U I D : Finset V} {c y : V}
    (hI : IsSpread G 𝒞 𝒯 I) (h : IsClustering G 𝒞 U) (h𝒯 : 𝒯 ⊆ 𝒞) (hD : D ∈ 𝒞) (hD𝒯 : D ∉ 𝒯)
    (hc : c ∈ D) (hcy : G.Adj c y) (hy : ∀ z ∈ I, ¬G.Adj z y) :
    IsSpread G 𝒞 (insert D 𝒯) (insert y I) := by
  have hne {C : Finset V} (hC : C ∈ 𝒞) {z : V} (hz : z ∈ I) (hyC : Near G C y)
      (hzC : Near G C z) : False := by
    obtain ⟨E, hE, e, he, hez⟩ := hI.mem z hz
    have h1 := h.sep C hC D hD y hyC (.inr ⟨c, hc, hcy⟩)
    have h2 := h.sep C hC E (h𝒯 hE) z hzC (.inr ⟨e, he, hez⟩)
    exact hD𝒯 (h1 ▸ h2 ▸ hE)
  refine ⟨fun z hz => ?_, fun C hC z hz w hw hzC hwC => ?_, fun z hz w hw hzw => ?_⟩
  · rcases mem_insert.1 hz with rfl | hz
    · exact ⟨D, mem_insert_self _ _, c, hc, hcy⟩
    · obtain ⟨C, hC, hCz⟩ := hI.mem z hz
      exact ⟨C, mem_insert_of_mem hC, hCz⟩
  · rcases mem_insert.1 hz with rfl | hz' <;> rcases mem_insert.1 hw with rfl | hw'
    · rfl
    · exact (hne hC hw' hzC hwC).elim
    · exact (hne hC hz' hwC hzC).elim
    · exact hI.inj C hC z hz' w hw' hzC hwC
  · rcases mem_insert.1 hz with rfl | hz' <;> rcases mem_insert.1 hw with rfl | hw'
    · exact hzw.ne rfl
    · exact hy w hw' hzw.symm
    · exact hy z hz' hzw
    · exact hI.indep z hz' w hw' hzw

/-- Joining each vertex of a spread set to its cluster gives an induced matching. -/
theorem IsSpread.card_le [Fintype V] {𝒞 : Finset (Finset V)} {U I : Finset V}
    (hI : IsSpread G 𝒞 𝒞 I) (h : IsClustering G 𝒞 U) : #I ≤ inducedMatchingNum G := by
  classical
  choose! K hK g hg hadj using hI.mem
  have hnear (y : V) (hy : y ∈ I) : Near G (K y) y := .inr ⟨g y, hg y hy, hadj y hy⟩
  have hdiff (y : V) (hy : y ∈ I) (z : V) (hz : z ∈ I) (hyz : y ≠ z) :
      ∀ u ∈ s(y, g y), ∀ v ∈ s(z, g z), u ≠ v ∧ ¬G.Adj u v := by
    have hKne : K y ≠ K z := fun e =>
      hyz (hI.inj _ (hK y hy) y hy z hz (hnear y hy) (e ▸ hnear z hz))
    have far (x : V) (h1 : Near G (K y) x) (h2 : Near G (K z) x) : False :=
      hKne (h.sep _ (hK y hy) _ (hK z hz) x h1 h2)
    intro u hu v hv
    rcases Sym2.mem_iff.1 hu with hu | hu <;> rcases Sym2.mem_iff.1 hv with hv | hv <;>
      rw [hu, hv]
    · exact ⟨hyz, hI.indep _ hy _ hz⟩
    · exact ⟨fun e => far _ (hnear _ hy) (.inl (e ▸ hg z hz)),
        fun e => far _ (hnear _ hy) (.inr ⟨_, hg z hz, e.symm⟩)⟩
    · exact ⟨fun e => far _ (.inl (hg y hy)) (by rw [e]; exact hnear z hz),
        fun e => far _ (.inr ⟨_, hg y hy, e⟩) (hnear _ hz)⟩
    · exact ⟨fun e => far _ (.inl (hg y hy)) (e ▸ .inl (hg z hz)),
        fun e => far _ (.inl (hg y hy)) (.inr ⟨_, hg z hz, e.symm⟩)⟩
  have hinj : Set.InjOn (fun y => s(y, g y)) I := fun y hy z hz e => by_contra fun hyz =>
    (hdiff y hy z hz hyz y (Sym2.mem_mk_left _ _) y (by
      have e' : s(y, g y) = s(z, g z) := e
      exact e' ▸ Sym2.mem_mk_left _ _)).1 rfl
  rw [← card_image_of_injOn hinj]
  refine le_inducedMatchingNum ⟨?_, ?_⟩
  · intro e he
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 he)
    exact (hadj y hy).symm
  · intro e he f hf hef
    obtain ⟨y, hy, rfl⟩ := mem_image.1 he
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hf
    exact hdiff y hy z hz fun e => hef (by rw [e])

/-- The state of the construction: the clusters in `𝒯` are joined by `W`, which contains a neighbor
of the cluster `ρ`, and `I ⊆ W` is a spread set. -/
structure IsJoined [DecidableEq V] (G : SimpleGraph V) (𝒞 : Finset (Finset V)) (U ρ : Finset V)
    (𝒯 : Finset (Finset V)) (W I : Finset V) : Prop where
  sub : 𝒯 ⊆ 𝒞.erase ρ
  nonempty : 𝒯.Nonempty
  conn : (G.induce ((W ∪ 𝒯.biUnion id : Finset V) : Set V)).Connected
  start : ∃ x ∈ W, ∃ r ∈ ρ, G.Adj r x
  subset : I ⊆ W
  spread : IsSpread G 𝒞 𝒯 I
  card : #W + #(rest G U W) ≤ #U + #𝒯 + #I

section Construction

variable [DecidableEq V] {𝒞 𝒯 : Finset (Finset V)} {U ρ W I : Finset V}

/-- Adding a cluster `D` through a vertex `y` of its closed neighborhood. -/
theorem IsJoined.add {D P J : Finset V} {y : V} (hW : IsJoined G 𝒞 U ρ 𝒯 W I)
    (h : IsClustering G 𝒞 U) (hD : D ∈ 𝒞) (hDρ : D ≠ ρ) (hD𝒯 : D ∉ 𝒯) (hy : Near G D y)
    (hWP : W ⊆ P) (hP : (G.induce ((P ∪ 𝒯.biUnion id : Finset V) : Set V)).Connected)
    (hPy : ∃ p ∈ P, G.Adj p y) (hJP : J ⊆ insert y P) (hJ : IsSpread G 𝒞 (insert D 𝒯) J)
    (hcard : #P + #(rest G U P) + #I ≤ #W + #(rest G U W) + #J) :
    IsJoined G 𝒞 U ρ (insert D 𝒯) (insert y P) J := by
  refine ⟨insert_subset (mem_erase.2 ⟨hDρ, hD⟩) hW.sub, insert_nonempty _ _, ?_, ?_, hJP, hJ, ?_⟩
  · obtain ⟨p, hp, hpy⟩ := hPy
    have h1 := connected_insert hP (.inr ⟨p, mem_union_left _ hp, hpy⟩)
    have h2 := connected_union_of_near (h.conn D hD) h1 (mem_insert_self _ _) hy
    rw [biUnion_insert, id, insert_union, union_left_comm, ← union_insert]
    exact h2
  · obtain ⟨x, hx, hxρ⟩ := hW.start
    exact ⟨x, mem_insert_of_mem (hWP hx), hxρ⟩
  · have h1 := card_rest_le G U (subset_insert y P)
    have h2 := card_insert_le y P
    have h3 := hW.card
    rw [card_insert_of_notMem hD𝒯]
    omega

/-- The first step: a link at `ρ`. -/
theorem IsClustering.exists_isJoined (h : IsClustering G 𝒞 U) {D : Finset V} (hρ : ρ ∈ 𝒞)
    (hD : D ∈ 𝒞) (hDρ : D ≠ ρ) (hl : Linked G U ρ D) :
    ∃ W I, IsJoined G 𝒞 U ρ {D} W I := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hl
  have hxD : ¬Near G D x := fun e => hDρ (h.sep D hD ρ hρ x e hx)
  have hyρ : ¬Near G ρ y := fun e => hDρ (h.sep D hD ρ hρ y hy e)
  have hxρ : ∃ r ∈ ρ, G.Adj r x := hx.resolve_left fun e => by
    rcases hxy with hxy | ⟨u, hu, hxu, -⟩
    · exact hyρ (.inr ⟨x, e, hxy⟩)
    · exact h.far u hu ρ hρ (.inr ⟨x, e, hxu⟩)
  obtain ⟨d, hd, hdy⟩ : ∃ d ∈ D, G.Adj d y := hy.resolve_left fun e => by
    rcases hxy with hxy | ⟨u, hu, -, huy⟩
    · exact hxD (.inr ⟨y, e, hxy.symm⟩)
    · exact h.far u hu D hD (.inr ⟨y, e, huy.symm⟩)
  have hs : IsSpread G 𝒞 {D} {y} := by
    refine ⟨fun z hz => ?_, fun C _ z hz w hw _ _ => ?_, fun z hz w hw => ?_⟩
    · exact ⟨D, mem_singleton_self D, d, hd, mem_singleton.1 hz ▸ hdy⟩
    · rw [mem_singleton.1 hz, mem_singleton.1 hw]
    · rw [mem_singleton.1 hz, mem_singleton.1 hw]
      exact G.irrefl
  have hsub : ({D} : Finset (Finset V)) ⊆ 𝒞.erase ρ :=
    singleton_subset_iff.2 (mem_erase.2 ⟨hDρ, hD⟩)
  have hy' := connected_insert (h.conn D hD) hy
  rcases hxy with hxy | ⟨u, hu, hxu, huy⟩
  · refine ⟨{x, y}, {y}, hsub, singleton_nonempty _, ?_, ⟨x, by simp, hxρ⟩, by simp, hs, ?_⟩
    · rw [singleton_biUnion, id, insert_union, singleton_union]
      exact connected_insert hy' (.inr ⟨y, mem_insert_self _ _, hxy.symm⟩)
    · have h1 := card_rest_le_card G U {x, y}
      have h2 : #({x, y} : Finset V) ≤ 2 := card_le_two
      rw [card_singleton, card_singleton]
      omega
  · refine ⟨{x, u, y}, {y}, hsub, singleton_nonempty _, ?_, ⟨x, by simp, hxρ⟩, by simp, hs, ?_⟩
    · rw [singleton_biUnion, id, insert_union, insert_union, singleton_union]
      exact connected_insert (connected_insert hy' (.inr ⟨y, mem_insert_self _ _, huy.symm⟩))
        (.inr ⟨u, mem_insert_self _ _, hxu.symm⟩)
    · have h0 := card_rest_le_card G U ∅
      have h1 : #(rest G U {x, u, y}) < #(rest G U ∅) :=
        card_rest_lt (empty_subset _) hu (by simp [Near]) (.inl (by simp))
      have h2 : #({x, u, y} : Finset V) ≤ 3 := card_le_three
      rw [card_singleton, card_singleton]
      omega

/-- One more cluster can be joined through a link between a joined cluster and a new one. -/
theorem IsJoined.grow (hW : IsJoined G 𝒞 U ρ 𝒯 W I) (h : IsClustering G 𝒞 U) {C D : Finset V}
    (hC : C ∈ 𝒯) (hD : D ∈ 𝒞) (hDρ : D ≠ ρ) (hD𝒯 : D ∉ 𝒯) (hl : Linked G U C D) :
    ∃ 𝒯' W' I', IsJoined G 𝒞 U ρ 𝒯' W' I' ∧ #𝒯 < #𝒯' := by
  have h𝒯 : 𝒯 ⊆ 𝒞 := hW.sub.trans (erase_subset _ _)
  have hlt (E : Finset V) (hE : E ∉ 𝒯) : #𝒯 < #(insert E 𝒯) := by
    rw [card_insert_of_notMem hE]
    exact Nat.lt_succ_self _
  by_cases hex : ∃ E ∈ 𝒞, E ≠ ρ ∧ E ∉ 𝒯 ∧ ∃ y, Near G E y ∧ ∃ w ∈ W, G.Adj w y
  · obtain ⟨E, hE, hEρ, hE𝒯, y, hy, hwy⟩ := hex
    refine ⟨insert E 𝒯, insert y W, I, hW.add h hE hEρ hE𝒯 hy Subset.rfl hW.conn hwy
      (hW.subset.trans (subset_insert _ _)) ⟨fun z hz => ?_, hW.spread.inj, hW.spread.indep⟩
      le_rfl, hlt E hE𝒯⟩
    obtain ⟨F, hF, hFz⟩ := hW.spread.mem z hz
    exact ⟨F, mem_insert_of_mem hF, hFz⟩
  push Not at hex
  obtain ⟨x, y, hx, hy, hxy⟩ := hl
  have hyW : ∀ w ∈ W, ¬G.Adj w y := hex D hD hDρ hD𝒯 y hy
  have hCD : C ≠ D := fun e => hD𝒯 (e ▸ hC)
  obtain ⟨d, hd, hdy⟩ : ∃ d ∈ D, G.Adj d y := hy.resolve_left fun e => by
    rcases hxy with hxy | ⟨u, hu, -, huy⟩
    · exact hCD (h.sep C (h𝒯 hC) D hD x hx (.inr ⟨y, e, hxy.symm⟩))
    · exact h.far u hu D hD (.inr ⟨y, e, huy.symm⟩)
  have hs := hW.spread.insert h h𝒯 hD hD𝒯 hd hdy fun z hz => hyW z (hW.subset hz)
  have hyI : y ∉ I := fun e => by
    obtain ⟨E, hE, e, he, hey⟩ := hW.spread.mem y e
    exact hD𝒯 (h.sep E (h𝒯 hE) D hD y (.inr ⟨e, he, hey⟩) hy ▸ hE)
  have hIP {P : Finset V} (hP : W ⊆ P) : insert y I ⊆ insert y P :=
    insert_subset_insert _ (hW.subset.trans hP)
  have hxT : Near G (W ∪ 𝒯.biUnion id) x :=
    hx.mono ((subset_biUnion_of_mem id hC).trans subset_union_right)
  have hcx := connected_insert hW.conn hxT
  rcases hxy with hxy | ⟨u, hu, hxu, huy⟩
  · refine ⟨_, _, _, hW.add h hD hDρ hD𝒯 hy (subset_insert x W) ?_ ⟨x, mem_insert_self _ _, hxy⟩
      (hIP (subset_insert x W)) hs ?_, hlt D hD𝒯⟩
    · rwa [insert_union]
    · have h1 := card_rest_le G U (subset_insert x W)
      have h2 := card_insert_le x W
      rw [card_insert_of_notMem hyI]
      omega
  · by_cases huW : Near G W u
    · refine ⟨_, _, _, hW.add h hD hDρ hD𝒯 hy (subset_insert u W) ?_
        ⟨u, mem_insert_self _ _, huy⟩ (hIP (subset_insert u W)) hs ?_, hlt D hD𝒯⟩
      · rw [insert_union]
        exact connected_insert hW.conn (huW.mono subset_union_left)
      · have h1 := card_rest_le G U (subset_insert u W)
        have h2 := card_insert_le u W
        rw [card_insert_of_notMem hyI]
        omega
    · have hsub : W ⊆ insert u (insert x W) := (subset_insert x W).trans (subset_insert u _)
      refine ⟨_, _, _, hW.add h hD hDρ hD𝒯 hy hsub ?_ ⟨u, mem_insert_self _ _, huy⟩ (hIP hsub) hs
        ?_, hlt D hD𝒯⟩
      · rw [insert_union, insert_union]
        exact connected_insert hcx (.inr ⟨x, mem_insert_self _ _, hxu⟩)
      · have h1 := card_rest_lt hsub hu huW (.inl (mem_insert_self _ _))
        have h2 := card_insert_le x W
        have h3 := card_insert_le u (insert x W)
        rw [card_insert_of_notMem hyI]
        omega

end Construction

/-- All clusters but one can be joined, with the last one still attached. -/
theorem IsClustering.exists_all_joined [Finite V] [DecidableEq V]
    {𝒞 : Finset (Finset V)} {U : Finset V} (h : IsClustering G 𝒞 U) (hc : G.Connected)
    (h2 : 1 < #𝒞) :
    ∃ ρ ∈ 𝒞, ∃ W I, IsJoined G 𝒞 U ρ (𝒞.erase ρ) W I := by
  cases nonempty_fintype V
  have hQ := h.linkGraph_connected hc (card_pos.1 (by omega))
  have : Nontrivial 𝒞 := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]
    exact h2
  obtain ⟨ρ, hρ⟩ := hQ.exists_connected_induce_compl_singleton_of_finite_nontrivial
  refine ⟨ρ, ρ.2, ?_⟩
  obtain ⟨D, hD⟩ := hQ.preconnected.exists_adj_of_nontrivial ρ
  obtain ⟨W₀, I₀, h₀⟩ := h.exists_isJoined ρ.2 D.2 (fun e => hD.1 (Subtype.ext e.symm)) hD.2
  obtain ⟨𝒯, h𝒯, hmax⟩ := Set.Finite.exists_maximalFor (fun 𝒯 : Finset (Finset V) => #𝒯)
    {𝒯 | ∃ W I, IsJoined G 𝒞 U ρ 𝒯 W I} (Set.toFinite _) ⟨_, W₀, I₀, h₀⟩
  obtain ⟨W, I, hW⟩ := h𝒯
  suffices hall : 𝒞.erase ρ ⊆ 𝒯 from ⟨W, I, (hW.sub.antisymm hall) ▸ hW⟩
  intro E hE
  by_contra hE𝒯
  obtain ⟨C, hC⟩ := hW.nonempty
  obtain ⟨hCρ, hC𝒞⟩ := mem_erase.1 (hW.sub hC)
  obtain ⟨hEρ, hE𝒞⟩ := mem_erase.1 hE
  obtain ⟨w⟩ := hρ.preconnected ⟨⟨C, hC𝒞⟩, fun e => hCρ (congrArg Subtype.val e)⟩
    ⟨⟨E, hE𝒞⟩, fun e => hEρ (congrArg Subtype.val e)⟩
  obtain ⟨⟨⟨p, q⟩, hpq⟩, -, hp, hq⟩ := w.exists_boundary_dart {F | F.1.1 ∈ 𝒯} hC hE𝒯
  obtain ⟨𝒯', W', I', h', hlt⟩ := hW.grow h hp q.1.2 (fun e => q.2 (Subtype.ext e)) hq hpq.2
  exact absurd (hmax ⟨W', I', h'⟩ hlt.le) (by simpa using hlt)

/-- A connected set whose closed neighborhood contains all vertices outside the independent set `U`
gives a connected dominating set: add a neighbor for each vertex of `U` that is left. -/
theorem connDomNum_le_card_add_rest [Nontrivial V] (hc : G.Connected) {E U : Finset V}
    (hE : (G.induce (E : Set V)).Connected) (hU : ∀ u ∈ U, ∀ v ∈ U, ¬G.Adj u v)
    (hdom : ∀ v, v ∈ U ∨ Near G E v) : connDomNum G ≤ #E + #(rest G U E) := by
  classical
  choose g hg using hc.preconnected.exists_adj_of_nontrivial
  have hconn : (G.induce (((rest G U E).image g \ E ∪ E : Finset V) : Set V)).Connected := by
    refine connected_union hE _ fun w hw => ?_
    obtain ⟨hw, hwE⟩ := mem_sdiff.1 hw
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
    have hgu := (hdom (g u)).resolve_left fun h => hU u (mem_filter.1 hu).1 _ h (hg u)
    exact hgu.resolve_left hwE
  rw [sdiff_union_self_eq_union] at hconn
  refine (connDomNum_le (fun v => ?_) hconn).trans ?_
  · by_cases hv : Near G E v
    · exact hv.mono subset_union_right
    · have hvU := (hdom v).resolve_right hv
      exact .inr ⟨g v, mem_union_left _ (mem_image_of_mem g (mem_filter.2 ⟨hvU, hv⟩)), (hg v).symm⟩
  · have h1 := card_union_le ((rest G U E).image g) E
    have h2 : #((rest G U E).image g) ≤ #(rest G U E) := card_image_le
    omega

variable [Fintype V]

/-- The bound for a clustering. -/
theorem IsClustering.connDomNum_le [Nontrivial V] {𝒞 : Finset (Finset V)} {U : Finset V}
    (h : IsClustering G 𝒞 U) (hc : G.Connected) (hne : 𝒞.Nonempty) :
    connDomNum G + 2 ≤ ∑ C ∈ 𝒞, (#C + 1) + #U + inducedMatchingNum G := by
  classical
  by_cases h2 : 1 < #𝒞
  · obtain ⟨ρ, hρ, W, I, hW⟩ := h.exists_all_joined hc h2
    obtain ⟨x, hx, r, hr, hrx⟩ := hW.start
    set E := W ∪ (𝒞.erase ρ).biUnion id with hEdef
    have hWE : W ⊆ E := subset_union_left
    have hEcard : #E + #(rest G U W) + 1 ≤ ∑ C ∈ 𝒞.erase ρ, (#C + 1) + #U + #I + 1 := by
      have h1 : #E ≤ #W + #((𝒞.erase ρ).biUnion id) := card_union_le _ _
      have h2 : #((𝒞.erase ρ).biUnion id) ≤ ∑ C ∈ 𝒞.erase ρ, #C := card_biUnion_le
      have h3 := hW.card
      rw [sum_add_distrib, ← card_eq_sum_ones]
      omega
    have hsum : ∑ C ∈ 𝒞, (#C + 1) = #ρ + 1 + ∑ C ∈ 𝒞.erase ρ, (#C + 1) :=
      (add_sum_erase 𝒞 (fun C => #C + 1) hρ).symm
    have hnear {C : Finset V} (hC : C ∈ 𝒞) (hCρ : C ≠ ρ) {v : V} (hv : Near G C v) : Near G E v :=
      hv.mono ((subset_biUnion_of_mem id (mem_erase.2 ⟨hCρ, hC⟩)).trans subset_union_right)
    have hspread : IsSpread G 𝒞 𝒞 I :=
      ⟨fun y hy => (hW.spread.mem y hy).imp fun _ hC => ⟨mem_of_mem_erase hC.1, hC.2⟩,
        hW.spread.inj, hW.spread.indep⟩
    by_cases hex : ∃ p ∈ ρ, ∃ q, G.Adj p q ∧ ∀ y ∈ I, ¬G.Adj y q
    · -- one more edge for the induced matching
      obtain ⟨p, hp, q, hpq, hq⟩ := hex
      have hs := (hW.spread.insert h (erase_subset _ _) hρ (notMem_erase ρ 𝒞) hp hpq hq)
      rw [insert_erase hρ] at hs
      have him := hs.card_le h
      rw [card_insert_of_notMem fun hqI => by
        obtain ⟨C, hC, c, hc, hcq⟩ := hW.spread.mem q hqI
        exact (mem_erase.1 hC).1
          (h.sep C (mem_of_mem_erase hC) ρ hρ q (.inr ⟨c, hc, hcq⟩) (.inr ⟨p, hp, hpq⟩))] at him
      have hconn : (G.induce ((ρ ∪ E : Finset V) : Set V)).Connected :=
        connected_union_of_near (h.conn ρ hρ) hW.conn (hWE hx) (.inr ⟨r, hr, hrx⟩)
      have hle := connDomNum_le_card_add_rest hc hconn h.indep fun v => by
        refine (h.cover v).imp_right fun ⟨C, hC, hv⟩ => ?_
        by_cases hCρ : C = ρ
        · exact (hCρ ▸ hv).mono subset_union_left
        · exact (hnear hC hCρ hv).mono subset_union_right
      have h1 := card_union_le ρ E
      have h2 := card_rest_le G U (hWE.trans (subset_union_right (s₁ := ρ)))
      omega
    · -- the cluster `ρ` is not needed
      push Not at hex
      have hρpos : 0 < #ρ := card_pos.2 ⟨r, hr⟩
      have hle := connDomNum_le_card_add_rest (E := E) hc hW.conn h.indep fun v => by
        refine (h.cover v).imp_right fun ⟨C, hC, hv⟩ => ?_
        by_cases hCρ : C = ρ
        · subst hCρ
          have hadj {q : V} (hq : ∃ p ∈ C, G.Adj p q) : Near G E q := by
            obtain ⟨p, hp, hpq⟩ := hq
            obtain ⟨y, hy, hyq⟩ := hex p hp q hpq
            exact .inr ⟨y, hWE (hW.subset hy), hyq⟩
          rcases hv with hv | hv
          · by_cases hvr : v = r
            · exact .inr ⟨x, hWE hx, hvr ▸ hrx.symm⟩
            · have : Nontrivial (C : Set V) :=
                ⟨⟨v, hv⟩, ⟨r, hr⟩, fun e => hvr (congrArg Subtype.val e)⟩
              obtain ⟨p, hp⟩ := (h.conn C hC).preconnected.exists_adj_of_nontrivial ⟨v, hv⟩
              exact hadj ⟨p, p.2, hp.symm⟩
          · exact hadj hv
        · exact hnear hC hCρ hv
      have h2 := card_rest_le G U hWE
      have him := hspread.card_le h
      omega
  · -- a single cluster
    obtain ⟨ρ, rfl⟩ := card_eq_one.1 (le_antisymm (not_lt.1 h2) (card_pos.2 hne))
    have hρ := mem_singleton_self ρ
    have hle := connDomNum_le_card_add_rest hc (h.conn ρ hρ) h.indep fun v =>
      (h.cover v).imp_right fun ⟨C, hC, hv⟩ => mem_singleton.1 hC ▸ hv
    have h1 := card_rest_le_card G U ρ
    obtain ⟨r, hr⟩ := (h.conn ρ hρ).nonempty
    obtain ⟨q, hq⟩ := hc.preconnected.exists_adj_of_nontrivial r
    have hs : IsSpread G {ρ} {ρ} {q} := by
      refine ⟨fun z hz => ?_, fun C _ z hz w hw _ _ => ?_, fun z hz w hw => ?_⟩
      · exact ⟨ρ, hρ, r, hr, mem_singleton.1 hz ▸ hq⟩
      · rw [mem_singleton.1 hz, mem_singleton.1 hw]
      · rw [mem_singleton.1 hz, mem_singleton.1 hw]
        exact G.irrefl
    have him := hs.card_le h
    rw [card_singleton] at him
    rw [sum_singleton]
    omega

/-- A nonempty set `B` leads to connected sets with pairwise disjoint closed neighborhoods that
cover `B`: merge as long as two closed neighborhoods meet. -/
theorem exists_clusters (G : SimpleGraph V) {B : Finset V} (hB : B.Nonempty) :
    ∃ 𝒞 : Finset (Finset V), 𝒞.Nonempty ∧ (∀ C ∈ 𝒞, (G.induce (C : Set V)).Connected) ∧
      (∀ C ∈ 𝒞, ∀ D ∈ 𝒞, ∀ x, Near G C x → Near G D x → C = D) ∧
      (∀ b ∈ B, ∃ C ∈ 𝒞, b ∈ C) ∧ ∑ C ∈ 𝒞, (#C + 1) ≤ 2 * #B := by
  classical
  let P (𝒞 : Finset (Finset V)) : Prop := 𝒞.Nonempty ∧
    (∀ C ∈ 𝒞, (G.induce (C : Set V)).Connected) ∧
    (∀ b ∈ B, ∃ C ∈ 𝒞, b ∈ C) ∧ ∑ C ∈ 𝒞, (#C + 1) ≤ 2 * #B
  have h₀ : P (B.image fun b => {b}) := by
    refine ⟨hB.image _, fun C hC => ?_, fun b hb => ⟨{b}, mem_image_of_mem _ hb, by simp⟩, ?_⟩
    · obtain ⟨b, -, rfl⟩ := mem_image.1 hC
      rw [coe_singleton]
      exact SimpleGraph.Connected.of_subsingleton
    · rw [sum_image fun _ _ _ _ e => singleton_injective e]
      simp [mul_comm]
  obtain ⟨𝒞, ⟨hne, hconn, hcov, hsum⟩, hmin⟩ :=
    Set.Finite.exists_minimalFor (fun 𝒞 : Finset (Finset V) => #𝒞) {𝒞 | P 𝒞} (Set.toFinite _)
      ⟨_, h₀⟩
  refine ⟨𝒞, hne, hconn, fun C hC D hD x hxC hxD => by_contra fun hCD => ?_, hcov, hsum⟩
  set 𝒟 := (𝒞.erase C).erase D with h𝒟
  have hD' : D ∈ 𝒞.erase C := mem_erase.2 ⟨Ne.symm hCD, hD⟩
  have h𝒟𝒞 : 𝒟 ⊆ 𝒞 := (erase_subset _ _).trans (erase_subset _ _)
  have hnew : P (insert (D ∪ insert x C) 𝒟) := by
    refine ⟨insert_nonempty _ _, fun E hE => ?_, fun b hb => ?_, ?_⟩
    · rcases mem_insert.1 hE with rfl | hE
      · exact connected_union_of_near (hconn D hD) (connected_insert (hconn C hC) hxC)
          (mem_insert_self _ _) hxD
      · exact hconn E (h𝒟𝒞 hE)
    · obtain ⟨E, hE, hbE⟩ := hcov b hb
      by_cases hEC : E = C
      · exact ⟨_, mem_insert_self _ _, by simp [← hEC, hbE]⟩
      by_cases hED : E = D
      · exact ⟨_, mem_insert_self _ _, by simp [← hED, hbE]⟩
      · exact ⟨E, by simp [h𝒟, hE, hEC, hED], hbE⟩
    · have h1 : #C + 1 + ∑ E ∈ 𝒞.erase C, (#E + 1) = ∑ E ∈ 𝒞, (#E + 1) :=
        add_sum_erase 𝒞 (fun E => #E + 1) hC
      have h2 : #D + 1 + ∑ E ∈ 𝒟, (#E + 1) = ∑ E ∈ 𝒞.erase C, (#E + 1) :=
        add_sum_erase (𝒞.erase C) (fun E => #E + 1) hD'
      have h3 := card_union_le D (insert x C)
      have h4 := card_insert_le x C
      have h5 : ∑ E ∈ insert (D ∪ insert x C) 𝒟, (#E + 1) ≤
          #(D ∪ insert x C) + 1 + ∑ E ∈ 𝒟, (#E + 1) := by
        by_cases hm : D ∪ insert x C ∈ 𝒟
        · rw [insert_eq_of_mem hm]
          omega
        · rw [sum_insert hm]
      omega
  have hlt : #(insert (D ∪ insert x C) 𝒟) < #𝒞 := by
    have h1 := card_insert_le (D ∪ insert x C) 𝒟
    have h2 := card_erase_add_one hC
    have h3 : #𝒟 + 1 = #(𝒞.erase C) := card_erase_add_one hD'
    omega
  exact absurd (hmin hnew hlt.le) (by simpa using hlt)

variable (G)

/-- In a connected graph with at least two vertices, `γ_c + 2 ≤ γ_R + im`. -/
theorem connDomNum_add_two_le_romanNum_add (hc : G.Connected) [Nontrivial V] :
    connDomNum G + 2 ≤ romanNum G + inducedMatchingNum G := by
  classical
  obtain ⟨f, hf, hsum, hone, -⟩ := exists_normal_roman G
  have hval (v : V) : f v = 0 ∨ f v = 1 ∨ f v = 2 := by have := hf.le_two v; omega
  obtain ⟨t, ht⟩ : ∃ t, f t = 2 := by
    have hzero (v : V) (h : f v = 0) : ∃ t, f t = 2 := (hf.defended v h).imp fun _ => And.right
    obtain ⟨v⟩ := hc.nonempty
    rcases hval v with h | h | h
    · exact hzero v h
    · obtain ⟨w, hw⟩ := hc.preconnected.exists_adj_of_nontrivial v
      exact hzero w (hone v w h hw)
    · exact ⟨v, h⟩
  obtain ⟨𝒞, hne, hconn, hsep, hcov, hcard⟩ :=
    exists_clusters G (B := ({v | f v = 2} : Finset V)) ⟨t, by simp [ht]⟩
  let U : Finset V := {v | ∀ C ∈ 𝒞, ¬Near G C v}
  have hU (v : V) (hv : v ∈ U) : f v = 1 := by
    have hv' : ∀ C ∈ 𝒞, ¬Near G C v := (mem_filter.1 hv).2
    rcases hval v with h | h | h
    · obtain ⟨u, huv, hu⟩ := hf.defended v h
      obtain ⟨C, hC, huC⟩ := hcov u (by simp [hu])
      exact absurd (.inr ⟨u, huC, huv⟩) (hv' C hC)
    · exact h
    · obtain ⟨C, hC, hvC⟩ := hcov v (by simp [h])
      exact absurd (.inl hvC) (hv' C hC)
  have hcl : IsClustering G 𝒞 U := by
    refine ⟨hconn, hsep, fun v => ?_, fun u hu => (mem_filter.1 hu).2, fun u hu v hv huv => ?_⟩
    · by_contra! hv
      exact hv.1 (mem_filter.2 ⟨mem_univ v, hv.2⟩)
    · have h1 := hone u v (hU u hu) huv
      have h2 := hU v hv
      omega
  have hmain := hcl.connDomNum_le hc hne
  have hUcard : #U ≤ #{v | f v = 1} := card_le_card fun v hv => by simp [hU v hv]
  have hroman : romanNum G = #{v | f v = 1} + 2 * #{v | f v = 2} := by
    rw [← hsum, card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rcases hval v with h | h | h <;> simp [h]
  omega

/-- In a connected graph with at least two vertices, `γ_c + 2 ≤ 2 γ + im`. -/
theorem connDomNum_add_two_le_two_mul_domNum_add (hc : G.Connected) [Nontrivial V] :
    connDomNum G + 2 ≤ 2 * domNum G + inducedMatchingNum G := by
  have h1 := connDomNum_add_two_le_romanNum_add G hc
  have h2 := romanNum_le_two_mul_domNum G
  omega

end Impossible
