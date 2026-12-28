module

public import Impossible.Joint.Facts
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Tactic.Ring

/-!
# More laws: isolated vertices, components, and products
-/

@[expose] public section

namespace Impossible.FinGraph

open Finset

variable (G : FinGraph)

theorem not_adj_of_Δ (h : G.Δ = 0) (u v : G.V) : ¬G.graph.Adj u v := by
  classical
  intro huv
  have := (G.graph.degree_pos_iff_exists_adj u).2 ⟨v, huv⟩
  have := G.le_Δ u
  omega

open Classical in
/-- The vertices without a neighbor. -/
noncomputable def isolated : Finset G.V := univ.filter fun v => ∀ u, ¬G.graph.Adj v u

variable {G} in
theorem mem_isolated {v : G.V} : v ∈ G.isolated ↔ ∀ u, ¬G.graph.Adj v u := by
  simp [isolated]

/-- Each isolated vertex is a component, and a graph with an edge has another one. -/
theorem card_isolated_lt (h : G.Δ ≠ 0) : G.isolated.card + 1 ≤ G.c := by
  classical
  obtain ⟨v, hv⟩ := G.exists_Δ
  obtain ⟨u, hu⟩ := (G.graph.degree_pos_iff_exists_adj v).1 (by omega)
  have hvi : v ∉ G.isolated := fun h' => mem_isolated.1 h' u hu
  have hinj : Set.InjOn G.graph.connectedComponentMk (insert v G.isolated : Finset G.V) := by
    have key : ∀ x ∈ G.isolated, ∀ y, G.graph.Reachable x y → x = y := by
      rintro x hx y ⟨p⟩
      cases p with
      | nil => rfl
      | cons h _ => exact absurd h (mem_isolated.1 hx _)
    intro x hx y hy hxy
    have hr := SimpleGraph.ConnectedComponent.exact hxy
    rcases mem_insert.1 (mem_coe.1 hx) with rfl | hx
    · rcases mem_insert.1 (mem_coe.1 hy) with rfl | hy
      · rfl
      · exact (key y hy _ hr.symm).symm
    · exact key x hx _ hr
  have := Fintype.ofFinite G.graph.ConnectedComponent
  have := card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
  rw [card_insert_of_notMem hvi, card_univ, ← Nat.card_eq_fintype_card] at this
  exact this

/-- The complement of a largest independent set, with the isolated vertices, dominates. -/
theorem α_add_γ_lt (h : G.Δ ≠ 0) : G.α + G.γ + 1 ≤ G.n + G.c := by
  classical
  obtain ⟨S, hS, hc⟩ := G.exists_indep
  have hd : IsDominating G.graph (Sᶜ ∪ G.isolated) := by
    intro v
    by_cases hv : v ∈ Sᶜ ∪ G.isolated
    · exact Or.inl hv
    · simp only [mem_union, mem_compl, not_or, not_not, mem_isolated, not_forall] at hv
      obtain ⟨hvS, u, hu⟩ := hv
      refine Or.inr ⟨u, ?_, hu.symm⟩
      rw [mem_union, mem_compl]
      exact Or.inl fun huS => hS hvS huS hu.ne hu
  have h1 := (domNum_le hd).trans (card_union_le _ _)
  rw [card_compl] at h1
  have h2 := G.card_isolated_lt h
  have h3 := card_le_univ S
  simp only [n, γ] at *
  omega

/-- Take from each edge of a largest matching an end with a neighbor outside the matching, if there
is one. With the isolated vertices these ends dominate. -/
theorem γ_lt_c_add_ν (h : G.Δ ≠ 0) : G.γ + 1 ≤ G.c + G.ν := by
  classical
  obtain ⟨F, hF, hc⟩ := exists_matchNum G.graph
  have hch : ∀ e : Sym2 G.V, ∃ x, x ∈ e ∧
      ((∃ y ∈ e, ∃ u, u ∉ covered F ∧ G.graph.Adj u y) → ∃ u, u ∉ covered F ∧ G.graph.Adj u x) := by
    intro e
    by_cases h' : ∃ y ∈ e, ∃ u, u ∉ covered F ∧ G.graph.Adj u y
    · obtain ⟨y, hy, hu⟩ := h'
      exact ⟨y, hy, fun _ => hu⟩
    · induction e with | _ x y => exact ⟨x, by simp, fun h'' => absurd h'' h'⟩
  choose φ hφe hφ using hch
  have hd : IsDominating G.graph (F.image φ ∪ G.isolated) := by
    intro v
    by_cases hv : v ∈ covered F
    · obtain ⟨e, he, hve⟩ := mem_covered.1 hv
      by_cases hvφ : v = φ e
      · exact Or.inl (mem_union_left _ (mem_image.2 ⟨e, he, hvφ.symm⟩))
      · refine Or.inr ⟨φ e, mem_union_left _ (mem_image.2 ⟨e, he, rfl⟩), ?_⟩
        have he' := (Sym2.mem_and_mem_iff hvφ).1 ⟨hve, hφe e⟩
        have := hF.1 he
        rw [he'] at this
        exact this.symm
    · by_cases hvi : v ∈ G.isolated
      · exact Or.inl (mem_union_right _ hvi)
      · simp only [mem_isolated, not_forall, not_not] at hvi
        obtain ⟨x, hx⟩ := hvi
        have hxc : x ∈ covered F := by
          by_contra hx'
          exact hF.not_adj_of_max hc hv hx' hx
        obtain ⟨e, he, hxe⟩ := mem_covered.1 hxc
        refine Or.inr ⟨φ e, mem_union_left _ (mem_image.2 ⟨e, he, rfl⟩), ?_⟩
        by_cases hxφ : x = φ e
        · exact hxφ ▸ hx.symm
        · obtain ⟨u, hu, huφ⟩ := hφ e ⟨x, hxe, v, hv, hx⟩
          have he' := (Sym2.mem_and_mem_iff hxφ).1 ⟨hxe, hφe e⟩
          by_cases huv : v = u
          · exact huv ▸ huφ.symm
          · exact absurd huφ fun h' => hF.no_augment hc hv hu huv (he' ▸ he) hx h'
  have h1 := (domNum_le hd).trans (card_union_le _ _)
  have h2 : (F.image φ).card ≤ F.card := card_image_le
  have h3 := G.card_isolated_lt h
  simp only [γ, ν] at *
  omega

theorem eq_one_of_c (hc : G.c = 1) (hδ : G.δ = 0) : G.n = 1 := by
  classical
  by_contra hn
  have h1 := G.one_le_n
  have : Nontrivial G.V := Fintype.one_lt_card_iff_nontrivial.1 (by simp only [n] at *; omega)
  have hs : Subsingleton G.graph.ConnectedComponent :=
    (Nat.card_eq_one_iff_unique.1 hc).1
  have hp : G.graph.Preconnected := fun u v =>
    SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
  have := hp.minDegree_pos_of_nontrivial
  have h2 : G.graph.minDegree = G.δ := rfl
  omega

/-! ### Products -/

theorem c_mul_le : G.c * (G.δ + 1) ≤ G.n := by
  classical
  have := Fintype.ofFinite G.graph.ConnectedComponent
  have h : ∀ C ∈ (univ : Finset G.graph.ConnectedComponent),
      G.δ + 1 ≤ (univ.filter fun v => G.graph.connectedComponentMk v = C).card := by
    intro C _
    induction C using SimpleGraph.ConnectedComponent.ind with | _ v
    refine le_trans ?_ (card_le_card (s := insert v (G.graph.neighborFinset v)) ?_)
    · rw [card_insert_of_notMem (by simp), G.graph.card_neighborFinset_eq_degree]
      have := G.δ_le v
      omega
    · intro u hu
      rcases mem_insert.1 hu with rfl | hu
      · simp
      · have : G.graph.Adj v u := by simpa using hu
        simpa using this.symm.reachable
  have h1 := card_nsmul_le_sum _ _ _ h
  rw [← card_eq_sum_card_fiberwise (f := G.graph.connectedComponentMk) (s := univ)
    (fun _ _ => mem_coe.2 (mem_univ _)), smul_eq_mul, card_univ, ← Nat.card_eq_fintype_card] at h1
  exact h1

/-- Every set of vertices colored with `k` colors has at most `k · α` vertices. -/
theorem card_le_mul_α {k : ℕ} (f : G.V → Fin k) (A : Finset G.V) (B : Finset (Fin k))
    (hf : ∀ u ∈ A, ∀ v ∈ A, G.graph.Adj u v → f u ≠ f v) (hB : ∀ v ∈ A, f v ∈ B) :
    A.card ≤ B.card * G.α := by
  classical
  rw [mul_comm]
  refine card_le_mul_card_image_of_maps_to hB _ fun i _ => ?_
  refine indep_le fun u hu v hv _ huv => ?_
  simp only [coe_filter, Set.mem_ofPred_eq] at hu hv
  exact hf u hu.1 v hv.1 huv (hu.2.trans hv.2.symm)

theorem n_le_α_mul_χ : G.n ≤ G.α * G.χ := by
  obtain ⟨f⟩ := G.colorable_iff.2 le_rfl
  have := G.card_le_mul_α f univ univ (fun u _ v _ h => f.valid h) (by simp)
  simpa [n, mul_comm] using this

/-- The neighbors of a vertex avoid its color. -/
theorem Δ_le_α_mul : G.Δ ≤ G.α * (G.χ - 1) := by
  classical
  obtain ⟨f⟩ := G.colorable_iff.2 le_rfl
  obtain ⟨v, hv⟩ := G.exists_Δ
  have := G.card_le_mul_α f (G.graph.neighborFinset v) (univ.erase (f v))
    (fun u _ v _ h => f.valid h) (fun u hu => by
      have : G.graph.Adj v u := by simpa using hu
      simpa using (f.valid this).symm)
  rwa [G.graph.card_neighborFinset_eq_degree, hv, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, mul_comm] at this

open Classical in
/-- If `S` dominates, each vertex of `A` can be charged to a vertex of `S`. -/
theorem card_le_mul_γ {k : ℕ} (A : Finset G.V)
    (h : ∀ u, (A.filter fun v => v = u ∨ G.graph.Adj u v).card ≤ k) : A.card ≤ G.γ * k := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_domNum G.graph
  have hsub : A ⊆ S.biUnion fun u => A.filter fun v => v = u ∨ G.graph.Adj u v := by
    intro v hv
    rcases hS v with h' | ⟨u, hu, huv⟩
    · exact mem_biUnion.2 ⟨v, h', by simp [hv]⟩
    · exact mem_biUnion.2 ⟨u, hu, by simp [hv, huv]⟩
  have h1 := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ k fun u _ => h u)
  rwa [hc] at h1

theorem n_le_γ_mul : G.n ≤ G.γ * (G.Δ + 1) := by
  classical
  refine G.card_le_mul_γ univ fun u => ?_
  have : (univ.filter fun v => v = u ∨ G.graph.Adj u v) = insert u (G.graph.neighborFinset u) := by
    ext; simp
  rw [this]
  refine (card_insert_le _ _).trans ?_
  rw [G.graph.card_neighborFinset_eq_degree]
  have := G.le_Δ u
  omega

theorem α_le_γ_mul (h : G.Δ ≠ 0) : G.α ≤ G.γ * G.Δ := by
  classical
  obtain ⟨S, hS, hc⟩ := G.exists_indep
  rw [← hc]
  refine G.card_le_mul_γ S fun u => ?_
  by_cases hu : u ∈ S
  · refine (card_le_one.2 fun x hx y hy => ?_).trans (Nat.one_le_iff_ne_zero.2 h)
    have key : ∀ z, z ∈ S.filter (fun v => v = u ∨ G.graph.Adj u v) → z = u := by
      intro z hz
      obtain ⟨hz, h' | h'⟩ := mem_filter.1 hz
      · exact h'
      · exact absurd h' (hS hu hz h'.ne)
    rw [key x hx, key y hy]
  · refine le_trans (card_le_card fun x hx => ?_)
      ((G.graph.card_neighborFinset_eq_degree u).trans_le (G.le_Δ u))
    obtain ⟨hxS, h' | h'⟩ := mem_filter.1 hx
    · exact absurd (h' ▸ hxS) hu
    · simpa using h'

theorem eq_of_α (h : G.α = 1) : G.χ = G.n := by
  have h1 := G.n_le_α_mul_χ
  have h2 := G.α_add_χ_le
  rw [h, one_mul] at h1
  omega

open Classical in
/-- With independence number 1 every vertex is adjacent to all others. -/
theorem δ_of_α (h : G.α = 1) : G.δ + 1 = G.n := by
  obtain ⟨v, hv⟩ := G.exists_δ
  have h1 : G.graph.neighborFinset v = univ.erase v := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true]
    refine ⟨fun h' => h'.ne', fun hne => ?_⟩
    by_contra hnot
    have h2 : G.graph.IsIndepSet (({u, v} : Finset G.V) : Set G.V) := by
      intro a ha b hb hab
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact fun h' => hnot h'.symm
      · exact hnot
      · exact absurd rfl hab
    have h3 := G.indep_le h2
    rw [card_pair hne] at h3
    omega
  have h4 : G.graph.degree v + 1 = G.n := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h1, card_erase_of_mem (mem_univ _), card_univ]
    have := G.one_le_n
    simp only [FinGraph.n] at *
    omega
  omega

open Classical in
/-- An isolated vertex is outside every matching. -/
theorem two_mul_ν_lt (h : G.δ = 0) : 2 * G.ν < G.n := by
  obtain ⟨v, hv⟩ := G.exists_δ
  obtain ⟨F, hF, hc⟩ := exists_matchNum G.graph
  have h1 : v ∉ covered F := by
    intro h'
    obtain ⟨e, he, hve⟩ := mem_covered.1 h'
    rw [h, SimpleGraph.degree_eq_zero] at hv
    exact SimpleGraph.isIsolated_iff_forall_edgeSet_notMem.1 hv e (hF.1 he) hve
  have h2 := card_lt_univ_of_notMem h1
  rw [hF.card_covered, hc] at h2
  exact h2

/-! ### Two boundary cases -/

/-- A triangle-free graph with a dominating vertex is a star. -/
theorem ν_le_one (hγ : G.γ = 1) (hω : G.ω ≤ 2) : G.ν ≤ 1 := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_domNum G.graph
  obtain ⟨x, rfl⟩ := card_eq_one.1 (hc.trans hγ)
  have hx : ∀ v, v = x ∨ G.graph.Adj x v := fun v => by simpa using hS v
  have := matchNum_le_of_cover (G := G.graph) {x} ∅ (fun u v huv => by
    by_contra! h
    simp only [mem_singleton] at h
    have hu := (hx u).resolve_left h.1
    have hv := (hx v).resolve_left h.2.1
    have h3 : G.graph.IsClique (({x, u, v} : Finset G.V) : Set G.V) := by
      simp [SimpleGraph.isClique_insert, hu, hv, huv]
    have := clique_le h3
    rw [card_eq_three.2 ⟨x, u, v, hu.ne, hv.ne, huv.ne, rfl⟩] at this
    omega)
  simpa [ν] using this

/-- If a clique has `2ν + 1` vertices, no edge leaves it or lies outside it. -/
theorem Δ_eq_of_ω (h : G.ω = 2 * G.ν + 1) : G.Δ = 2 * G.ν := by
  classical
  obtain ⟨K, hK, hKc⟩ := G.graph.exists_isNClique_cliqueNum
  replace hKc : K.card = 2 * G.ν + 1 := hKc.trans h
  have key : ∀ v u, v ∉ K → ¬G.graph.Adj v u := by
    intro v u hv huv
    obtain ⟨w, hw, hwu⟩ : ∃ w ∈ K, u ∉ K.erase w := by
      by_cases hu : u ∈ K
      · exact ⟨u, hu, by simp⟩
      · obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < K.card)
        exact ⟨w, hw, fun h' => hu (mem_of_mem_erase h')⟩
    have hvw : v ∉ K.erase w := fun h' => hv (mem_of_mem_erase h')
    have hcard : Fintype.card (Fin G.ν ⊕ Fin G.ν) = Fintype.card (K.erase w) := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hw]
      omega
    let e := Fintype.equivOfCardEq hcard
    have hin : ∀ i, (e i).1 ∈ K.erase w := fun i => (e i).2
    have hinj : ∀ i j, (e i).1 = (e j).1 → i = j := fun i j h' => e.injective (Subtype.ext h')
    have := le_matchNum_of_injective (G := G.graph) (ι := Option (Fin G.ν))
      (fun i => i.elim v fun i => (e (.inl i)).1) (fun i => i.elim u fun i => (e (.inr i)).1)
      (by
        rintro (_ | i) (_ | j) hij
        · rfl
        · exact absurd (hin (.inl j)) ((show v = (e (.inl j)).1 from hij) ▸ hvw)
        · exact absurd (hin (.inl i)) ((show (e (.inl i)).1 = v from hij) ▸ hvw)
        · simpa using hinj _ _ hij)
      (by
        rintro (_ | i) (_ | j) hij
        · rfl
        · exact absurd (hin (.inr j)) ((show u = (e (.inr j)).1 from hij) ▸ hwu)
        · exact absurd (hin (.inr i)) ((show (e (.inr i)).1 = u from hij) ▸ hwu)
        · simpa using hinj _ _ hij)
      (by
        rintro (_ | i) (_ | j) hij
        · exact huv.ne hij
        · exact absurd (hin (.inr j)) ((show v = (e (.inr j)).1 from hij) ▸ hvw)
        · exact absurd (hin (.inl i)) ((show (e (.inl i)).1 = u from hij) ▸ hwu)
        · simpa using hinj _ _ hij)
      (by
        rintro (_ | i)
        · exact huv
        · exact hK (mem_of_mem_erase (hin _)) (mem_of_mem_erase (hin _))
            fun h' => by simpa using hinj _ _ h')
    rw [Fintype.card_option, Fintype.card_fin] at this
    simp only [ν] at this
    omega
  obtain ⟨v, hv⟩ := G.exists_Δ
  have h1 := G.ω_le_χ
  have h2 := G.χ_le
  have h3 : G.graph.degree v ≤ 2 * G.ν := by
    by_cases hvK : v ∈ K
    · rw [← G.graph.card_neighborFinset_eq_degree]
      refine (card_le_card (t := K.erase v) fun u hu => ?_).trans ?_
      · have hvu : G.graph.Adj v u := by simpa using hu
        refine mem_erase.2 ⟨hvu.ne', ?_⟩
        by_contra hu'
        exact key u v hu' hvu.symm
      · rw [card_erase_of_mem hvK]
        omega
    · by_contra h'
      obtain ⟨u, hu⟩ := (G.graph.degree_pos_iff_exists_adj v).1 (by omega)
      exact key v u hvK hu
  omega

end Impossible.FinGraph
