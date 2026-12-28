module

public import Impossible.IndependentRoman
public import Impossible.Joint.Matching

/-!
# Laws that every finite graph obeys

Each law links a few of the nine parameters of `Joint/Params.lean`. Together they rule out every
combination of values that `Joint/Pairs.lean` and `Joint/Triples.lean` call impossible.
-/

@[expose] public section

namespace Impossible.FinGraph

open Finset

variable (G : FinGraph)

/-! ### The parameters, unfolded -/

theorem colorable_iff {k : ℕ} : G.graph.Colorable k ↔ G.χ ≤ k := by
  have h := G.graph.colorable_chromaticNumber_of_fintype
  constructor
  · intro hk
    exact ENat.toNat_le_of_le_natCast (SimpleGraph.chromaticNumber_le_iff_colorable.2 hk)
  · intro hk
    exact h.mono hk

theorem exists_indep : ∃ S : Finset G.V, G.graph.IsIndepSet (S : Set G.V) ∧ S.card = G.α := by
  obtain ⟨S, hS⟩ := G.graph.exists_isNIndepSet_indepNum
  exact ⟨S, hS.1, hS.2⟩

variable {G} in
theorem indep_le {S : Finset G.V} (h : G.graph.IsIndepSet (S : Set G.V)) : S.card ≤ G.α :=
  h.card_le_indepNum

variable {G} in
theorem clique_le {S : Finset G.V} (h : G.graph.IsClique (S : Set G.V)) : S.card ≤ G.ω :=
  h.card_le_cliqueNum

theorem δ_le (v : G.V) [Fintype (G.graph.neighborSet v)] : G.δ ≤ G.graph.degree v := by
  classical
  convert G.graph.minDegree_le_degree v
  rfl

theorem le_Δ (v : G.V) [Fintype (G.graph.neighborSet v)] : G.graph.degree v ≤ G.Δ := by
  classical
  convert G.graph.degree_le_maxDegree v
  rfl

open Classical in
theorem exists_δ : ∃ v, G.graph.degree v = G.δ := by
  obtain ⟨v, hv⟩ := G.graph.exists_minimal_degree_vertex
  exact ⟨v, hv.symm⟩

open Classical in
theorem exists_Δ : ∃ v, G.graph.degree v = G.Δ := by
  obtain ⟨v, hv⟩ := G.graph.exists_maximal_degree_vertex
  exact ⟨v, hv.symm⟩

/-! ### Laws between two parameters -/

theorem one_le_n : 1 ≤ G.n := Fintype.card_pos

theorem one_le_c : 1 ≤ G.c := Nat.card_pos

theorem one_le_ω : 1 ≤ G.ω := by
  obtain ⟨v⟩ := G.nonempty
  simpa using clique_le (G := G) (S := {v}) (by simp)

open Classical in
theorem δ_le_Δ : G.δ ≤ G.Δ := G.graph.minDegree_le_maxDegree

open Classical in
theorem Δ_lt_n : G.Δ + 1 ≤ G.n := G.graph.maxDegree_lt_card_verts

theorem ω_le_χ : G.ω ≤ G.χ := by
  obtain ⟨S, hS⟩ := G.graph.exists_isNClique_cliqueNum
  have := hS.1.card_le_of_colorable (G.colorable_iff.2 le_rfl)
  rwa [hS.2] at this

/-- Every component contains a vertex of every dominating set. -/
theorem c_le_γ : G.c ≤ G.γ := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_domNum G.graph
  have : Function.Surjective fun v : S => G.graph.connectedComponentMk v.1 := by
    intro C
    induction C using SimpleGraph.ConnectedComponent.ind with | _ v
    rcases hS v with h | ⟨u, hu, huv⟩
    · exact ⟨⟨v, h⟩, rfl⟩
    · exact ⟨⟨u, hu⟩, SimpleGraph.ConnectedComponent.sound huv.reachable⟩
  have := Nat.card_le_card_of_surjective _ this
  simpa [c, γ, hc] using this

theorem γ_le_α : G.γ ≤ G.α := by
  obtain ⟨S, hS, hi⟩ := exists_isDominating_isIndepSet G.graph
  exact (domNum_le hS).trans (indep_le hi)

theorem two_mul_ν_le : 2 * G.ν ≤ G.n := by
  classical
  exact two_mul_matchNum_le _

/-- Greedy coloring. -/
theorem χ_le : G.χ ≤ G.Δ + 1 := by
  classical
  rw [← colorable_iff]
  have key : ∀ S : Finset G.V, ∃ f : G.V → Fin (G.Δ + 1),
      ∀ u ∈ S, ∀ v ∈ S, G.graph.Adj u v → f u ≠ f v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert a S ha ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨x, hx⟩ : ∃ x, x ∉ (G.graph.neighborFinset a).image f := by
        by_contra! h
        have h1 : (univ : Finset (Fin (G.Δ + 1))) ⊆ (G.graph.neighborFinset a).image f :=
          fun x _ => h x
        have h2 := (card_le_card h1).trans card_image_le
        have h3 := G.le_Δ a
        rw [card_univ, Fintype.card_fin, G.graph.card_neighborFinset_eq_degree] at h2
        omega
      have hx' : ∀ v, G.graph.Adj a v → f v ≠ x := fun v hv h =>
        hx (mem_image.2 ⟨v, by simpa using hv, h⟩)
      refine ⟨Function.update f a x, fun u hu v hv huv => ?_⟩
      rcases mem_insert.1 hu with rfl | hu₁ <;> rcases mem_insert.1 hv with rfl | hv₁
      · exact absurd huv (G.graph.irrefl)
      · rw [Function.update_self, Function.update_of_ne huv.ne']
        exact (hx' v huv).symm
      · rw [Function.update_self, Function.update_of_ne huv.ne]
        exact hx' u huv.symm
      · rw [Function.update_of_ne (by rintro rfl; exact ha hu₁),
          Function.update_of_ne (by rintro rfl; exact ha hv₁)]
        exact hf u hu₁ v hv₁ huv
  obtain ⟨f, hf⟩ := key univ
  exact ⟨SimpleGraph.Coloring.mk f fun {u v} h => hf u (mem_univ _) v (mem_univ _) h⟩

/-! ### Laws with the order -/

/-- Color an independent set with one color, and every other vertex with its own. -/
theorem χ_add_card_le {S : Finset G.V} (hS : G.graph.IsIndepSet (S : Set G.V)) :
    G.χ + S.card ≤ G.n + 1 := by
  classical
  have hc : G.graph.Colorable (Fintype.card (Option {v // v ∉ S})) := by
    refine (SimpleGraph.Coloring.mk (α := Option {v // v ∉ S})
      (fun v => if h : v ∈ S then none else some ⟨v, h⟩) ?_).colorable
    intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
    · exact hS hu hv huv.ne huv
    · exact huv.ne
  have h := G.colorable_iff.1 hc
  rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe] at h
  have := card_le_univ S
  simp only [n] at *
  omega

theorem α_add_χ_le : G.α + G.χ ≤ G.n + 1 := by
  obtain ⟨S, hS, hc⟩ := G.exists_indep
  have := G.χ_add_card_le hS
  omega

theorem α_add_δ_le : G.α + G.δ ≤ G.n := by
  classical
  obtain ⟨S, hS, hc⟩ := G.exists_indep
  have hpos : 0 < S.card := by have := G.one_le_c; have := G.c_le_γ; have := G.γ_le_α; omega
  obtain ⟨v, hv⟩ := card_pos.1 hpos
  have hd : Disjoint S (G.graph.neighborFinset v) := by
    rw [disjoint_left]
    intro u hu huv
    have huv' : G.graph.Adj v u := by simpa using huv
    exact hS hv hu huv'.ne huv'
  have h1 := card_le_univ (S ∪ G.graph.neighborFinset v)
  rw [card_union_of_disjoint hd, G.graph.card_neighborFinset_eq_degree] at h1
  have := G.δ_le v
  simp only [n]
  omega

theorem γ_add_Δ_le : G.γ + G.Δ ≤ G.n := by
  classical
  obtain ⟨v, hv⟩ := G.exists_Δ
  have h1 : IsDominating G.graph (G.graph.neighborFinset v)ᶜ := by
    intro u
    by_cases h : G.graph.Adj v u
    · exact Or.inr ⟨v, by simp, h⟩
    · exact Or.inl (by simpa using h)
  have h2 := domNum_le h1
  rw [card_compl, G.graph.card_neighborFinset_eq_degree, hv] at h2
  have := G.Δ_lt_n
  simp only [n, γ] at *
  omega

/-! ### Laws with the matching number -/

theorem α_add_ν_le : G.α + G.ν ≤ G.n := by
  classical
  obtain ⟨S, hS, hc⟩ := G.exists_indep
  have := matchNum_le_of_cover (G := G.graph) Sᶜ ∅ (fun u v huv => by
    by_contra! h
    simp only [mem_compl, not_not] at h
    exact hS h.1 h.2.1 huv.ne huv)
  rw [card_compl] at this
  have h2 := card_le_univ S
  simp only [n, ν, card_empty] at *
  omega

/-- The vertices outside a largest matching. -/
theorem exists_uncovered : ∃ S : Finset G.V,
    G.graph.IsIndepSet (S : Set G.V) ∧ S.card + 2 * G.ν = G.n := by
  classical
  obtain ⟨F, hF, hc⟩ := exists_matchNum G.graph
  refine ⟨(covered F)ᶜ, ?_, ?_⟩
  · intro u hu v hv _
    exact hF.not_adj_of_max hc (by simpa using hu) (by simpa using hv)
  · have h1 := card_compl_add_card (covered F)
    rw [hF.card_covered, hc] at h1
    exact h1

theorem n_le_α_add : G.n ≤ G.α + 2 * G.ν := by
  obtain ⟨S, hS, hc⟩ := G.exists_uncovered
  have := indep_le hS
  omega

theorem χ_le_two_mul_ν : G.χ ≤ 2 * G.ν + 1 := by
  obtain ⟨S, hS, hc⟩ := G.exists_uncovered
  have := G.χ_add_card_le hS
  omega

theorem ω_eq_one (h : G.ω = 1) : G.Δ = 0 := by
  classical
  obtain ⟨v, hv⟩ := G.exists_Δ
  by_contra hne
  obtain ⟨u, hu⟩ := (G.graph.degree_pos_iff_exists_adj v).1 (by omega)
  have := clique_le (G := G) (S := {v, u}) (by
    simpa [SimpleGraph.isClique_pair] using fun _ => hu)
  rw [card_pair hu.ne] at this
  omega

theorem ν_eq_zero (h : G.ν = 0) : G.Δ = 0 := by
  classical
  obtain ⟨v, hv⟩ := G.exists_Δ
  by_contra hne
  obtain ⟨u, hu⟩ := (G.graph.degree_pos_iff_exists_adj v).1 (by omega)
  have := le_matchNum_of_injective (G := G.graph) (ι := Unit) (fun _ => v) (fun _ => u)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (fun _ _ => hu.ne) (fun _ => hu)
  simp only [ν, Fintype.card_unit] at *
  omega

theorem c_eq_n (h : G.Δ = 0) : G.c = G.n := by
  classical
  have hbot : ∀ u v, ¬G.graph.Adj u v := by
    intro u v huv
    have := (G.graph.degree_pos_iff_exists_adj u).2 ⟨v, huv⟩
    have := G.le_Δ u
    omega
  have hinj : Function.Injective G.graph.connectedComponentMk := by
    intro u v huv
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact huv
    cases p with
    | nil => rfl
    | cons h _ => exact absurd h (hbot _ _)
  have := Nat.card_le_card_of_injective _ hinj
  have h1 := G.c_le_γ
  have h2 := G.γ_add_Δ_le
  simp only [c, n, Nat.card_eq_fintype_card (α := G.V)] at *
  omega

/-- Two vertices outside a largest matching have together at most two neighbors on each of its
edges. -/
theorem δ_le_ν_or : G.δ ≤ G.ν ∨ G.n ≤ 2 * G.ν + 1 := by
  classical
  obtain ⟨F, hF, hc⟩ := exists_matchNum G.graph
  by_contra! hcon
  have h1 := card_compl_add_card (covered F)
  rw [hF.card_covered, hc] at h1
  have h2 : 1 < (covered F)ᶜ.card := by simp only [n, ν] at hcon; omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 h2
  rw [mem_compl] at hu hv
  have hdeg : ∀ w, w ∉ covered F →
      G.graph.degree w = ∑ e ∈ F, (G.graph.neighborFinset w ∩ e.toFinset).card := by
    intro w hw
    rw [← card_biUnion, ← G.graph.card_neighborFinset_eq_degree, ← inter_biUnion]
    · congr 1
      symm
      rw [inter_eq_left]
      intro x hx
      by_contra hx'
      exact hF.not_adj_of_max hc hw hx' (by simpa using hx)
    · intro e he f hf hne
      exact (hF.pairwise he hf hne).mono inter_subset_right inter_subset_right
  have hsum : G.graph.degree u + G.graph.degree v ≤ F.card * 2 := by
    rw [hdeg u hu, hdeg v hv, ← sum_add_distrib]
    refine sum_le_card_nsmul _ _ _ fun e he => ?_
    induction e with | _ x y
    have hxy : x ≠ y := (hF.1 he : G.graph.Adj x y).ne
    have n1 := hF.no_augment hc hu hv huv he
    have n2 := hF.no_augment hc hv hu huv.symm he
    have cnt : ∀ w, (G.graph.neighborFinset w ∩ (s(x, y)).toFinset).card =
        (if G.graph.Adj w x then 1 else 0) + (if G.graph.Adj w y then 1 else 0) := by
      intro w
      have : G.graph.neighborFinset w ∩ (s(x, y)).toFinset =
          ({x, y} : Finset G.V).filter (G.graph.Adj w) := by
        ext z; simp [Sym2.toFinset_mk_eq, and_comm]
      rw [this, card_filter, sum_pair hxy]
    rw [cnt, cnt]
    split_ifs <;> simp_all
  have := G.δ_le u
  have := G.δ_le v
  simp only [ν] at hcon
  omega

end Impossible.FinGraph
