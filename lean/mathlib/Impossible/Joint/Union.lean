module

public import Impossible.Joint.Tools
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Finset.Sum

/-!
# Disjoint unions

Under disjoint union the order, the number of components, `α`, `γ` and `ν` add up, `Δ`, `ω` and `χ`
take the maximum, and `δ` takes the minimum.
-/

@[expose] public section

namespace Impossible

open Finset SimpleGraph

/-- The ends of the edges of a largest matching. -/
theorem exists_matchNum_ends {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ f g : Fin (matchNum G) → V, Function.Injective f ∧ Function.Injective g ∧
      (∀ i j, f i ≠ g j) ∧ ∀ i, G.Adj (f i) (g i) := by
  obtain ⟨F, hF, hc⟩ := exists_matchNum G
  let e : Fin (matchNum G) ≃ F := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  have hrep : ∀ s : Sym2 V, ∃ p : V × V, s = s(p.1, p.2) := fun s => by
    induction s with | _ x y => exact ⟨(x, y), rfl⟩
  choose p hp using hrep
  have hadj : ∀ i, G.Adj (p (e i)).1 (p (e i)).2 := fun i => by
    have := hF.1 (e i).2
    rw [hp (e i).1] at this
    exact this
  have key : ∀ i j v, v ∈ (e i).1 → v ∈ (e j).1 → i = j := fun i j v h1 h2 => by
    by_contra hne
    exact hF.2 _ (e i).2 _ (e j).2 (fun h => hne (e.injective (Subtype.ext h))) v h1 h2
  have mem : ∀ (s : Sym2 V) (q : V × V), s = s(q.1, q.2) → q.1 ∈ s ∧ q.2 ∈ s := by
    rintro _ q rfl
    simp
  have m1 : ∀ i, (p (e i)).1 ∈ (e i).1 := fun i => (mem _ _ (hp _)).1
  have m2 : ∀ i, (p (e i)).2 ∈ (e i).1 := fun i => (mem _ _ (hp _)).2
  refine ⟨fun i => (p (e i)).1, fun i => (p (e i)).2, ?_, ?_, ?_, hadj⟩
  · intro i j h
    replace h : (p (e i)).1 = (p (e j)).1 := h
    exact key i j _ (m1 i) (h ▸ m1 j)
  · intro i j h
    replace h : (p (e i)).2 = (p (e j)).2 := h
    exact key i j _ (m2 i) (h ▸ m2 j)
  · intro i j h
    replace h : (p (e i)).1 = (p (e j)).2 := h
    have := key i j _ (m1 i) (h ▸ m2 j)
    subst this
    exact (hadj i).ne h

namespace FinGraph

/-- The disjoint union. -/
abbrev union (G H : FinGraph) : FinGraph where
  V := G.V ⊕ H.V
  graph := G.graph ⊕g H.graph

variable (G H : FinGraph)

theorem union_n : (G.union H).n = G.n + H.n := Fintype.card_sum

theorem reachable_union {x y : G.V ⊕ H.V} (h : (G.graph ⊕g H.graph).Reachable x y) :
    Sum.elim (fun u => ∃ v, y = .inl v ∧ G.graph.Reachable u v)
      (fun u => ∃ v, y = .inr v ∧ H.graph.Reachable u v) x := by
  obtain ⟨p⟩ := h
  induction p with
  | @nil u => rcases u with u | u <;> exact ⟨u, rfl, .refl _⟩
  | @cons u v w huv _ ih =>
    rcases u with u | u <;> rcases v with v | v
    · obtain ⟨z, hz, hr⟩ := ih
      exact ⟨z, hz, (show G.graph.Adj u v from huv).reachable.trans hr⟩
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)
    · obtain ⟨z, hz, hr⟩ := ih
      exact ⟨z, hz, (show H.graph.Adj u v from huv).reachable.trans hr⟩

theorem union_c : (G.union H).c = G.c + H.c := by
  rw [c, c, c, ← Nat.card_sum]
  refine (Nat.card_congr (Equiv.ofBijective (Sum.elim
    (ConnectedComponent.map (Embedding.sumInl (G := G.graph) (H := H.graph)).toHom)
    (ConnectedComponent.map (Embedding.sumInr (G := G.graph) (H := H.graph)).toHom)) ⟨?_, ?_⟩)).symm
  · rintro (C | C) (D | D) h <;> induction C using ConnectedComponent.ind with | _ u <;>
      induction D using ConnectedComponent.ind with | _ v <;>
      obtain ⟨w, hw, hr⟩ := reachable_union G H (ConnectedComponent.exact h)
    · cases hw
      exact congrArg _ (ConnectedComponent.sound hr)
    · cases hw
    · cases hw
    · cases hw
      exact congrArg _ (ConnectedComponent.sound hr)
  · intro C
    induction C using ConnectedComponent.ind with | _ u
    rcases u with u | u
    · exact ⟨.inl (G.graph.connectedComponentMk u), rfl⟩
    · exact ⟨.inr (H.graph.connectedComponentMk u), rfl⟩

theorem union_degree_inl (v : G.V)
    [Fintype ((G.union H).graph.neighborSet (Sum.inl v : G.V ⊕ H.V))]
    [Fintype (G.graph.neighborSet v)] :
    (G.union H).graph.degree (Sum.inl v : G.V ⊕ H.V) = G.graph.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  symm
  refine card_bij (fun u _ => (Sum.inl u : G.V ⊕ H.V)) ?_ (fun _ _ _ _ h => Sum.inl_injective h) ?_
  · intro u hu
    rw [mem_neighborFinset] at hu ⊢
    exact hu
  · rintro (u | u) hu <;> rw [mem_neighborFinset] at hu
    · exact ⟨u, by rw [mem_neighborFinset]; exact hu, rfl⟩
    · exact absurd hu (not_adj_sum_inl_inr _ _)

theorem union_degree_inr (v : H.V)
    [Fintype ((G.union H).graph.neighborSet (Sum.inr v : G.V ⊕ H.V))]
    [Fintype (H.graph.neighborSet v)] :
    (G.union H).graph.degree (Sum.inr v : G.V ⊕ H.V) = H.graph.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  symm
  refine card_bij (fun u _ => (Sum.inr u : G.V ⊕ H.V)) ?_ (fun _ _ _ _ h => Sum.inr_injective h) ?_
  · intro u hu
    rw [mem_neighborFinset] at hu ⊢
    exact hu
  · rintro (u | u) hu <;> rw [mem_neighborFinset] at hu
    · exact absurd hu.symm (not_adj_sum_inl_inr _ _)
    · exact ⟨u, by rw [mem_neighborFinset]; exact hu, rfl⟩

theorem union_δ : (G.union H).δ = min G.δ H.δ := by
  classical
  apply le_antisymm
  · obtain ⟨u, hu⟩ := G.exists_δ
    obtain ⟨v, hv⟩ := H.exists_δ
    have h1 := (G.union H).δ_le (Sum.inl u : G.V ⊕ H.V)
    have h2 := (G.union H).δ_le (Sum.inr v : G.V ⊕ H.V)
    rw [union_degree_inl, hu] at h1
    rw [union_degree_inr, hv] at h2
    exact le_min h1 h2
  · obtain ⟨u | u, hu⟩ := (G.union H).exists_δ <;> rw [← hu]
    · rw [union_degree_inl]
      exact (min_le_left _ _).trans (G.δ_le u)
    · rw [union_degree_inr]
      exact (min_le_right _ _).trans (H.δ_le u)

theorem union_Δ : (G.union H).Δ = max G.Δ H.Δ := by
  classical
  apply le_antisymm
  · obtain ⟨u | u, hu⟩ := (G.union H).exists_Δ <;> rw [← hu]
    · rw [union_degree_inl]
      exact (G.le_Δ u).trans (le_max_left _ _)
    · rw [union_degree_inr]
      exact (H.le_Δ u).trans (le_max_right _ _)
  · obtain ⟨u, hu⟩ := G.exists_Δ
    obtain ⟨v, hv⟩ := H.exists_Δ
    have h1 := (G.union H).le_Δ (Sum.inl u : G.V ⊕ H.V)
    have h2 := (G.union H).le_Δ (Sum.inr v : G.V ⊕ H.V)
    rw [union_degree_inl, hu] at h1
    rw [union_degree_inr, hv] at h2
    exact max_le h1 h2

theorem union_χ : (G.union H).χ = max G.χ H.χ := by
  apply le_antisymm
  · exact (G.union H).colorable_iff.1 (colorable_sum.2
      ⟨G.colorable_iff.2 (le_max_left _ _), H.colorable_iff.2 (le_max_right _ _)⟩)
  · have := colorable_sum.1 ((G.union H).colorable_iff.2 le_rfl)
    exact max_le (G.colorable_iff.1 this.1) (H.colorable_iff.1 this.2)

theorem union_ω : (G.union H).ω = max G.ω H.ω := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := (G.union H).graph.exists_isNClique_cliqueNum
    have hsplit : S.toLeft = ∅ ∨ S.toRight = ∅ := by
      by_contra! h
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
      exact not_adj_sum_inl_inr u v
        (hS (mem_coe.2 (mem_toLeft.1 hu)) (mem_coe.2 (mem_toRight.1 hv)) (by simp))
    have h1 : S.toLeft.card ≤ G.ω := clique_le fun u hu v hv huv =>
      hS (mem_coe.2 (mem_toLeft.1 (mem_coe.1 hu))) (mem_coe.2 (mem_toLeft.1 (mem_coe.1 hv)))
        (by simpa using huv)
    have h2 : S.toRight.card ≤ H.ω := clique_le fun u hu v hv huv =>
      hS (mem_coe.2 (mem_toRight.1 (mem_coe.1 hu))) (mem_coe.2 (mem_toRight.1 (mem_coe.1 hv)))
        (by simpa using huv)
    have h3 := card_toLeft_add_card_toRight (u := S)
    have h4 : S.card = (G.union H).ω := hc
    rcases hsplit with h | h <;> rw [h, card_empty] at h3 <;> omega
  · obtain ⟨S, hS, hc⟩ := G.graph.exists_isNClique_cliqueNum
    obtain ⟨T, hT, hd⟩ := H.graph.exists_isNClique_cliqueNum
    refine max_le ?_ ?_
    · rw [ω, ← hc, ← card_map Function.Embedding.inl]
      refine clique_le (G := G.union H) ?_
      rintro _ hu' _ hv' huv
      obtain ⟨u, hu, rfl⟩ := mem_map.1 (mem_coe.1 hu')
      obtain ⟨v, hv, rfl⟩ := mem_map.1 (mem_coe.1 hv')
      exact hS hu hv fun h => huv (by rw [h])
    · rw [ω, ← hd, ← card_map Function.Embedding.inr]
      refine clique_le (G := G.union H) ?_
      rintro _ hu' _ hv' huv
      obtain ⟨u, hu, rfl⟩ := mem_map.1 (mem_coe.1 hu')
      obtain ⟨v, hv, rfl⟩ := mem_map.1 (mem_coe.1 hv')
      exact hT hu hv fun h => huv (by rw [h])

theorem union_α : (G.union H).α = G.α + H.α := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := (G.union H).exists_indep
    rw [← hc]
    refine (card_toLeft_add_card_toRight (u := S)).symm.trans_le (Nat.add_le_add ?_ ?_)
    · exact indep_le fun u hu v hv huv h =>
        hS (mem_coe.2 (mem_toLeft.1 (mem_coe.1 hu))) (mem_coe.2 (mem_toLeft.1 (mem_coe.1 hv)))
          (by simpa using huv) h
    · exact indep_le fun u hu v hv huv h =>
        hS (mem_coe.2 (mem_toRight.1 (mem_coe.1 hu))) (mem_coe.2 (mem_toRight.1 (mem_coe.1 hv)))
          (by simpa using huv) h
  · obtain ⟨S, hS, hc⟩ := G.exists_indep
    obtain ⟨T, hT, hd⟩ := H.exists_indep
    rw [← hc, ← hd, ← card_disjSum]
    refine indep_le (G := G.union H) ?_
    rintro (u | u) hu (v | v) hv huv h
    · exact hS (by simpa using hu) (by simpa using hv) (fun h' => huv (by rw [h'])) h
    · exact not_adj_sum_inl_inr _ _ h
    · exact not_adj_sum_inl_inr _ _ h.symm
    · exact hT (by simpa using hu) (by simpa using hv) (fun h' => huv (by rw [h'])) h

theorem union_γ : (G.union H).γ = G.γ + H.γ := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := exists_domNum G.graph
    obtain ⟨T, hT, hd⟩ := exists_domNum H.graph
    rw [show G.γ = S.card from hc.symm, show H.γ = T.card from hd.symm, ← card_disjSum]
    refine γ_le (G := G.union H) _ ?_
    rintro (v | v)
    · rcases hS v with h | ⟨u, hu, huv⟩
      · exact Or.inl (inl_mem_disjSum.2 h)
      · exact Or.inr ⟨.inl u, inl_mem_disjSum.2 hu, huv⟩
    · rcases hT v with h | ⟨u, hu, huv⟩
      · exact Or.inl (inr_mem_disjSum.2 h)
      · exact Or.inr ⟨.inr u, inr_mem_disjSum.2 hu, huv⟩
  · obtain ⟨S, hS, hc⟩ := exists_domNum (G.union H).graph
    have hc' : S.card = (G.union H).γ := hc
    rw [← hc', ← card_toLeft_add_card_toRight (u := S)]
    refine Nat.add_le_add (γ_le (G := G) _ fun v => ?_) (γ_le (G := H) _ fun v => ?_)
    · rcases hS (.inl v) with h | ⟨u | u, hu, huv⟩
      · exact Or.inl (mem_toLeft.2 h)
      · exact Or.inr ⟨u, mem_toLeft.2 hu, huv⟩
      · exact absurd huv.symm (not_adj_sum_inl_inr _ _)
    · rcases hS (.inr v) with h | ⟨u | u, hu, huv⟩
      · exact Or.inl (mem_toRight.2 h)
      · exact absurd huv (not_adj_sum_inl_inr _ _)
      · exact Or.inr ⟨u, mem_toRight.2 hu, huv⟩

theorem union_ν : (G.union H).ν = G.ν + H.ν := by
  classical
  apply le_antisymm
  · obtain ⟨f, g, hf, hg, hfg, h⟩ := exists_matchNum_ends (G.union H).graph
    have hL : ∀ i : {i // (f i).isLeft}, ∃ p : G.V × G.V,
        f i = .inl p.1 ∧ g i = .inl p.2 ∧ G.graph.Adj p.1 p.2 := by
      rintro ⟨i, hi⟩
      have hi' := h i
      cases h1 : f i with
      | inr u => simp [h1] at hi
      | inl u => cases h2 : g i with
        | inl v => exact ⟨(u, v), rfl, rfl, by rw [h1, h2] at hi'; exact hi'⟩
        | inr v => rw [h1, h2] at hi'; exact absurd hi' (not_adj_sum_inl_inr _ _)
    have hR : ∀ i : {i // ¬(f i).isLeft}, ∃ p : H.V × H.V,
        f i = .inr p.1 ∧ g i = .inr p.2 ∧ H.graph.Adj p.1 p.2 := by
      rintro ⟨i, hi⟩
      have hi' := h i
      cases h1 : f i with
      | inl u => simp [h1] at hi
      | inr u => cases h2 : g i with
        | inr v => exact ⟨(u, v), rfl, rfl, by rw [h1, h2] at hi'; exact hi'⟩
        | inl v => rw [h1, h2] at hi'; exact absurd hi'.symm (not_adj_sum_inl_inr _ _)
    choose p hp1 hp2 hp using hL
    choose q hq1 hq2 hq using hR
    have h1 : Fintype.card {i // (f i).isLeft} ≤ G.ν :=
      le_matchNum_of_injective (fun i => (p i).1) (fun i => (p i).2)
        (fun i j hij => Subtype.ext (hf (by rw [hp1, hp1]; exact congrArg _ hij)))
        (fun i j hij => Subtype.ext (hg (by rw [hp2, hp2]; exact congrArg _ hij)))
        (fun i j hij => hfg i j (by rw [hp1, hp2]; exact congrArg _ hij)) hp
    have h2 : Fintype.card {i // ¬(f i).isLeft} ≤ H.ν :=
      le_matchNum_of_injective (fun i => (q i).1) (fun i => (q i).2)
        (fun i j hij => Subtype.ext (hf (by rw [hq1, hq1]; exact congrArg _ hij)))
        (fun i j hij => Subtype.ext (hg (by rw [hq2, hq2]; exact congrArg _ hij)))
        (fun i j hij => hfg i j (by rw [hq1, hq2]; exact congrArg _ hij)) hq
    have h3 := Fintype.card_subtype_compl fun i => (f i).isLeft = true
    have h4 := Fintype.card_subtype_le fun i => (f i).isLeft = true
    rw [Fintype.card_fin] at h3 h4
    have h5 : matchNum (G.union H).graph = (G.union H).ν := rfl
    omega
  · obtain ⟨f, g, hf, hg, hfg, h⟩ := exists_matchNum_ends G.graph
    obtain ⟨f', g', hf', hg', hfg', h'⟩ := exists_matchNum_ends H.graph
    have := le_matchNum_of_injective (G := (G.union H).graph)
      (Sum.map f f') (Sum.map g g') (hf.sumMap hf') (hg.sumMap hg')
      (by
        rintro (i | i) (j | j) hij
        · exact hfg i j (Sum.inl_injective hij)
        · cases hij
        · cases hij
        · exact hfg' i j (Sum.inr_injective hij))
      (by
        rintro (i | i)
        · exact h i
        · exact h' i)
    rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this

end FinGraph

end Impossible
