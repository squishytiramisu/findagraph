module

public import Impossible.Joint.Families

/-!
# Connected graphs with any clique number and any larger chromatic number

Zykov's construction (1949) takes `k` copies of a connected graph `H` with chromatic number `k`, and
one new vertex for each way to choose a vertex in every copy, joined to the chosen vertices. The
result needs one more color, and its largest clique does not grow.
-/

@[expose] public section

open Finset

namespace Impossible

namespace FinGraph

variable (H : FinGraph)

/-- Adjacency in Zykov's construction. -/
def zykovAdj (k : ℕ) : (Fin k × H.V) ⊕ (Fin k → H.V) → (Fin k × H.V) ⊕ (Fin k → H.V) → Prop
  | .inl p, .inl q => p.1 = q.1 ∧ H.graph.Adj p.2 q.2
  | .inl p, .inr f => f p.1 = p.2
  | .inr f, .inl p => f p.1 = p.2
  | .inr _, .inr _ => False

open Classical in
/-- Zykov's construction with `k` copies of `H`. -/
noncomputable def zykov (k : ℕ) : FinGraph where
  V := (Fin k × H.V) ⊕ (Fin k → H.V)
  graph :=
    { Adj := H.zykovAdj k
      symm := ⟨fun u v h => by
        rcases u with p | f <;> rcases v with q | g
        · exact ⟨h.1.symm, h.2.symm⟩
        · exact h
        · exact h
        · exact h⟩
      loopless := ⟨fun u h => by
        rcases u with p | f
        · exact H.graph.irrefl h.2
        · exact h⟩ }

variable {H} {k : ℕ}

theorem reachable_of_c (h : H.c = 1) (u v : H.V) : H.graph.Reachable u v := by
  have := (Nat.card_eq_one_iff_unique.1 h).1
  exact SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)

theorem zykov_c (hk : 1 ≤ k) (h : H.c = 1) : (H.zykov k).c = 1 := by
  have copy : ∀ (i : Fin k) (u v : H.V),
      (H.zykov k).graph.Reachable (Sum.inl (i, u)) (Sum.inl (i, v)) := fun i u v =>
    (reachable_of_c h u v).map
      (⟨fun w => Sum.inl (i, w), fun h' => ⟨rfl, h'⟩⟩ : H.graph →g (H.zykov k).graph)
  have choice : ∀ (f : Fin k → H.V) (i : Fin k),
      (H.zykov k).graph.Reachable (Sum.inr f) (Sum.inl (i, f i)) := fun f i =>
    SimpleGraph.Adj.reachable (show H.zykovAdj k (Sum.inr f) (Sum.inl (i, f i)) from rfl)
  let i₀ : Fin k := ⟨0, hk⟩
  let x : H.V := Classical.choice H.nonempty
  have key : ∀ v, (H.zykov k).graph.Reachable (Sum.inr fun _ => x) v := by
    rintro (⟨i, u⟩ | f)
    · exact (choice _ i).trans (copy i x u)
    · exact ((choice _ i₀).trans (copy i₀ x (f i₀))).trans (choice f i₀).symm
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun C D => ?_⟩,
    ⟨(H.zykov k).graph.connectedComponentMk (Sum.inr fun _ => x)⟩⟩
  induction C using SimpleGraph.ConnectedComponent.ind with | _ u
  induction D using SimpleGraph.ConnectedComponent.ind with | _ v
  exact SimpleGraph.ConnectedComponent.sound ((key u).symm.trans (key v))

theorem zykov_χ (hk : 1 ≤ k) (h : H.χ = k) : (H.zykov k).χ = k + 1 := by
  apply le_antisymm
  · obtain ⟨C⟩ := H.colorable_iff.2 h.le
    refine (colorable_iff _).1 ⟨SimpleGraph.Coloring.mk
      (fun v => Sum.elim (fun p : Fin k × H.V => (C p.2).castSucc) (fun _ => Fin.last k) v) ?_⟩
    rintro (⟨i, u⟩ | f) (⟨j, v⟩ | g) h'
    · exact fun e => C.valid h'.2 (Fin.castSucc_injective _ e)
    · exact (Fin.castSucc_lt_last _).ne
    · exact (Fin.castSucc_lt_last _).ne'
    · exact h'.elim
  · by_contra hlt
    obtain ⟨C⟩ := (colorable_iff _).2 (show (H.zykov k).χ ≤ k by omega)
    have key : ∀ i : Fin k, ∃ u : H.V, C (Sum.inl (i, u)) = i := by
      intro i
      by_contra hne
      push Not at hne
      let D : H.graph.Coloring {c : Fin k // c ≠ i} :=
        SimpleGraph.Coloring.mk (fun u => ⟨C (Sum.inl (i, u)), hne u⟩) fun {u v} huv e =>
          C.valid (show (H.zykov k).graph.Adj (Sum.inl (i, u)) (Sum.inl (i, v)) from ⟨rfl, huv⟩)
            (congrArg Subtype.val e)
      have := H.colorable_iff.1 D.colorable
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique] at this
      omega
    choose f hf using key
    exact C.valid (show (H.zykov k).graph.Adj (Sum.inl (C (Sum.inr f), f (C (Sum.inr f))))
      (Sum.inr f) from rfl) (hf _)

theorem zykov_ω (hk : 1 ≤ k) (h : 2 ≤ H.ω) : (H.zykov k).ω = H.ω := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS⟩ : ∃ S : Finset ((Fin k × H.V) ⊕ (Fin k → H.V)),
        (H.zykov k).graph.IsNClique (H.zykov k).graph.cliqueNum S :=
      (H.zykov k).graph.exists_isNClique_cliqueNum
    rw [show (H.zykov k).ω = S.card from hS.card_eq.symm]
    have hadj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.zykovAdj k u v := fun u hu v hv huv =>
      hS.isClique hu hv huv
    by_cases hf : ∃ f, Sum.inr f ∈ S
    · obtain ⟨f, hf⟩ := hf
      have h1 : (S.erase (Sum.inr f)).card ≤ 1 := by
        refine card_le_one.2 fun u hu v hv => ?_
        rw [mem_erase] at hu hv
        have h2 := hadj _ hu.2 _ hf hu.1
        have h3 := hadj _ hv.2 _ hf hv.1
        rcases u with ⟨i, u⟩ | g
        · rcases v with ⟨j, v⟩ | g
          · by_contra hne
            have h4 : i = j := (hadj _ hu.2 _ hv.2 hne).1
            subst h4
            exact hne (congrArg (fun w => Sum.inl (i, w)) (Eq.trans (Eq.symm h2) h3))
          · exact h3.elim
        · exact h2.elim
      rw [card_erase_of_mem hf] at h1
      omega
    · let p : (Fin k × H.V) ⊕ (Fin k → H.V) → H.V :=
        Sum.elim (fun q : Fin k × H.V => q.2) fun _ => Classical.choice H.nonempty
      have hp : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.graph.Adj (p u) (p v) := by
        intro u hu v hv huv
        rcases u with u | f
        · rcases v with v | f
          · exact (hadj _ hu _ hv huv).2
          · exact (hf ⟨f, hv⟩).elim
        · exact (hf ⟨f, hu⟩).elim
      have hinj : Set.InjOn p S := by
        intro u hu v hv huv
        by_contra hne
        exact (hp u hu v hv hne).ne huv
      rw [← card_image_of_injOn hinj]
      refine H.clique_le ?_
      intro u hu v hv huv
      simp only [coe_image, Set.mem_image, mem_coe] at hu hv
      obtain ⟨u, hu, rfl⟩ := hu
      obtain ⟨v, hv, rfl⟩ := hv
      exact hp u hu v hv fun e => huv (congrArg p e)
  · obtain ⟨S, hS⟩ := H.graph.exists_isNClique_cliqueNum
    let e : H.V ↪ (H.zykov k).V := ⟨fun w => Sum.inl (⟨0, hk⟩, w), fun u v h =>
      congrArg Prod.snd (Sum.inl_injective h)⟩
    rw [show H.ω = (S.map e).card from hS.card_eq.symm.trans (card_map e).symm]
    refine clique_le ?_
    intro u hu v hv huv
    simp only [coe_map, Set.mem_image, mem_coe] at hu hv
    obtain ⟨u, hu, rfl⟩ := hu
    obtain ⟨v, hv, rfl⟩ := hv
    exact ⟨rfl, hS.isClique hu hv fun e' => huv (congrArg e e')⟩

/-- A connected graph with any clique number `ω ≥ 2` and any chromatic number `χ ≥ ω`. -/
theorem exists_ω_χ {ω χ : ℕ} (hω : 2 ≤ ω) (h : ω ≤ χ) :
    ∃ G : FinGraph, G.c = 1 ∧ G.ω = ω ∧ G.χ = χ := by
  induction χ, h using Nat.le_induction with
  | base =>
    obtain ⟨G, -, h2, -, -, h5, h6, -⟩ :=
      has_multi (a := ω - 2) (b := 1) (c := 1) le_rfl le_rfl (Or.inr rfl)
    exact ⟨G, h2, by omega, by omega⟩
  | succ χ h ih =>
    obtain ⟨H, h1, h2, h3⟩ := ih
    exact ⟨H.zykov χ, zykov_c (by omega) h1, by rw [zykov_ω (by omega) (by omega), h2],
      zykov_χ (by omega) h3⟩

end FinGraph

end Impossible
