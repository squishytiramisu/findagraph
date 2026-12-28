module

public import Impossible.Joint.MoreFacts
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Computing the parameters of a given graph

Each parameter is a smallest or largest size, so a set, a map or a coloring gives a bound. The
bounds here are stated for graphs on `0, …, n - 1` whose adjacency is given by a relation `r i j`
for `i < j`.
-/

@[expose] public section

namespace Impossible

open Finset

/-- The graph on `0, …, n - 1` in which `i < j` are adjacent when `r i j`. -/
def graphOn (n : ℕ) (r : ℕ → ℕ → Prop) : SimpleGraph (Fin n) where
  Adj i j := (i.1 < j.1 ∧ r i j) ∨ (j.1 < i.1 ∧ r j i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact absurd h.1 (lt_irrefl _)⟩

/-- `graphOn` as a `FinGraph`. -/
def onFin (n : ℕ) (hn : 0 < n) (r : ℕ → ℕ → Prop) : FinGraph :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  { V := Fin n, graph := graphOn n r }

namespace FinGraph

variable {G : FinGraph}

theorem c_eq_one (x : G.V) (h : ∀ v, v = x ∨ G.graph.Adj x v ∨
    ∃ u, G.graph.Adj x u ∧ G.graph.Adj u v) : G.c = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun C D => ?_⟩, ⟨G.graph.connectedComponentMk x⟩⟩
  have key : ∀ v, G.graph.Reachable x v := by
    intro v
    rcases h v with rfl | h | ⟨u, h1, h2⟩
    · exact .refl _
    · exact h.reachable
    · exact h1.reachable.trans h2.reachable
  induction C using SimpleGraph.ConnectedComponent.ind with | _ v
  induction D using SimpleGraph.ConnectedComponent.ind with | _ w
  exact SimpleGraph.ConnectedComponent.sound ((key v).symm.trans (key w))

theorem γ_eq_one (x : G.V) (h : ∀ v, v = x ∨ G.graph.Adj x v) : G.γ = 1 := by
  have h1 : G.γ ≤ ({x} : Finset G.V).card := domNum_le fun v => by simpa using h v
  have := G.one_le_c
  have := G.c_le_γ
  rw [card_singleton] at h1
  omega

theorem γ_le (S : Finset G.V) (h : ∀ v, v ∈ S ∨ ∃ u ∈ S, G.graph.Adj u v) : G.γ ≤ S.card :=
  domNum_le h

/-- Vertices `x i` whose closed neighborhoods are told apart by `φ`. -/
theorem le_γ {k : ℕ} (x : Fin k → G.V) (φ : G.V → ℕ)
    (h : ∀ i u, u = x i ∨ G.graph.Adj u (x i) → φ u = i.1) : k ≤ G.γ := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_domNum G.graph
  have : ∀ i : Fin k, ∃ u ∈ S, φ u = i.1 := by
    intro i
    rcases hS (x i) with h' | ⟨u, hu, hux⟩
    · exact ⟨_, h', h i _ (Or.inl rfl)⟩
    · exact ⟨u, hu, h i _ (Or.inr hux)⟩
  choose f hf hφ using this
  have h1 := card_le_card_of_injOn (s := univ) (t := S) f (fun i _ => hf i) fun i _ j _ hij =>
    Fin.ext ((hφ i).symm.trans ((congrArg φ hij).trans (hφ j)))
  rw [card_univ, Fintype.card_fin, hc] at h1
  exact h1

/-- A graph covered by `k` cliques has `α ≤ k`. -/
theorem α_le {k : ℕ} (f : G.V → ℕ) (hf : ∀ v, f v < k)
    (h : ∀ u v, f u = f v → u ≠ v → G.graph.Adj u v) : G.α ≤ k := by
  obtain ⟨S, hS, hc⟩ := G.exists_indep
  rw [← hc, ← card_range k]
  refine card_le_card_of_injOn f (fun v _ => by simpa using hf v) fun u hu v hv huv => ?_
  by_contra hne
  exact hS hu hv hne (h u v huv hne)

theorem χ_le_of {k : ℕ} (f : G.V → ℕ) (hf : ∀ v, f v < k)
    (h : ∀ u v, G.graph.Adj u v → f u ≠ f v) : G.χ ≤ k :=
  G.colorable_iff.1 ⟨SimpleGraph.Coloring.mk (fun v => (⟨f v, hf v⟩ : Fin k)) fun {u v} huv h' =>
    h u v huv (by simpa using h')⟩

theorem le_ω {k : ℕ} (f : Fin k → G.V) (h : ∀ i j, i.1 < j.1 → G.graph.Adj (f i) (f j)) :
    k ≤ G.ω := by
  classical
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with h' | h' | h'
    · exact absurd hij (h i j h').ne
    · exact Fin.ext h'
    · exact absurd hij.symm (h j i h').ne
  have := clique_le (G := G) (S := univ.image f) (by
    intro u hu v hv huv
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    rcases lt_trichotomy i.1 j.1 with h' | h' | h'
    · exact h i j h'
    · exact absurd (congrArg f (Fin.ext h')) huv
    · exact (h j i h').symm)
  rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this

theorem le_α {k : ℕ} (f : Fin k → G.V) (hinj : Function.Injective f)
    (h : ∀ i j, ¬G.graph.Adj (f i) (f j)) : k ≤ G.α := by
  classical
  have := indep_le (G := G) (S := univ.image f) (by
    intro u hu v hv _
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    exact h i j)
  rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this

theorem le_ν {k : ℕ} (f g : Fin k → G.V) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ i j, f i ≠ g j) (h : ∀ i, G.graph.Adj (f i) (g i)) : k ≤ G.ν := by
  have := le_matchNum_of_injective f g hf hg hfg h
  rwa [Fintype.card_fin] at this

/-! ### Degrees and matchings on `0, …, n - 1` -/

section onFin

variable {n : ℕ} {hn : 0 < n} {r : ℕ → ℕ → Prop}

/-- Adjacency in `onFin`, on numbers. -/
abbrev NumAdj (r : ℕ → ℕ → Prop) (i j : ℕ) : Prop := (i < j ∧ r i j) ∨ (j < i ∧ r j i)

/-- The vertex `i` of `onFin`. -/
def vtx (i : ℕ) (h : i < n) : (onFin n hn r).V := (⟨i, h⟩ : Fin n)

/-- The number of a vertex of `onFin`. -/
def num (v : (onFin n hn r).V) : ℕ := Fin.val (show Fin n from v)

theorem num_lt (v : (onFin n hn r).V) : num v < n := Fin.is_lt (show Fin n from v)

@[simp] theorem num_vtx {i : ℕ} (h : i < n) : num (vtx (hn := hn) (r := r) i h) = i := rfl

theorem num_inj {u v : (onFin n hn r).V} (h : num u = num v) : u = v :=
  Fin.ext (a := (show Fin n from u)) (b := (show Fin n from v)) h

theorem onFin_adj {u v : (onFin n hn r).V} :
    (onFin n hn r).graph.Adj u v ↔ NumAdj r (num u) (num v) := Iff.rfl

theorem onFin_n : (onFin n hn r).n = n := Fintype.card_fin n

open Classical in
theorem onFin_degree (v : (onFin n hn r).V) (S : Finset ℕ)
    (h : ∀ j, j ∈ S ↔ j < n ∧ NumAdj r (num v) j) : (onFin n hn r).graph.degree v = S.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun u _ => num u) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact (h _).2 ⟨num_lt u, onFin_adj.1 hu⟩
  · intro u _ w _ huw
    exact num_inj huw
  · intro j hj
    obtain ⟨h1, h2⟩ := (h j).1 hj
    exact ⟨vtx j h1, by rw [SimpleGraph.mem_neighborFinset]; exact onFin_adj.2 h2, rfl⟩

open Classical in
theorem onFin_degree' (v : (onFin n hn r).V) : (onFin n hn r).graph.degree v =
    ((range n).filter fun j => NumAdj r (num v) j).card :=
  onFin_degree v _ (by simp)

theorem onFin_δ_le (v : ℕ) (hv : v < n) (S : Finset ℕ) (h : ∀ j, j < n → NumAdj r v j → j ∈ S) :
    (onFin n hn r).δ ≤ S.card := by
  classical
  refine ((onFin n hn r).δ_le (vtx v hv)).trans ?_
  rw [onFin_degree']
  refine card_le_card fun j hj => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hj
  exact h j (mem_range.1 h1) h2

theorem onFin_le_δ {k : ℕ} (S : ℕ → Finset ℕ) (hS : ∀ v, v < n → k ≤ (S v).card)
    (h : ∀ v, v < n → ∀ j ∈ S v, j < n ∧ NumAdj r v j) : k ≤ (onFin n hn r).δ := by
  classical
  obtain ⟨v, hv⟩ := (onFin n hn r).exists_δ
  rw [← hv, onFin_degree']
  refine (hS _ (num_lt v)).trans (card_le_card fun j hj => ?_)
  obtain ⟨h1, h2⟩ := h _ (num_lt v) j hj
  exact mem_filter.2 ⟨mem_range.2 h1, h2⟩

theorem onFin_Δ_le {k : ℕ} (S : ℕ → Finset ℕ) (hS : ∀ v, v < n → (S v).card ≤ k)
    (h : ∀ v, v < n → ∀ j, j < n → NumAdj r v j → j ∈ S v) : (onFin n hn r).Δ ≤ k := by
  classical
  obtain ⟨v, hv⟩ := (onFin n hn r).exists_Δ
  rw [← hv, onFin_degree']
  refine le_trans (card_le_card fun j hj => ?_) (hS _ (num_lt v))
  obtain ⟨h1, h2⟩ := mem_filter.1 hj
  exact h _ (num_lt v) j (mem_range.1 h1) h2

theorem onFin_le_Δ (v : ℕ) (hv : v < n) (S : Finset ℕ) (h : ∀ j ∈ S, j < n ∧ NumAdj r v j) :
    S.card ≤ (onFin n hn r).Δ := by
  classical
  refine le_trans ?_ ((onFin n hn r).le_Δ (vtx v hv))
  rw [onFin_degree']
  refine card_le_card fun j hj => ?_
  obtain ⟨h1, h2⟩ := h j hj
  exact mem_filter.2 ⟨mem_range.2 h1, h2⟩

theorem onFin_ν_le (A B : Finset ℕ)
    (h : ∀ i j, i < j → j < n → r i j → i ∈ A ∨ j ∈ A ∨ (i ∈ B ∧ j ∈ B)) :
    (onFin n hn r).ν ≤ A.card + B.card / 2 := by
  classical
  have hle : ∀ S : Finset ℕ,
      (univ.filter fun v : (onFin n hn r).V => num v ∈ S).card ≤ S.card := fun S =>
    card_le_card_of_injOn num (fun v hv => (mem_filter.1 hv).2) fun _ _ _ _ h => num_inj h
  refine (matchNum_le_of_cover (G := (onFin n hn r).graph)
    (univ.filter fun v => num v ∈ A) (univ.filter fun v => num v ∈ B) ?_).trans
    (Nat.add_le_add (hle A) (Nat.div_le_div_right (hle B)))
  intro u v huv
  simp only [mem_filter, mem_univ, true_and]
  rcases onFin_adj.1 huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h _ _ h1 (num_lt v) h2
  · rcases h _ _ h1 (num_lt u) h2 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)

/-- The edges `f i — g i` form a matching. -/
theorem le_onFin_ν {k : ℕ} (f g : ℕ → ℕ) (hf : ∀ i j, i < k → j < k → f i = f j → i = j)
    (hg : ∀ i j, i < k → j < k → g i = g j → i = j) (hfg : ∀ i j, i < k → j < k → f i ≠ g j)
    (h : ∀ i, i < k → f i < n ∧ g i < n ∧ NumAdj r (f i) (g i)) : k ≤ (onFin n hn r).ν := by
  refine le_ν (G := onFin n hn r) (fun i : Fin k => vtx (f i) (h i i.2).1)
    (fun i : Fin k => vtx (g i) (h i i.2).2.1) ?_ ?_ ?_ ?_
  · intro i j hij
    exact Fin.ext (hf i j i.2 j.2 (congrArg num hij))
  · intro i j hij
    exact Fin.ext (hg i j i.2 j.2 (congrArg num hij))
  · intro i j hij
    exact hfg i j i.2 j.2 (congrArg num hij)
  · intro i
    exact onFin_adj.2 (h i i.2).2.2

end onFin

end FinGraph

end Impossible
