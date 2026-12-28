module

public import Impossible.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Nine parameters of a finite graph, side by side

`FinGraph` is a finite simple graph with at least one vertex. The nine parameters are its order `n`,
number of components `c`, minimum and maximum degree `δ` and `Δ`, clique number `ω`, chromatic
number `χ`, independence number `α`, domination number `γ` and matching number `ν`.

`Joint/Pairs.lean` and `Joint/Triples.lean` say exactly which values of these parameters occur
together.
-/

@[expose] public section

namespace Impossible

open Finset

variable {V : Type*} (G : SimpleGraph V)

/-- The matching number ν: the largest size of a matching. -/
noncomputable def matchNum : ℕ :=
  sSup {k | ∃ F : Finset (Sym2 V), IsMatchingSet G F ∧ F.card = k}

theorem bddAbove_matchings [Fintype V] :
    BddAbove {k | ∃ F : Finset (Sym2 V), IsMatchingSet G F ∧ F.card = k} := by
  classical
  exact ⟨Fintype.card (Sym2 V), by rintro _ ⟨F, -, rfl⟩; exact card_le_univ F⟩

variable {G} in
theorem IsMatchingSet.card_le [Fintype V] {F : Finset (Sym2 V)} (h : IsMatchingSet G F) :
    F.card ≤ matchNum G :=
  le_csSup (bddAbove_matchings G) ⟨F, h, rfl⟩

theorem exists_matchNum [Fintype V] :
    ∃ F : Finset (Sym2 V), IsMatchingSet G F ∧ F.card = matchNum G :=
  Nat.sSup_mem (s := {k | ∃ F : Finset (Sym2 V), IsMatchingSet G F ∧ F.card = k})
    ⟨0, ∅, by simp [IsMatchingSet], rfl⟩ (bddAbove_matchings G)

/-- A finite simple graph with at least one vertex. -/
structure FinGraph where
  /-- The vertices. -/
  V : Type
  [fintype : Fintype V]
  [nonempty : Nonempty V]
  /-- The graph itself. -/
  graph : SimpleGraph V

namespace FinGraph

attribute [instance] FinGraph.fintype FinGraph.nonempty

variable (G : FinGraph)

/-- The order: the number of vertices. -/
def n : ℕ := Fintype.card G.V

/-- The number of connected components. -/
noncomputable def c : ℕ := Nat.card G.graph.ConnectedComponent

open Classical in
/-- The minimum degree. -/
noncomputable def δ : ℕ := G.graph.minDegree

open Classical in
/-- The maximum degree. -/
noncomputable def Δ : ℕ := G.graph.maxDegree

/-- The clique number. -/
noncomputable def ω : ℕ := G.graph.cliqueNum

/-- The chromatic number. -/
noncomputable def χ : ℕ := G.graph.chromaticNumber.toNat

/-- The independence number. -/
noncomputable def α : ℕ := G.graph.indepNum

/-- The domination number. -/
noncomputable def γ : ℕ := domNum G.graph

/-- The matching number. -/
noncomputable def ν : ℕ := matchNum G.graph

end FinGraph

end Impossible
