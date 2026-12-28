module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

/-!
# Domination parameters

The definitions behind the impossibility theorems of this package, for finite simple graphs in
Mathlib's sense. Each parameter is the smallest or largest size of a set (or weight of a function)
with a stated property, exactly as in `docs/graph-parameters.md`.

Every "smallest" parameter `p` is `sInf` of a set of natural numbers. `sInf ∅ = 0`, so a parameter
whose set can be empty (only `connDomNum`, unless the graph is connected) must be used with a
hypothesis that rules this out.
-/

@[expose] public section

namespace Impossible

open Finset

variable {V : Type*} (G : SimpleGraph V)

/-- Every vertex is in `S` or has a neighbor in `S`. -/
def IsDominating (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- The domination number γ. -/
noncomputable def domNum : ℕ :=
  sInf {k | ∃ S : Finset V, IsDominating G S ∧ S.card = k}

/-- The independent domination number i: the least size of an independent dominating set. -/
noncomputable def indepDomNum : ℕ :=
  sInf {k | ∃ S : Finset V, IsDominating G S ∧ G.IsIndepSet (S : Set V) ∧ S.card = k}

/-- The connected domination number γ_c: the least size of a dominating set that induces a
connected subgraph. Meaningful for connected graphs. -/
noncomputable def connDomNum : ℕ :=
  sInf {k | ∃ S : Finset V, IsDominating G S ∧ (G.induce (S : Set V)).Connected ∧ S.card = k}

/-- A Roman dominating function: values 0, 1, 2, and every vertex of value 0 has a neighbor of
value 2. -/
structure IsRoman (f : V → ℕ) : Prop where
  le_two : ∀ v, f v ≤ 2
  defended : ∀ v, f v = 0 → ∃ u, G.Adj u v ∧ f u = 2

/-- The Roman domination number γ_R: the least total value of a Roman dominating function. -/
noncomputable def romanNum [Fintype V] : ℕ :=
  sInf {k | ∃ f : V → ℕ, IsRoman G f ∧ ∑ v, f v = k}

/-- The vertices observed from `S` in power domination: `S` and its neighbors, and then
repeatedly the only unobserved neighbor of an observed vertex. -/
inductive Observed (S : Finset V) : V → Prop
  | mem {v : V} : v ∈ S → Observed S v
  | adj {u v : V} : u ∈ S → G.Adj u v → Observed S v
  | force {u v : V} : Observed S u → G.Adj u v →
      (∀ w, G.Adj u w → w ≠ v → Observed S w) → Observed S v

/-- The power domination number γ_P: the least size of a set from which all vertices are
observed. -/
noncomputable def powerDomNum : ℕ :=
  sInf {k | ∃ S : Finset V, (∀ v, Observed G S v) ∧ S.card = k}

/-- `F` is a set of edges, and every edge of `G` is in `F` or shares an end with a member of `F`. -/
def IsEdgeDominating (F : Finset (Sym2 V)) : Prop :=
  (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ ∀ e ∈ G.edgeSet, ∃ f ∈ F, ∃ v, v ∈ e ∧ v ∈ f

/-- The edge domination number γ′: the least size of an edge dominating set. -/
noncomputable def edgeDomNum : ℕ :=
  sInf {k | ∃ F : Finset (Sym2 V), IsEdgeDominating G F ∧ F.card = k}

/-- `F` is a matching: a set of edges, no two of which share an end. -/
def IsMatchingSet (F : Finset (Sym2 V)) : Prop :=
  (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ∀ v, v ∈ e → v ∉ f

/-- `F` is an induced matching: a set of edges, and for two different members no end of one is
equal or adjacent to an end of the other. -/
def IsInducedMatching (F : Finset (Sym2 V)) : Prop :=
  (F : Set (Sym2 V)) ⊆ G.edgeSet ∧
    ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ∀ u ∈ e, ∀ v ∈ f, u ≠ v ∧ ¬G.Adj u v

/-- The induced matching number: the largest size of an induced matching. -/
noncomputable def inducedMatchingNum : ℕ :=
  sSup {k | ∃ F : Finset (Sym2 V), IsInducedMatching G F ∧ F.card = k}

/-- The feedback vertex set number: the least number of vertices whose removal leaves a forest. -/
noncomputable def feedbackNum : ℕ :=
  sInf {k | ∃ S : Finset V, (G.induce ((S : Set V)ᶜ)).IsAcyclic ∧ S.card = k}

/-! ## Using the definitions: a witness bounds the parameter, and a best witness exists -/

variable {G}

theorem domNum_le {S : Finset V} (h : IsDominating G S) : domNum G ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

theorem indepDomNum_le {S : Finset V} (h : IsDominating G S) (hi : G.IsIndepSet (S : Set V)) :
    indepDomNum G ≤ S.card :=
  Nat.sInf_le ⟨S, h, hi, rfl⟩

theorem connDomNum_le {S : Finset V} (h : IsDominating G S)
    (hc : (G.induce (S : Set V)).Connected) : connDomNum G ≤ S.card :=
  Nat.sInf_le ⟨S, h, hc, rfl⟩

theorem romanNum_le [Fintype V] {f : V → ℕ} (h : IsRoman G f) : romanNum G ≤ ∑ v, f v :=
  Nat.sInf_le ⟨f, h, rfl⟩

theorem powerDomNum_le {S : Finset V} (h : ∀ v, Observed G S v) : powerDomNum G ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

theorem edgeDomNum_le {F : Finset (Sym2 V)} (h : IsEdgeDominating G F) :
    edgeDomNum G ≤ F.card :=
  Nat.sInf_le ⟨F, h, rfl⟩

theorem feedbackNum_le {S : Finset V} (h : (G.induce ((S : Set V)ᶜ)).IsAcyclic) :
    feedbackNum G ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

theorem le_inducedMatchingNum [Fintype V] {F : Finset (Sym2 V)} (h : IsInducedMatching G F) :
    F.card ≤ inducedMatchingNum G :=
  le_csSup ⟨Fintype.card (Sym2 V), by rintro _ ⟨F, -, rfl⟩; exact F.card_le_univ⟩ ⟨F, h, rfl⟩

variable (G) [Fintype V]

theorem exists_domNum : ∃ S : Finset V, IsDominating G S ∧ S.card = domNum G :=
  Nat.sInf_mem (s := {k | ∃ S : Finset V, IsDominating G S ∧ S.card = k})
    ⟨_, univ, fun v => Or.inl (mem_univ v), rfl⟩

theorem exists_romanNum : ∃ f : V → ℕ, IsRoman G f ∧ ∑ v, f v = romanNum G :=
  Nat.sInf_mem (s := {k | ∃ f : V → ℕ, IsRoman G f ∧ ∑ v, f v = k})
    ⟨_, fun _ => 1, ⟨fun _ => by omega, fun _ h => by omega⟩, rfl⟩

theorem exists_powerDomNum :
    ∃ S : Finset V, (∀ v, Observed G S v) ∧ S.card = powerDomNum G :=
  Nat.sInf_mem (s := {k | ∃ S : Finset V, (∀ v, Observed G S v) ∧ S.card = k})
    ⟨_, univ, fun v => .mem (mem_univ v), rfl⟩

theorem exists_edgeDomNum :
    ∃ F : Finset (Sym2 V), IsEdgeDominating G F ∧ F.card = edgeDomNum G := by
  classical
  refine Nat.sInf_mem (s := {k | ∃ F : Finset (Sym2 V), IsEdgeDominating G F ∧ F.card = k})
    ⟨_, G.edgeFinset, ⟨by simp, fun e he => ⟨e, by simpa using he, ?_⟩⟩, rfl⟩
  induction e with
  | _ a b => exact ⟨a, by simp, by simp⟩

theorem exists_feedbackNum :
    ∃ S : Finset V, (G.induce ((S : Set V)ᶜ)).IsAcyclic ∧ S.card = feedbackNum G :=
  Nat.sInf_mem (s := {k | ∃ S : Finset V, (G.induce ((S : Set V)ᶜ)).IsAcyclic ∧ S.card = k})
    ⟨_, univ, by
      intro v
      exact absurd (mem_univ v.1) (by simpa using v.2), rfl⟩

theorem exists_inducedMatchingNum :
    ∃ F : Finset (Sym2 V), IsInducedMatching G F ∧ F.card = inducedMatchingNum G :=
  Nat.sSup_mem (s := {k | ∃ F : Finset (Sym2 V), IsInducedMatching G F ∧ F.card = k})
    ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    ⟨Fintype.card (Sym2 V), by rintro _ ⟨F, -, rfl⟩; exact F.card_le_univ⟩

end Impossible
