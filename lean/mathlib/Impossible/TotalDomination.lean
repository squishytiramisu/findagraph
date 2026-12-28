module

public import Impossible.Defs

/-!
# Total domination is at most domination plus induced matching

In a graph without isolated vertices the total domination number is at most the domination number
plus the induced matching number: `γ_t ≤ γ + im`.

Proof. Let `D` be a minimum dominating set and `S` the set of its members with no neighbor in `D`.
Take a largest set `F` of pairs `(s, w)` with `s ∈ S` and `w` a neighbor of `s`, such that for two
different pairs `(s, w)`, `(s', w')` neither `s` nor `w` is adjacent to `w'`. The edges `sw` form an
induced matching. Add all the vertices `w` to `D`, and replace each `d ∈ S` that is adjacent to no
such `w` by one of its neighbors. The result has at most `|D| + |F|` members. It is total
dominating: the only vertices in doubt are the neighbors `v` of a replaced `d`, and since `(d, v)`
cannot be added to `F`, such a `v` is adjacent to `s` or `w` for some `(s, w) ∈ F`.
-/

@[expose] public section

namespace Impossible

open Finset

variable {V : Type*} (G : SimpleGraph V)

/-- Every vertex, also a vertex of `S`, has a neighbor in `S`. -/
def IsTotalDominating (S : Finset V) : Prop :=
  ∀ v, ∃ u ∈ S, G.Adj u v

/-- The total domination number γ_t: the least size of a total dominating set. Meaningful for
graphs without isolated vertices. -/
noncomputable def totalDomNum : ℕ :=
  sInf {k | ∃ S : Finset V, IsTotalDominating G S ∧ S.card = k}

variable {G}

theorem totalDomNum_le {S : Finset V} (h : IsTotalDominating G S) : totalDomNum G ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

/-- `F` consists of edges `(s, w)` with `s ∈ D` isolated in `D`, and for two different members
neither end of one is adjacent to the second end of the other. -/
private def IsPairing (G : SimpleGraph V) (D : Finset V) (F : Finset (V × V)) : Prop :=
  (∀ p ∈ F, p.1 ∈ D ∧ (∀ u ∈ D, ¬G.Adj p.1 u) ∧ G.Adj p.1 p.2) ∧
    ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ¬G.Adj p.1 q.2 ∧ ¬G.Adj p.2 q.2

/-- The edges of a pairing form an induced matching. -/
private theorem IsPairing.card_le [Fintype V] {D : Finset V} {F : Finset (V × V)}
    (h : IsPairing G D F) : F.card ≤ inducedMatchingNum G := by
  classical
  obtain ⟨h1, h2⟩ := h
  have key : ∀ p ∈ F, ∀ q ∈ F, p ≠ q →
      ∀ u ∈ s(p.1, p.2), ∀ v ∈ s(q.1, q.2), u ≠ v ∧ ¬G.Adj u v := by
    intro p hp q hq hpq u hu v hv
    obtain ⟨hpD, hpi, hpa⟩ := h1 p hp
    obtain ⟨hqD, hqi, hqa⟩ := h1 q hq
    obtain ⟨n1, n2⟩ := h2 p hp q hq hpq
    obtain ⟨n3, -⟩ := h2 q hq p hp hpq.symm
    rw [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨fun e => n1 (e ▸ hqa), hpi _ hqD⟩
    · exact ⟨fun e => hqi _ hpD (e ▸ hqa), n1⟩
    · exact ⟨fun e => hpi _ hqD (e ▸ hpa), fun a => n3 a.symm⟩
    · exact ⟨fun e => n1 (e ▸ hpa), n2⟩
  have inj : Set.InjOn (fun p : V × V => s(p.1, p.2)) (F : Set (V × V)) := by
    intro p hp q hq e
    by_contra hpq
    have e' : s(p.1, p.2) = s(q.1, q.2) := e
    exact (key p hp q hq hpq p.1 (by simp) p.1 (by rw [← e']; simp)).1 rfl
  rw [← card_image_of_injOn inj]
  refine le_inducedMatchingNum ⟨?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 he)
    exact (h1 p hp).2.2
  · intro e he f hf hef
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hf
    exact key p hp q hq fun hpq => hef (by rw [hpq])

/-- A dominating set `D` and a largest pairing `F` give a total dominating set of size at most
`|D| + |F|`. -/
private theorem IsPairing.totalDomNum_le {D : Finset V} {F : Finset (V × V)}
    (hG : ∀ v, ∃ w, G.Adj v w) (hD : IsDominating G D) (h : IsPairing G D F)
    (hmax : ∀ F', IsPairing G D F' → F'.card ≤ F.card) : totalDomNum G ≤ D.card + F.card := by
  classical
  choose nb hnb using hG
  let M : V → Prop := fun d => (∀ u ∈ D, ¬G.Adj d u) ∧ ∀ p ∈ F, ¬G.Adj d p.2
  let T : Finset V := D.image (fun d => if M d then nb d else d) ∪ F.image Prod.snd
  have hkeep : ∀ d ∈ D, ¬M d → d ∈ T := fun d hd hM =>
    mem_union_left _ (mem_image.2 ⟨d, hd, ite_eq_right hM⟩)
  have hsnd : ∀ p ∈ F, p.2 ∈ T := fun p hp => mem_union_right _ (mem_image_of_mem _ hp)
  have hfst : ∀ p ∈ F, p.1 ∈ T := fun p hp =>
    hkeep _ (h.1 p hp).1 fun hM => hM.2 p hp (h.1 p hp).2.2
  have hT : IsTotalDominating G T := by
    intro v
    by_cases hv : v ∈ D
    · by_cases hM : M v
      · exact ⟨nb v, mem_union_left _ (mem_image.2 ⟨v, hv, ite_eq_left hM⟩), (hnb v).symm⟩
      · by_cases hi : ∀ u ∈ D, ¬G.Adj v u
        · have : ∃ p ∈ F, G.Adj v p.2 := by
            by_contra hc
            push Not at hc
            exact hM ⟨hi, hc⟩
          obtain ⟨p, hp, ha⟩ := this
          exact ⟨p.2, hsnd p hp, ha.symm⟩
        · push Not at hi
          obtain ⟨u, hu, ha⟩ := hi
          exact ⟨u, hkeep u hu fun hM' => hM'.1 v hv ha.symm, ha.symm⟩
    · obtain ⟨d, hd, hdv⟩ := (hD v).resolve_left hv
      by_cases hM : M d
      · by_contra hc
        push Not at hc
        have hnew : (d, v) ∉ F := fun hm => hM.2 _ hm hdv
        have hP : IsPairing G D (insert (d, v) F) := by
          constructor
          · intro p hp
            rcases mem_insert.1 hp with rfl | hp
            · exact ⟨hd, hM.1, hdv⟩
            · exact h.1 p hp
          · intro p hp q hq hpq
            rcases mem_insert.1 hp with rfl | hp <;> rcases mem_insert.1 hq with rfl | hq
            · exact absurd rfl hpq
            · exact ⟨hM.2 q hq, fun a => hc _ (hsnd q hq) a.symm⟩
            · exact ⟨hc _ (hfst p hp), hc _ (hsnd p hp)⟩
            · exact h.2 p hp q hq hpq
        have := hmax _ hP
        rw [card_insert_of_notMem hnew] at this
        omega
      · exact ⟨d, hkeep d hd hM, hdv⟩
  exact (Impossible.totalDomNum_le hT).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

/-- In a graph without isolated vertices, `γ_t ≤ γ + im`. -/
theorem totalDomNum_le_domNum_add_inducedMatchingNum [Fintype V] (G : SimpleGraph V)
    (hG : ∀ v, ∃ w, G.Adj v w) : totalDomNum G ≤ domNum G + inducedMatchingNum G := by
  classical
  obtain ⟨D, hD, hcard⟩ := exists_domNum G
  obtain ⟨F, hF, hmax⟩ := (univ.filter (IsPairing G D)).exists_max_image card
    ⟨∅, by simp [IsPairing]⟩
  have hF' : IsPairing G D F := (mem_filter.1 hF).2
  have h1 := hF'.totalDomNum_le hG hD fun F' h' => hmax F' (by simpa using h')
  have h2 := hF'.card_le
  omega

end Impossible
