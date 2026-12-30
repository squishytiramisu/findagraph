module

public import Impossible.BergeFulkerson
public import Impossible.ConnectedMatching
public import Impossible.EdgeDom
public import Impossible.Feedback
public import Impossible.IndependentRoman
public import Impossible.Joint.Pairs
public import Impossible.Joint.Singles
public import Impossible.Joint.Triples
public import Impossible.LovaszRyser
public import Impossible.MinimallyTough
public import Impossible.PerfectMatchingCovers
public import Impossible.PowerRoman
public import Impossible.TotalDomination

/-!
# Impossible combinations of graph parameters

The theorems behind rows 200 to 206 of `docs/impossible-graphs.md`; `docs/domination-case-study.md`
is a guide to them. The files in `Impossible/Joint` prove the rules of
`docs/parameter-combinations.md`, which say exactly which values one, two or three parameters can have
together. `PerfectMatchingCovers.lean`,
`KempeSwap.lean` and the `BergeFulkerson` files belong to `docs/cubic-multipoles.md`, and
`MinimallyTough.lean` to `docs/minimally-tough-graphs.md`. `LovaszRyser.lean` has counterexamples to
Lovász's strong form of Ryser's conjecture. The checks below fail the build if a proof uses anything
but the three standard axioms of Lean.
-/

/-- info: 'Impossible.domNum_add_powerDomNum_le_romanNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Impossible.domNum_add_powerDomNum_le_romanNum

/-- info: 'Impossible.domNum_add_connDomNum_add_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Impossible.domNum_add_connDomNum_add_two_le

/-- info: 'Impossible.romanNum_le_indepDomNum_add_edgeDomNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Impossible.romanNum_le_indepDomNum_add_edgeDomNum

/-- info: 'Impossible.inducedMatchingNum_le_edgeDomNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Impossible.inducedMatchingNum_le_edgeDomNum

/-- info: 'Impossible.edgeDomNum_le_inducedMatchingNum_add_feedbackNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Impossible.edgeDomNum_le_inducedMatchingNum_add_feedbackNum

/-- info: 'Impossible.totalDomNum_le_domNum_add_inducedMatchingNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Impossible.totalDomNum_le_domNum_add_inducedMatchingNum

/-- info: 'Impossible.connDomNum_add_two_le_romanNum_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Impossible.connDomNum_add_two_le_romanNum_add

/-- info: 'Impossible.exists_matching_edgeDomNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Impossible.exists_matching_edgeDomNum

/-- info: 'Impossible.no_constant_bounds_minDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Impossible.no_constant_bounds_minDegree

open Lean Elab Command in
/-- Fails if one of the theorems uses an axiom other than the three standard ones. -/
elab "#check_axioms " names:ident* : command => do
  for name in names do
    let theoremName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo name)
    for ax in ← liftCoreM (collectAxioms theoremName) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwErrorAt name "{theoremName} depends on the axiom {ax}"

open Impossible in
#check_axioms
  n_alone n_c n_c_δ n_c_ω n_c_χ n_c_α n_c_γ n_c_ν n_δ n_δ_α n_δ_ν n_Δ n_Δ_ω n_Δ_χ n_Δ_α n_Δ_γ
  n_Δ_ν n_ω n_ω_γ n_ω_ν n_χ n_χ_α n_χ_γ n_χ_ν n_α n_α_γ n_α_ν n_γ n_γ_ν n_ν c_alone c_δ c_δ_Δ
  c_δ_ω c_δ_χ c_δ_α c_Δ c_Δ_ω c_Δ_χ c_ω c_ω_χ c_ω_α c_ω_ν c_χ c_χ_α c_χ_ν c_α c_α_γ c_α_ν c_γ
  c_γ_ν c_ν δ_alone δ_Δ δ_Δ_α δ_Δ_γ δ_ω δ_χ δ_α δ_α_γ δ_α_ν δ_γ δ_ν Δ_alone Δ_ω Δ_ω_γ Δ_ω_ν Δ_χ
  Δ_χ_α Δ_χ_γ Δ_α Δ_α_γ Δ_γ Δ_ν ω_alone ω_χ ω_α ω_α_γ ω_γ ω_γ_ν ω_ν χ_alone χ_α χ_α_γ χ_γ χ_γ_ν
  χ_ν α_alone α_γ α_γ_ν α_ν γ_alone γ_ν ν_alone
  bergeFulkerson_triple_inter_empty bergeFulkerson_implies_fanRaspaud hasFanRaspaud_of_hasBergeFulkerson
  fourPMCover_triple_inter_empty fourPMCover_implies_fanRaspaud mem_fourPMEvenPart_iff_mod_two
  mem_fourPMEvenPart_iff_coverCount fourPMEvenPart_deg_zero_or_two fourPMEvenPart_cover_card
  fourPMEvenPart_covers_edges fourPMEvenPart_sum_card_eq_two_mul_card_verts
  fourPMEvenPart_three_mul_sum_card threeEdgeColorable_hasFourPMCover
  CubicMultigraph.loopless_of_bridgeless CubicMultigraph.digon_reduction
  CubicMultigraph.triangle_reduction CubicMultigraph.fourCycle_reduction
  CubicMultigraph.smallest_fanRaspaud_counterexample_girth_ge_5
  smallest_bergeFulkerson_counterexample_petersen_free
  connDomNum_add_two_le_two_mul_domNum_add edgeDomNum_eq_inducedMatchingNum_of_isAcyclic
  exists_matching_edgeDomNum fourPMCoverCount_eq_one_or_two connDomNum_add_two_le FinGraph.exists_ω_χ
  domNum_add_powerDomNum_le_romanNum domNum_add_connDomNum_add_two_le
  romanNum_le_indepDomNum_add_edgeDomNum inducedMatchingNum_le_edgeDomNum
  edgeDomNum_le_inducedMatchingNum_add_feedbackNum totalDomNum_le_domNum_add_inducedMatchingNum
  connDomNum_add_two_le_romanNum_add domNum_le_romanNum romanNum_le_two_mul_domNum
  FinGraph.two_mul_ν_lt FinGraph.c_mul_le FinGraph.α_add_γ_lt FinGraph.γ_lt_c_add_ν
  FinGraph.Δ_eq_of_ω FinGraph.ν_le_one exists_minimallyTough_degree_ge no_constant_bounds_minDegree
  Lovasz.IsLovaszSystem.isCounterexample Lovasz.IsLovaszSystem.exists_isCounterexample
  Lovasz.isCounterexample_three Lovasz.card_hypergraphThree Lovasz.not_lovaszStatement_three
  Lovasz.not_lovaszStatement_four Lovasz.not_lovaszStatement_five Lovasz.not_lovaszStatement_six
  Lovasz.not_lovaszStatement_seven Lovasz.not_lovaszStatement_nine Lovasz.not_lovaszStatement
