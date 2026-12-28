module

public import Impossible.ConnectedMatching
public import Impossible.EdgeDom
public import Impossible.Feedback
public import Impossible.IndependentRoman
public import Impossible.PowerRoman
public import Impossible.TotalDomination

/-!
# Impossible combinations of domination parameters

The theorems behind rows 200 to 206 of `docs/impossible-graphs.md`; `docs/domination-case-study.md`
is a guide to them. The checks below fail the build if a proof uses anything but the three standard
axioms of Lean.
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
