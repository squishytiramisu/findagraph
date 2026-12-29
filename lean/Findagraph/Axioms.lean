import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Findagraph.Bounds
import Findagraph.Fold
import Findagraph.Multipole
import Findagraph.SimpleGraph

/-!
# The axioms behind the main theorems

The build fails if one of the theorems below uses an axiom other than the three standard ones of
Lean. `sorry` and `native_decide` would each add another axiom.
-/

open Lean Elab Command in
/-- Fails if one of the theorems uses an axiom other than the three standard ones. -/
elab "#check_axioms " names:ident* : command => do
  for name in names do
    let theoremName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo name)
    for ax in ← liftCoreM (collectAxioms theoremName) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwErrorAt name "{theoremName} depends on the axiom {ax}"

open Findagraph Findagraph.SGraph Findagraph.Fold Findagraph.Multipole in
#check_axioms
  petersen_not_fourCoverable petersen_no_four_pm_cover petersenPM_classify petersenPM_inter_one
  value_eq_sum_solutions fold_counts fold_decides value_change total_advance total_merge
  value_reorder value_symmetry containment_glued kempe_sound kempe_empty_reducible
  kempe_disjoint_reduces parity_lemma twoSwitch_deg_eq twoSwitch_numEdges_eq
  twoSwitch_regular_preserved degSum_even max_edges_bound regular_handshaking_parity regular_lt_n
  max_degree_edge_bound moore_diam_two_bound moore_girth5_bound mantel_div_four clique_le_colors
  greedy_coloring_bound bipartite_regular_even_n euler_planar_bound
  euler_planar_triangle_free_bound
