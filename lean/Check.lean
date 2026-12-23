import Riesz
import Lean.Util.CollectAxioms

/-! Inspect the definitions and hypotheses alongside the kernel dependencies.
Run with `lake env lean Check.lean` after building the library. -/
set_option autoImplicit false

#print Riesz.Haar
#print Riesz.Projected
#print Riesz.Contract
#print Riesz.Rectangle
#print Riesz.RectangleInf
#print Riesz.ManuscriptTheorem
#print Riesz.geometricMean
#print Riesz.GeometricContract
#print Riesz.outputs
#print Riesz.outputsInf
#print Riesz.cutoff
#print Riesz.critical
#print Riesz.criticalInf
#print Riesz.qMin
#print Riesz.BoundaryInnerMultiple
#check Riesz.haar_probability
#check Riesz.projection_spec
#check Riesz.strict_operator
#check Riesz.strict_infinity
#check Riesz.local_coercivity
#check Riesz.positive_and_geometric_below
#check Riesz.minimum_input_eq
#check Riesz.no_outputs
#check Riesz.critical_two
#check Riesz.equality_threshold
#check Riesz.equality_finite
#check Riesz.equality_infinity
#check Riesz.three_ranges

/- Use the same dependency traversal as #print axioms. An undeclared
name, an unfinished proof or a nonstandard axiom fails this command. -/
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let results := #[
    ``Riesz.strict_rectangles,
    ``Riesz.strict_operator,
    ``Riesz.strict_infinity,
    ``Riesz.three_four,
    ``Riesz.Appendix.direct_three_four,
    ``Riesz.trig_fourth_loss,
    ``Riesz.local_coercivity,
    ``Riesz.positive_and_geometric_below,
    ``Riesz.minimum_input_eq,
    ``Riesz.critical_range,
    ``Riesz.critical_infinity_range,
    ``Riesz.minimum_input_range,
    ``Riesz.critical_two,
    ``Riesz.no_outputs,
    ``Riesz.three_ranges,
    ``Riesz.equality_finite,
    ``Riesz.equality_threshold,
    ``Riesz.equality_infinity,
    ``Riesz.projection_two,
    ``Riesz.Projected.unique]
  for n in results do
    let deps ← collectAxioms n
    let extra := deps.filter fun a => !allowed.contains a
    unless extra.isEmpty do
      throwError m!"{n} has unexpected axioms {extra.toList}"
    logInfo m!"{n} depends on {deps.toList}"
  logInfo m!"Checked {results.size} declarations."
