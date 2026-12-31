import ParityFlowDensity
/-!
# Both orders of the local density response fit the geometric majorant
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited Bare
open Filter
open scoped Topology
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


open Carry YMCS.Curvature.Scales
variable {p : PairStep.Split a} (q : p.Terms)


theorem within_budget (p : PairStep.Split a) :
    densityPrice p ≤ s.passedCost p.bond p.smallBond + s.directCost p.leaf p.smallLeaf := by
  have a := weight_pos p.inherited.pos
  have b := weight_pos (p.ref.fixed 0).pos
  have c := weight_pos (p.ref.small 1).pos
  have y := powerPrice_pos s.p.room.scale 2
  have d := powerPrice_pos s.p.room.scale 4
  have f := output_pos s
  rw [densityPrice,carryPrice,layerPrice,show (4:ℕ) = 2*2 by decide,
    show (6:ℕ) = 2*3 by decide,s.order_cost,s.order_cost,← mul_assoc (Carry.weight p.leaf^2)]
  refine add_le_add (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_)
  all_goals positivity

#print axioms within_budget
end YMCS.Torus.ParityClover.Flow
end
