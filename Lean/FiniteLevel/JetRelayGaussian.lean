import JetRelayField
import JetShadePrefix
/-!
# Identification of the leading connected field at every background
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s} (v : Resolution a)

set_option maxHeartbeats 1000000 in
theorem passed_below (u : AngleSlot s.M → ℝ) : v.passedAt 2 u = 0 := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 1) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ b v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P b v.H a.q t.radius v.carry.1)
  unfold passedAt
  apply mul_eq_zero_of_right
  unfold BoundMarks.meanBelow meanLow
  apply tsum_zero_of
  intro m
  split
  next h =>
    apply mul_eq_zero_of_right
    by_contra live
    exact (not_le.mpr h) (inherited_order v.mixed v.P YMCS.Marked.Rows.right BoundMarks.tag
      (BoundMarks.factor s.p.s₂ b a.q) v.spare row 0 m live).1
  rfl

theorem gaussian_background {u : AngleSlot s.M → ℝ} (b : ‖u‖ ≤ s.p.c) :
    v.passedAt 2 u + v.directAt 4 u = (s.weight:ℂ) * v.tangentCovariance u := by
  rw [v.passed_below,zero_add,← v.tangent_formula b]
  rfl

#print axioms passed_below
#print axioms gaussian_background
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
