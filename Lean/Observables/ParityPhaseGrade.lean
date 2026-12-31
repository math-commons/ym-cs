import ParityPhaseChart
/-!
# The two relevant grades on arbitrary unit perturbations

The last two coordinates are auxiliary tags and may be arbitrary.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)

def actualGrade (Y : Free s.l s.M ⊕ Fin 2 → Colour.Triple) (d : ℕ) :=
  Response.U v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare d Y

def oddAverage (X : Modes s.l s.M) := (exponent v X - exponent v (-X))/2
def evenAverage (X : Modes s.l s.M) := (exponent v X + exponent v (-X))/2

theorem grade_bound (Y : Free s.l s.M ⊕ Fin 2 → Colour.Triple)
    (e : ∀ i, Y (.inl i) = X i) (h : pulse S X) :
    ‖oddAverage v X - actualGrade v Y 1‖ ≤ remainder v.P S 3 ∧
    ‖evenAverage v X - actualGrade v Y 2‖ ≤ remainder v.P S 4 := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have row := TwoFields.joint_row s.p.s₂ b v.G v.anchor v.ok.toTuning
  unfold actualGrade Resolution.probes Resolution.factors
  rw [BoundMarks.grade_read,BoundMarks.grade_read,funext e]
  exact isolate _ v.P _ X h (BoundMarks.vacuum_bound s.p.s₂ b) row

#print axioms grade_bound
end YMCS.Torus.ParityClover.Bare
end
