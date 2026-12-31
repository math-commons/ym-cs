import ParityWilsonRead
import JetLocalPolar
/-!
# Recovering just the quadratic phase of the signed logarithm

The fourth degree term of grade two cancels algebraically at half
amplitude. The remaining price comes from grades four and higher.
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

def measuredQuad (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  (16 * measuredEven s T (Sparse.half X) - measuredEven s T X)/3

def sourceQuad (X : Modes s.l s.M) :=
  Sparse.quadratic (TwoFields.input s.p.s₂ (TwoFields.corners s.l s.M) v.G) v.P
    (BoundMarks.vacuumFactor s.p.s₂ (TwoFields.corners s.l s.M)) X

def evenSource (X : Modes s.l s.M) :=
  Sparse.low (TwoFields.input s.p.s₂ (TwoFields.corners s.l s.M) v.G) v.P
    (BoundMarks.vacuumFactor s.p.s₂ (TwoFields.corners s.l s.M)) X 2

theorem source_quad (h : Sparse.pulse S X) :
    16 * evenSource v (Sparse.half X) - evenSource v X = 3 * sourceQuad v X := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have row := TwoFields.joint_row s.p.s₂ b v.G v.anchor v.ok.toTuning
  apply quadratic_only _ v.P _ X h (BoundMarks.vacuum_bound s.p.s₂ b) row
  intro a j x
  rfl

lemma measured_second (bare : s.laws = Laws.start _ s.β 1)
    (h : Sparse.pulse S X) (small : S.card ≤ 1048576) :
    |measuredEven s T X - (evenSource v X).im| ≤ Sparse.remainder v.P S 4 := by
  let Y : Free s.l s.M ⊕ Fin 2 → Colour.Triple := Sum.elim X (fun _ => 0)
  have t := (determinant_grades v T X bare Y (fun i => rfl) h small).2
  unfold actualGrade Resolution.probes Resolution.factors at t
  rw [BoundMarks.grade_read] at t
  exact t

theorem wilson_quadratic (bare : s.laws = Laws.start _ s.β 1)
    (h : Sparse.pulse S X) (small : S.card ≤ 1048576) :
    |measuredQuad s T X - (sourceQuad v X).im| ≤ 17/3 * Sparse.remainder v.P S 4 := by
  have a := abs_le.mp (measured_second v T X bare h small)
  have b := abs_le.mp (measured_second v T _ bare (half_pulse X h) small)
  have c := congrArg Complex.im (source_quad v X h)
  simp [Complex.mul_im] at c
  rw [measuredQuad,abs_le]
  constructor <;> linarith

#print axioms wilson_quadratic
end YMCS.Torus.ParityClover.Bare
end
