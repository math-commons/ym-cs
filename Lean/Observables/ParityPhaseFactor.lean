import ParityPhaseSite
import ParityPhaseRead
/-!
# Factor the phase of the actual density on the low chart

The ratio with the complex conjugate cancels the real Jacobian.
No logarithm of the incoming partition function is required.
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
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving TwoFields.Coarse
open YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence YMCS.MeanSeries
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    (u : AngleSlot s.M → ℝ) (b : ‖u‖ ≤ s.p.c) (T : CoreForm s.E s.p.t u)
open YMCS.OutputRow YMCS.Ward YMCS.Ward.Link
variable [LinearOrder (Free s.l s.M)]

open Carry
variable (y : Site s.M)
open Torus.ParityClover.Bare

theorem turn_step (V : Field s.M) (h : InPatch s.p V) :
    Torus.ParityClover.Bare.turn (s.window.cut.applyK (heat s.τ s.ε) s.laws.a V) =
      Torus.ParityClover.Bare.turn (s.laws.a (s.E.center V)) * Torus.ParityClover.Bare.turn (Complex.exp (∑ x, v.logField x V)) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨Z⟩ := low_form (s:=s) x h
  have e := (v.density x h Z).1
  rw [v.factorization x h Z,packet_center,turn_mul]
  rw [packet_center] at e
  rw [turn_real _ _ e]
  simp only [sumAt,v.logField_at x h]

include v in
theorem output_ne (V : Field s.M) (h : InPatch s.p V) :
    s.window.cut.applyK (heat s.τ s.ε) s.laws.a V ≠ 0 := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨Z⟩ := low_form (s:=s) x h
  rw [v.factorization x h Z]
  exact mul_ne_zero (v.density x h Z).1 (Complex.exp_ne_zero _)

#print axioms turn_step
#print axioms output_ne
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
