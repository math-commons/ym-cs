import ParityFourthCubic
import ParityFourthChart
import ParityFourthOdd
/-!
# All numerator and denominator phase terms for the reference covariance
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


open YMCS.Degrees YMCS.MeanSeries
namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet YMCS.Curvature.Scales
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)

open YMCS.Marked.Rows YMCS.Occurrence
variable {u : AngleSlot s.M → ℝ} (b : ‖u‖ ≤ s.p.c)

variable (r : ∀ i U V, (s.φ i U).im = (s.φ i V).im)

include r b
theorem real_through_three :
    Response.realUpToThree v.probes v.P BoundMarks.tag (hereFactors s u) v.spare := by
  intro i n l h
  interval_cases n
  · exact v.background_real r b i
  · exact v.background_second_real r b i
  exact v.background_third_real r b i

set_option maxHeartbeats 1000000 in
theorem direct_phase :
    (v.directAt 6 u).im = s.weight *
      Response.referenceFour v.probes v.P BoundMarks.tag (hereFactors s u) v.spare := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let p := TwoFields.corners s.l s.M
  let t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ p v.G v.anchor t
  have row := attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P p v.D s.q t.radius v.pair.1)
  have disk : ∀ j, ‖(u j:ℂ)‖ ≤ 1 := by
    intro j
    simpa using unit_box (b.trans (chart_small s.p).le) j
  have paid (k) : ‖hereFactors s u k‖ ≤ 1 := by
    have h := BoundMarks.allowance s.p.s₂ p s.q k
    have le := one_le_exp_iff.mpr (mul_nonneg (rate_pos s.p.s₂).le (BoundMarks.nn p s.q k))
    have y := (le_mul_of_one_le_right (norm_nonneg _) le).trans h
    exact (norm_mul_le _ _).trans (mul_le_one₀
      ((character (fun j => (u j:ℂ)) disk).le _) (norm_nonneg _) y)
  rw [v.direct_polynomial b,directPolynomial,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,add_zero]
  exact congrArg (s.weight * ·) (Response.odd_background v.probes v.P BoundMarks.tag
    (hereFactors s u) v.spare row paid (v.real_through_three b r))

#print axioms real_through_three
#print axioms direct_phase
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
