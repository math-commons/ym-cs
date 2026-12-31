import ParityBondDivide
/-!
# Local real-pair error, uniformly in the running scale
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

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Retained Torus.WilsonLoop.Marked YMCS.SeriesGradient

def pairConstant (r : Rule p) := 2 * (radialCost p * r.pairFactor + r.payPair 0)

lemma pairConstant_pos (r : Rule p) : 0 < pairConstant r :=
  mul_pos (by norm_num) (add_pos (mul_pos (radial_pos _) r.pair_pos) (r.pair_pay_pos 0))


open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation Retained
namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ)
    (u : AngleSlot v.w.M → ℝ)
    {f g : v.first.Tangent → ℝ}
open YMCS.Degrees
variable (a : Reference v.first) (m : v.first.Response)
    (q : Resolution ((v.w.step v.d).otherCarry
      ((v.w.rawPair v.d a).fixed 0) ((v.w.rawPair v.d a).fixed 1)))
    (b : Paired a m α)
open YMCS.SeriesGradient
variable (y : RealBond v.first) (e : m.Quadratic)
  (wide : 2 * radialCost p ≤ v.w.F)

include b q wide in
theorem direct_bound (A : v.last.Tangent) :
    |(Retained.jet (v.crossing a) A).re - α^2 * v.newPair T ht m A| ≤
      pairConstant r * v.decayWeight * ‖direction p.t A‖^2 := by
  obtain ⟨F,h,d⟩ := v.crossing_jet T ht a m q b
  have k := congrArg Complex.re (d A)
  simp only [Complex.add_re,Complex.ofReal_re] at k
  rw [mul_left_comm (α^2)] at k
  have g := (Complex.abs_re_le_norm _).trans ((h.all_fields (direction p.t A)).trans
    (mul_le_mul_of_nonneg_left v.angular_cost (sq_nonneg _)))
  refine (remove_factor v.w.fp wide v.radial_cost (v.crossing_bound a A) g k).trans_eq ?_
  unfold pairConstant
  ring

include b e q wide in
theorem step_bound (A : v.last.Tangent) :
    |pairGap (v.w.nextBond v.d v.e a y v.exactStep)
        (m.advance (v.edgeOf ht (v.form T)).K) α A -
      pairGap y m α (lowLift v.w.D A)| ≤
      pairConstant r * v.decayWeight * ‖direction p.t A‖^2 := by
  have h := congrArg Complex.re (v.ref_jet ht a y A)
  simp only [Complex.add_re,Complex.ofReal_re] at h
  have j := congrArg₂ (· - ·) h (congrArg (α^2 * ·) (gaussian_bond v T ht m e A))
  refine le_trans (le_of_eq (congrArg abs ?_)) (v.direct_bound T ht a m q b wide A)
  refine (congrArg (· - pairGap y m α (lowLift v.w.D A)) j).trans ?_
  unfold pairGap
  ring

#print axioms pairConstant_pos
#print axioms direct_bound
#print axioms step_bound
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
