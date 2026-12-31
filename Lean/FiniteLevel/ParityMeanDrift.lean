import ParityMeanReality
import ParityMeanBackground
import ParityMeanSecond
/-!
# The imaginary part of the leading generated reference mark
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
variable (r : ∀ i U V, (s.φ i U).im = (s.φ i V).im)
    {u : AngleSlot s.M → ℝ} (b : ‖u‖ ≤ s.p.c)

def backgroundDrift (u : AngleSlot s.M → ℝ) (X : Free s.l s.M ⊕ Fin 2 → Colour.Triple) :=
  (Response.U v.probes v.P BoundMarks.tag (hereFactors s u) v.spare 1 X).im

set_option maxHeartbeats 1100000 in
include r b in
theorem drift_formula (i : Fin 2) :
    (v.markAt i 4 u).im = s.w i *
      ∫ X, v.backgroundDrift u X *
        (Response.Y v.probes v.P BoundMarks.tag (hereFactors s u) v.spare i 1 X).re
        ∂gaussian (Free s.l s.M ⊕ Fin 2) v.P := by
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
  have m : BoundMarks.meanBelow s.p.s₂ v.P p v.D s.q v.G v.spare i 4
      (fun j => (u j:ℂ)) = ∫ X, Response.meanTwo v.probes v.P BoundMarks.tag
        (hereFactors s u) v.spare i X ∂gaussian (Free s.l s.M ⊕ Fin 2) v.P :=
    Response.background_mean v.probes v.P BoundMarks.tag
      (BoundMarks.factor s.p.s₂ p s.q) v.spare row YMCS.Marked.Rows.right
      (YMCS.Marked.Rows.support _ _ _) BoundMarks.lowPart _ disk paid i
  have k := (Torus.WilsonLoop.Marked.High.sample (highOrder v.probes)
    (character (hereFactors s u) paid) 2).integrable_comp
      (Response.first_int v.probes v.P BoundMarks.tag v.spare row i)
  have h := k.congr (Eventually.of_forall
    (Response.order_first v.probes v.P BoundMarks.tag (hereFactors s u) v.spare row paid i))
  rw [markAt,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,m,
    Response.im_avg h]
  apply congrArg (s.w i * ·)
  apply integral_congr_ae
  filter_upwards with X
  rw [Response.meanTwo,Complex.add_im,Complex.mul_im,v.background_real r b i X,
    v.background_second_real r b i X,mul_zero,zero_add,zero_add]
  rfl

#print axioms drift_formula
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
