import ParityMeanDrift
import ParityDriftCross
/-!
# The exact drift read by the marked expansion with auxiliary tags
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
open YMCS.TagMoment BoundMarks Carry.Retained
variable (X : Free s.l s.M ⊕ Fin 2 → Colour.Triple) (c : v.Shared)

set_option maxHeartbeats 1000000 in
theorem background_read (u : AngleSlot s.M → ℝ) :
    v.backgroundDrift u X =
    (Drift.linear v.G v.P.t (atSource s.p.s₂ v.P (highClip v.P X)) u).im := by
  let p := TwoFields.corners s.l s.M
  let V := TwoFields.input s.p.s₂ p v.G
  have hx : ∀ i, ‖highClip v.P X i‖ ≤ v.P.δ/v.P.t :=
    fun i => by simpa using highClip_mem v.P X i
  have e (i) : YMCS.Vertices.Input.clip v.P (highClip v.P X i) = highClip v.P X i :=
    if_pos (hx i)
  unfold backgroundDrift Response.U Response.part Drift.linear
  apply congrArg Complex.im
  rw [← (show Function.Injective (Sum.inl : TwoFields.Letter s.l s.M (AngleSlot s.M) →
      Letters s.l s.M (AngleSlot s.M) 2) from Sum.inl_injective).tsum_eq]
  · refine tsum_congr fun i => ?_
    have f : V.term v.P (highClip v.P X) i = V.term v.P (fun t => X (.inl t)) i := by
      simp only [YMCS.Vertices.Input.term,e]
      rfl
    change (if V.p i = 1 then
      TwoFields.factors s.p.s₂ p (Drift.atAngle u) i * V.term v.P (fun t => X (.inl t)) i
      else 0) = if V.p i = 1 then Drift.term _ _ _ _ _ else 0
    rw [← f]
    unfold Drift.term V
    rw [TwoFields.actual_term _ _ _ _ _ hx]
  rintro (i|w) ne
  · exact ⟨i,rfl⟩
  refine (ne ?_).elim
  simp [item,tag,idTag]

include c in
theorem zero_drift : v.backgroundDrift 0 X = 0 := by
  have h : hereFactors s 0 = factors s := by
    simp only [hereFactors,factors,originFactors,Pi.zero_apply,Complex.ofReal_zero]
  rw [backgroundDrift,h]
  exact Common.drift_zero v.D s.q v.spare X v.anchor v.ok.toTuning c

include c in
theorem drift_scaled (hu : ScoreRows.Propagation.Box u) {t : ℝ} (ht : |t| ≤ 1) :
    v.backgroundDrift (t • u) X =
      t * (mixedSlope v u (highClip v.P X) t).im := by
  have y := v.at_box (highClip v.P X) (by simpa only [v.temp,v.width] using highClip_mem v.P X)
  have h := v.zero_drift X c
  rw [v.background_read] at h ⊢
  rw [← sub_zero (Drift.linear _ _ _ _).im,← h,← Complex.sub_im,
    Drift.linear_difference hu y ht,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero]
  rfl

#print axioms background_read
#print axioms zero_drift
#print axioms drift_scaled
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
