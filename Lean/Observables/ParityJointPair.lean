import ParityJointReading
/-!
# Two real fields and two mixed pairs on the same high law
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0)
open Bare Response
variable {a : PairStep.Inherited s} (v : Resolution a)

lemma direct_parts (real : s.noPhase (s.φ 0) ∨ s.noPhase (s.φ 1)) :
    v.directBase.im =
      cov (cutLaw s) (evenPart s T (s.φ 0)) (oddPartAt s T (s.φ 1)) +
      cov (cutLaw s) (oddPartAt s T (s.φ 0)) (evenPart s T (s.φ 1)) := by
  have i := v.mark_integrable 0
  have j := v.mark_integrable 1
  have h := Probe.product (v.law 2) i (v.mark_bound 0) j
  rw [v.direct_eq,YMCS.Curvature.Jet.covariance,Complex.sub_im,Complex.mul_im,
    im_avg h,re_avg i,re_avg j,im_avg i,im_avg j,
    ← drop_cov v 2,← drop_cov v 2,cov,cov]
  unfold evenPart oddPartAt
  simp only [← mark_measurement T v,Complex.mul_im]
  rcases real with b|b
  · simp [v.real_component 0 b]
  simp [v.real_component 1 b]

theorem direct_left (real : s.noPhase (s.φ 0)) :
    v.directBase.im = cov (cutLaw s) (evenPart s T (s.φ 0)) (oddPartAt s T (s.φ 1)) := by
  rw [direct_parts T v (.inl real),← drop_cov v 2 (oddPartAt s T (s.φ 0))]
  simp only [cov,oddPartAt,← mark_measurement T v,v.real_component 0 real,zero_mul,
    integral_zero,sub_zero,add_zero]

theorem direct_right (real : s.noPhase (s.φ 1)) :
    v.directBase.im = cov (cutLaw s) (evenPart s T (s.φ 1)) (oddPartAt s T (s.φ 0)) := by
  rw [direct_parts T v (.inr real),← drop_cov v 2 (evenPart s T (s.φ 0))]
  have e : cov (v.law 2)
      (fun Y => evenPart s T (s.φ 0) (BoundMarks.highClip v.P Y))
      (fun Y => oddPartAt s T (s.φ 1) (BoundMarks.highClip v.P Y)) = 0 := by
    simp only [cov,oddPartAt,← mark_measurement T v,v.real_component 1 real,mul_zero,
      integral_zero,sub_zero]
  rw [e,zero_add,cov,cov]
  simp only [mul_comm]

#print axioms direct_left
#print axioms direct_right
end YMCS.Torus.ParityClover.Flow
end
