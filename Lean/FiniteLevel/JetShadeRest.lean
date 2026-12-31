import JetShadeTail
/-!
# Improved odd estimates at zero retained field for real incoming marks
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
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s} (v : Resolution a)
    {u : AngleSlot s.M → ℝ}

theorem real_carry (r : ∀ i U V, (a.field i U).im = (a.field i V).im) :
    v.carryBase.im = 0 := by
  have e (X) : conj (quadField v.mixed v.P BoundMarks.tag (jointFactors a) v.spare 0 X) =
      quadField v.mixed v.P BoundMarks.tag (jointFactors a) v.spare 0 X := by
    rw [← Response.Y_two,mixed,jointFactors,BoundMarks.marked_piece,v.temp]
    apply Complex.ext
    · simp
    have w := s.real_piece v.carry a.wp r 0 (BoundMarks.highClip v.P X)
      (by simpa only [v.width,v.temp] using BoundMarks.highClip_mem v.P X) 1
    rw [Complex.conj_im,w,neg_zero]
  have f : conj v.carryBase = v.carryBase := by
    unfold carryBase Response.base
    simp only [map_mul,Complex.conj_ofReal,← integral_conj,e]
  have t := congrArg Complex.im f
  rw [Complex.conj_im] at t
  exact neg_eq_self.mp t

include v

lemma mean_value :
    ‖a.change‖ ≤ a.w 0 * (YMCS.Curvature.Jet.coefficient 2 / s.p.ε * s.ε)^2 := by
  simpa only [v.prefixes.2.1,sub_zero] using v.mean_price 2

lemma pair_value :
    ‖s.value‖ ≤ s.weight * exp (-s.separation) *
      (YMCS.Curvature.Jet.coefficient 4 / s.p.ε * s.ε)^4 := by
  simpa only [v.prefixes.1.1,sub_zero] using v.pair_price 4

lemma mean_imag (r : ∀ i U V, (a.field i U).im = (a.field i V).im) :
    |a.change.im| ≤ a.w 0 * (YMCS.Curvature.Jet.coefficient 4 / s.p.ε * s.ε)^4 := by
  have e : v.meanPrefix 4 = v.carryBase := v.prefixes.2.2.1.trans v.previous_pair.1
  have t := (Complex.abs_im_le_norm _).trans (v.mean_price 4)
  rwa [e,Complex.sub_im,v.real_carry r,sub_zero] at t

lemma pair_imag (r : ∀ i U V, (s.φ i U).im = (s.φ i V).im) :
    |s.value.im| ≤ s.weight * exp (-s.separation) *
      (YMCS.Curvature.Jet.coefficient 6 / s.p.ε * s.ε)^6 := by
  have e : v.pairPrefix 6 = v.directBase := v.prefixes.1.2.1.trans v.new_pair.1
  have t := (Complex.abs_im_le_norm _).trans (v.pair_price 6)
  rwa [e,Complex.sub_im,real_base s v r,sub_zero] at t

#print axioms real_carry
#print axioms pair_imag
#print axioms mean_imag
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
