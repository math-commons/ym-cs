import JetRefineTotal
/-!
# A real component in a mixed pair gives a real quadratic field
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

open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball

theorem real_component (i : Fin 2) (e : s.noPhase (s.φ i)) (X : Draw s 2) :
    (v.markQuad i X).im = 0 := by
  rw [markQuad,← Response.Y_two,probes,factors,BoundMarks.marked_piece,v.temp,
    Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero]
  refine mul_eq_zero_of_right _ ?_
  let Y := BoundMarks.highClip v.P X
  have hx : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε) := by
    simpa only [v.width,v.temp] using BoundMarks.highClip_mem v.P X
  obtain ⟨T,c,field⟩ := v.pair.2 0 (by simpa using s.p.room.live.le)
  refine piece_real _ _ _ _ (high_unit s.src Y hx) ?_ 1
  intro z hz
  have h := e (Comparison.displaced T s.ε (z • Y)) (Comparison.displaced T s.ε ((0:ℝ) • Y))
  rw [field i _ (Ray.ball_scale Y hx hz),
    field i _ (Ray.ball_scale Y hx (by simp : |(0:ℝ)| ≤ 1))] at h
  simp only [Pi.zero_apply,Complex.ofReal_zero,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,Complex.add_im] at h
  have u := add_right_cancel (mul_left_cancel₀ (s.wp i).ne' h)
  refine u.trans ?_
  rw [Ray.eval,Complex.ofReal_zero,zero_mul,Complex.zero_im]

#print axioms real_component
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
