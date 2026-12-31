import JetClipRead
import JetChartFormula
/-!
# Real high jets for a real observable up to an additive constant
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open YMCS.Degrees
variable {k : ℤ} (s : PairStep k) {n : ℕ}
    {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ} {w : Fin n → ℝ}
    {D : Fin n → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))}
    {q : Fin n → Site (Cells.fine s.l s.M)}

theorem real_piece (r : JointRows s.p s.E s.ε φ w D q) (wp : ∀ i, 0 < w i)
    (re : ∀ i U V, (φ i U).im = (φ i V).im) (i : Fin n)
    (X : Modes s.l s.M) (hx : X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε)) (d : ℕ) :
    (Torus.WilsonLoop.Marked.piece s.p.s₂ s.ε 0 (D i) (d+1) X).im = 0 := by
  obtain ⟨T,c,field⟩ := r.2 0 (by simpa using s.p.room.live.le)
  apply piece_real _ _ _ _ (high_unit s.src X hx)
  intro z hz
  have h := re i (Comparison.displaced T s.ε (z • X)) (Comparison.displaced T s.ε ((0:ℝ) • X))
  rw [field i _ (Ray.ball_scale X hx hz),
    field i _ (Ray.ball_scale X hx (by simp : |(0:ℝ)| ≤ 1))] at h
  simp only [Pi.zero_apply,Complex.ofReal_zero,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,Complex.add_im] at h
  have e := add_right_cancel (mul_left_cancel₀ (wp i).ne' h)
  refine e.trans ?_
  rw [Ray.eval,Complex.ofReal_zero,zero_mul,Complex.zero_im]

namespace Inherited.Resolution
variable {a : Inherited s} (v : Resolution a)
theorem real_probe (re : ∀ i U V, (s.φ i U).im = (s.φ i V).im) (i : Fin 2)
    (d : ℕ) (X : Free s.l s.M ⊕ Fin 2 → Colour.Triple) :
    (YMCS.Curvature.Jet.Response.Y v.probes v.P BoundMarks.tag (factors s) v.spare i (d+1) X).im = 0 := by
  unfold probes factors
  rw [BoundMarks.marked_piece,v.temp]
  apply s.real_piece v.pair s.wp re
  simpa only [v.width,v.temp] using BoundMarks.highClip_mem v.P X

#print axioms real_probe
end Inherited.Resolution
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
