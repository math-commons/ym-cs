import ParityResponseRay
import ParityResponseCutoff
import LoopMarkedJetPiece
/-!
# Global radial bounds for the real and imaginary probes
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
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball YMCS.Degrees
variable {n : ℕ}
    {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ} {w : Fin n → ℝ}
    {D : Fin n → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))}
    {q : Fin n → Site (Cells.fine s.l s.M)}
    (r : JointRows s.p s.E s.ε φ w D q) (i : Fin n) (wp : 0 < w i)
    (hR : 1 ≤ s.p.ε / s.ε)
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Conditioned

lemma high_cont_on (U : TwoFields.Mixed s.l s.M (AngleSlot s.M)) :
    ContinuousOn (highPiece s U) (Gibbs.box (Free s.l s.M) (s.p.ε/s.ε)) := by
  refine continuousOn_tsum
    (f:=fun a : BoundMarks.Live s.l s.M (AngleSlot s.M) => fun X =>
      if Ray.order a = 2 then Ray.coefficient s.p.s₂ s.ε 0 U X a else 0)
    ?_ ((absolute U).1.subtype _) ?_
  · intro a
    split
    · unfold Ray.coefficient Occurrence.power Finsupp.prod
      exact ((continuous_finsetProd _ (fun i _ =>
        (Ball.Slot.joint_cont s.p.s₂ s.ε 0 i).pow _)).mul continuous_const).continuousOn
    exact continuousOn_const
  intro a X g
  split
  · exact Evaluation.bounded (TwoFields.point _ _ (high_unit s.src X g)
      (by intro _; simp)) a.val U
  simp

include hR in
theorem high_cont (U : TwoFields.Mixed s.l s.M (AngleSlot s.M)) :
    Continuous (highPiece s U) := by
  have t : Continuous (fun X : Modes s.l s.M => stretch X) :=
    continuous_const.max continuous_norm
  have b : Continuous (fun X : Modes s.l s.M => (stretch X)⁻¹ • X) :=
    (t.inv₀ (fun X => (stretch_pos X).ne')).smul continuous_id
  have c := (high_cont_on U).comp_continuous b (stretch_box hR)
  have e : highPiece s U = fun X => (stretch X:ℂ)^2 *
      highPiece s U ((stretch X)⁻¹ • X) := by
    funext X
    rw [← piece_homogeneous,smul_inv_smul₀ (stretch_pos X).ne']
  rw [e]
  exact ((Complex.continuous_ofReal.comp t).pow 2).mul c

include r wp hR in
theorem coefficient_growth :
    Growth (evenPart s T (φ i)) (w i) 1 ∧ Growth (oddPartAt s T (φ i)) (w i) 1 := by
  have k : coefficient s T (φ i) =
      fun X => (w i:ℂ) * highPiece s (D i) X := by
    funext X
    exact (all_directions T r i wp hR X).limUnder_eq
  have c : Continuous (coefficient s T (φ i)) := by
    rw [k]
    exact continuous_const.mul (high_cont hR _)
  have a (X : Modes s.l s.M) (u : ∀ j, ‖X j‖ ≤ 1) :
      ‖coefficient s T (φ i) X‖ ≤ w i := by
    have hx : X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε) := by
      intro j
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (u j).trans hR
    rw [k,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp]
    exact mul_le_of_le_one_right wp.le (s.piece_size r i X hx)
  have b (t : ℝ) (X : Modes s.l s.M) :
      coefficient s T (φ i) (t • X) = ((t^2:ℝ):ℂ) * coefficient s T (φ i) X := by
    simp only [k,piece_homogeneous,Complex.ofReal_pow,mul_left_comm]
  refine ⟨homogeneous_bound wp.le (Complex.continuous_re.comp c) ?_ (fun X u =>
    (Complex.abs_re_le_norm _).trans (a X u)),homogeneous_bound wp.le (Complex.continuous_im.comp c) ?_ (fun X u =>
    (Complex.abs_im_le_norm _).trans (a X u))⟩
  · intro t X
    rw [evenPart,b,Complex.re_ofReal_mul]
    rfl
  intro t X
  rw [oddPartAt,b,Complex.im_ofReal_mul]
  rfl

#print axioms high_cont
#print axioms coefficient_growth
end YMCS.Torus.ParityClover.Flow
end
