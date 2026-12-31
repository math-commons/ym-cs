import ParityJointReading
import JetRefineExtract
/-!
# Unrestricted probes from the same marked series

The chart need only contain the unit box. Dilating the direction
in the second difference, while shrinking its step, leaves the
quadratic coefficient homogeneous on the entire input space.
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

def highPiece (s : PairStep 1) (U : TwoFields.Mixed s.l s.M (AngleSlot s.M))
    (X : Modes s.l s.M) := Torus.WilsonLoop.Marked.piece s.p.s₂ s.ε 0 U 2 X

lemma piece_homogeneous (U : TwoFields.Mixed s.l s.M (AngleSlot s.M))
    (a : ℝ) (X : Modes s.l s.M) :
    highPiece s U (a • X) = (a:ℂ)^2 * highPiece s U X := by
  change (∑' j : BoundMarks.Live s.l s.M (AngleSlot s.M), if Ray.order j = 2 then
    Ray.coefficient s.p.s₂ s.ε 0 U (a • X) j else 0) = (a:ℂ)^2 *
      (∑' j : BoundMarks.Live s.l s.M (AngleSlot s.M), if Ray.order j = 2 then
        Ray.coefficient s.p.s₂ s.ε 0 U X j else 0)
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [Ray.power_scale]
  split <;> simp_all only [mul_zero]

def stretch {V : Type} [NormedAddCommGroup V] (X : V) := max 1 ‖X‖
lemma stretch_pos {V : Type} [NormedAddCommGroup V] (X : V) : 0 < stretch X :=
  zero_lt_one.trans_le (le_max_left _ _)

include hR in
theorem stretch_box (X : Modes s.l s.M) :
    (stretch X)⁻¹ • X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε) := by
  intro j
  rw [Metric.mem_closedBall,dist_zero_right,Pi.smul_apply,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (stretch_pos X).le)]
  apply le_trans _ hR
  rw [inv_mul_le_iff₀ (stretch_pos X),mul_one]
  exact (norm_le_pi_norm X j).trans (le_max_right _ _)

lemma probe_dilate (f : s.InputField) (a : ℝ) (ha : 0 < a) (X : Modes s.l s.M)
    (c : ℂ) (h : Tendsto (Probe.second (s.explore T f X)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (Probe.second (s.explore T f (a • X))) (𝓝[>] 0) (𝓝 ((a:ℂ)^2*c)) := by
  have p : Tendsto (fun x => x*a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const a
    filter_upwards [self_mem_nhdsWithin] with x e using mul_pos e ha
  apply ((h.comp p).const_mul ((a:ℂ)^2)).congr'
  filter_upwards [self_mem_nhdsWithin] with x e
  have hx : 0 < x := e
  simp only [Function.comp_apply,Probe.second,PairStep.explore,smul_smul,neg_mul,
    zero_mul,Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']

include r wp hR in
theorem all_directions (X : Modes s.l s.M) :
    Tendsto (Probe.second (s.explore T (φ i) X)) (𝓝[>] 0)
      (𝓝 ((w i:ℂ) * highPiece s (D i) X)) := by
  have ha := stretch_pos X
  have k := chart_piece_limit _ r i wp (stretch_box hR X)
  rw [← form_unique T (s.probeCore r)] at k
  have t := probe_dilate T (φ i) _ ha _ _ k
  rw [smul_inv_smul₀ ha.ne'] at t
  convert t using 2
  change _ = (stretch X:ℂ)^2 * ((w i:ℂ) * highPiece s (D i) ((stretch X)⁻¹ • X))
  rw [piece_homogeneous,Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']

#print axioms piece_homogeneous
#print axioms probe_dilate
#print axioms all_directions
end YMCS.Torus.ParityClover.Flow
end
