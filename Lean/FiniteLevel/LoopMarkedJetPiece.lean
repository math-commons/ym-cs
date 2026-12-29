import LoopMarkedJetSource

/-!
# Continuity and integrability of arbitrary homogeneous pieces on the conditioned cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)

open Slice.BoundMarks (Live)

lemma joint_cont (s : Scale l m H) (ε : ℝ) (x : J → ℂ) (i : Slot l M ⊕ J) :
    Continuous (fun X : Modes l M => TwoFields.combined (highArgument (scaleHigh s) ε X) x i) := by
  rcases i with i|i <;> simp [TwoFields.combined,highArgument] <;> fun_prop

include src hx in
theorem piece_cont (U : TwoFields.Mixed l M J) (d : ℕ) :
    ContinuousOn (piece s ε x U d) (Gibbs.box (Free l M) (δ/ε)) := by
  refine continuousOn_tsum
    (f:=fun a : Live l M J => fun X =>
      if Ray.order a = d then Ray.coefficient s ε x U X a else 0)
    ?_ ((absolute U).1.subtype _) ?_
  · intro a
    split
    · unfold Ray.coefficient Occurrence.power Finsupp.prod
      exact ((continuous_finsetProd _ (fun i _ =>
        (joint_cont s ε x i).pow _)).mul continuous_const).continuousOn
    exact continuousOn_const
  intro a X g
  split
  · exact Evaluation.bounded (TwoFields.point _ _ (high_unit src.source X g) hx) a.val U
  simp

lemma box_integral {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 < r)
    {f : (ι → T) → ℂ} (h : ContinuousOn f (Gibbs.box ι r)) :
    Integrable f (product ι r) := by
  letI : IsProbabilityMeasure (product ι r) := YMCS.Gibbs.prob_cube ι _ hr
  have t := YMCS.Gibbs.cube (I:=ι) (volume : Measure T) hr
  have z := h.integrableOn_compact (μ:=product ι r) t.compact
  unfold IntegrableOn at z
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂product ι r, _ from t.full)] at z
  exact z

include src in
lemma radius_positive : 0 < δ/ε :=
  div_pos (physical_disc src.source).2.1 (physical_disc src.source).1

include src hx in
theorem first_piece_integral (U : TwoFields.Mixed l M J) (d : ℕ) :
    Integrable (fun X => O 0 X * piece s ε x U d X) (product (Free l M) (δ/ε)) := by
  have v := box_integral (radius_positive src) (piece_cont src hx U d)
  have t := YMCS.Gibbs.cube (I:=Free l M) (volume : Measure T) (radius_positive src)
  refine (first_integrable src).mul_bdd v.aestronglyMeasurable (c:=‖U‖) ?_
  filter_upwards [t.full] with X hX
  exact Ray.piece_bound s ε x U X hx (high_unit src.source X hX) d

#print axioms joint_cont
#print axioms piece_cont
#print axioms box_integral
#print axioms radius_positive
#print axioms first_piece_integral
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
