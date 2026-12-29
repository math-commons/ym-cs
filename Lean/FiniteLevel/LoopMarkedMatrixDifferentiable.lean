import LoopMarkedMatrixTurn
/-!
# Differentiability at zero forced by the actual lift and entry series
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
open YMCS.SeriesGradient YMCS.Marked.Analytic
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion

def direction (s : Scale l m H) (ε : ℝ) :
    Modes l M →ₗ[ℝ] (Slot l M ⊕ AngleSlot M → ℝ) where
  toFun X := physicalRow s ε X 0
  map_add' X Y := by
    funext i
    cases i <;> simp [physicalRow,highArgument,mul_add]
  map_smul' a X := by
    funext i
    cases i <;> simp [physicalRow,highArgument]
    ring

variable {R₀ : Series (AngleSlot (fine l M))} {φ : Field (fine l M) → ℂ}
  (h : FieldSeries t b φ R₀)

include src row hb W h

lemma agrees (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    evaluateReal (subst R₀ L) (direction s ε X) = φ (displaced W ε X) := by
  have hu := high_unit src.source X hX
  have z : Box (direction s ε X) := by
    rintro (i|i)
    · exact hu i
    simp [direction,physicalRow]
  have u := lift_unit (le_refl (rateOut s)) (rate_pos s).le L row.reads
  have e : rc (direction s ε X) = TwoFields.combined
      (highArgument (scaleHigh s) ε X) (rc (0:AngleSlot M → ℝ)) := by
    funext i
    cases i <;> rfl
  have a := ev_row _ _ _ _ R₀ u _ _ hu (rc_unit (unit_box (by simp : ‖(0:AngleSlot M → ℝ)‖ ≤ 1)))
  rw [eval_eq _ _ z]
  change ev (rc (direction s ε X)) _ = _
  rw [e]
  exact a.trans (observed_field src row hb W h X hX)

theorem deriv_field : DifferentiableAt ℝ (fun X => φ (displaced W ε X)) 0 := by
  let w := (direction (M:=M) s ε).toContinuousLinearMap
  have d : DifferentiableAt ℝ (evaluateReal (subst R₀ L)) (w 0) := by
    rw [map_zero]
    exact (YMCS.SeriesGradient.derivative _ _ (by simp)).differentiableAt
  refine (d.comp 0 w.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [Metric.closedBall_mem_nhds 0 (radius_positive src)] with X hX
  refine (agrees src row hb W h X ?_).symm
  rw [box_balls]
  exact fun i => (norm_le_pi_norm X i).trans (by simpa using hX)

#print axioms direction
#print axioms agrees
#print axioms deriv_field
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
