import MassStretch
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Coupling
variable {m : ℕ+} {B γ A : ℝ}

/-- Combined error on the common prefix. The coefficient of an
extensive scalar vanishes since the half has half the cube's volume. -/
def remainder (w x d h : ℝ) := x + w*(14*h-8*d)

lemma three_boxes {M₁ M₂ : Shape} {W : Laws M₁} {U : Laws M₂} {Y : Laws M}
    {w : ℝ} (s : W.positive) (v : Y.positive) (z : 0 < ‖W.trace‖)
    (g : Pressure W Y w (2*log ‖U.trace‖-log ‖W.trace‖)) (x d h : ℝ) :
    discrepancy Y x ≤ remainder w x d h +
      w*(8*discrepancy W d-14*discrepancy U h+7*(2*log U.reference-log W.reference)) := by
  have u := mul_pos (exp_pos (-(7*w*(2*log ‖U.trace‖-log ‖W.trace‖))))
    (rpow_pos_of_pos z w)
  have a := log_le_log v.1 g.pure
  have b := log_le_log v.2 g.pair
  have c := log_le_log u g.secant
  rw [log_rpow s.1] at a
  rw [log_rpow s.2] at b
  rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos z w).ne',log_exp,log_rpow z] at c
  unfold discrepancy remainder
  rw [reference_log s,reference_log v]
  linarith only [a,b,c]

lemma Anchor.prefix {C : ℝ} {x : ℕ → ℝ} {j : ℕ}
    (a : Anchor p M B (n+j) C x) :
    |discrepancy (source l k M B (n+j)) (x n)| ≤
      C + p.transport * (count M/B^3) * (B*l.val^j-B) := by
  have h := a.2.2 n (Nat.le_add_right n j)
  rw [Nat.add_sub_cancel_left] at h
  have e : discrepancy (source l k M B (n+j)) (x n) =
      discrepancy (source l k M B (n+j)) (x (n+j)) + (x n-x (n+j)) := by
    unfold discrepancy
    ring
  rw [e]
  exact (abs_add_le ..).trans (add_le_add a.2.1 h)

lemma source_pos (l : ℕ+) (k : ℤ) (M : Shape) (b : 0 < B) (n : ℕ) :
    0 < ‖(source l k M B n).trace‖ := by
  unfold source
  have c : 0 ≤ B*l.val^n := by positivity
  rw [Bridge.Chart.signed_norm c]
  exact (Torus.strict_trace _ c _).2

theorem balanced_boxes {C E K : ℝ} {x : ℝ} {d h : ℕ → ℝ} {j : ℕ}
    (b : 0 < B) (t : Tall (2*(l.val^j*m.val)) M)
    (f : Anchor p (doubled m) B (n+j) C d) (g : Anchor p (halved m) B (n+j) E h)
    (q : positiveCost l k m B (n+j) ≤ K) :
    discrepancy (source l k M (B*l.val^j) n) x ≤
    remainder (copies l m j M) x (d n) (h n) +
      copies l m j M * (8*C + 14*E + 7*K) +
      15*p.transport * (count M/(B*l.val^j)^3) * (B*l.val^j-B) := by
  have s := source_pressure k n j b t
  have u := three_boxes (W := source l k (doubled m) B (n+j))
    (Y := source l k M (B*l.val^j) n) (Laws.actual_positive _ _ _) (Laws.actual_positive _ _ _)
    (source_pos l k (doubled m) b (n+j)) s x (d n) (h n)
  refine u.trans ?_
  have a := (abs_le.mp f.prefix).2
  have y := (abs_le.mp g.prefix).1
  have r : count (halved m) = count (doubled m)/2 := by rw [ratio_double]; ring
  rw [r,div_right_comm (count (doubled m)) 2 (B^3)] at y
  unfold positiveCost at q
  rw [← copies_size l m j M B]
  have w := (copies_pos l m j M).le
  linarith only [mul_le_mul_of_nonneg_left a w,mul_le_mul_of_nonneg_left y w,
    mul_le_mul_of_nonneg_left q w]

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
