import MassBalance
import MassChoice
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

/-- Total retained variation divided by the original Wilson integral. -/
def relativeMass (l : ℕ+) (k : ℤ) (M : Shape) (F : ℝ) (n : ℕ) (y : ℝ) :=
  y / (Z (inputGrid l n M) (F*l.val^n) k).re

lemma Quoted.returned {x y : ℝ} (r : Quoted p D M F n x y) (f : 0 < F) :
    relativeMass l k M F n y ≤
      exp (discrepancy (source l k M F n) x + tiltPrice p D M F) := by
  have s : 0 ≤ F*l.val^n := by positivity
  have q : 0 < (source l k M F n).reference :=
    Laws.reference_pos (Laws.actual_positive _ _ _)
  have e : (Z (inputGrid l n M) (F*l.val^n) k).re = ‖(source l k M F n).trace‖ :=
    (Bridge.Chart.signed_norm s k _).symm
  rw [relativeMass,e]
  apply two_ratios (mul_pos (exp_pos x) q) (source_pos l k M f n) _ r.2
  rw [log_div (mul_pos (exp_pos x) q).ne' (source_pos l k M f n).ne',
    log_mul (exp_pos _).ne' q.ne',log_exp]
  exact le_rfl

def Setup.rate (p : Setup l τ k) (D : ℝ) :=
  p.slope D + 15*p.transport

def allowance (m : ℕ+) (V U C E K : ℝ) :=
  V*U^3/count (doubled m) * max (8*C+14*E+7*(K+15/2*log U)) 0

theorem mass_transfer {C E K U x y : ℝ} {d h : ℕ → ℝ} {j : ℕ}
    (b : 0 < B) (u : B ≤ U) (v : 0 < V) (s : WindowSize a V (B*l.val^j) M)
    (t : Tall (2*(l.val^j*m.val)) M)
    (f : Anchor p (doubled m) B (n+j) C d) (g : Anchor p (halved m) B (n+j) E h)
    (q : positiveCost l k m B (n+j) ≤ K + 15/2 * log B)
    (r : Quoted p D M (B*l.val^j) n x y) :
    relativeMass l k M (B*l.val^j) n y ≤
      exp (p.base + allowance m V U C E K +
        p.rate D * (count M/(B*l.val^j)^3) * (B*l.val^j) +
        remainder (copies l m j M) x (d n) (h n)) := by
  apply (r.returned (by positivity)).trans
  apply exp_le_exp.mpr
  have a₁ := balanced_boxes (x := x) b t f g q
  have a₂ : 8*C + 14*E + 7*(K+15/2*log B) ≤ max (8*C+14*E+7*(K+15/2*log U)) 0 :=
    le_trans (by linarith only [log_le_log b u]) (le_max_left _ _)
  have a₃ := (mul_le_mul_of_nonneg_left a₂ (copies_pos l m j M).le).trans
    (mul_le_mul_of_nonneg_right (copies_bound l m b v u s) (le_max_right _ _))
  have z : (1:ℝ) ≤ l.val := by exact_mod_cast l.property
  have r₀ : 0 ≤ p.transport := div_nonneg (cost_pos l p.p₂ p.p₃).le (sub_nonneg.mpr z)
  have i : 0 ≤ p.transport * (count M/(B*l.val^j)^3) * B :=
    mul_nonneg (mul_nonneg r₀ (div_nonneg (Forest.count_pos M).le (by positivity))) b.le
  unfold Setup.rate allowance tiltPrice
  linarith only [a₁,a₃,i]

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
