import RectVolume
import RectAnchor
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

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}

open Forest.Coupling
theorem raw_discrepancy {C E K U x : ℝ} {d h : ℕ → ℝ} {j : ℕ}
    (b : 0 < B) (u : B ≤ U) (v : 0 < V) (s : WindowSize a V (B*l.val^j) M)
    (t : Tall (2*(l.val^j*m.val)) M)
    (f : Anchor p (doubled m) B (n+j) C d) (g : Anchor p (halved m) B (n+j) E h)
    (q : positiveCost l k m B (n+j) ≤ K + 15/2 * log B)
    (w : |remainder (copies l m j M) x (d n) (h n)| ≤ (count M/(B*l.val^j)^3)/(B*l.val^j))
    (v₀ : V = count M/(B*l.val^j)^3) (lo : 1 ≤ B*l.val^j) :
    discrepancy (source l k M (B*l.val^j) n) x ≤
      (1 + allowance m 1 U C E K)*V + 15*p.transport * V * (B*l.val^j) := by
  have a₁ := balanced_boxes (x := x) b t f g q
  have a₂ : 8*C + 14*E + 7*(K+15/2*log B) ≤ max (8*C+14*E+7*(K+15/2*log U)) 0 :=
    le_trans (by linarith only [log_le_log b u]) (le_max_left _ _)
  have a₃ := (mul_le_mul_of_nonneg_left a₂ (copies_pos l m j M).le).trans
    (mul_le_mul_of_nonneg_right (copies_bound l m b v u s) (le_max_right _ _))
  have z : (1:ℝ) ≤ l.val := by exact_mod_cast l.property
  have r₀ : 0 ≤ p.transport := div_nonneg (cost_pos l p.p₂ p.p₃).le (sub_nonneg.mpr z)
  have i : 0 ≤ p.transport * (count M/(B*l.val^j)^3) * B :=
    mul_nonneg (mul_nonneg r₀ (div_nonneg (Forest.count_pos M).le (by positivity))) b.le
  have y₀ := (abs_le.mp w).2.trans (div_le_self
    (show 0 ≤ count M/(B*l.val^j)^3 from v₀ ▸ v.le) lo)
  subst V
  rw [mul_div_assoc _ (U^3)] at a₃
  unfold allowance
  rw [one_mul]
  linarith only [a₁,a₃,i,y₀]



end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
