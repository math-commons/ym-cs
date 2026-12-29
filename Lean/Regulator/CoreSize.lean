import CoreChoice
import CoreSettle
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
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

variable {X : CoreRows M} {J : Laws M} {w : AngleSlot M → ℝ}

def fee (p : Setup l τ k) (M : Shape) (D R : ℝ) :=
  count M*D*p.t^2*R + count M*p.T

lemma coord {w : AngleSlot M → ℝ} (b : ‖w‖ ≤ p.c) (i : AngleSlot M) :
    |w i| ≤ p.c := by simpa using (norm_le_pi_norm w i).trans b

lemma DescribesAt.fee_bound (z : DescribesAt p D F J X)
    (gate : Gate p.t) (r : ‖w‖ ≤ p.c) (f : |F| ≤ K) :
    ‖X.atAngle p.t F w‖ ≤ fee p M D K := by
  have e := smaller p
  have z₁ := p.room.live.le
  have b := (gate.inside (r.trans e.le)).trans r
  have h := (Complex.abs_re_le_norm _).trans
    ((FixedSeries.bound z₁ e.le (coord b) X.classical).trans z.1)
  have i := (FixedSeries.bound z₁ e.le (coord r) X.quantum).trans z.2.1
  have j := mul_le_mul_of_nonneg_right h (sq_nonneg p.t)
  rw [CoreRows.atAngle,fee]
  refine (norm_add_le ..).trans (add_le_add ?_ i)
  simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg p.t)]
  exact mul_le_mul j f (abs_nonneg F) (le_trans (by positivity) j)

lemma cap_cost (k : ℤ) (M : Shape) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ U : Field M,
      ‖determinant k U/determinant k (1 : Field M)‖ ≤ Y := by
  obtain ⟨Y,e⟩ := isCompact_univ.exists_bound_of_continuousOn
    (((determinant_continuous (N := M) k).div_const (determinant k (1 : Field M))).continuousOn)
  exact ⟨Y,(norm_nonneg _).trans (e 1 trivial),fun U => e U trivial⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
