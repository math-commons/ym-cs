import MaskWindow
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

/-- Two sums of rows on the observation grid. We keep the real
classical and complex interacting terms separate. -/
structure CoreRows (M : Shape) where
  classical : OutputSeries M
  quantum : OutputSeries M

def CoreRows.atAngle (X : CoreRows M) (t F : ℝ) (u : AngleSlot M → ℝ) : ℂ :=
  -((Scalar.value X.classical (enter t u)).re * t^2 * F : ℝ) + Scalar.value X.quantum u

def DescribesAt (p : Setup l τ k) (D F : ℝ) (J : Laws M) (X : CoreRows M) :=
  ‖X.classical‖ ≤ count M*D ∧ ‖X.quantum‖ ≤ count M*p.T ∧
  ∃ c : ℂ, c ≠ 0 ∧ ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ p.c →
    J.a (expPoint p.t u) =
      c * Complex.exp (X.atAngle p.t F u) * determinant k (expPoint p.t u)

lemma sum_paid (x : Site M → OutputSeries M) (b : ∀ i, ‖x i‖ ≤ A) :
    ‖∑ i, x i‖ ≤ count M*A := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => b i).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ]
  rfl

lemma sum_value (x : Site M → OutputSeries M) {u : AngleSlot M → ℝ} (h : Propagation.Box u) :
    sumAt x u = Scalar.value (∑ i, x i) u := by
  unfold sumAt
  simp only [← Scalar.read _ _ h,map_sum]

lemma sum_total (x : Site M → OutputSeries M) {u : AngleSlot M → ℝ} (h : Propagation.Box u) :
    YMCS.SeriesGradient.total x u = Scalar.value (∑ i, x i) u := by
  unfold YMCS.SeriesGradient.total
  simp only [eval_eq _ _ h,← Scalar.read _ _ h,map_sum]
  rfl

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
