import ScalarSurface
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

open Torus.ObservationGrid (bare trim SurfaceBound)
open Torus.Bridge.Chart (bulkPrice extra area reciprocal)

variable {w : ℝ → ℕ → ℝ}

lemma to_rate {x u C : ℝ} {M : Shape}
    (b : |x - Forest.count M*u| ≤ C*(area M/F^2)) :
    |x/Forest.count M-u| ≤ C/F^2*reciprocal M := by
  have h := Forest.count_pos M
  rw [← mul_le_mul_iff_right₀ h,← abs_of_pos h,← abs_mul,abs_of_pos h,mul_sub,
    mul_div_cancel₀ _ h.ne']
  exact b.trans_eq (by unfold area; ring)

theorem SurfacePrice.pair (z : SurfacePrice p γ D w) (v : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ F in atTop, ∀ {M N : Shape}, SideFloor a F M → SideFloor a F N →
      ∀ n {I : Laws M} {J : Laws N}, ReadAt p γ D M F n I → ReadAt p γ D N F n J →
        |log ‖removed l k F n I‖/Forest.count M - log ‖removed l k F n J‖/Forest.count N| ≤
          C/F^2 * (reciprocal M+reciprocal N) := by
  obtain ⟨C,b,h⟩ := z _ v
  refine ⟨C,b,?_⟩
  filter_upwards [h] with F e M N x y n I J i j
  have f := to_rate (e x n i)
  have g := to_rate (e y n j)
  rw [abs_le] at f g ⊢
  constructor <;> linarith only [f.1,f.2,g.1,g.2]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
