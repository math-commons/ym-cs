import ScalarPatch
import ScalarTrace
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

variable {J : Laws M}

lemma ReadAt.recover (w : ReadAt p γ D M F n J) (f : 0 < F)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ) :
    log ‖removed l k F n J‖ = log ‖J.a 1‖ - rawLog l k M F n := by
  obtain ⟨_,v⟩ := w
  have b : J.a 1 ≠ 0 := alive budget p.room.live p.room.strict v .signed
  have u : (Z (inputGrid l n M) (F*l.val^n) k).re = ‖(source l k M F n).trace‖ :=
    (Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n) k _).symm
  rw [rawLog,u,removed,norm_div,log_div (norm_ne_zero_iff.mpr b) (source_pos l k _ f n).ne']

lemma finite_diff {x y u v E z C : ℝ}
    (a : |x-z*u| ≤ E) (b : |y-z*v| ≤ C*E) :
    |x-y-z*(u-v)| ≤ (1+C)*E := by
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
