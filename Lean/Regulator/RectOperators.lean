import DeckOperators
import RectStationary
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
variable {N : Shape}

variable (a₀ : Rect M N)

def pulled (a₀ : Rect M N) : (AngleSlot M → ℝ) →L[ℝ] (AngleSlot N → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v i => v ((a₀.project i.1.1,i.1.2),i.2)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

lemma pull_exp (t : ℝ) (u : AngleSlot M → ℝ) :
    expPoint t (pulled a₀ u) = a₀.copy (expPoint t u) := rfl

lemma pull_norm (u : AngleSlot M → ℝ) : ‖pulled a₀ u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => norm_le_pi_norm u ((a₀.project i.1.1,i.1.2),i.2)

variable {a : Rect M N} (g : Translation a)

def exchanged (g : Translation a) : (AngleSlot N → ℝ) →L[ℝ] (AngleSlot N → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v i => v ((g.turn i.1.1,i.1.2),i.2)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

lemma exchange_exp (t : ℝ) (u : AngleSlot N → ℝ) :
    expPoint t (exchanged g u) = g.roll (expPoint t u) := rfl

lemma exchange_norm (u : AngleSlot N → ℝ) : ‖exchanged g u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => norm_le_pi_norm u ((g.turn i.1.1,i.1.2),i.2)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
