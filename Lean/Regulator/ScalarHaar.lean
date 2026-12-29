import ScalarInterval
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

lemma widths (M : Shape) (d : 0 ≤ D) (f : 1 ≤ F) (q : log F ≤ Forest.count M) :
    Forest.roofLog M C D (√F) ≤ (C+2*D+3)*Forest.count M - 3*Forest.count M*log F ∧
      -(C+3*D+2)*Forest.count M - 3*Forest.count M*log F ≤
        Forest.floorLog M C 0 D (√F) := by
  rw [Forest.roofLog,Forest.floorLog,log_sqrt (zero_le_one.trans f),
    show (Fintype.card (Forest.Node M):ℝ) = Forest.count M-1 by
      linarith only [Forest.count_node M]]
  have c := le_mul_of_one_le_right d (Forest.count_ge M)
  have z := Forest.count_pos M
  constructor <;> linarith only [q,d,c,z]

lemma fixed_log (M : Shape) : 2*log 2 ≤ 2*Forest.count M := by
  linarith only [Forest.count_ge M,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
