import QuotientSlice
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

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

variable {X : OutputSeries M} {Y : OutputSeries N} {i : LawIndex}

lemma line_diff {U : Set ℂ} (o : IsOpen U) (s : Rect M N)
    (X : OutputSeries M) (Y : OutputSeries N) (z : ℂ → AngleSlot M → ℂ)
    (e : ∀ j, DifferentiableOn ℂ (fun w => z w j) U)
    (v : ∀ w ∈ U, ∀ j, ‖z w j‖ ≤ 1) :
    DifferentiableOn ℂ (fun w => analyticDifference s X Y (z w)) U := by
  have x := complex_on X z o e v
  have y := complex_on Y (fun w => upValue s (z w)) o (fun j => e _)
    (fun w h j => v _ h _)
  exact ((x.sub_const _).div_const _).sub ((y.sub_const _).div_const _)

lemma split_diff {z : AngleSlot M → ℂ} (v : ‖z‖ ≤ p.c/6)
    (s : Rect M N) (X : OutputSeries M) (Y : OutputSeries N) :
    DifferentiableOn ℂ (fun w => analyticDifference s X Y (splitting z w))
      (Metric.closedBall (0:ℂ) 4) := by
  have u : DifferentiableOn ℂ (fun w => analyticDifference s X Y (splitting z w))
      (Metric.ball (0:ℂ) 5) := by
    apply line_diff Metric.isOpen_ball s X Y (splitting z)
    · intro j
      unfold splitting
      fun_prop
    exact fun _ h => split_unit v h
  exact u.mono (Metric.closedBall_subset_ball (by norm_num))

lemma split_bounded (q : QuantumRow p F J i X) (r : QuantumRow p F J' i Y)
    {z : AngleSlot M → ℂ} (v : ‖z‖ ≤ p.c/6) (s : Rect M N)
    {w : ℂ} (h : ‖w‖ ≤ 4) :
    ‖analyticDifference s X Y (splitting z w)‖ ≤ 8*p.T := by
  have e := split_unit v (w := w) (by simpa using h.trans_lt (by norm_num))
  exact (norm_sub_le _ _).trans ((add_le_add (complex_budget q e)
    (complex_budget r (z := upValue s (splitting z w)) (fun _ => e _))).trans_eq (by ring))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
