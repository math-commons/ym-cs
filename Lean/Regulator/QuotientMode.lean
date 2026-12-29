import QuotientDefect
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


open YMCS.PeriodicCoefficient

lemma LocalBound.mode (h : LocalBound s X Y (p.c/6) B)
    (m : AngleSlot M →₀ ℕ) :
    (p.c/6)^deg m * ‖entry m (defectTerms s X Y)‖ ≤ B := by
  have a : 0 ≤ p.c/6 := (div_pos p.room.live (by norm_num : (0:ℝ) < 6)).le
  have d : p.c/6 ≤ 1 := by linarith [smaller p]
  apply coefficient_bound _ a d _ m
  intro g
  rw [defect_test]
  exact h _ ((pi_norm_le_iff_of_nonneg a).mpr fun j => (wheel_size a g j).le)

lemma slot_size (M : Shape) : (Fintype.card (AngleSlot M):ℝ) = 9*Forest.count M := by
  rw [Fintype.card_prod,show Fintype.card Axis = 3 by simp [Axis],Nat.cast_mul,
    Forest.count_link]
  norm_num
  ring

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
