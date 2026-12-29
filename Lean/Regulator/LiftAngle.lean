import ScalarComplete
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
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

def origin (p : Setup l τ k) (M : Shape) : AngleBox M p.c :=
  ⟨0,by rw [norm_zero]; exact p.room.live.le⟩

lemma box_convex (p : Setup l τ k) (M : Shape) :
    Convex ℝ {u : AngleSlot M → ℝ | ‖u‖ ≤ p.c} := by
  simpa only [Metric.closedBall,dist_zero_right] using
    convex_closedBall (0 : AngleSlot M → ℝ) p.c

lemma box_connected (p : Setup l τ k) (M : Shape) :
    SimplyConnectedSpace (AngleBox M p.c) := by
  letI : ContractibleSpace (AngleBox M p.c) :=
    (box_convex p M).contractibleSpace ⟨_,(origin p M).property⟩
  infer_instance

def Anchor (p : Setup l τ k) (J : Laws M) (P : AngleBox M p.c → ℂ) :=
  Continuous P ∧ P (origin p M) = 0 ∧ J.a 1 ≠ 0 ∧
    ∀ u : AngleBox M p.c, J.a (expPoint p.t u.val) = J.a 1 * Complex.exp (P u)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
