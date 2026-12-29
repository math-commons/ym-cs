import QuotientComplex
import Annulus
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


lemma radial_diff (s : Rect M N) (X : OutputSeries M) (Y : OutputSeries N)
    (z : AngleSlot M → ℂ) (v : ‖z‖ ≤ 1) :
    DiffContOnCl ℂ (fun w : ℂ => analyticDifference s X Y (w • z))
      (Metric.ball (0:ℂ) (p.c/6)) := by
  apply DifferentiableOn.diffContOnCl
  have t : DifferentiableOn ℂ (fun w : ℂ => analyticDifference s X Y (w • z))
      (Metric.ball (0:ℂ) 1) := by
    apply line_diff Metric.isOpen_ball s X Y (fun w => w • z)
    · intro i
      simp only [Pi.smul_apply,smul_eq_mul]
      fun_prop
    intro w hw j
    apply (norm_le_pi_norm (w • z) j).trans
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) v).trans
      (show ‖w‖ < 1 by simpa using hw).le
  exact t.mono (Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (by linarith [smaller p])))

def LocalBound (s : Rect M N) (X : OutputSeries M) (Y : OutputSeries N) (a B : ℝ) :=
  ∀ z : AngleSlot M → ℂ, ‖z‖ ≤ a → ‖analyticDifference s X Y z‖ ≤ B

lemma LocalBound.jets (h : LocalBound s X Y (p.c/6) B) (z : AngleSlot M → ℂ)
    (v : ‖z‖ ≤ 1) (j : ℕ) :
    ‖iteratedDeriv j (fun w : ℂ => analyticDifference s X Y (w • z)) 0‖ ≤
      j.factorial * B / (p.c/6)^j := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (show 0 < p.c/6 from div_pos p.room.live (by norm_num))
    (radial_diff s X Y z v) ?_
  intro w hw
  apply h
  rw [Metric.mem_sphere,dist_zero_right] at hw
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) v).trans_eq hw

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
