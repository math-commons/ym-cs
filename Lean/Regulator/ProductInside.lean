import ClosedContraction
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}


variable {I J E : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

lemma joint_norm (u : J → ℝ) (x : I → ℝ) :
    ‖Sum.elim x u‖ ≤ max ‖u‖ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr
  rintro (i|i)
  · exact (norm_le_pi_norm x i).trans (le_max_right _ _)
  exact (norm_le_pi_norm u i).trans (le_max_left _ _)

theorem joint_at {f : E → J → ℝ} {g : E → I → ℝ}
    (a : ContDiffAt ℝ ω f p) (b : ContDiffAt ℝ ω g p) :
    ContDiffAt ℝ ω (fun y => Sum.elim (g y) (f y)) p := by
  apply contDiffAt_pi.mpr
  rintro (i|i)
  · exact contDiffAt_pi.mp b i
  exact contDiffAt_pi.mp a i

theorem vector_at {f : E → Slot l M → ℝ} (a : ContDiffAt ℝ ω f p) :
    ContDiffAt ℝ ω (fun y => vector (f y)) p :=
  (contDiffAt_piLp 2).mpr fun i =>
    (contDiffAt_piLp 2).mpr fun j => contDiffAt_pi.mp a (i,j)

theorem chart_at {f : E → AngleSlot M → ℝ} (a : ContDiffAt ℝ ω f p) :
    ContDiffAt ℝ ω (fun y => atField t (f y)) p :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    contDiffAt_const.mul (contDiffAt_pi.mp a (i,j))

end
end YMCS.Torus.Vacuum.Slice.Continuation
