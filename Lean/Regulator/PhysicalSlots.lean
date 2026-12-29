import CenterReadback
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

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}
variable (gate : Gate t) (cover : Covers t q d) (core : AtCore B P Q E q m H r D)
  (hu : ‖u‖ < d) (rep : ReadsCenter B t Y)


def hessAt (E : Branch l M β τ P) (w : Space M) :=
  hessian (Slice.physical E) (w,0)

theorem hess_entry (i j : Slot l M) (a : Space M) :
    mat (hessAt E a) i j =
      (Stationary.block (Slice.physical E) (a,0) (pulse j.1 j.2) (pulse i.1 i.2) : ℂ) := by
  rw [mat,Matrix.of_apply,← test_axis,hessAt,Stationary.pairing]

theorem mat_faithful {T O : Op l M} (e : mat T = mat O) : T = O := by
  apply LinearMap.ext
  intro x
  ext i j
  change T x i j = O x i j
  rw [apply_op (i,j) T,apply_op (i,j) O]
  refine sum_congr rfl fun k _ => congrArg (· * x k.1 k.2) ?_
  exact Complex.ofReal_injective (congrArg (fun w => w (i,j) k) e)

include core gate cover hu in
theorem hess_at (i j : Slot l M) :
    ContDiffAt ℝ ω (fun w => mat (hessAt E (angleInput t w)) i j) u := by
  have a := (core.kinetic.localAt _ (cover.2.2 hu)).2.2.2.1
  rw [angle_coord gate cover hu] at a
  have y₀ := (regular_block a).comp u
    ((angle_input_at gate cover hu).prodMk (contDiffAt_const (c := 0)))
  simp only [hess_entry]
  exact Germ.cx ((y₀.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

end
end YMCS.Torus.Vacuum.Slice.Continuation
