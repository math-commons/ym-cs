import ContinuingGerms
import UniformLinkBall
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

def out (X : Slot l M → OutputSeries M) (u : AngleSlot M → ℝ) : Slot l M → ℝ :=
  fun i => (evaluateReal (X i) u).re

theorem out_eq (u : AngleSlot M → ℝ) (a : ∀ i, |u i| ≤ 1) :
    out X u = ScoreRows.value X u a := by
  funext i
  rw [out,eval_eq _ _ a]
  rfl

theorem out_regular {u : AngleSlot M → ℝ} (a : ‖u‖ < 1) :
    ContDiffAt ℝ ω (out X) u := by
  rw [contDiffAt_pi]
  intro i
  exact Complex.reCLM.contDiff.contDiffAt.comp _ (analytic_eval (X i) a)

lemma out_bound (c : ScoreRows.Chart B hr σ b t X)
    (u : AngleSlot M → ℝ) (a : ∀ i, |u i| ≤ 1) (j : Slot l M) :
    |out X u j| ≤ 1/2 := by
  rw [out_eq u a]
  have y := small_read c.rows (unitPoint u a) j
  rwa [c.real u a j,Complex.norm_real,Real.norm_eq_abs] at y

lemma out_solves (c : ScoreRows.Chart B hr σ b t X)
    (u : AngleSlot M → ℝ) (a : ∀ i, |u i| ≤ 1) :
    grad l M β τ A (pair σ b t u (out X u)) = 0 := by
  rw [out_eq u a]
  exact (c.solves u a).1

theorem vector_regular (x : Slot l M → ℝ) : ContDiffAt ℝ ω vector x := by
  rw [contDiffAt_piLp]
  intro i
  rw [contDiffAt_piLp]
  intro j
  exact contDiffAt_pi.mp (contDiffAt_id (𝕜 := ℝ) (n := ω) (x := x)) (i,j)

end
end YMCS.Torus.Vacuum.Slice.Continuation
