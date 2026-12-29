import EarnLaws
import JointSources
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

open Comparison
variable {T : Axis → Series Axis}


open Forest (LawIndex component)
variable {U : Field M → ℝ} {I J Z : Field M → ℂ}

lemma out_add (G H : Dens M) (u : AngleSlot M → ℝ) (hu : Propagation.Box u) :
    YMCS.SeriesGradient.total (G+H) u =
      YMCS.SeriesGradient.total G u + YMCS.SeriesGradient.total H u := by
  simp only [YMCS.SeriesGradient.total,Pi.add_apply,eval_eq _ _ hu,map_add,sum_add_distrib]

theorem pair_income {c₁ c₂ : ℂ} {G H : Dens M} (a : income U I b c₁ G)
    (p : income U J b c₂ H) (y : ∀ V, I V * J V = Z V * Complex.exp (-(U V:ℂ))) :
    income U Z b (c₁*c₂) (G+H) := by
  refine ⟨mul_ne_zero a.1 p.1,fun v hv => ?_⟩
  apply mul_right_cancel₀ (Complex.exp_ne_zero (-(U (lift (atField b v)):ℂ)))
  rw [← y,a.2 _ hv,p.2 _ hv,out_add G H v hv,Complex.exp_add,Complex.exp_add,Complex.exp_add,
    Complex.exp_add]
  ring

theorem empty_income (U : Field M → ℝ) :
    income U (fun V => (Real.exp (-(U V)):ℂ)) b 1 0 := by
  refine ⟨one_ne_zero,fun v hv => ?_⟩
  simp [YMCS.SeriesGradient.total,eval_eq _ _ hv,Complex.ofReal_exp]

end
end YMCS.Torus.Vacuum.Slice.Continuation
