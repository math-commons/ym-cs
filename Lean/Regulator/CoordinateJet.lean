import CommonClassical

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)


def Tangent (φ : Angular.R → Angular.R) :=
  ContDiffAt ℝ ω φ 0 ∧ φ 0 = 0 ∧ HasFDerivAt φ (ContinuousLinearMap.id ℝ Angular.R) 0

lemma incoming : Tangent Angular.test := ⟨Angular.analytic,Angular.test_zero,Angular.linear⟩
lemma outgoing : Tangent Angular.undo := by
  have d := (undo_reg.differentiableAt (by simp)).hasFDerivAt
  have y : HasFDerivAt Angular.test (ContinuousLinearMap.id ℝ Angular.R) (Angular.undo 0) := by
    rw [undo_zero]
    exact Angular.linear
  have v : HasFDerivAt (Angular.test ∘ Angular.undo) (ContinuousLinearMap.id ℝ Angular.R) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) 0).congr_of_eventuallyEq undo_right
  have z : fderiv ℝ Angular.undo 0 = ContinuousLinearMap.id ℝ Angular.R := (y.comp 0 d).unique v
  exact ⟨undo_reg,undo_zero,z ▸ d⟩

def component (x : Angular.R) := (φ x j : ℂ)

lemma component_jet (a : Tangent φ) :
    ContDiffAt ℝ ω (component φ j) 0 ∧ component φ j 0 = 0 ∧
    ∀ x : Angular.R, fderiv ℝ (component φ j) 0 x = (x j:ℂ) := by
  exact ⟨(SeriesGradient.coord j).contDiff.contDiffAt.comp _ a.1,by simp [component,a.2.1],
    fun x => DFunLike.congr_fun ((SeriesGradient.coord j).hasFDerivAt.comp _ a.2.2).fderiv x⟩

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
