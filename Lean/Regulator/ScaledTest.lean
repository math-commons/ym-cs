import LocatedCenter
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

variable {I J : Type} [Fintype I] [Fintype J]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : I → Series J) {g : E → (J → ℝ)} {x u v : E}
  {D₀ : E →L[ℝ] (J → ℝ)} {i j : J} {c : ℝ}

lemma scale_four {z : J → ℝ} (h : ‖z‖ < 1/4) :
    ‖(4:ℝ) • z‖ < 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (4:ℝ) > 0)]
  linarith

lemma lift_point {z : J → ℝ} (h : ‖z‖ < 1) :
    Propagation.Box z := fun i => (norm_le_pi_norm _ i).trans h.le

lemma read_mark {z : J → ℝ} (h : ‖z‖ < 1/4) (i : J) :
    fderiv ℝ (YMCS.SeriesGradient.total L) z (Pi.single i 1) =
      evaluateReal (YMCS.SeriesGradient.marked L i) ((4:ℝ) • z) := by
  rw [eval_eq _ _ (lift_point (scale_four h)),marked_read,smul_smul]
  norm_num

lemma read_partial (F : Series J) {z : J → ℝ} (h : ‖z‖ < 1/4) (j : J) :
    fderiv ℝ (evaluateReal F) z (Pi.single j 1) =
      evaluateReal (partialRow F j) ((4:ℝ) • z) := by
  rw [eval_eq _ _ (lift_point (scale_four h)),partial_read,smul_smul]
  norm_num

lemma real_test {G : (J → ℝ) → ℂ} (dg : HasFDerivAt g D₀ x)
    (d : DifferentiableAt ℝ G (g x)) (e : D₀ u = c • Pi.single i 1) :
    fderiv ℝ (fun y => (G (g y)).re) x u =
      c * (fderiv ℝ G (g x) (Pi.single i 1)).re := by
  have h := (Complex.reCLM.hasFDerivAt.comp x (d.hasFDerivAt.comp _ dg)).fderiv
  change fderiv ℝ (Complex.reCLM ∘ (G ∘ g)) x u = _
  rw [h,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,e,map_smul,map_smul]
  rfl

theorem total_test (dg : HasFDerivAt g D₀ x) (h : ‖g x‖ < 1/4)
    (e : D₀ u = c • Pi.single i 1) :
    fderiv ℝ (fun y => (YMCS.SeriesGradient.total L (g y)).re) x u =
      c * (evaluateReal (YMCS.SeriesGradient.marked L i) ((4:ℝ) • g x)).re := by
  rw [real_test dg ((regular_total L (h.trans (by norm_num : (1:ℝ)/4 < 1))).differentiableAt
    (by simp)) e,read_mark L h]

end
end YMCS.Torus.Vacuum.Slice.Continuation
