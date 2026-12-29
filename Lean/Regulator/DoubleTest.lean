import ScaledTest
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

theorem partial_test (F : Series J) (dg : HasFDerivAt g D₀ x) (h : ‖g x‖ < 1/4)
    (e : D₀ u = c • Pi.single i 1) :
    fderiv ℝ (fun y => (evaluateReal F (g y)).re) x u =
      c * (evaluateReal (partialRow F i) ((4:ℝ) • g x)).re := by
  rw [real_test dg ((analytic_eval F (h.trans (by norm_num : (1:ℝ)/4 < 1))).differentiableAt
    (by simp)) e,read_partial F h]

def twice (i j : J) := partialRow (YMCS.SeriesGradient.marked L i) j

lemma first_test {f : E → ℝ} (e : D₀ u = c • Pi.single i 1)
    (dg : ∀ z, HasFDerivAt g D₀ z) (h : ‖g x‖ < 1/16)
    (a : f =ᶠ[𝓝 x] fun y => (YMCS.SeriesGradient.total L (g y)).re) :
    (fun z => fderiv ℝ f z u) =ᶠ[𝓝 x] fun z =>
      c * (evaluateReal (YMCS.SeriesGradient.marked L i) ((4:ℝ) • g z)).re := by
  filter_upwards [a.eventuallyEq_nhds, (dg x).continuousAt.norm.eventually
    (gt_mem_nhds (h.trans (by norm_num : (1:ℝ)/16 < 1/4)))] with z hz fz
  rw [hz.fderiv_eq]
  exact total_test L (dg z) fz e

theorem double_test {f : E → ℝ} (df : ContDiffAt ℝ ω f x)
    (e : D₀ u = c • Pi.single i 1) (d : D₀ v = c • Pi.single j 1)
    (dg : ∀ z, HasFDerivAt g D₀ z) (h : ‖g x‖ < 1/16)
    (a : f =ᶠ[𝓝 x] fun y => (YMCS.SeriesGradient.total L (g y)).re) :
    fderiv ℝ (fderiv ℝ f) x v u =
      c * (4*c) * (evaluateReal (twice L i j) ((16:ℝ) • g x)).re := by
  have w : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (df.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  let U := ContinuousLinearMap.apply ℝ ℝ u
  have q : fderiv ℝ (fun z => fderiv ℝ f z u) x v = fderiv ℝ (fderiv ℝ f) x v u :=
    DFunLike.congr_fun (U.hasFDerivAt.comp _ w.hasFDerivAt).fderiv v
  rw [← q,(first_test L e dg h a).fderiv_eq]
  have m : ‖(4:ℝ) • g x‖ < 1/4 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (4:ℝ) > 0)]
    linarith
  have r₀ := (dg x).const_smul (4:ℝ)
  have y₀ : ((4:ℝ) • D₀) v = (4*c) • Pi.single j 1 := by rw [_root_.smul_apply,d,smul_smul]
  have t₀ := partial_test (YMCS.SeriesGradient.marked L i) r₀ m y₀
  let T z := (evaluateReal (YMCS.SeriesGradient.marked L i) ((4:ℝ) • g z)).re
  have k : DifferentiableAt ℝ T x := by
    have q₀ := (analytic_eval (YMCS.SeriesGradient.marked L i)
      (m.trans (by norm_num : (1:ℝ)/4 < 1))).differentiableAt (by simp)
    exact Complex.reCLM.differentiableAt.comp x
      (q₀.comp (f := (4:ℝ) • g) x r₀.differentiableAt)
  rw [(k.hasFDerivAt.const_mul c).fderiv]
  change c * fderiv ℝ T x v = _
  rw [show fderiv ℝ T x v = _ from t₀,Pi.smul_apply,smul_smul]
  norm_num [twice,mul_assoc]

end
end YMCS.Torus.Vacuum.Slice.Continuation
