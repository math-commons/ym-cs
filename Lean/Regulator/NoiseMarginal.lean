import NoiseRatio
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ : ℝ}

def score (s : ℝ) (e : Site M × Axis) (V : Field M) := exp (s/2*defect (V e))

lemma score_cont (s : ℝ) (e : Site M × Axis) : Continuous (score s e) :=
  continuous_exp.comp (continuous_const.mul (defect_continuous.comp (continuous_apply e)))

theorem one_marginal (s : ℝ) (e : Site M × Axis) :
    (∫ V : Field M, std s V * score s e V ∂prior M) =
      normal s ^ Fintype.card (Site M × Axis) * (normal (s/2) / normal s) := by
  let w := fun (i : Site M × Axis) (x : SU) =>
    factor s x * (if i = e then exp (s/2*defect x) else 1)
  have a (V : Field M) : std s V * score s e V = ∏ i, w i (V i) := by
    dsimp only [w]
    rw [prod_mul_distrib]
    simp [std,score]
  have b (i : Site M × Axis) : (∫ x, w i x ∂haar) =
      normal s * if i = e then normal (s/2)/normal s else 1 := by
    by_cases g : i = e
    · rw [if_pos g,mul_div_cancel₀ _ (normal_pos s).ne',normal]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [w,if_pos g,Slice.factor,← exp_add]; congr 1; ring)
    · simp [w,g,normal]
  simp_rw [a]
  unfold prior
  rw [integral_fintype_prod_eq_prod w]
  simp_rw [b]
  rw [prod_mul_distrib]
  simp

theorem conditional_score (s : ℝ) (e : Site M × Axis) (U : Field (fine l M)) :
    (∫ V, kernel l M s U V * score s e (V * (predict l M U)⁻¹) ∂prior M) =
      normal (s/2) / normal s := by
  letI := right_haar
  have h : MeasurePreserving (fun V => V * (predict l M U)⁻¹) (prior M) (prior M) := by
    unfold prior
    exact measurePreserving_mul_right _ _
  have a := ((cont_std s).mul (score_cont s e)).measurable.aestronglyMeasurable
    (μ := Measure.map (fun V => V * (predict l M U)⁻¹) (prior M))
  have k := integral_map h.measurable.aemeasurable a
  simp only [Pi.mul_apply] at k
  rw [h.map_eq,one_marginal] at k
  simp only [kernel,div_mul_eq_mul_div,integral_div,← k]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (normal_pos s).ne')

end
end YMCS.Torus.Vacuum.Forest
