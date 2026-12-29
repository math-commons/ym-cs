import AnalyticPrediction
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open Finset Filter
namespace YMCS.MeanSeries
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Torus YMCS.Torus.Vacuum
open scoped Classical
noncomputable section
variable {J : Type*} [AddCommMonoid J] {M : Shape} {l : ℕ+}

open scoped Matrix.Norms.Operator NNReal
open NormedSpace

lemma op_entry (X : Two (A J)) (i j : Fin 2) : ‖X i j‖ ≤ ‖X‖ := by
  change (↑‖X i j‖₊ : ℝ) ≤ ↑‖X‖₊
  rw [Matrix.linfty_opNNNorm_def,NNReal.coe_le_coe]
  exact (single_le_sum (f := fun j => ‖X i j‖₊) (fun _ _ => zero_le) (mem_univ j)).trans
    (Finset.le_sup (f := fun i => ∑ j, ‖X i j‖₊) (mem_univ i))

lemma op_norm (X : Two (A J)) {h : ℝ} (b : ∀ i j, ‖X i j‖ ≤ h) :
    ‖X‖ ≤ 2*h := by
  have h0 := (norm_nonneg _).trans (b 0 0)
  let a : ℝ≥0 := ⟨2*h,by positivity⟩
  change (↑‖X‖₊ : ℝ) ≤ ↑a
  rw [Matrix.linfty_opNNNorm_def,NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [Fin.sum_univ_two,← NNReal.coe_le_coe,NNReal.coe_add]
  exact (add_le_add (b i 0) (b i 1)).trans_eq (two_mul h).symm

lemma exp_tail {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (x : R) :
      HasSum (fun n : ℕ => (((n+1).factorial:ℝ)⁻¹) • x^(n+1)) (exp x - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr (exp_series_hasSum_exp' (𝕂 := ℝ) x)

lemma exp_small {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (X : B) (hx : ‖X‖ ≤ 1) : ‖exp X - 1‖ ≤ 2 * ‖X‖ := by
  have a : ‖exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
    rw [Real.exp_eq_exp_ℝ,← (exp_tail X).tsum_eq]
    refine tsum_of_norm_bounded (exp_tail ‖X‖) fun n => ?_
    rw [norm_smul,Real.norm_of_nonneg (by positivity),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (by omega)) (by positivity)
  have e := Real.abs_exp_sub_one_le (x := ‖X‖) (by simpa using hx)
  rw [abs_of_nonneg (norm_nonneg X)] at e
  exact a.trans ((le_abs_self _).trans e)

set_option backward.isDefEq.respectTransparency false in
lemma exp_near (X : Two (A J)) {h : ℝ} (b : ∀ i j, ‖X i j‖ ≤ h) (hs : h ≤ 1/2) :
    Near (exp X) (4*h) := by
  have s := op_norm X b
  have e := exp_small X (by linarith)
  exact fun i j => (op_entry (exp X - 1) i j).trans (e.trans (by linarith))

set_option backward.isDefEq.respectTransparency false in
lemma read_exp (v : Value J) (X : Two (A J)) :
    read v (exp X) = exp (read v X) := by
  let f : Two (A J) →ₐ[ℝ] Two ℂ := (evaluate v).mapMatrix
  have hf : Continuous f := by
    refine continuous_matrix fun i j => ?_
    exact (test v).continuous.comp (continuous_id.matrix_elem i j)
  exact map_exp f hf X

set_option backward.isDefEq.respectTransparency false in
lemma neg_exp {X : Two (A J)} {g : SU} {v : Value J} (h : exp (read v X) = g.val) :
    read v (exp (-X)) = (g⁻¹).val := by
  have e : read v (-X) = -read v X := map_neg (evaluate v).mapMatrix _
  rw [read_exp,e,Matrix.exp_neg,h]
  exact Matrix.inv_eq_right_inv (show g.val * (g⁻¹).val = 1 from
    congrArg Subtype.val (mul_inv_cancel g))

end
end YMCS.MeanSeries
