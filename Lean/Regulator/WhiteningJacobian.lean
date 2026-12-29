import GaussianChange
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section

open Slice YMCS.HighForm
variable {l : ℕ+} {M : Shape} {F : Space2 l M → ℝ} {t : ℝ} (W : Form F)

lemma root_det :
    (LinearMap.det (root W.symm))^2 * LinearMap.det W.op = 1 := by
  have e : (root W.symm).comp (W.op.comp (root W.symm)) = 1 :=
    LinearMap.ext (HighForm.square W.symm W.positive)
  have h := congrArg LinearMap.det e
  rw [LinearMap.det_comp,LinearMap.det_comp,map_one] at h
  linarith

lemma determinant_pos : 0 < LinearMap.det W.op := by
  by_contra! k
  have w := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (LinearMap.det (root W.symm))) k
  linarith [root_det W]

theorem det_factor :
    |LinearMap.det (root W.symm)| = (Real.sqrt (LinearMap.det W.op))⁻¹ := by
  have p := determinant_pos W
  apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,inv_pow,Real.sq_sqrt p.le]
  exact eq_inv_of_mul_eq_one_left (root_det W)

def whiten (t : ℝ) : Modes l M →ₗ[ℝ] Modes l M :=
  let e := WithLp.linearEquiv 2 ℝ (Modes l M)
  e.toLinearMap.comp ((t • root W.symm).comp e.symm.toLinearMap)

lemma whiten_apply (t : ℝ) (X : Modes l M) :
    whiten W t X = (offset W t X).ofLp := rfl

theorem whiten_inj (p : 0 < t) : Function.Injective (whiten W t) := by
  intro X Y h
  have e : offset W t X = offset W t Y := WithLp.ofLp_injective 2 h
  unfold offset at e
  have a := smul_right_injective _ p.ne' e
  have u := congrArg (fun z => root W.symm (W.op z)) a
  simp only [HighForm.square W.symm W.positive] at u
  exact congrArg WithLp.ofLp u

theorem whiten_det (p : 0 < t) :
    |LinearMap.det (whiten W t)| =
      t^(3*Fintype.card (Free l M)) * (Real.sqrt (LinearMap.det W.op))⁻¹ := by
  have d : Module.finrank ℝ (Space2 l M) = 3 * Fintype.card (Free l M) := by
    rw [(WithLp.linearEquiv 2 ℝ (Modes l M)).finrank_eq]
    rw [Module.finrank_pi_fintype]
    simp [Triple,Axis,mul_comm]
  change |LinearMap.det (_ ∘ₗ (t • root W.symm) ∘ₗ _)| = _
  rw [LinearMap.det_conj,LinearMap.det_smul,d,abs_mul,
    abs_of_pos (pow_pos p _),det_factor W]

end
end YMCS.Torus.Vacuum.Angular
