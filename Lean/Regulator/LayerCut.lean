import LayerVectors
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

lemma run_zero (x : Vec N) : act 0 x = 0 := by simp [act]

lemma Cut.split (p : Cut P) (x y : Vec N) :
    ‖act P x + act (1-P) y‖^2 = ‖act P x‖^2 + ‖act (1-P) y‖^2 := by
  have h : inner ℂ (act P x) (act (1-P) y) = 0 := by
    have a : ContinuousLinearMap.adjoint (act P) = act P := by
      rw [← ContinuousLinearMap.star_eq_adjoint,act,← map_star,p.self]
    rw [← ContinuousLinearMap.adjoint_inner_right,a,← run_mul,
      mul_sub,mul_one,p.idem,sub_self,run_zero,inner_zero_right]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h

lemma Cut.balance (p : Cut P) (x : Vec N) :
    ‖act P x‖^2 + ‖act (1-P) x‖^2 = ‖x‖^2 := by
  rw [← p.split,← run_add,add_sub_cancel,run_one]

lemma Cut.contract (p : Cut P) (x : Vec N) : ‖act P x‖ ≤ ‖x‖ := by
  apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (norm_nonneg _)
  rw [← p.balance x]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma Cut.convex (p : Cut P) {u : ℝ} (b : u ∈ Set.Icc (0 : ℝ) 1) (x : Vec N) :
    ‖act (P + u • (1-P)) x‖ ≤ ‖x‖ := by
  rw [run_add,run_scale,← Complex.coe_smul,← map_smul]
  apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (norm_nonneg _)
  rw [p.split,← p.balance x,map_smul,Complex.coe_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg b.1]
  exact add_le_add le_rfl (pow_le_pow_left₀ (mul_nonneg b.1 (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) b.2) _)
end
end YMCS.Torus.WilsonFree.Layers
