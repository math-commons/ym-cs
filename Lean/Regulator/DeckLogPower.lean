import WideRoot
import TraceDisk
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
set_option autoImplicit false
open Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.HighForm.Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} {K q : ℝ}
    (h : A.IsSymmetric) (b : Bounds A (K*(1-q)) (K*(1+q)))
    (k : 0 < K) (u : q < 1)

include b k u in
lemma log_mode (i) :
    HasSum (fun n => (TraceSeries.coeff n • step A K ^ (n+1)) (h.eigenvectorBasis rfl i))
      ((Real.log K • (LinearMap.id : E →ₗ[ℝ] E) - applyReal h Real.log) (h.eigenvectorBasis rfl i)) := by
  obtain ⟨l,t⟩ := spectrum h b i
  have p := lt_of_lt_of_le (mul_pos k (sub_pos.mpr u)) l
  have v : |rate (h.eigenvalues rfl i) K| < 1 := by
    rw [rate,abs_lt]
    constructor
    · have z : h.eigenvalues rfl i / K ≤ 1+q := (div_le_iff₀ k).mpr (t.trans_eq (mul_comm _ _))
      linarith
    linarith [div_pos p k]
  have a := h.apply_eigenvectorBasis rfl i
  have z := Real.hasSum_pow_div_log_of_abs_lt_one v
  rw [rate,sub_sub_cancel,Real.log_div p.ne' k.ne',neg_sub] at z
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,on_vector _ _ a,
    mode a,smul_smul,← sub_smul]
  refine (z.smul_const _).congr_fun fun n => ?_
  rw [TraceSeries.coeff,rate,div_eq_mul_inv _ ((n:ℝ)+1),mul_comm]
  rfl

include b k u in
theorem log_expansion (x : E) :
    HasSum (fun n => (TraceSeries.coeff n • step A K ^ (n+1)) x)
      ((Real.log K • (LinearMap.id : E →ₗ[ℝ] E) - applyReal h Real.log) x) := by
  rw [← (h.eigenvectorBasis rfl).sum_repr x]
  simp only [map_sum,map_smul]
  exact hasSum_sum fun i _ => (log_mode h b k u i).const_smul _

end YMCS.HighForm.Series
end
