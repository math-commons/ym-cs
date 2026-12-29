import SignedBinomial

open Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.HighForm.Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} {K q : ℝ}
    (h : A.IsSymmetric) (b : Bounds A (K*(1-q)) (K*(1+q)))
    (k : 0 < K) (u : q < 1)

include b k u in
lemma wide_mode (i) :
    HasSum (fun n => piece A K n (h.eigenvectorBasis rfl i))
      (root h (h.eigenvectorBasis rfl i)) := by
  obtain ⟨l,t⟩ := spectrum h b i
  have p := lt_of_lt_of_le (mul_pos k (sub_pos.mpr u)) l
  have v : |rate (h.eigenvalues rfl i) K| < 1 := by
    rw [rate,abs_lt]
    constructor
    · have z : h.eigenvalues rfl i / K ≤ 1+q := (div_le_iff₀ k).mpr (t.trans_eq (mul_comm _ _))
      linarith
    linarith [div_pos p k]
  have a := h.apply_eigenvectorBasis rfl i
  rw [root,on_vector _ _ a]
  simp only [piece,LinearMap.smul_apply,mode a,smul_smul]
  exact (scaled_signed p k v).smul_const _

include b k u in
theorem wide_expansion (x : E) :
    HasSum (fun n => piece A K n x) (root h x) := by
  rw [← (h.eigenvectorBasis rfl).sum_repr x]
  simp only [map_sum,map_smul]
  exact hasSum_sum fun i _ => (wide_mode h b k u i).const_smul _

end YMCS.HighForm.Series
end
