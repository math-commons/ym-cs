import RootPowers

open Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.HighForm.Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} {m K : ℝ}

def piece (A : E →ₗ[ℝ] E) (K : ℝ) (n : ℕ) :=
  ((Real.sqrt K)⁻¹ * c n) • (step A K)^n

variable (h : A.IsSymmetric) (b : Bounds A m K) (p : 0 < m) (k : 0 < K) (s : m ≤ K)

include b p k in
lemma mode_sum (i) :
    HasSum (fun n => piece A K n (h.eigenvectorBasis rfl i))
      (root h (h.eigenvectorBasis rfl i)) := by
  obtain ⟨l,u⟩ := spectrum h b i
  have a := h.apply_eigenvectorBasis rfl i
  rw [root,on_vector _ _ a]
  simp only [piece,LinearMap.smul_apply,mode a,smul_smul]
  exact (scaled (p.trans_le l) k u).smul_const _

include b p k in
theorem expansion (x : E) :
    HasSum (fun n => piece A K n x) (root h x) := by
  rw [← (h.eigenvectorBasis rfl).sum_repr x]
  simp only [map_sum,map_smul]
  exact hasSum_sum fun i _ => (mode_sum h b p k i).const_smul _

include h b k s in
lemma piece_bound (x : E) (n : ℕ) :
    ‖piece A K n x‖ ≤ (Real.sqrt K)⁻¹ * rate m K ^ n * ‖x‖ := by
  rw [piece,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (coeff n).1),mul_assoc (Real.sqrt K)⁻¹ (rate _ _ ^ n)]
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) (coeff n).2)
    (powers h b k s x n) (norm_nonneg _) (by positivity)

variable {a : ℝ}

lemma choose_decay {L : ℝ} (p : 0 < m) (k : 0 < K) :
    ∃ α : ℝ, 0 < α ∧ Real.exp (2*α*L) * rate m K < 1 := by
  have e : Continuous (fun α : ℝ => Real.exp (2*α*L) * rate m K) := by fun_prop
  have t : Real.exp (2*0*L) * rate m K < 1 := by simpa using below p k
  obtain ⟨α,hα,q⟩ := (eventually_mem_nhdsWithin.and
    ((e.continuousAt.continuousWithinAt (s := Set.Ioi 0)).tendsto.eventually (gt_mem_nhds t))).exists
  exact ⟨α,hα,q⟩

end YMCS.HighForm.Series
end
