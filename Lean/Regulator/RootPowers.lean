import RootScalar

open Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.HighForm.Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} {m K : ℝ}

def Bounds (A : E →ₗ[ℝ] E) (m K : ℝ) :=
  ∀ v, m * ‖v‖^2 ≤ inner ℝ (A v) v ∧ inner ℝ (A v) v ≤ K * ‖v‖^2

def step (A : E →ₗ[ℝ] E) (K : ℝ) := LinearMap.id - K⁻¹ • A

def rate (m K : ℝ) := 1 - m/K

lemma low (k : 0 < K) (s : m ≤ K) : 0 ≤ rate m K :=
  sub_nonneg.mpr ((div_le_one k).mpr s)

lemma below (p : 0 < m) (k : 0 < K) : rate m K < 1 := sub_lt_self _ (div_pos p k)

variable (h : A.IsSymmetric) (b : Bounds A m K) (p : 0 < m) (k : 0 < K) (s : m ≤ K)

include b in
lemma spectrum (i) : m ≤ h.eigenvalues rfl i ∧ h.eigenvalues rfl i ≤ K := by
  have a := b (h.eigenvectorBasis rfl i)
  rwa [h.apply_eigenvectorBasis,real_inner_smul_left,real_inner_self_eq_norm_sq,
    OrthonormalBasis.norm_eq_one,one_pow,mul_one,mul_one,mul_one] at a

lemma coords (x : E) (i) :
    (h.eigenvectorBasis rfl).repr (step A K x) i =
      rate (h.eigenvalues rfl i) K * (h.eigenvectorBasis rfl).repr x i := by
  simp only [step,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,
    map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
    h.eigenvectorBasis_apply_self_apply,rate]
  change _ - K⁻¹ * (h.eigenvalues rfl i * (h.eigenvectorBasis rfl).repr x i) = _
  ring

include h b k s in
lemma contraction (x : E) : ‖step A K x‖ ≤ rate m K * ‖x‖ := by
  apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (mul_nonneg (low k s) (norm_nonneg _))
  rw [← (h.eigenvectorBasis rfl).repr.norm_map (step A K x),
    ← (h.eigenvectorBasis rfl).repr.norm_map x,mul_pow,
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨a,t⟩ := spectrum h b i
  rw [coords,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (low k t),mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (low k t)
    (sub_le_sub_left (div_le_div_of_nonneg_right a k.le) 1) _) (sq_nonneg _)

include h b k s in
lemma powers (x : E) (n : ℕ) : ‖(step A K ^ n) x‖ ≤ rate m K ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' (rate _ _),Module.End.mul_apply,mul_assoc]
    exact (contraction h b k s _).trans (mul_le_mul_of_nonneg_left ih (low k s))

omit [FiniteDimensional ℝ E] in
lemma mode {u : ℝ} {x : E} (hx : A x = u • x) (n : ℕ) :
    (step A K ^ n) x = rate u K ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,map_smul,pow_succ]
    have a : step A K x = rate u K • x := by
      rw [step,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,hx,smul_smul,
        rate,sub_smul,one_smul,div_eq_inv_mul]
    rw [a,smul_smul]

end YMCS.HighForm.Series
end
