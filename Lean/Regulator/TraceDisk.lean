import DetVariation

open Matrix Finset Filter
open scoped Matrix.Norms.Operator Classical
noncomputable section
namespace YMCS.TraceSeries
variable {I : Type*} [Fintype I] [DecidableEq I]

def coeff (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

lemma coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by unfold coeff; positivity

lemma coeff_small (n : ℕ) : coeff n ≤ 1 := inv_le_one_of_one_le₀ (by simp)

variable (A : Matrix I I ℂ)

def term (n : ℕ) (z : ℂ) := coeff n • (z^(n+1) * (A^(n+1)).trace)
def slope (n : ℕ) (z : ℂ) := ((z • A)^n * A).trace
def series (z : ℂ) := ∑' n, term A n z

lemma slope_term (n : ℕ) (z : ℂ) : HasDerivAt (term A n) (slope A n z) z := by
  have h := (((hasDerivAt_id' z).fun_pow (n+1)).mul_const (A^(n+1)).trace).const_mul
    (coeff n : ℂ)
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one] at h
  unfold term
  simp only [Complex.real_smul]
  unfold slope
  rw [smul_pow,smul_mul_assoc,← pow_succ,trace_smul,smul_eq_mul]
  convert! h using 1
  unfold coeff
  push_cast
  field_simp

open scoped NNReal

lemma trace_bound (B : Matrix I I ℂ) : ‖B.trace‖ ≤ (Fintype.card I : ℝ) * ‖B‖ := by
  rw [trace]
  refine (norm_sum_le _ _).trans ?_
  have e (i : I) : ‖B i i‖ ≤ ‖B‖ := by
    change (↑‖B i i‖₊ : ℝ) ≤ ↑‖B‖₊
    rw [Matrix.linfty_opNNNorm_def,NNReal.coe_le_coe]
    exact (single_le_sum (f := fun j => ‖B i j‖₊) (fun _ _ => zero_le) (mem_univ i)).trans
      (le_sup (f := fun k => ∑ j, ‖B k j‖₊) (mem_univ i))
  exact (sum_le_sum fun i _ => e i).trans_eq (by simp)

lemma half (h : ‖A‖ ≤ 1/4) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 2) :
    ‖z • A‖ ≤ 1/2 := by
  rw [Metric.mem_ball,dist_zero_right] at hz
  rw [norm_smul]
  exact (mul_le_mul hz.le h (norm_nonneg _) (by norm_num)).trans (by norm_num)

variable [Nonempty I]

lemma slope_bound (h : ‖A‖ ≤ 1/4) (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 2) :
    ‖slope A n z‖ ≤ (Fintype.card I : ℝ) * ((1/2 : ℝ)^n * ‖A‖) := by
  refine (trace_bound ((z • A)^n * A)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (half A h hz) _)) (norm_nonneg _))

lemma diff (h : ‖A‖ ≤ 1/4) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 2) :
    HasDerivAt (series A) (∑' n, slope A n z) z := by
  have t := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact hasDerivAt_tsum_of_isPreconnected ((t.mul_right ‖A‖).mul_left (Fintype.card I : ℝ))
    Metric.isOpen_ball (convex_ball (0:ℂ) 2).isPreconnected (g := term A)
    (g' := slope A) (fun n y _ => slope_term A n y) (fun n _ e => slope_bound A h n e)
    (Metric.mem_ball_self (by norm_num : (0:ℝ)<2)) (by simp [term]) hz

end YMCS.TraceSeries
end
