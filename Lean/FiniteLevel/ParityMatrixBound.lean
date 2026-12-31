import ParityMatrixTest
/-!
# Covariance estimates for a general quadratic with bounded rows
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
namespace Signs
variable {ι : Type} [Fintype ι]
open YMCS.Triple Torus Torus.Vacuum Torus.Vacuum.Slice
local notation "Noise" => PiLp 2 (fun _ : ι => Colour.Triple)
variable {f : (PiLp 2 (fun _ : ι => Colour.Triple)) → ℝ} {B R : ℝ}

def UnitCost (f : Noise → ℝ) (B : ℝ) := ∀ x, |f x| ≤ B * ‖x.ofLp‖^2

lemma UnitCost.test (q : QuadPoly f) (a : UnitCost f B) (b : 0 ≤ B)
    (r : 0 < R) (x y : Noise) (u : ‖x.ofLp‖ ≤ R) (v : ‖y.ofLp‖ ≤ 1) :
    |crossTerm f x y| ≤ 4 * B * R := by
  have m : ‖(R • y).ofLp‖ ≤ R := by
    change ‖R • y.ofLp‖ ≤ R
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r]
    exact mul_le_of_le_one_right r.le v
  apply cross_test q.1 q.2 x y r
  · refine (a _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) b)
    exact (norm_add_le x.ofLp (R • y).ofLp).trans (by linarith)
  · refine (a _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) b)
    exact (norm_sub_le x.ofLp (R • y).ofLp).trans (by linarith)

theorem UnitCost.rows (q : QuadPoly f) (a : UnitCost f B) (b : 0 ≤ B) : Rows f (4*B) := by
  intro x y j u e w
  have t : ‖y.ofLp‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases h : i = j
    · exact h.symm ▸ w
    rw [e i h,norm_zero]
    norm_num
  simpa using a.test q b zero_lt_one x y u t

lemma average_test {C : ℝ} (g : Tests ι → ℝ) (x : ℝ)
    (e : 2*count ι*x = ∑ w, g w) (h : ∀ w, |g w| ≤ C) :
    |x| ≤ 3/2*C := by
  have a := count_pos ι
  apply (mul_le_mul_iff_right₀ (show 0 < 2*count ι by positivity)).mp
  rw [← abs_of_pos (show 0 < 2*count ι by positivity),← abs_mul,e,abs_of_pos (show 0 < 2*count ι by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => h w).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_prod,show Fintype.card Axis = 3 by decide,nsmul_eq_mul]
  unfold count
  push_cast
  ring

theorem general_cov {H : Noise → ℝ} (d : QuadPoly H) (z : H 0 = 0)
    (r : 0 < R) (h : Rows H R) (q : QuadPoly f) (a : UnitCost f B) (b : 0 ≤ B) :
    |cov (stdGaussian Noise) H f| ≤ 6 * B * R := by
  have e := cross_sum q.1 q.2 (fun w : Tests ι => vector d (probe w)) probe (polar d z)
  refine (average_test _ _ e (C:=4*B*R) ?_).trans_eq (by ring)
  intro w
  exact a.test q b r _ _ (vector_norm d r.le h _ (probe_size w)) (probe_size w)

#print axioms UnitCost.rows
#print axioms general_cov
end Signs
end YMCS.Curvature.Block.Matching
end
