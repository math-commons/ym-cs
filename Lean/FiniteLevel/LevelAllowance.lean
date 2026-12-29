import LevelPeriod
/-!
# Room for the signed cell and the much smaller return error
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


def fee (k : ℕ) := 1/(k:ℝ)^18
def slack (k : ℕ) := 256/(k:ℝ)^15

theorem covered :
    ∀ᶠ k : ℕ in atTop, slack k ≤ tolerance (2*k) := by
  filter_upwards [eventual_budget (by norm_num : (0:ℝ) ≤ 1024),
    eventually_ge_atTop 1] with k h i
  have a : 1 ≤ (k:ℝ) := by exact_mod_cast i
  have b := pow_le_pow_right₀ a (show (12:ℕ) ≤ 15 by decide)
  have t : 256/(k:ℝ)^15 ≤ 256/(k:ℝ)^12 :=
    div_le_div_of_nonneg_left (by norm_num) (by have := zero_lt_one.trans_le a; positivity) b
  apply t.trans
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h,tol_pos (2*k)]

theorem fees (i : 2 ≤ k) : 2 * fee k ≤ slack k / 16 := by
  have a : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have s : 0 < (k:ℝ) := zero_lt_one.trans_le a
  have t : 1/(k:ℝ)^18 ≤ 1/(k:ℝ)^15 := div_le_div_of_nonneg_left
    (by norm_num) (by positivity) (pow_le_pow_right₀ a (by decide))
  unfold fee slack
  simp only [div_eq_mul_inv] at t ⊢
  linarith only [t,show 0 ≤ ((k:ℝ)^15)⁻¹ by positivity]

theorem return_fee (i : 2 ≤ k) (w : slack k ≤ tolerance (2*k))
    {C v : ℝ} (a : 9*log (k:ℝ) ≤ C*v) :
    2 * exp (-2*C*v) ≤ tolerance (2*k)/16 := by
  have p : 0 < k := by omega
  have h : -2*C*v ≤ -log ((k:ℝ)^18) := by
    rw [log_pow]
    push_cast
    linarith only [a]
  have x := exp_le_exp.mpr h
  rw [exp_neg,exp_log (by positivity : 0 < (k:ℝ)^18)] at x
  have t := fees i
  unfold fee at t
  rw [one_div] at t
  linarith only [x,t,w]

theorem vol_bound {s : Shape3} (a : Boxes s) : |vol s| ≤ 27 := by
  rcases a with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [vol,little,big,triple,sheet,cube]

def densityFactor (k H : ℕ) : ℂ := -(k:ℂ)*(H:ℂ)^3

theorem coeff (k H : ℕ) (h : (H:ℝ)^3 ≤ k) :
    ‖densityFactor k H‖ ≤ (k:ℝ)^2 := by
  rw [densityFactor,norm_mul,norm_neg,norm_pow,Complex.norm_natCast,Complex.norm_natCast,pow_two]
  exact mul_le_mul_of_nonneg_left h (by positivity)

#print axioms covered
#print axioms fees
#print axioms return_fee
#print axioms vol_bound
#print axioms coeff

end YMCS.Level
