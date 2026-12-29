import LevelAllowance
/-!
# A uniform eighteen-stage error budget at the rounded scale
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


open YMCS.Terminal

theorem algebra {x : ℝ} (a : 1 ≤ x) :
    27*x^2 * (4*(1/x^18) + (x⁻¹)^18 * (2*x)) +
       (1/x^18 + 27*(1/x^18)) + (1/x^18 + 27*(1/x^18)) ≤ 256/x^15 := by
  have p := zero_lt_one.trans_le a
  have y : 1 ≤ x^3 := one_le_pow₀ a
  have z : x^2 ≤ x^3 := pow_le_pow_right₀ a (by decide)
  rw [inv_pow]
  field_simp
  linarith only [y,z]

theorem cell_cost (i : 2 ≤ k) (w : slack k ≤ tolerance (2*k)) {V : ℝ} (v : |V| ≤ 27)
    {H : ℕ} (size : (H:ℝ)^3 ≤ k) :
    price k (densityFactor k H) V (fee k) k (fee k) 18 +
     (fee k + |V| * fee k) ≤ tolerance (2*k) := by
  have a : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  apply le_trans _ ((algebra a).trans w)
  unfold price fee
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_inv,Complex.norm_natCast]
  have h := coeff k H size
  gcongr

#print axioms algebra
#print axioms cell_cost

end YMCS.Level
