import HighFactors
/-!
# An absolute bound for the exact signed effective density
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Decimation
open Vacuum (defect)

open Vacuum.Slice (factor normal normal_pos cont_factor)



def allowance (Q : Field N) (k : ℤ) (m s : ℝ) :=
  reserve (Decimation.twice N) k m * Torus.gauge s Q

lemma allowance_nn (Q : Field N) (k : ℤ) (m s : ℝ) :
    0 ≤ allowance Q k m s := mul_nonneg (reserve_nn _ _ _) (exp_pos _).le

theorem conditioned_abs (Q : Field N) {m β s : ℝ} {k : ℤ}
    (h : ∀ a, m ≤ (((Decimation.twice N) a).val:ℝ))
    (p : 0 ≤ s) (v : 3*s ≤ margin β k) :
    (∫ V, ‖density β k (expand Q V)‖ ∂law N) ≤ allowance Q k m s * normalization N s := by
  rw [← penalty_eval,← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((penalty_int s).const_mul _) (ae_of_all _ fun V => joint Q V h p v)

theorem effective_norm (Q : Field N) {m β s : ℝ} {k : ℤ}
    (h : ∀ a, m ≤ (((Decimation.twice N) a).val:ℝ))
    (p : 0 ≤ s) (v : 3*s ≤ margin β k) :
    ‖effective β k Q‖ ≤ allowance Q k m s * normalization N s :=
  (norm_integral_le_integral_norm _).trans (conditioned_abs Q h p v)

lemma normal_upper : ∃ A : ℝ, 0 < A ∧ ∀ s : ℝ, 1 ≤ s → normal s ≤ A / (√s)^3 := by
  obtain ⟨D,a⟩ := Vacuum.Forest.prices (c:=1) zero_lt_one
  refine ⟨exp D,exp_pos _,fun s h => ?_⟩
  have e := a.upper _ (Real.one_le_sqrt.mpr h)
  rw [one_mul,Real.sq_sqrt (zero_le_one.trans h),Real.exp_sub,
    show 3 * Real.log (√s) = (↑(3:ℕ):ℝ)*Real.log (√s) by norm_num,
    Real.exp_nat_mul,Real.exp_log (Real.sqrt_pos.mpr (zero_lt_one.trans_le h))] at e
  exact e

theorem gaussian_price : ∃ A : ℝ, 0 < A ∧ ∀ (M : Shape) (s : ℝ), 1 ≤ s →
    normalization M s ≤ (A / s^3)^Fintype.card (Site M) := by
  obtain ⟨a,p,h⟩ := normal_upper
  refine ⟨a^2,by positivity,fun M s e => ?_⟩
  rw [normalization,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  have u := pow_le_pow_left₀ (normal_pos _).le (h s e) 2
  rw [div_pow,← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (zero_le_one.trans e)] at u
  exact u

end LocalDet

#print axioms LocalDet.allowance_nn
#print axioms LocalDet.conditioned_abs
#print axioms LocalDet.effective_norm
#print axioms LocalDet.normal_upper
#print axioms LocalDet.gaussian_price

end FiveBox
end YMCS.Marked.FiniteLevel
