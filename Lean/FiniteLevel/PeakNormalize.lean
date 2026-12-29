import PeakWeights
/-!
# Averaging frame transports and normalizing them without a linear loss
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Peak

variable {ι R : Type} [Fintype ι] [NormedDivisionRing R] [NormedAlgebra ℝ R]
  {h s d : ℝ} {U A B V : R}


def unit (X : R) : R := ‖X‖⁻¹ • X

lemma norm_unit (a : 0 < ‖A‖) : ‖unit A‖ = 1 := by
  rw [unit,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖A‖⁻¹),inv_mul_cancel₀ a.ne']

lemma restore (a : 0 < ‖A‖) : ‖A‖ • unit A = A := by
  rw [unit,smul_smul,mul_inv_cancel₀ a.ne',one_smul]

lemma near_unit (a : ‖A-1‖ ≤ s) (c : s ≤ 1/2) :
    1/2 ≤ ‖A‖ ∧ ‖unit A - 1‖ ≤ 2*s := by
  have w := (abs_norm_sub_norm_le _ _).trans a
  rw [norm_one] at w
  have h : 1/2 ≤ ‖A‖ := by linarith only [(abs_le.mp w).1,c]
  have v : 0 < ‖A‖ := by linarith only [h]
  have b : ‖unit A - A‖ ≤ s := by
    rw [show unit A - A = (1-‖A‖) • unit A by rw [sub_smul,restore v,one_smul],
      norm_smul,norm_unit v,mul_one,Real.norm_eq_abs,abs_sub_comm]
    exact w
  exact ⟨h,(norm_sub_le_norm_sub_add_norm_sub (unit A) A 1).trans
    (by linarith only [a,b])⟩

omit [NormedAlgebra ℝ R] in
theorem scale (u : ‖U‖ = 1) (a : ‖A‖ ≤ 1) (v : 1-h^2 ≤ ‖V‖) (w : ‖V‖ ≤ 1)
    (e : ‖U*B - A*V‖ ≤ d) : |‖B‖ - ‖A‖| ≤ d + h^2 := by
  have f := (abs_norm_sub_norm_le _ _).trans e
  rw [norm_mul,norm_mul,u,one_mul] at f
  have t := mul_le_mul_of_nonneg_left w (norm_nonneg A)
  have b := mul_le_mul_of_nonneg_left v (norm_nonneg A)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp f).1,(abs_le.mp f).2,t,b,
    mul_le_mul_of_nonneg_right a (sq_nonneg h),sq_nonneg h]

theorem unit_bound (a : 0 < ‖A‖) (b : 1/2 ≤ ‖B‖) (w : ‖V‖ ≤ 1)
    (e : ‖U*B - A*V‖ ≤ d) (g : |‖B‖ - ‖A‖| ≤ d + h^2) :
    ‖(unit A)⁻¹ * (U * unit B) - V‖ ≤ 4*d+2*h^2 := by
  have f := norm_unit a
  have z := norm_pos_iff.mp (f.symm ▸ (one_pos : (0:ℝ)<1) : 0 < ‖unit A‖)
  have r : ‖(unit A)⁻¹ * (U * unit B) - V‖ = ‖U * unit B - unit A * V‖ := by
    rw [← one_mul ‖_‖,← f,← norm_mul,mul_sub,mul_inv_cancel_left₀ z]
  have t : ‖B‖ • (U * unit B - unit A * V) =
      U*B - A*V + ((‖A‖-‖B‖) • (unit A * V)) := by
    have p : 0 < ‖B‖ := by linarith only [b]
    rw [smul_sub,← mul_smul_comm,restore p,sub_smul,← smul_mul_assoc _ (unit A),
      ← smul_mul_assoc _ (unit A),restore a]
    abel
  have l := norm_add_le (U*B - A*V) ((‖A‖-‖B‖) • (unit A * V))
  rw [← t,norm_smul,Real.norm_of_nonneg (norm_nonneg B),norm_smul,norm_mul,
    f,one_mul,Real.norm_eq_abs,abs_sub_comm] at l
  rw [r]
  linarith only [l,e,g,mul_le_mul_of_nonneg_left w (abs_nonneg (‖B‖-‖A‖)),
    mul_le_mul_of_nonneg_right b (norm_nonneg (U*unit B-unit A*V))]

#print axioms norm_unit
#print axioms restore
#print axioms near_unit
#print axioms scale
#print axioms unit_bound

end YMCS.Peak
