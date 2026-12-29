import LoopStepBundleProfile
/-!
# Sharp contraction bound for signed reference factors
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Bundle
open scoped Matrix.Norms.L2Operator
open Real

lemma exchange_norm : ‖exchange‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  constructor <;> rw [Matrix.star_eq_conjTranspose,hermitian,square]

lemma sym_norm : ‖sym‖ ≤ 1 := by
  have e : sym = ((1/2:ℝ):ℂ) • (1+exchange) := by
    ext i j
    simp only [sym,alt,Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,smul_eq_mul]
    push_cast
    ring
  rw [e,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := norm_add_le (1:Mat) exchange
  rw [norm_one,exchange_norm] at h
  linarith

lemma prop_norm {x : ℝ} (v : 0 ≤ x) : ‖prop (x:ℂ)‖ ≤ max 1 x := by
  have he : prop x = (((1+x)/2:ℝ):ℂ) • (1:Mat) + (((x-1)/2:ℝ):ℂ) • exchange := by
    ext i j
    simp only [prop,sym,alt,Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,smul_eq_mul]
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_one,exchange_norm,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+x)/2)]
  rcases le_total x 1 with p|p
  · rw [max_eq_left p,abs_of_nonpos (by linarith : (x-1)/2 ≤ 0)]
    linarith
  · rw [max_eq_right p,abs_of_nonneg (by linarith : 0 ≤ (x-1)/2)]
    linarith

lemma gate_small {s : ℝ} (x : 0 ≤ s) : ‖gate s‖ ≤ 1 := by
  exact (prop_norm (Real.exp_pos _).le).trans (max_le le_rfl
    (Real.exp_le_one_iff.mpr (by linarith)))

lemma gate_bound {s c : ℝ} (hc : 0 ≤ c) (x : -c ≤ s) : ‖gate s‖ ≤ Real.exp (4*c) := by
  exact (prop_norm (Real.exp_pos _).le).trans (max_le
    (Real.one_le_exp_iff.mpr (by positivity)) (Real.exp_le_exp.mpr (by linarith)))

end Bundle
end Step

#print axioms Step.Bundle.exchange_norm
#print axioms Step.Bundle.sym_norm
#print axioms Step.Bundle.prop_norm
#print axioms Step.Bundle.gate_small
#print axioms Step.Bundle.gate_bound

end YMCS.Torus.WilsonLoop.Time
