import LoopTimePhase
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-!
# A positive Fourier mixture reproducing the two-sided exponential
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

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

open scoped FourierTransform
open Real

def laplace (x : ℝ) : ℂ := Real.exp (-|x|)
def cauchy (w : ℝ) := 2 * (1+(2*π*w)^2)⁻¹
def phase (w x : ℝ) := Complex.exp (↑(2*π*w*x) * Complex.I)

lemma phase_norm (w x : ℝ) : ‖phase w x‖ = 1 := by rw [phase,Complex.norm_exp]; simp

lemma phase_add (w x y : ℝ) : phase w (x+y) = phase w x * phase w y := by
  simp only [phase,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma cauchy_pos (w : ℝ) : 0 < cauchy w := by unfold cauchy; positivity

lemma cauchy_mass : ∫ w, cauchy w = 1 := by
  rw [show cauchy = fun w => 2 * (1 + (2*π*w)^2)⁻¹ from rfl,integral_const_mul,
    Measure.integral_comp_mul_left (fun y : ℝ => (1+y^2)⁻¹) (2*π),
    integral_univ_inv_one_add_sq,abs_of_pos (by positivity),smul_eq_mul]
  have e := Real.pi_pos
  field_simp

lemma cauchy_integrable : Integrable cauchy :=
  .of_integral_ne_zero (by rw [cauchy_mass]; norm_num)

lemma laplace_integrable : Integrable laplace := by
  have e : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
    rw [← integrableOn_univ,← (show Set.Iic (0:ℝ) ∪ Set.Ioi 0 = Set.univ from Set.Iic_union_Ioi),integrableOn_union]
    refine ⟨(integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic,
      (integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi⟩
    · intro x h
      simp only [abs_of_nonpos (show x ≤ 0 from h),neg_neg]
    intro x h
    simp only [abs_of_pos (show 0 < x from h)]
  exact e.ofReal

lemma transform_aux (w : ℝ) :
    𝓕 laplace w = 1 / (1 - ↑(2*π*w)*Complex.I) - 1 / (-1 - ↑(2*π*w)*Complex.I) := by
  let F := fun v : ℝ => Complex.exp (↑(-2 * π * v * w) * Complex.I) * laplace v
  have a : Integrable F := by
    apply Integrable.mono' laplace_integrable.norm (by unfold F laplace; fun_prop)
    exact ae_of_all _ fun t => by
      dsimp only [F]
      rw [norm_mul,Complex.norm_exp]
      simp
  let z : ℂ := ↑(2*π*w)*Complex.I
  have p : 0 < (1-z).re := by simp [z]
  have q : (-1-z).re < 0 := by simp [z]
  have l : Set.EqOn F (fun x : ℝ => Complex.exp ((1-z)*x)) (Set.Iic 0) := by
    intro x h
    unfold F laplace z
    rw [abs_of_nonpos (show x ≤ 0 from h),neg_neg,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have r : Set.EqOn F (fun x : ℝ => Complex.exp ((-1-z)*x)) (Set.Ioi 0) := by
    intro x h
    unfold F laplace z
    rw [abs_of_pos (show 0 < x from h),Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ v, F v) = _
  rw [← integral_add_compl measurableSet_Iic a,Set.compl_Iic,
    setIntegral_congr_fun measurableSet_Iic l,setIntegral_congr_fun measurableSet_Ioi r,
    integral_exp_mul_complex_Iic p,integral_exp_mul_complex_Ioi q]
  simp [z,sub_eq_add_neg,div_eq_mul_inv]

end Ribbon

#print axioms Ribbon.phase_norm
#print axioms Ribbon.phase_add
#print axioms Ribbon.cauchy_pos
#print axioms Ribbon.cauchy_mass
#print axioms Ribbon.cauchy_integrable
#print axioms Ribbon.laplace_integrable
#print axioms Ribbon.transform_aux

end YMCS.Torus.WilsonLoop.Time
