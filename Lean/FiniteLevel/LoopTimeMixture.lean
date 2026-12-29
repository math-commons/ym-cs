import LoopTimeInversion
/-!
# Passing the Fourier mixture through the signed expectation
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

def crown (X : C(Field N,ℝ)) : Weight N :=
  ⟨fun U => (Real.exp (X U):ℂ),by fun_prop⟩

def tail (X : C(Field N,ℝ)) : Weight N :=
  ⟨fun U => (soft (X U):ℂ),by unfold soft; fun_prop⟩

def wave (X : C(Field N,ℝ)) : C(ℝ,Weight N) :=
  ContinuousMap.curry (⟨fun p : ℝ × Field N =>
    (Real.exp (X p.2):ℂ) * phase p.1 (X p.2),by unfold phase; fun_prop⟩ : C(ℝ × Field N,ℂ))

lemma wave_apply (X : C(Field N,ℝ)) (w : ℝ) (U : Field N) :
    wave X w U = (Real.exp (X U):ℂ) * phase w (X U) := rfl

lemma wave_bound (X : C(Field N,ℝ)) (w : ℝ) : ‖wave X w‖ ≤ ‖crown X‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro U
  rw [wave_apply,norm_mul,phase_norm,mul_one]
  exact (crown X).norm_coe_le_norm U

lemma wave_integrable (X : C(Field N,ℝ)) :
    Integrable (fun w => (cauchy w:ℂ) • wave X w) := by
  have h : Continuous cauchy := by unfold cauchy; fun_prop (disch:=intro; positivity)
  refine (cauchy_integrable.mul_const ‖crown X‖).mono'
    ((Complex.continuous_ofReal.comp h).smul (wave X).continuous).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cauchy_pos _)]
  exact mul_le_mul_of_nonneg_left (wave_bound _ _) (cauchy_pos _).le

theorem tail_formula (X : C(Field N,ℝ)) :
    ∫ w, (cauchy w:ℂ) • wave X w = tail X := by
  apply ContinuousMap.ext
  intro U
  rw [ContinuousMap.integral_apply (wave_integrable X)]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,wave_apply]
  exact soft_mixture _

theorem tail_control {X : C(Field N,ℝ)} {B : ℝ}
    (a : ∀ w, Controlled β k B (wave X w)) : Controlled β k B (tail X) := by
  intro L
  let F := pairing β k L
  change ‖F (tail X)‖ ≤ B
  rw [← tail_formula,← ContinuousLinearMap.integral_comp_comm F (wave_integrable X)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have z : B = ∫ w, cauchy w * B := by rw [integral_mul_const,cauchy_mass,one_mul]
  refine le_trans ?_ z.ge
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (cauchy_integrable.mul_const B) (ae_of_all _ fun w => ?_)
  dsimp only
  rw [map_smul,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (cauchy_pos _)]
  exact mul_le_mul_of_nonneg_left (a w L) (cauchy_pos _).le

end Ribbon

#print axioms Ribbon.wave_apply
#print axioms Ribbon.wave_bound
#print axioms Ribbon.wave_integrable
#print axioms Ribbon.tail_formula
#print axioms Ribbon.tail_control

end YMCS.Torus.WilsonLoop.Time
