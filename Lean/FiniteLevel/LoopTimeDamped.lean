import LoopTimeCurvatureLaw
/-!
# An integrating factor comparing squared energy with the Rayleigh quotient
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

open Real
def damped (μ : ℝ) (x y : E) (t : ℝ) : ℝ :=
  exp ((-2 * μ) * t) * (μ * ‖A.T t.toNNReal x‖^2 - cross A x y t)

lemma damped_zero (μ : ℝ) (x y : E) :
    damped A μ x y 0 = μ * ‖x‖^2 - (⟪x,y⟫_ℂ).re := by
  rw [damped,cross,mul_zero,exp_zero,one_mul,toNNReal_zero,A.start,A.start]

variable [CompleteSpace E] {x y : support A}

lemma damped_derivative (μ : ℝ) (h : energyGraph (reduced A) x y) {t : ℝ} (p : 0 < t) :
    HasDerivAt (damped (reduced A) μ x y)
      (2 * exp ((-2*μ) * t) * (‖(reduced A).T t.toNNReal y‖^2 -
        μ^2 * ‖(reduced A).T t.toNNReal x‖^2)) t := by
  have d := ((hasDerivAt_id' t).const_mul (-2*μ)).exp
  have k := ((norm_derivative A h p).const_mul μ).sub (cross_derivative A h p)
  convert d.mul k using 1 <;> first | rfl | (simp only [cross,Pi.sub_apply]; ring)

lemma damped_continuous (μ : ℝ) (x y : support A) :
    Continuous (damped (reduced A) μ x y) := by
  have u := (strong A x).comp continuous_real_toNNReal
  have v := (strong A y).comp continuous_real_toNNReal
  exact (continuous_const.mul continuous_id).rexp.mul
    ((continuous_const.mul (u.norm.pow 2)).sub (Complex.continuous_re.comp (u.inner (𝕜:=ℂ) v)))

lemma damped_bdd {μ : ℝ} (p : 0 ≤ μ) (h : energyGraph (reduced A) x y) (t : ℝ) :
    damped (reduced A) μ x y t ≤ exp ((-2*μ) * t) * (μ * ‖x‖^2) := by
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (sub_le_self _ (graph_positive _ (graph_shift _ h t.toNNReal))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((reduced A).contract _ _) _) p)

end Transfer

#print axioms Transfer.damped_zero
#print axioms Transfer.damped_derivative
#print axioms Transfer.damped_continuous
#print axioms Transfer.damped_bdd

end YMCS.Torus.WilsonLoop.Time
