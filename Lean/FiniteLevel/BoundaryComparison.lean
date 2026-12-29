import BoundaryMean
/-!
# The arithmetic mean inequality for two closed half histories
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

variable {I : Type} [Fintype I]

def dot (a b : I → ℂ) := ∑ i, a i * conj (b i)

lemma dot_diagonal (a : I → ℂ) : dot a a = ↑(∑ i, ‖a i‖^2 : ℝ) := by
  simp only [dot,Complex.mul_conj',Complex.ofReal_sum,Complex.ofReal_pow]

lemma dot_positive (a : I → ℂ) : 0 ≤ (dot a a).re := by
  rw [dot_diagonal,Complex.ofReal_re]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma dot_bound (a b : I → ℂ) : 2 * ‖dot a b‖ ≤ (dot a a).re + (dot b b).re := by
  rw [dot_diagonal,dot_diagonal,Complex.ofReal_re,Complex.ofReal_re,← sum_add_distrib,dot]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,RCLike.norm_conj]
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]

namespace Cut
variable (c : Cut N)
def panel (B : Field N) (k : ℤ) (f g : Field N → ℝ) :=
  ∫ U, ∫ V, determinant k (c.paste B U V) * ((f U:ℂ) * (g V:ℂ)) ∂prior N ∂prior N

theorem arithmetic (B : Field N) (k : ℤ) {f g : Field N → ℝ}
    (h : Continuous f) (v : Continuous g) :
    2 * ‖c.panel B k f g‖ ≤ (c.panel B k f f).re + (c.panel B k g g).re ∧
    0 ≤ (c.panel B k f f).re ∧ 0 ≤ (c.panel B k g g).re := by
  obtain ⟨J,u,p,q,t⟩ := c.expansion B k
  let a := fun (l : Field N → ℝ) i => feature (prior N) (p i) l
  have e {l m : Field N → ℝ} (x : Continuous l) (y : Continuous m) :
      c.panel B k l m = dot (a l) (a m) := by
    unfold panel
    simp only at t
    simp_rw [t]
    exact average_features _ _ q x y
  rw [e h v,e h h,e v v]
  exact ⟨dot_bound _ _,dot_positive _,dot_positive _⟩
end Cut

end SiteCut

#print axioms SiteCut.dot_diagonal
#print axioms SiteCut.dot_positive
#print axioms SiteCut.dot_bound
#print axioms SiteCut.Cut.arithmetic

end FiveBox
end YMCS.Marked.FiniteLevel
