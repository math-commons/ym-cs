import WilsonSpacePlaceSwap
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
/-!
# Nonnegative weights for spatial momentum on a finite torus
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


variable {G : Type} [AddCommGroup G] [Fintype G]
    {K : G → ℂ} (a : LinkRP.formPositive (fun x y => K (x-y)))


def coefficient (K : G → ℂ) (χ : AddChar G ℂ) :=
  (∑ x, χ x * K x) / (Fintype.card G:ℂ)

def power (K : G → ℂ) (χ : AddChar G ℂ) := (coefficient K χ).re

theorem mode_form (K : G → ℂ) (χ : AddChar G ℂ) :
    (∑ x, ∑ y, χ x * conj (χ y) * K (x-y)) =
      (Fintype.card G:ℂ)^2 * coefficient K χ := by
  have e (x : G) : (∑ y, χ x * conj (χ y) * K (x-y)) = ∑ v, χ v * K v := by
    apply Fintype.sum_equiv (Equiv.subLeft x)
    intro y
    change _ = χ (x-y) * K (x-y)
    rw [χ.map_sub_eq_div,div_eq_mul_inv,Complex.inv_eq_conj (χ.norm_apply y)]
  simp_rw [e,sum_const,card_univ,nsmul_eq_mul]
  have n : (Fintype.card G:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold coefficient
  field_simp

include a

theorem mode_positive (χ : AddChar G ℂ) :
    0 ≤ power K χ ∧ (power K χ : ℂ) = coefficient K χ := by
  have v := a χ
  rw [mode_form,Complex.nonneg_iff,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_mul,add_zero,sub_zero] at v
  have e : 0 < (Fintype.card G:ℝ)^2 := by positivity
  refine ⟨nonneg_of_mul_nonneg_right v.1 e,Complex.ext rfl ?_⟩
  simpa only [Complex.ofReal_im] using
    (show (0:ℝ) = (coefficient K χ).im from
      ((mul_eq_zero.mp v.2.symm).resolve_left e.ne').symm)

#print axioms mode_form
#print axioms mode_positive
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
