import WilsonSpaceOffsetExact
/-!
# Exact two-axis momentum cutoff and the Fourier weight of a positive window
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : Shape}


def momentum (χ : AddChar (Plane.Base N) ℂ) :=
  max ((N 0).val * phase χ (1,0)) ((N 1).val * phase χ (0,1))

def beyond (K : Plane.Base N → ℂ) (R : ℝ) :=
  ∑ χ : AddChar (Plane.Base N) ℂ, if R < momentum χ then power K χ else 0

def below (K : Plane.Base N → ℂ) (R : ℝ) :=
  ∑ χ : AddChar (Plane.Base N) ℂ, if R < momentum χ then 0 else power K χ

theorem partition_mass {K : Plane.Base N → ℂ}
    (a : LinkRP.formPositive (fun x y => K (x-y))) (R : ℝ) :
    below K R + beyond K R = (K 0).re := by
  rw [below,beyond,← sum_add_distrib,← mass a]
  exact sum_congr rfl (fun _ _ => by split <;> simp)

namespace Bump

variable (f : Bump)

def coeff (χ : AddChar (Plane.Base N) ℂ) :=
  ∑ y, (f.price N y:ℂ) * χ y

theorem total_nonneg (N : Shape) : 0 ≤ f.total N := sum_nonneg fun y _ => f.price_nonneg N y

theorem coeff_bound (χ : AddChar (Plane.Base N) ℂ) : ‖f.coeff χ‖ ≤ f.total N := by
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro y _
  rw [norm_mul,χ.norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (f.price_nonneg _ _)]

theorem coeff_real (χ : AddChar (Plane.Base N) ℂ) :
    f.total N - (f.coeff χ).re = ∑ y, f.price N y * (1-(χ y).re) := by
  simp only [total,coeff,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,mul_sub,mul_one,sum_sub_distrib]

#print axioms partition_mass
#print axioms total_nonneg
#print axioms coeff_bound
#print axioms coeff_real
end Bump
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
