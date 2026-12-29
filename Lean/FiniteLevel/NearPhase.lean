import NearMatrix
/-!
# The signed relative determinant stays in the right half-plane on the small product region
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

namespace Near
open Matrix LocalDet
open scoped Matrix.Norms.L2Operator

open BulkFree
variable {u β : ℝ} {U : Field N} {k : ℤ}

def phase (k : ℤ) (U : Field N) :=
  (if k < 0 then star (rel U).det else (rel U).det)^k.natAbs

lemma rel_mul (U : Field N) :
    (dirac (1:Field N)).det * (rel U).det = (dirac U).det := by
  rw [← Matrix.det_mul,rel,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (cap_unit (identity_cap N)),one_mul]

lemma phase_mul (k : ℤ) (U : Field N) :
    determinant k (1:Field N) * phase k U = determinant k U := by
  unfold determinant phase
  split <;> rw [← mul_pow] <;> simp only [← star_mul',rel_mul]

lemma phase_bound (a : Close u U) (p : 0 < u) (k : ℤ) :
    ‖phase k U - 1‖+1 ≤ exp ((k.natAbs:ℝ) * (96 * (size N)^3 * u⁻¹)) := by
  have r := relative_det a p
  rw [Real.exp_nat_mul]
  refine (error_pow _ _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  split
  · simpa only [star_sub,star_one,norm_star] using
      (show ‖star ((rel U).det-1)‖+1 ≤ _ by rw [norm_star]; exact r)
  exact r

structure Radius (N : Shape) (β : ℝ) (k : ℤ) (u : ℝ) : Prop where
  one : 1 ≤ u
  coupling : 32 * β ≤ u
  level : 384 * k.natAbs * (size N)^3 ≤ u

lemma phase_re (a : Close u U) (p : Radius N β k u) :
    1/2 ≤ (phase k U).re := by
  have t : 0 < u := zero_lt_one.trans_le p.one
  have e : (k.natAbs:ℝ) * (96 * (size N)^3 * u⁻¹) ≤ 1/4 := by
    rw [← mul_assoc,mul_inv_le_iff₀ t]
    linarith only [p.level]
  have w := (Complex.abs_re_le_norm _).trans (quarter (phase_bound a t k) e)
  rw [Complex.sub_re,Complex.one_re] at w
  linarith [(abs_le.mp w).1]

end Near

end SiteCut

#print axioms SiteCut.Near.rel_mul
#print axioms SiteCut.Near.phase_mul
#print axioms SiteCut.Near.phase_bound
#print axioms SiteCut.Near.phase_re

end FiveBox
end YMCS.Marked.FiniteLevel
