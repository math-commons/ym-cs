import LoopTimeChargeSymmetricSlope
/-!
# Normalized direct determinant current per winding link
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

variable {x : Base N} (f : Probe x m)

def current (β : ℝ) (k : ℕ) :=
  (deriv (exactDirect e f β k) 0).re / (((n:ℝ)+1) * ‖Z N β k‖)

lemma linear_charge (d : EvenBox N) (p : 1 ≤ β) (k : ℕ) :
    m * (measured e β k f.fn).re + current e f β k =
      numerator e f β k / (((n:ℝ)+1)*‖Z N β k‖) := by
  have y := Complex.nonneg_iff.mp (real_norm d p k).le
  have z : Z N β k = (‖Z N β k‖:ℂ) := by
    have r : Z N β k = ((Z N β k).re:ℂ) := Complex.ext rfl y.2.symm
    rw [r,Complex.norm_of_nonneg y.1]
  rw [measured,current,numerator,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,show (inserted e β k f.fn / Z N β k).re =
      (inserted e β k f.fn).re/‖Z N β k‖ from by
        conv_lhs => rw [z]
        rw [Complex.div_ofReal_re]]
  push_cast
  have h := norm_pos_iff.mpr (real_norm d p k).ne'
  field_simp

end Charge

#print axioms Charge.linear_charge

end YMCS.Torus.WilsonLoop.Time
