import LoopTimeChargeExactSlope
/-!
# A supporting line for the exact finite signed response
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

def numerator (β : ℝ) (k : ℕ) :=
  ((m:ℂ)*((n+1:ℕ):ℂ) * inserted e β k f.fn + deriv (exactDirect e f β k) 0).re

lemma exact_tangent (d : NoSelf N) (p : 0 ≤ β) (k : ℕ) (t : ℝ) :
    (inserted e β k f.fn).re + t * numerator e f β k ≤ (response e β k f.fn x t).re := by
  rw [← response_zero e β k f.fn x]
  exact le_of_tendsto_of_tendsto
    (((Complex.continuous_re.tendsto _).comp (combined_limit e f d p k 0)).add
      (((Complex.continuous_re.tendsto _).comp (combined_derivative e f p k)).const_mul _))
    ((Complex.continuous_re.tendsto _).comp (combined_limit e f d p k t))
    (Eventually.of_forall fun j => combined_bound e f p j k t)

lemma numerator_upper (d : EvenBox N) (p : 0 ≤ β) (k : ℕ) (t : ℝ) :
    t * numerator e f β k ≤ Real.exp (4*(n+1)*fee β t) * ‖Z N β k‖ :=
  le_trans (le_add_of_nonneg_left
    (Complex.nonneg_iff.mp (inserted_pos e (no_self d) p k f.type)).1)
    ((exact_tangent e f (no_self d) p k t).trans
      ((Complex.re_le_norm _).trans (f.upper e d p k t)))

end Charge

#print axioms Charge.exact_tangent
#print axioms Charge.numerator_upper

end YMCS.Torus.WilsonLoop.Time
