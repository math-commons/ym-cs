import LoopTimeChargeScreening
/-!
# Only the original determinant varies in the physical color current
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

def responseDet (β : ℝ) (k : ℕ) (t : ℝ) :=
  ∫ b, (Torus.gauge β b.1:ℂ) * (f.fn (loop e b) * (dirac (altered e x t b)).det ^ k)
    ∂lawSample N

lemma response_angle (β : ℝ) (k : ℕ) (t : ℝ) :
    responseDet e f β k t = exactDirect e f β k (angle t) := by
  simp only [responseDet,exactDirect,currentTest,spinTest_angle]

lemma response_deriv (β : ℝ) (k : ℕ) :
    HasDerivAt (responseDet e f β k) (deriv (exactDirect e f β k) 0 * Complex.I) 0 := by
  have u := exactDirect_entire e f β k
  have z : HasDerivAt (fun z : ℂ => exactDirect e f β k (z * Complex.I))
      (deriv (exactDirect e f β k) 0 * Complex.I) ((0:ℝ):ℂ) := by
    simpa only [Complex.ofReal_zero,zero_mul,one_mul,Function.comp_def] using!
      (u (0*Complex.I)).hasDerivAt.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).mul_const Complex.I)
  rw [funext (response_angle e f β k)]
  exact z.comp_ofReal

theorem current_deriv (β : ℝ) (k : ℕ) :
    current e f β k =
      (deriv (responseDet e f β k) 0).im / (((n:ℝ)+1)*‖Z N β k‖) := by
  rw [current,(response_deriv e f β k).deriv,Complex.mul_I_im]

end Charge

#print axioms Charge.response_angle
#print axioms Charge.response_deriv
#print axioms Charge.current_deriv

end YMCS.Torus.WilsonLoop.Time
