import LoopTimeChargeCombine
/-!
# A convergent derivative including both external charge and determinant response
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

lemma exp_deriv {F : ℂ → ℂ} (u : Differentiable ℂ F) (c : ℂ) :
    deriv (fun z => Complex.exp (c*z) * F z) 0 = c * F 0 + deriv F 0 := by
  have d : HasDerivAt (fun z => Complex.exp (c*z)) c 0 := by
    simpa only [mul_zero,Complex.exp_zero,one_mul,mul_one] using
      ((hasDerivAt_id' (0:ℂ)).const_mul c).cexp
  simpa only [mul_zero,Complex.exp_zero,one_mul] using! (d.mul (u 0).hasDerivAt).deriv

lemma exact_value (β : ℝ) (k : ℕ) :
    exactDirect e f β k 0 = inserted e β k f.fn := by
  simp only [exactDirect,currentTest,inserted,density,determinant,Int.natAbs_natCast,if_neg (not_lt_of_ge (Int.natCast_nonneg k)),
    spin_zero,mul_left_comm (Torus.gauge β _:ℂ) (f.fn _)]

lemma combined_limit (d : NoSelf N) (p : 0 ≤ β) (k : ℕ) (z : ℂ) :
    Tendsto (fun j => combined e f β j k z) atTop (𝓝 (response e β k f.fn x z)) :=
  (response_limit e d p k f.type.cont x z).congr (fun j => (continued e f d p j k z).symm)

lemma combined_derivative (p : 0 ≤ β) (k : ℕ) :
    Tendsto (fun j => deriv (combined e f β j k) 0) atTop
      (𝓝 ((m:ℂ)*((n+1:ℕ):ℂ) * inserted e β k f.fn + deriv (exactDirect e f β k) 0)) := by
  rw [← exact_value e]
  refine (((direct_limit e f p k 0).const_mul _).add (slope_limit e f p k)).congr fun j => ?_
  exact (exp_deriv (polyDirect_entire e f β j k) _).symm

end Charge

#print axioms Charge.exp_deriv
#print axioms Charge.exact_value
#print axioms Charge.combined_limit
#print axioms Charge.combined_derivative

end YMCS.Torus.WilsonLoop.Time
