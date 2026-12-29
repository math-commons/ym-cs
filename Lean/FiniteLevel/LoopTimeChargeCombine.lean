import LoopTimeChargeSlopeLimit
/-!
# Analytic identification of the full response and its supporting line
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

def combined (β : ℝ) (j k : ℕ) (z : ℂ) :=
  Complex.exp ((m:ℂ)*((n+1:ℕ):ℂ)*z) * polyDirect e f β j k z

lemma combined_entire (β : ℝ) (j k : ℕ) : Differentiable ℂ (combined e f β j k) :=
  Differentiable.mul (by fun_prop) (polyDirect_entire e f _ _ _)

lemma combined_angle (p : 0 ≤ β) (j k : ℕ) (t : ℝ) :
    combined e f β j k (angle t) = tested β j k n f.fn (pin x t) := by
  rw [combined,tested_direct e f p,polyDirect]
  simp only [currentTest,mul_left_comm (polynomial β j _:ℂ) (f.fn _)]

lemma combined_bound (p : 0 ≤ β) (j k : ℕ) (t : ℝ) :
    (combined e f β j k 0).re + t * (deriv (combined e f β j k) 0).re ≤
      (combined e f β j k t).re :=
  (test_form p j k f.type x (f.pinning (n+1))).support
    (combined_entire e f _ _ _) (combined_angle e f p j k) t

lemma continued (d : NoSelf N) (p : 0 ≤ β) (j k : ℕ) (z : ℂ) :
    combined e f β j k z = ∫ b, localize e β j k f.fn x z b ∂lawSample N := by
  have u := (localize_sep e p j k f.type.cont x).entire (lawSample N)
  exact congrFun (along_angles (combined_entire e f β j k) u
    (fun t => (combined_angle e f p j k t).trans (localize_angle e d p j k f.type.cont x t).symm)) z

end Charge

#print axioms Charge.combined_entire
#print axioms Charge.combined_angle
#print axioms Charge.combined_bound
#print axioms Charge.continued

end YMCS.Torus.WilsonLoop.Time
