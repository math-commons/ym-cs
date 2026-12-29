import LoopTimeAuxPlaneRep
/-!
# The unmarked charged trace bound, including the padded copy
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

variable (e : (N 2).val = n+1)

def uncut (k : ℕ) (L : List (Base N)) (U : Field N) :=
  (2 * (dirac U).det) * ((dirac U).det^k * circuits e L U)

theorem uncut_rep (k : ℕ) (L : List (Base N)) : Realizes e (uncut e k L) := by
  have p : Realizes e (fun U => 2 * (dirac U).det) :=
    ⟨_,inferInstance,⟨(Fock.subsetEquiv _).symm ∅⟩,_,_,padded_rep e⟩
  exact p.mul (realizes_charged e k L)

theorem uncut_bound (d : EvenBox N) (β : ℝ) (k : ℕ) (L : List (Base N)) :
    ‖∫ U, (Torus.gauge β U:ℂ) * uncut e k L U ∂prior N‖ ≤
      2 * 3^L.length * ‖Z N β ((k+1:ℕ):ℤ)‖ := by
  have w (U : Field N) : (Torus.gauge β U:ℂ) * uncut e k L U =
      2 * ((Torus.gauge β U:ℂ) * ((dirac U).det^(k+1) * circuits e L U)) := by
    rw [uncut,pow_succ]
    ring
  simp_rw [w]
  rw [integral_const_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (unmarked e d β (k+1) L) (by norm_num)

end Aux
end Charge

#print axioms Charge.Aux.uncut_rep
#print axioms Charge.Aux.uncut_bound

end YMCS.Torus.WilsonLoop.Time
