import LoopTimeAuxColorPair
/-!
# The physical Wilson transporter across the temporal seam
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

variable (x y : Base N) (p q : Bool) (s t : T n)

def landing (q : Bool) (t : T n) := if q then t else finRotate _ t

def rowPhase (q : Bool) (t : T n) := if q then (1:ℂ) else edgeSign t

def physicalLine (v : T n → Line N) (x : Base N) (q : Bool) (s t : T n) :=
  segment v s t x * (if q then (v t x)⁻¹ else 1)

def physicalTransport (U : Field N) :=
  colorPair (physicalLine (line e U) x q s t)
    (actualCofactor e x x p q s (landing q t) U)

lemma rowPhase_sq : rowPhase q t * rowPhase q t = 1 := by
  cases q <;> by_cases h : t=Fin.last n <;> simp [rowPhase,edgeSign,h]

lemma rowPhase_norm : ‖rowPhase q t‖ = 1 := by
  cases q <;> by_cases h : t=Fin.last n <;> simp [rowPhase,edgeSign,h]

theorem physical_transport (U : Field N) :
    physicalTransport e x p q s t U = rowPhase q t * transport e x p q s t U := by
  cases q
  · simp only [physicalTransport,physicalLine,landing,rowPhase,Bool.false_eq_true,
      if_false,mul_one]
    have a := funext fun i => funext (actual_lower e x x p s t U i)
    rw [a,colorPair_scale]
    rfl
  simp only [physicalTransport,physicalLine,landing,rowPhase,if_true,one_mul]
  have a := funext fun i => funext (actual_upper e x x p s t U i)
  rw [a,colorPair_change,inv_mul_cancel_right]
  rfl

end Aux
end Charge

#print axioms Charge.Aux.rowPhase_sq
#print axioms Charge.Aux.rowPhase_norm
#print axioms Charge.Aux.physical_transport

end YMCS.Torus.WilsonLoop.Time
