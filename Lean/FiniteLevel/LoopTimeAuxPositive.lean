import LoopTimeAuxReadPairs
/-!
# Spin-sign conventions in linear endpoint coordinates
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

variable (B C W : T n → Mat I) (x y : X I) (s t : T n)

variable (even : Even (Fintype.card I)) (d : ∀ t, (W t).det=1)
    (unit : ∀ t, W t * (W t)ᴴ = 1) (h : ∀ t, (B t).PosSemidef)
include even d unit h

lemma read_positive (p : Bool) (eq : upper x = p) :
    readOp (fun r => spinLink (W r)) (fun r => sheet (B r) (C r))
      p s t (srcOp (ket x)) (srcOp (ket y))ᴴ =
    spinSign p * (2*sign s t) * (GaugeTime.raw B C W).adjugate (y,t) (x,s) := by
  subst p
  change spinRead B C W x s t (srcOp (ket x)) (srcOp (ket y))ᴴ = _
  rw [signed_read,paired _ _ _ _ _ _ _ even d unit h,← mul_assoc]

end Aux
end Charge

#print axioms Charge.Aux.read_positive

end YMCS.Torus.WilsonLoop.Time
