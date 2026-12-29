import LoopTimeAuxBlocks
/-!
# Explicit block formulas for the two inverse transfer shears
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

variable (P Q : T n → Mat I) (v w : T n → Matrix I Unit ℂ) (u : T n → Matrix Unit I ℂ)

lemma extend_P (t : T n) :
    extendedP (P t) (v t) (u t) =
      fromBlocks (P t+(P t*v t)*u t) (P t*v t) (u t) 1 := by
  simp [extendedP,pad,upShear,downShear,fromBlocks_multiply]

lemma extend_Q (t : T n) :
    extendedQ (Q t) (w t) = fromBlocks (Q t) (Q t*w t) 0 1 := by
  simp [extendedQ,pad,upShear,fromBlocks_multiply]

def V (P : T n → Mat I) (v : T n → Matrix I Unit ℂ) := blockDiagonal (fun t => P t*v t)

lemma expanded_P :
    regroup (blockDiagonal (fun t => extendedP (P t) (v t) (u t))) =
      fromBlocks (blockDiagonal P + V P v * blockDiagonal u)
        (V P v) (blockDiagonal u) 1 := by
  simp_rw [extend_P]
  rw [regroup_diagonal,V,← blockDiagonal_mul,← blockDiagonal_add,GaugeTime.diagonal_id]
  rfl

lemma expanded_Q :
    regroup (blockDiagonal (fun t => extendedQ (Q t) (w t))) =
      fromBlocks (blockDiagonal Q) (V Q w) 0 1 := by
  simp_rw [extend_Q]
  rw [regroup_diagonal,V,GaugeTime.diagonal_id]
  have z : blockDiagonal (fun _ : T n => (0:Matrix Unit I ℂ)) = 0 := blockDiagonal_zero
  rw [z]

end Aux
end Charge

#print axioms Charge.Aux.extend_P
#print axioms Charge.Aux.extend_Q
#print axioms Charge.Aux.expanded_P
#print axioms Charge.Aux.expanded_Q

end YMCS.Torus.WilsonLoop.Time
