import WeaveHit
/-!
# A matched color source and sink cost at most two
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


open Charge.Aux Plane

lemma pair_charge (p : Bool) (s t : Aux.T n) (V H : Mat I)
    (a : ‖V‖ ≤ Real.sqrt 2) (b : ‖H‖ ≤ Real.sqrt 2) :
    cost (before p s V) (after p s t V H) ≤ 2 := by
  refine (gate_cost _ _ _ _ _).trans ?_
  exact (mul_le_mul a b (norm_nonneg H) (Real.sqrt_nonneg _)).trans
    (Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)).le

lemma two_gates (x : Base N) (p q : Bool) (s t : Aux.T n) :
    cost (before p s (openGate p x)) (after p s t (openGate p x) (closeGate q x)) ≤ 2 := by
  exact pair_charge p s t (openGate p x) (closeGate q x)
    (openGate_bound p x) (closeGate_bound q x)

#print axioms two_gates

end Interlace
end YMCS.Torus.WilsonLoop.Time
