import WeaveRepeat
/-!
# Dimension-free endpoint cost and a reference trace of identical letters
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


def cost (L R : Fin n → Mat I) := ∏ i, ‖L i‖ * ‖R i‖

lemma cost_nonnegative (L R : Fin n → Mat I) : 0 ≤ cost L R := by
  unfold cost
  positivity

variable [DecidableEq J]

lemma rprod_constant (A : Mat I) (n : ℕ) : rprod (fun _ : Fin n => A) = A ^ n := by
  induction n with
  | zero => simp [rprod_zero]
  | succ n ih => rw [rprod_cons,ih,pow_succ]

lemma estimate_cost {T : Mat (I × J)} (p : T.PosSemidef) (L R : Fin n → Mat J)
    (F : Fin n → Mat (I × J)) (h : ∀ i, Covers T (F i)) :
    ‖trace (rprod (fun i => repeatMat I (L i) * F i * repeatMat I (R i)))‖ ≤
    cost L R * ‖trace (rprod (fun _ : Fin n => T))‖ := by
  rw [rprod_constant]
  refine (estimate p _ _ F h).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
  exact mul_le_mul (repeat_bound _) (repeat_bound _) (norm_nonneg _) (norm_nonneg _)

#print axioms cost_nonnegative
#print axioms estimate_cost

end Interlace
end YMCS.Torus.WilsonLoop.Time
