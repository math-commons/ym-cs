import LoopStepHoldTrace
/-!
# A noncommuting difference expansion with the zero-mark term removed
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

namespace Step
open Reference Vacuum.Forest

namespace Wind
open Interlace
open WilsonSlice (Mat)
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]
variable {P : Mat I → Prop} {X Y : Mat I} {n m : ℕ}

variable {A B : Mat I} {K a : ℝ} {j : ℕ}
lemma expand (p : P A) (q : P B) (c : 0 ≤ a)
    (h : ∀ W, Run P (n+n) 0 W → ‖trace W‖ ≤ K) (r : Run P j 0 Y)
    (e : m+j=n+n) :
    ‖trace ((A+a • B)^m*Y)-trace (A^m*Y)‖ ≤ ((1+a)^m-1)*K := by
  induction m generalizing j Y with
  | zero => simp
  | succ m ih =>
    have t : m+(j+1)=n+n := by omega
    have x := ih (.step p r) t
    have y := ih (.step q r) t
    have v := (power p m).join (.step q r)
    rw [t] at v
    have z := (norm_sub_norm_le (trace ((A+a • B)^m*(B*Y))) (trace (A^m*(B*Y)))).trans y
    have w : ‖trace ((A+a • B)^m*(B*Y))‖ ≤ (1+a)^m*K := by linarith [h _ v]
    rw [pow_succ,pow_succ A,pow_succ (1+a),Matrix.mul_assoc,Matrix.add_mul,Matrix.smul_mul,
      Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,Matrix.mul_assoc (A^m),add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg c]
    refine (add_le_add x (mul_le_mul_of_nonneg_left w c)).trans ?_
    exact le_of_eq (by ring)

end Wind
end Step

#print axioms Step.Wind.expand

end YMCS.Torus.WilsonLoop.Time
