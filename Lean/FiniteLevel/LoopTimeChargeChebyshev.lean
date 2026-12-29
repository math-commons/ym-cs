import LoopTimeChargeRecurrence
import Mathlib.RingTheory.Polynomial.Chebyshev
/-!
# SU(2) character identity for the averaged winding coefficient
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

open Polynomial.Chebyshev
lemma char_zero (A : SU) : character 0 A = 1 := by simp [character,monomial]

lemma char_one (A : SU) : character 1 A = A.val.trace / 2 := by
  have h := recurrence 0 A
  simp [char_zero] at h
  linear_combination h / 2

lemma chebyshev (m : ℕ) (A : SU) :
    (Polynomial.Chebyshev.U ℂ (m:ℤ)).eval (A.val.trace/2) = ((m:ℂ)+1) * character m A := by
  induction m using Nat.twoStepInduction with
  | zero => simp [char_zero]
  | one => norm_num [char_one]
  | more m ih ih' =>
    rw [Nat.cast_add,show ((2:ℕ):ℤ) = 2 by norm_num,U_add_two,
      Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X,ih]
    have y := ih'
    rw [Nat.cast_add,Nat.cast_one] at y
    rw [y]
    have r := recurrence (m+1) A
    rw [Nat.succ_sub_one] at r
    push_cast at r ⊢
    linear_combination -r

end Charge

#print axioms Charge.char_zero
#print axioms Charge.char_one
#print axioms Charge.chebyshev

end YMCS.Torus.WilsonLoop.Time
