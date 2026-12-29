import LoopTimeChargeFullSquare
/-!
# The sharp inverse-dimension-squared contact floor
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

variable (x : Base N)

lemma sizeSq_pos (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ) :
    1 ≤ expectation β k (sizeSq e x m) := by
  induction m with
  | zero =>
    rw [show sizeSq e x 0 = fun _ => 1 by funext U;simp [sizeSq,full,char_zero]]
    exact (expect_one β k d p).ge
  | succ m ih =>
    refine ih.trans (sub_nonneg.mp ?_)
    rw [sizeSq_step]
    exact mul_nonneg (by positivity) (average_pos_charge e x d p k _)

theorem sharp (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ) :
    1/((m:ℝ)+1)^2 ≤ (correlation e β k m x x).re := by
  have y := sizeSq_pos e x d p k m
  rw [read_sizeSq] at y
  have h := (Complex.le_def.mp y).1
  rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at h
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact h

end Charge

#print axioms Charge.sizeSq_pos
#print axioms Charge.sharp

end YMCS.Torus.WilsonLoop.Time
