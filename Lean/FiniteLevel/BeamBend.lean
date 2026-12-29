import BeamSplit
/-!
# Second differences are positive transfer sums on the shortened interval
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]

variable {n m d j : ℕ} {r K : ℝ}

def bend (f : ℕ → ℝ) (d j : ℕ) :=
  f (j*d) - 2*f ((j+1)*d) + f ((j+2)*d)

namespace Table
variable (D : Table n)

def diff (d : ℕ) : Table (n-2*d) where
  label := D.label
  finite := D.finite
  c i := D.c i * (D.u i ^ d - D.v i ^ d)^2
  u := D.u
  v := D.v
  pos i := mul_nonneg (D.pos i) (sq_nonneg _)
  left := D.left
  right := D.right

theorem sum_diff (w : (j+2)*d ≤ n) :
    (D.diff d).sum (j*d) = bend D.sum d j := by
  have h : n-j*d = 2*d+(n-2*d-j*d) := by rw [Nat.add_mul] at w; omega
  have g : n-(j+1)*d = d+(n-2*d-j*d) := by
    rw [Nat.add_mul] at w
    rw [Nat.add_mul,one_mul]
    omega
  have a : n-(j+2)*d = n-2*d-j*d := by rw [Nat.add_mul]; omega
  simp only [bend,Table.sum,diff,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h,g,a,Nat.add_mul j 1,one_mul,Nat.add_mul j 2,
    pow_add,pow_add,pow_add,pow_add,Nat.mul_comm 2 d,pow_mul,pow_mul]
  ring

lemma split (q : 0 ≤ r) (w : j ≤ m) (h : m*d ≤ n) :
    r^(m-j)*D.sum (j*d) ≤ r^m*D.sum 0+D.sum (m*d) := by
  simp only [Table.sum,mul_sum,pow_zero,mul_one,Nat.sub_zero,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have b := mul_le_mul_of_nonneg_left
    (scalar_split (D.left i) (D.right i) q w h) (D.pos i)
  linarith only [b]

end Table

#print axioms Table.sum_diff
#print axioms Table.split

end Beam
end YMCS.Torus.WilsonLoop.Time
