import BeamTriplet
/-!
# Fixed-ratio slopes of the finite curvature are monotone after rescaling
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

def slope (f : ℕ → ℝ) (r : ℝ) (j : ℕ) := f (j+1)-r*f j

theorem Table.ratio (D : Table n) (r : ℝ) (w : (j+2)*d ≤ n) :
    r*slope (fun i => D.sum (i*d)) r j ≤ slope (fun i => D.sum (i*d)) r (j+1) := by
  have h : n-j*d = 2*d+(n-2*d-j*d) := by rw [Nat.add_mul] at w; omega
  have g : n-(j+1)*d = d+(n-2*d-j*d) := by
    rw [Nat.add_mul] at w
    rw [Nat.add_mul,one_mul]
    omega
  have a : n-(j+2)*d = n-2*d-j*d := by rw [Nat.add_mul]; omega
  simp only [slope,show j+1+1=j+2 from rfl,Table.sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [h,g,a,Nat.add_mul j 1,one_mul,Nat.add_mul j 2,
    pow_add,pow_add,pow_add,pow_add,Nat.mul_comm 2 d,pow_mul (D.u i) d 2,pow_mul (D.v i) d 2]
  have e := mul_nonneg (mul_nonneg (mul_nonneg (D.pos i) (pow_nonneg (D.left i) (j*d)))
    (pow_nonneg (D.right i) (n-2*d-j*d))) (sq_nonneg (D.u i^d-r*D.v i^d))
  rw [Nat.mul_comm 2 d] at e
  linarith only [e]

theorem Table.bend_ratio (D : Table n) (r : ℝ) (w : (j+4)*d ≤ n) :
    r*slope (bend D.sum d) r j ≤ slope (bend D.sum d) r (j+1) := by
  have h : (j+2)*d ≤ n-2*d := by
    rw [Nat.add_mul] at w ⊢
    omega
  have a (i : ℕ) (u : i ≤ j+2) : (i+2)*d ≤ n :=
    (Nat.mul_le_mul_right _ (by omega : i+2 ≤ j+4)).trans w
  have k := (D.diff d).ratio r h
  simp only [slope] at k ⊢
  rw [sum_diff _ (a (j+1) (by omega)),sum_diff _ (a j (by omega)),
    sum_diff _ (a (j+1+1) le_rfl)] at k
  exact k

#print axioms Table.ratio
#print axioms Table.bend_ratio

end Beam
end YMCS.Torus.WilsonLoop.Time
