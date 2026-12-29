import BeamSquare
/-!
# The same late window locates the stationary value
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

lemma sum_tail {f : ℕ → ℝ} {q : ℝ} (p : 0 < q) (b : q < 1)
    (h : ∀ i < m, |f i - f (i+1)| ≤ 90*q^i) (l : j ≤ m) :
    |f j-f m| ≤ 90/(1-q)*q^j := by
  have u := sub_pos.mpr b
  induction l using Nat.decreasingInduction with
  | self =>
    rw [sub_self,abs_zero]
    positivity
  | of_succ i t ih =>
    refine (abs_sub_le _ (f (i+1)) _).trans ((add_le_add (h i t) ih).trans ?_)
    rw [pow_succ]
    have y := div_mul_cancel₀ (90:ℝ) u.ne'
    linarith only [congrArg (fun x => x*q^i) y]

theorem Cube.tailBound (c : Cube n) (p : 0 < r) (b : r < 1) (w : (m+3)*d ≤ n)
    (t : Beam.bend c.reading d (m+1) ≤ r*Beam.bend c.reading d m) (l : j ≤ m) :
    |c.reading (j*d)-c.reading (m*d)| ≤ 90/(1-Real.sqrt r)*(Real.sqrt r)^j := by
  have a := Real.sqrt_pos.mpr p
  have e : Real.sqrt r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa)
  refine sum_tail (f:=fun i => c.reading (i*d)) a e (fun i u => ?_) l
  apply c.difference ((Nat.mul_le_mul_right d (by omega : i+2 ≤ m+3)).trans w) (pow_pos a i)
  rw [← pow_mul,Nat.mul_comm, pow_mul,Real.sq_sqrt p.le]
  exact c.propagate p w t i u.le

#print axioms sum_tail
#print axioms Cube.tailBound

end Beam
end YMCS.Torus.WilsonLoop.Time
