import LoopStepRow
/-!
# Normalized log expectation per unit area increases for all fitting even rectangles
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

variable {β : ℝ} {l m n r s : ℕ} {i j : Axis}
variable (g : Guard N β l) (p : i ≠ j)
include g p

theorem scale_box (a : 0 < r) (b : r ≤ m) (a' : 0 < s) (b' : s ≤ n)
    (u : 2*m ≤ (N i).val) (v : 2*n ≤ (N j).val) :
    (m:ℝ)*n * Real.log (R N β l i j (2*r) (2*s)) ≤
      (r:ℝ)*s * Real.log (R N β l i j (2*m) (2*n)) := by
  have h := scale_row g p a b u (show 2*s ≤ (N j).val by omega)
  have k := scale_row g p.symm a' b' v u
  rw [Reference.turn (i:=j),Reference.turn (i:=j)] at k
  have q := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)
  have t := mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℝ) r)
  linarith only [q,t]

theorem area_rate (a : 0 < r) (b : r ≤ m) (a' : 0 < s) (b' : s ≤ n)
    (u : 2*m ≤ (N i).val) (v : 2*n ≤ (N j).val) :
    Real.log (R N β l i j (2*r) (2*s)) / ((r:ℝ)*s) ≤
      Real.log (R N β l i j (2*m) (2*n)) / ((m:ℝ)*n) := by
  have h := scale_box g p a b a' b' u v
  have e := lt_of_lt_of_le a b
  have f := lt_of_lt_of_le a' b'
  rwa [div_le_div_iff₀ (by positivity) (by positivity),mul_comm,mul_comm (Real.log _)]

end Step

#print axioms Step.scale_box
#print axioms Step.area_rate

end YMCS.Torus.WilsonLoop.Time
