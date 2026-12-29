import LoopStepRecursion
/-!
# Moving-square floor directly from a single-scale deficit at most one half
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

namespace Band
open Real

lemma absorb {H A C : ℝ} (n : 0 ≤ H) (p : C ≤ 1/2) (u : H ≤ A+C*H) :
    H ≤ 2*A := by
  linarith only [u,mul_le_mul_of_nonneg_right p n]

theorem floor {β Q K : ℝ} {l m n r : ℕ} {i j : Axis}
    (g : Guard N β l) (p : i ≠ j) (a : 0 < r) (b : r ≤ m) (c : r ≤ n)
    (u : 2*m ≤ (N i).val) (v : 2*n ≤ (N j).val)
    (h : β*(1-R N β l i j (2*r) (2*r)) ≤ K*r)
    (d : 2*K*r ≤ β)
    (s : (m:ℝ) ≤ Q*r) (t : (n:ℝ) ≤ Q*r) :
    Real.exp (Real.log (1/2)*Q^2) ≤ R N β l i j (2*m) (2*n) := by
  have x : (1:ℝ)/2 ≤ R N β l i j (2*r) (2*r) := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le g.weak)
    linarith only [h,d]
  have z : Real.log (1/2) ≤ Real.log (R N β l i j (2*r) (2*r)) :=
    Real.log_le_log (by norm_num) x
  have o : 0 ≤ Q*(r:ℝ) := (Nat.cast_nonneg _).trans s
  have y := mul_le_mul s t (Nat.cast_nonneg _) o
  have e := mul_le_mul_of_nonpos_right y
    (Real.log_nonpos (x:=(1:ℝ)/2) (by norm_num) (by norm_num))
  apply (Real.le_log_iff_exp_le (g.positive p u v)).mp
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)*r by positivity)
  linarith only [e,scale_box g p a b a c u v,mul_le_mul_of_nonneg_left z
    (show 0 ≤ (m:ℝ)*n by positivity)]

end Band

end Step

#print axioms Step.Band.absorb
#print axioms Step.Band.floor

end YMCS.Torus.WilsonLoop.Time
