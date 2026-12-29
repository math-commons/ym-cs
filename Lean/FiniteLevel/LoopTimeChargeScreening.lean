import LoopTimeChargePhysicalCurrent
/-!
# Exact square-root error in the charge-screening law for arbitrary row spectators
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

variable {x : Base N} (f : Probe x m)

lemma sqrt_ratio {x y : ℝ} (p : 0 < x) (q : 0 < y) :
    Real.sqrt (y/x) * Real.sqrt (x*y) = y := by
  rw [← Real.sqrt_mul (div_pos q p).le,div_mul_eq_mul_div,mul_left_comm,
    mul_div_cancel_left₀ _ p.ne',← sq,Real.sqrt_sq q.le]

theorem screening (d : EvenBox N) (p : 1 ≤ β) (k : ℕ) :
    |m * (measured e β k f.fn).re + current e f β k| ≤
      Real.exp 4 / Real.sqrt (((n:ℝ)+1)/β) := by
  obtain ⟨_,_,w⟩ := angle_small p n
  have b : 0 < β := by linarith
  have z := norm_pos_iff.mpr (real_norm d p k).ne'
  have u := (weighted_numerator e f d (zero_le_one.trans p) k _).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr w) z.le)
  rw [linear_charge e f d p,abs_div,abs_of_pos (by positivity : 0 < ((n:ℝ)+1)*‖Z N β k‖),
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity)] at u
  have r := mul_le_mul_of_nonneg_right u
    (show 0 ≤ Real.sqrt (((n:ℝ)+1)/β) by positivity)
  rw [mul_assoc (Real.exp 4 * _),mul_comm (Real.sqrt (β*_)),sqrt_ratio b (by positivity)] at r
  exact r.trans_eq (by ring)

end Charge

#print axioms Charge.sqrt_ratio
#print axioms Charge.screening

end YMCS.Torus.WilsonLoop.Time
