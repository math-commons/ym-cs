import LoopTimeChargeIncident
/-!
# One incident time-face costs at most beta times cosh minus one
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

def fee (β t : ℝ) := β * (Real.cosh t - 1)

lemma local_fee (d : NoSelf N) (p : 0 ≤ β) (t : ℝ) (b : Sample N) (u : Fin (n+1))
    (i : Plane.Edge N) :
    ‖shiftFactor e x β t b u i‖ ≤ Real.exp (fee β t) := by
  rw [shiftFactor,Complex.norm_exp,Real.exp_le_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,fee]
  apply mul_le_mul_of_nonneg_left _ p
  rw [spot,spot,deformed_re x i (d i),deformed_zero x i (d i),Complex.ofReal_re]
  split
  · rw [← sub_one_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (Real.one_le_cosh _)) (abs_le.mp (half_bound _)).2
  · simp

lemma shift_cont (β t : ℝ) (u : Fin (n+1)) (i : Plane.Edge N) :
    Continuous (fun b => shiftFactor e x β t b u i) := by
  have h := deformed_sep x i (h:=fun b => frame e b u) (v:=fun b => stream e b u)
    (A:=fun b => source e b u) (B:=fun b => source e b (finRotate _ u))
    ((continuous_apply u).comp (frame_cont e)) ((continuous_apply u).comp (stream_cont e))
    ((continuous_apply u).comp (source_cont e))
    ((continuous_apply (finRotate _ u)).comp (source_cont e))
  exact (continuous_const.mul ((h.cont (t:ℂ)).sub (h.cont 0))).cexp

end Charge

#print axioms Charge.local_fee
#print axioms Charge.shift_cont

end YMCS.Torus.WilsonLoop.Time
