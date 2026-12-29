import LoopTimeChargeOneStep
/-!
# The residual mean color charge is the slope forced by both real tilts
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
open scoped MatrixOrder Matrix.Norms.L2Operator
open YMCS.StripPrice.Cut (frame Frame)
open WilsonSlice (Mat)
variable {I : Type} [Fintype I] [DecidableEq I] {A P S : Mat I} {c : ℝ}

variable {D : ℝ} (F : Form I D)

def Form.current (n : ℕ) := (trace (F.P * (voltage F.q * F.A^n))).re

lemma voltage_add (m : ℕ) :
    voltage (fun i => m+F.q i) = (m:ℂ) • (1:Mat I) + voltage F.q := by
  rw [voltage,voltage,← diagonal_one,← diagonal_smul,diagonal_add]
  congr 1
  funext i
  simp

lemma Form.offset (m n : ℕ) :
    (trace (F.P * (voltage (fun i => m + F.q i) * F.A^n))).re =
      m * (F.eval m n 0).re + F.current n := by
  rw [voltage_add,add_mul,smul_mul_assoc,one_mul,mul_add,mul_smul_comm,trace_add,trace_smul,
    smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
    sub_zero,F.base]
  rfl

theorem Form.tangent (m n : ℕ) (t : ℝ) :
    (F.eval m n 0).re + t * (n+1) * (m * (F.eval m n 0).re + F.current n) ≤
      (F.eval m n t).re := by
  have q := one_step F.h F.a F.p (fun i => m+F.q i) t n
  rw [F.offset,← F.base m] at q
  have y := trace_tangent F.h F.a F.p (energy_pos (fun i => m + F.q i) t) n
  rw [← eval_shift F,← F.base m] at y
  linarith only [y,mul_le_mul_of_nonneg_left q (show 0 ≤ (n:ℝ)+1 by positivity)]

end Charge

#print axioms Charge.Form.current
#print axioms Charge.voltage_add
#print axioms Charge.Form.offset
#print axioms Charge.Form.tangent

end YMCS.Torus.WilsonLoop.Time
