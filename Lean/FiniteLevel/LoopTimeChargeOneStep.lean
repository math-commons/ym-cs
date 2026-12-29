import LoopTimeChargeVoltage
/-!
# Control the single-step Fock charge in the positive seam state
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

lemma trace_pos_step (h : Commute A P) (a : A.PosSemidef) (p : P.PosSemidef)
    (q : S.PosSemidef) (n : ℕ) :
    0 ≤ (trace (P * (S*A^n))).re := by
  let F := YMCS.StripPrice.Cut.frame a
  rw [tr F p]
  refine sum_nonneg fun i _ => ?_
  rw [diag_right h]
  exact mul_nonneg (pow_nonneg (F.nn i) n) (nn F P q i)

lemma one_step (h : Commute A P) (a : A.PosSemidef) (p : P.PosSemidef)
    (q : I → ℝ) (t : ℝ) (n : ℕ) :
    (trace (P * A^n)).re + t * (trace (P * (voltage q * A^n))).re ≤
      (trace (P * (energy q t * A^n))).re := by
  have y := trace_pos_step h a p (energy_tangent q t) n
  rw [sub_mul,add_mul,one_mul,smul_mul_assoc,mul_sub,mul_add,mul_smul_comm,trace_sub,
    trace_add,trace_smul,smul_eq_mul,Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at y
  exact sub_nonneg.mp y

end Charge

#print axioms Charge.trace_pos_step
#print axioms Charge.one_step

end YMCS.Torus.WilsonLoop.Time
