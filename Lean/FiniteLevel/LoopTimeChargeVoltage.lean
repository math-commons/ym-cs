import LoopTimeChargeTraceTangent
/-!
# Absorb the external character charge into the Fock diagonal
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

def voltage (q : I → ℝ) : Mat I := Matrix.diagonal (fun i => (q i : ℂ))

omit [Fintype I] in
lemma energy_tangent (q : I → ℝ) (t : ℝ) :
    (energy q t - (1 + (t:ℂ) • voltage q)).PosSemidef := by
  rw [voltage,energy,← diagonal_one,← diagonal_smul,diagonal_add,diagonal_sub]
  apply PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ Complex.exp (q i * (t:ℂ)) - (1 + (t:ℂ) * (q i:ℂ))
  rw [← Complex.ofReal_mul,← Complex.ofReal_exp,← Complex.ofReal_mul,← Complex.ofReal_one,
    ← Complex.ofReal_add,← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr
    (by rw [add_comm,mul_comm t]; exact Real.add_one_le_exp _))

omit [Fintype I] in
lemma energy_increment (q : I → ℝ) (m : ℕ) (z : ℂ) :
    energy (fun i => m+q i) z = Complex.exp (m*z) • energy q z := by
  rw [energy,energy,← diagonal_smul]
  congr 1
  funext i
  rw [Complex.ofReal_add,Complex.ofReal_natCast,add_mul,Complex.exp_add]
  rfl

lemma eval_shift (m n : ℕ) (z : ℂ) :
    F.eval m n z = trace (F.P * chain F.A (energy (fun i => m+F.q i) z) n) := by
  rw [Form.eval,energy_increment,chain,chain,smul_mul_assoc,smul_pow,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,mul_smul_comm,smul_smul,trace_smul,smul_eq_mul,← pow_succ,← Complex.exp_nat_mul]
  congr 2
  ring

end Charge

#print axioms Charge.voltage
#print axioms Charge.energy_tangent
#print axioms Charge.energy_increment
#print axioms Charge.eval_shift

end YMCS.Torus.WilsonLoop.Time
