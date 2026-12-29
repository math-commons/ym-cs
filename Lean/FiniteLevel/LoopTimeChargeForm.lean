import LoopTimeChargePinPair
/-!
# Charged transfer form and gain under a real exponential tilt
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

structure Form (I : Type) [Fintype I] (D : ℝ) where
  A : Mat I
  P : Mat I
  q : I → ℝ
  a : A.PosSemidef
  p : P.PosSemidef
  h : Commute A P
  v : ∀ i, -D ≤ q i

variable {D : ℝ} [DecidableEq I] (F : Form I D)

def Form.eval (m n : ℕ) (z : ℂ) :=
  Complex.exp ((m:ℂ) * (↑(n+1 : ℕ)) * z) * trace (F.P * chain F.A (energy F.q z) n)

lemma Form.base (m n : ℕ) : F.eval m n 0 = trace (F.P * F.A^n) := by
  simp [Form.eval,energy_zero,chain]

lemma Form.nonnegative (m n : ℕ) : 0 ≤ F.eval m n 0 := by
  rw [F.base]
  exact positive F.a F.p n

lemma Form.gain (m n : ℕ) {t : ℝ} (u : 0 ≤ t) :
    Real.exp (((m:ℝ)-D)*(n+1)*t) * (F.eval m n 0).re ≤ (F.eval m n t).re := by
  have z := mul_le_mul_of_nonneg_left
    (lower F.a F.p F.h (Real.exp_pos _).le (energy_pos F.q t) (energy_ge F.v u) n)
    (Real.exp_pos ((m:ℝ)*(n+1)*t)).le
  rw [← mul_assoc,← Real.exp_nat_mul,← Real.exp_add] at z
  push_cast at z
  rw [show (m:ℝ)*(n+1)*t+(n+1)*(-D*t) = (m-D)*(n+1)*t by ring] at z
  rw [F.base,Form.eval,← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  push_cast
  exact z

def Admits (D : ℝ) (m n : ℕ) (R : ℝ → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (A : Form J D),
    ∀ t, A.eval m n (angle t) = R t

end Charge

#print axioms Charge.Form.base
#print axioms Charge.Form.nonnegative
#print axioms Charge.Form.gain

end YMCS.Torus.WilsonLoop.Time
