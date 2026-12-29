import SignalLevel
/-!
# The spin orientation and antisymmetrized trace for the regulator matrices
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal.Band

open Matrix YMCS.Torus
abbrev Spinor := Matrix Spin Spin ℂ
abbrev Triple := Fin 3 → ℝ

def rep (a : ℝ) (x : Triple) : Spinor :=
  !![(a:ℂ)+Complex.I*x 2, (x 0:ℂ)-Complex.I*x 1;
     -(x 0:ℂ)-Complex.I*x 1, (a:ℂ)-Complex.I*x 2]

theorem gamma_rep (a : ℝ) (x : Triple) : rep a x =
    (a:ℂ) • (1 : Spinor) + ∑ j, (Complex.I*(x j:ℂ)) • gamma j := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rep,Fin.sum_univ_three,gamma,Matrix.one_apply] <;>
    apply Complex.ext <;> simp

def volume (x y z : Triple) : ℝ :=
  x 0*(y 1*z 2-y 2*z 1) - x 1*(y 0*z 2-y 2*z 0) + x 2*(y 0*z 1-y 1*z 0)

def alternating (A B C : Spinor) :=
  (A*B*C).trace - (A*C*B).trace + (B*C*A).trace - (B*A*C).trace +
    (C*A*B).trace - (C*B*A).trace

lemma cyclic (A B C : Spinor) :
    alternating A B C = 3 * ((A*B*C).trace - (A*C*B).trace) := by
  have f (a b c : Spinor) : (a*b*c).trace = (c*a*b).trace := by
    rw [Matrix.trace_mul_comm,Matrix.mul_assoc]
  rw [alternating,f B C A,← f A C B,← f A B C,f C B A]
  ring

set_option maxHeartbeats 2000000 in
theorem trace_three (a b c : ℝ) (x y z : Triple) :
    alternating (rep a x) (rep b y) (rep c z) = 12 * (volume x y z:ℂ) := by
  rw [cyclic]
  apply Complex.ext <;>
    simp [rep,volume,Matrix.trace,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;>
    ring

#print axioms gamma_rep
#print axioms cyclic
#print axioms trace_three

end YMCS.Terminal.Band
