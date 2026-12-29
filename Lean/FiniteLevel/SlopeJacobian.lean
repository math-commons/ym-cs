import SlopeResolvent
/-!
# The alternating trace equals twelve times the oriented radial Jacobian
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal.Band

open Matrix YMCS.Torus
variable {a b c : ℝ} {x y z : Triple}


def jac (a : ℝ) (x y : Triple) :=
  a*y 0*y 1*y 2 - (x 0)^2*y 1*y 2 - (x 1)^2*y 0*y 2 - (x 2)^2*y 0*y 1

def axisPart (y : Triple) (j : Fin 3) : Triple := Pi.single j (y j)

def velocity (x y : Triple) (j : Fin 3) := rep (x j) (axisPart y j)

def maurer (a : ℝ) (x y : Triple) (j : Fin 3) := invSpin a x * velocity x y j

def coeff (a : ℝ) (x y : Triple) (j : Fin 3) := left a x (x j) (axisPart y j)

set_option maxHeartbeats 1000000 in
lemma volume_coeff (a : ℝ) (x y : Triple) :
    volume (coeff a x y 0) (coeff a x y 1) (coeff a x y 2) = mag a x * jac a x y := by
  simp [volume,coeff,left,mag,jac,axisPart]
  ring

lemma scale_alt (t : ℂ) (X Y Z : Spinor) :
    alternating (t • X) (t • Y) (t • Z) = t^3 * alternating X Y Z := by
  simp only [cyclic,smul_mul_assoc,mul_smul_comm,trace_smul,smul_eq_mul]
  ring

theorem density (h : 0 < mag a x) (y : Triple) :
    alternating (maurer a x y 0) (maurer a x y 1) (maurer a x y 2) =
    (12*jac a x y / (mag a x)^2 : ℝ) := by
  simp only [maurer,velocity,form]
  rw [scale_alt,trace_three]
  change ((mag a x:ℂ)⁻¹)^3 * (12*(volume (coeff a x y 0) (coeff a x y 1)
      (coeff a x y 2):ℂ)) = _
  rw [volume_coeff]
  push_cast
  have u := Complex.ofReal_ne_zero.mpr h.ne'
  field_simp

#print axioms volume_coeff
#print axioms scale_alt
#print axioms density

end YMCS.Terminal.Band
