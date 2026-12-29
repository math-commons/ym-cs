import SlopeVertex
/-!
# The parity-odd vacuum slope as a real oriented Jacobian
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal.Band

open Matrix YMCS.Torus
variable {a b c : ℝ} {x y z : Triple}


def polar (A : Fin 3 → Fin 3 → Fin 3 → ℂ) : ℂ :=
  (A 0 1 2 - A 0 2 1 + A 1 2 0 - A 1 0 2 + A 2 0 1 - A 2 1 0) / 6

def radial (q : Triple) : ℝ := jac (even q) (sine q) (cosine q) / mag (even q) (sine q) ^ 2

theorem response_jacobian (q : Triple) :
    polar (fun i k j => deriv (bubble q i k j) 0) = -4*(radial q:ℂ) := by
  have e (i k j) := (bubble_d q i k j).deriv
  let X := maurer (even q) (sine q) (cosine q)
  have f : polar (fun i k j => deriv (bubble q i k j) 0) =
      -alternating (X 0) (X 1) (X 2)/3 := by
    simp only [polar,e,coefficient,alternating,X]
    ring
  rw [f,show alternating (X 0) (X 1) (X 2) = _ from
    density (zero_lt_one.trans_le (gap q)) (cosine q),radial]
  push_cast
  ring

theorem leading {x : ℂ} (h : x = ((-4:ℝ)*(-2*Real.pi^2)/(2*Real.pi)^3 : ℝ)) :
    x = 1 / (Real.pi:ℂ) := by
  have g : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [h]
  push_cast
  field_simp
  ring

#print axioms response_jacobian
#print axioms leading

end YMCS.Terminal.Band
