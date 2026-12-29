import LoopTimeChargePulse
/-!
# Twisting at one spatial site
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

variable {S : Type} [DecidableEq S]

def pin (x : S) (t : ℝ) (y : S) : SU := if y = x then pulse t else 1

def placed (x : S) (i : Color × S) : ℝ := if i.2 = x then tone i.1 else 0

lemma pin_colour (x : S) (t : ℝ) :
    colour (pin x t) = energy (placed x) (angle t) := by
  have v (s : S) :
      (pin x t s).val = energy (fun i => placed x (i,s)) (angle t) := by
    by_cases e : s = x
    · subst s
      simp [pin,pulse,placed]
    · simp [pin,e,placed,energy]
  simp_rw [colour,v,energy]
  rw [blockDiagonal_diagonal]

lemma pin_read (x : S) (t : ℝ) (g : S → SU) :
    ((pin x t * g) x).val 0 0 = Complex.exp (angle t) * (g x).val 0 0 := by
  simp only [Pi.mul_apply,pin]
  change (energy tone (angle t) * (g x).val) 0 0 = _
  rw [energy,diagonal_mul]
  simp [tone]

end Charge

#print axioms Charge.pin_colour
#print axioms Charge.pin_read

end YMCS.Torus.WilsonLoop.Time
