import LoopTimeChargeCocycle
/-!
# The transported-link twist telescopes to an endpoint character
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

variable {G : Type} [Group G] {n : ℕ}

def ladder (r : G) (i : Fin (n+1)) := r ^ i.val

def twist (r : G) (h v : Fin (n+1) → G) (i : Fin (n+1)) :=
  (h i)⁻¹ * (r * (h i * v i))

lemma twist_one (h v : Fin (n+1) → G) : twist 1 h v = v := by
  ext i
  simp [twist]

lemma ladder_zero (r : G) (h : Fin (n+1) → G) : (ladder r * h : Fin (n+1) → G) 0 = h 0 := by
  simp [ladder]

lemma ladder_inv (r : G) (h : Fin (n+1) → G) :
    ladder r⁻¹ * (ladder r * h) = h := by
  ext i
  simp [ladder]

lemma shifted (r : G) (h : Fin (n+1) → G) (g : G) :
    between (ladder r * h) (r^(n+1)*g) = twist r h (between h g) := by
  ext i
  cases i using Fin.lastCases with
  | cast j => simp [twist,between_edge,ladder,pow_succ,mul_assoc]
  | last => simp [twist,between_end,ladder,pow_succ,mul_assoc]

lemma reverse_shift (r : G) (h : Fin (n+1) → G) (g : G) :
    twist r⁻¹ (ladder r * h) (between (ladder r * h) (r^(n+1)*g)) = between h g := by
  rw [← shifted,ladder_inv,inv_pow,inv_mul_cancel_left]

end Charge

#print axioms Charge.twist_one
#print axioms Charge.ladder_zero
#print axioms Charge.ladder_inv
#print axioms Charge.shifted
#print axioms Charge.reverse_shift

end YMCS.Torus.WilsonLoop.Time
