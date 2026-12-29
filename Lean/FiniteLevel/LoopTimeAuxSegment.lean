import LoopTimeAuxWrap
/-!
# The ordered vertical Wilson segment including the periodic seam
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

variable (v : T n → Line N) (s t : T n)

def tailLinks (r : T n) := if s ≤ r then v r else 1
def through := follow 1 v t * v t
def segment :=
  if s ≤ t then through (tailLinks v s) t else
    through (tailLinks v s) (Fin.last n) * through v t

lemma dual_tail (x : Base N) :
    since s (fun r => dualWire x (v r)⁻¹) =
      fun r => dualWire x (tailLinks v s r)⁻¹ := by
  funext r
  by_cases h : s ≤ r
  · simp [since,h,tailLinks]
  simp [since,h,tailLinks,dualWire,wire_one]

lemma dual_entry (x : Base N) (g : Line N) (i j : Color) :
    trace (release j * (dualWire x g⁻¹ * ignite i)) = (g x).val i j := by
  rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,ignite,release,
    ignite,conjTranspose_single,star_one,Matrix.single_mul_single_same,
    trace_single_mul,dual_form]
  change (1:ℂ) * 1 * ((g x).valᴴᴴ i j) = _
  simp

lemma idle_out (x : Base N) (g : Line N) (i : Color) :
    dualWire x g * release i = release i := by
  have h := congrArg Matrix.conjTranspose (idle_in x g⁻¹ i)
  rw [conjTranspose_mul,(dual_rotation x).inverse,inv_inv] at h
  exact h

end Aux
end Charge

#print axioms Charge.Aux.dual_tail
#print axioms Charge.Aux.dual_entry
#print axioms Charge.Aux.idle_out

end YMCS.Torus.WilsonLoop.Time
