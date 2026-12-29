import LoopTimeAuxColourCreate
/-!
# Change of basis on the conjugate color endpoints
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

def ignite (c : Color) : Mat Hub := Matrix.single (active c) idle 1
def release (c : Color) : Mat Hub := (ignite c)ᴴ

lemma dual_form (x : Base N) (g : Line N) :
    dualWire x g = pad (((g x).valᴴ)ᵀ) := by
  ext (i|i) (j|j) <;> simp [dualWire,wire,pad]

lemma idle_in (x : Base N) (g : Line N) (c : Color) : ignite c * dualWire x g = ignite c := by
  ext (i|i) (j|j) <;>
    simp [ignite,idle,active,dual_form,pad,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.single]

lemma dual_cov (x : Base N) (g : Line N) (c : Color) :
    dualWire x g * ignite c =
    (conj ((g x).val 0 c) • ignite 0 + conj ((g x).val 1 c) • ignite 1) * dualWire x g := by
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,idle_in,idle_in]
  ext (i|i) (j|j) <;>
    simp [ignite,idle,active,dual_form,pad,Matrix.mul_apply,Matrix.single]
  fin_cases i <;> simp

end Aux
end Charge

#print axioms Charge.Aux.dual_form
#print axioms Charge.Aux.idle_in
#print axioms Charge.Aux.dual_cov

end YMCS.Torus.WilsonLoop.Time
