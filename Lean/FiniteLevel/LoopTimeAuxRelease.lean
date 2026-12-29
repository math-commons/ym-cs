import LoopTimeAuxReverseSegment
/-!
# Fundamental endpoint maps switching a complementary temporal arc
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

def emitGate (p : Bool) (x : Base N) : Mat (Joint N) :=
  ∑ c, create p x c ⊗ₖ release c
def absorbGate (p : Bool) (x : Base N) : Mat (Joint N) := (emitGate p x)ᴴ

lemma absorbGate_sum (p : Bool) (x : Base N) :
    absorbGate p x = ∑ c, (create p x c)ᴴ ⊗ₖ ignite c := by
  simp only [absorbGate,emitGate,conjTranspose_sum,conjTranspose_kronecker,release,
    conjTranspose_conjTranspose]

lemma wire_cov (x : Base N) (g : Line N) (c : Color) :
    wire x g * ignite c =
    ((g x).val 0 c • ignite 0 + (g x).val 1 c • ignite 1) * wire x g := by
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,wire_idle,wire_idle]
  ext (i|i) (j|j) <;>
    simp [ignite,idle,active,wire,pad,Matrix.mul_apply,Matrix.single]
  fin_cases i <;> simp

lemma release_cov (x : Base N) (g : Line N) (c : Color) :
    wire x g * release c =
    (conj ((g x).val 0 c) • release 0 + conj ((g x).val 1 c) • release 1) * wire x g := by
  have v := wire_cov x g c
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,wire_idle,wire_idle] at v
  have d := congrArg Matrix.conjTranspose v
  simp only [conjTranspose_mul,conjTranspose_add,conjTranspose_smul,Complex.star_def] at d
  have b : (wire x g)ᴴ * wire x g = 1 := by
    simpa only [mul_one,wire_one] using (wire_rotation x).cancel g 1
  rw [wire_out,release,release,release,← d,Matrix.mul_assoc,b,Matrix.mul_one]

end Aux
end Charge

#print axioms Charge.Aux.absorbGate_sum
#print axioms Charge.Aux.wire_cov
#print axioms Charge.Aux.release_cov

end YMCS.Torus.WilsonLoop.Time
