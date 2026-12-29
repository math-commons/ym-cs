import LoopStepPauli
/-!
# The normalized commutator and two exact four-point averages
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

namespace Step
open Reference Vacuum.Forest

namespace Word

def tr (X : SU) := X.val.trace / 2

def value (X Y : SU) := tr (X * Y * X⁻¹ * Y⁻¹)

lemma continuous_tr : Continuous tr := by
  have h := Charge.char_cont 1
  simpa only [show tr = Charge.character 1 from funext (fun X => (Charge.char_one X).symm)]
    using h

lemma continuous_value : Continuous (Function.uncurry value) := by
  unfold Function.uncurry value
  exact continuous_tr.comp (show Continuous (fun x : SU × SU => x.1*x.2*x.1⁻¹*x.2⁻¹) by fun_prop)

lemma tr_inv (X : SU) : (X⁻¹).val.trace = X.val.trace := by
  rw [show (X⁻¹).val=X.valᴴ from rfl,trace_conjTranspose,real_trace]

lemma average_tr (X : SU) :
    tr X^2 + tr (j*X)^2 + tr (k*X)^2 + tr (j*k*X)^2 = 1 := by
  have h := four_squares X.val
  rw [(mem_specialUnitaryGroup_iff.mp X.property).2] at h
  change (X.val.trace/2)^2 + ((j.val*X.val).trace/2)^2 +
    ((k.val*X.val).trace/2)^2 + ((j.val*k.val*X.val).trace/2)^2 = _
  linear_combination h/4

lemma average_value (X Y : SU) :
    value X Y + value (X*j) Y + value (X*k) Y + value (X*(j*k)) Y = 4 * tr Y^2 := by
  let φ (M : Block) := (X.val * M * (X⁻¹).val * (Y⁻¹).val).trace
  have h := congrArg φ (twirl Y.val)
  have i : X.val * (X⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel X)
  simp only [φ,Matrix.mul_add,Matrix.add_mul,trace_add,Matrix.mul_smul,Matrix.smul_mul,
    mul_one,i,one_mul,trace_smul,tr_inv,smul_eq_mul] at h
  have z (Q : SU) : value (X*Q) Y = φ (Q.val * Y.val * Q.valᴴ)/2 := by
    have e : X*Q*Y*(X*Q)⁻¹*Y⁻¹ = X*(Q*Y*Q⁻¹)*X⁻¹*Y⁻¹ := by
      rw [_root_.mul_inv_rev]; simp only [mul_assoc]
    rw [value,e]
    rfl
  rw [z,z,z]
  change φ Y.val / 2 + _ + _ + _ = 4*(Y.val.trace/2)^2
  unfold φ
  linear_combination h/2

end Word

end Step

#print axioms Step.Word.continuous_tr
#print axioms Step.Word.continuous_value
#print axioms Step.Word.tr_inv
#print axioms Step.Word.average_tr
#print axioms Step.Word.average_value

end YMCS.Torus.WilsonLoop.Time
