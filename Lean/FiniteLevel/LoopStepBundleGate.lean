import LoopStepBundleFlow
/-!
# Ordered real parameter gate and its differential on color space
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

namespace Bundle
open scoped Kronecker Matrix.Norms.L2Operator

def gate (s : ℝ) : Mat := prop (Real.exp (-4*s) : ℂ)

lemma gate_zero : gate 0 = 1 := by simp [gate,prop_one]

lemma gate_add (s t : ℝ) : gate (s+t) = gate s * gate t := by
  rw [gate,gate,gate,prop_mul,mul_add,Real.exp_add,Complex.ofReal_mul]

lemma gate_list (L : List ℝ) : (L.map gate).prod = gate L.sum := by
  induction L with
  | nil => simp [gate_zero]
  | cons x xs ih => simp [ih,gate_add]

lemma gate_cancel (L : List ℝ) :
    ∑ a, total a * (L.map gate).prod * total a =
        (2:ℂ) • ((L.map gate).prod * gen) := by
  rw [gate_list]
  exact cancel _

lemma gate_gen (s : ℝ) : gate s * gen =
    (↑(Real.exp (-4*s)*(-4)):ℂ) • sym := by
  simp only [gate,prop,generator,Matrix.mul_smul,add_mul,alt_sym,Matrix.smul_mul,
     sym_mul,smul_zero,zero_add,smul_smul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
  rw [mul_comm]

lemma gate_deriv (s : ℝ) : HasDerivAt gate (gate s * gen) s := by
  rw [gate_gen]
  have h : HasDerivAt (fun x : ℝ => Real.exp (-4*x)) (Real.exp (-4*s)*(-4)) s :=
    by simpa using ((hasDerivAt_id' s).const_mul (-4:ℝ)).exp
  exact (h.ofReal_comp.smul_const sym).const_add alt

end Bundle
end Step

#print axioms Step.Bundle.gate_zero
#print axioms Step.Bundle.gate_add
#print axioms Step.Bundle.gate_list
#print axioms Step.Bundle.gate_cancel
#print axioms Step.Bundle.gate_gen
#print axioms Step.Bundle.gate_deriv

end YMCS.Torus.WilsonLoop.Time
