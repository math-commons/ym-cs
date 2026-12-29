import LoopStepBundlePauli
/-!
# Singlet and triplet projection identities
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
open scoped Kronecker

def alt : Mat := (1/2:ℂ) • (1-exchange)
def sym : Mat := 1-alt

lemma alt_exchange : alt * exchange = -alt := by
  rw [alt,Matrix.smul_mul,sub_mul,Matrix.one_mul,square,← neg_sub,smul_neg]

lemma alt_mul : alt * alt = alt := by
  conv => lhs; rhs; rw [alt]
  rw [Matrix.mul_smul,mul_sub,Matrix.mul_one,alt_exchange,sub_neg_eq_add,
    ← two_smul ℂ alt,smul_smul]
  norm_num

lemma sym_mul : sym * sym = sym := by
  rw [sym,sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,alt_mul,sub_self,sub_zero]

lemma alt_sym : alt * sym = 0 := by rw [sym,mul_sub,Matrix.mul_one,alt_mul,sub_self]
lemma sym_alt : sym * alt = 0 := by rw [sym,sub_mul,Matrix.one_mul,alt_mul,sub_self]

lemma alt_trace : alt.trace = 1 := by
  rw [alt,trace_smul,trace_sub,exchange_trace,trace_one]
  norm_num [Index,Fintype.card_prod,Color]

lemma sym_trace : sym.trace = 3 := by
  rw [sym,trace_sub,alt_trace,trace_one]
  norm_num [Index,Fintype.card_prod,Color]

lemma generator : gen = (-4:ℂ) • sym := by
  ext i j
  simp only [gen, g_eq, sym, alt, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end Bundle
end Step

#print axioms Step.Bundle.alt_exchange
#print axioms Step.Bundle.alt_mul
#print axioms Step.Bundle.sym_mul
#print axioms Step.Bundle.alt_sym
#print axioms Step.Bundle.sym_alt
#print axioms Step.Bundle.alt_trace
#print axioms Step.Bundle.sym_trace
#print axioms Step.Bundle.generator

end YMCS.Torus.WilsonLoop.Time
