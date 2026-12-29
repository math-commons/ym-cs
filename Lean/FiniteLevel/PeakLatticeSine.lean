import PeakLatticeCurvature
/-!
# Sine plaquette as a real Lie algebra element and its commutator
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
def sine (g : SU) := Colour.unpack (g.val - (g.val.trace.re/2) • (1:Block))

lemma sine_lie (g : SU) :
    Colour.lie (sine g) = g.val - (g.val.trace.re/2) • (1:Block) := by
  apply Colour.recovered
  · have e : (g.val.trace.re : ℂ) = g.val.trace := Complex.conj_eq_iff_re.mp (real_trace g)
    rw [trace_sub,trace_smul,trace_one,Complex.real_smul]
    norm_num [e]
  have z₀ := Torus.trace_scalar g
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one]
  change (g⁻¹).val - _ = _
  rw [show (g⁻¹).val = g.val.trace.re • (1:Block) - g.val from eq_sub_of_add_eq z₀]
  module

def lieBracket (u v : Colour.Triple) := Colour.unpack
  (Colour.lie u * Colour.lie v - Colour.lie v * Colour.lie u)

lemma bracket_lie (u v : Colour.Triple) :
    Colour.lie (lieBracket u v) = Colour.lie u * Colour.lie v - Colour.lie v * Colour.lie u := by
  apply Colour.recovered
  · rw [trace_sub,trace_mul_comm,sub_self]
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,Colour.skew,Colour.skew,
    neg_mul_neg,neg_mul_neg,neg_sub]

lemma sine_commutator (g : SU) (u : Colour.Triple) :
    Colour.lie (lieBracket (sine g) u) = bracket g (Colour.lie u) := by
  rw [bracket_lie,sine_lie,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    bracket]
  abel

#print axioms sine_lie
#print axioms bracket_lie
#print axioms sine_commutator

end YMCS.Peak.Lattice
