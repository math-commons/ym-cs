import ParityProfileLinear
/-!
# Bounds on the real mark responses under the Gaussian law
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited Bare
open Filter
open scoped Topology
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


open YMCS.Curvature.Jet.Response

def mark (j : Fin 2) := lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare j
def prior := lead v.mixed v.P BoundMarks.tag (Resolution.jointFactors a) v.spare 0

lemma mark_read (j : Fin 2) (Y : Resolution.Draw s 2) :
    mark v j Y = (s.w j)⁻¹ * (v.markQuad j Y).re := by
  simp only [mark,lead,Resolution.markQuad,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,inv_mul_cancel_left₀ (s.wp j).ne']

lemma mark_int (j : Fin 2) : Integrable (mark v j) (v.law 2) := by
  simp_rw [show mark v j = fun Y => (s.w j)⁻¹ * (v.markQuad j Y).re from funext (mark_read v j)]
  exact (v.mark_integrable j).re.const_mul _

lemma prior_int : Integrable (prior v) (v.law 1) := by
  have e : prior v = fun Y => (a.w 0)⁻¹ * (v.bondQuad Y).re := by
    funext Y
    simp only [prior,lead,Resolution.bondQuad,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,inv_mul_cancel_left₀ (a.wp 0).ne']
  rw [e]
  exact v.bond_integrable.re.const_mul _

lemma product_int : Integrable (fun Y => mark v 0 Y * mark v 1 Y) (v.law 2) := by
  refine (mark_int v 1).bdd_mul (mark_int v 0).aestronglyMeasurable
    (Eventually.of_forall (p:=fun X => ‖mark v 0 X‖ ≤ 1) fun X => ?_)
  rw [mark_read,norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (s.wp _))]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (v.mark_bound _ _))
    (inv_pos.mpr (s.wp 0)).le).trans_eq ?_
  exact inv_mul_cancel₀ (s.wp 0).ne'

#print axioms prior_int
#print axioms product_int
end YMCS.Torus.ParityClover.Flow
end
