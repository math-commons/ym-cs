import ParityDiracSymmetry
/-!
# The imaginary single-propagator trace is odd under link inversion

Averaging translates of the Wilson matrix depends only on the sum
of links in each direction. Rearranging the link origins by full
inversion leaves those sums unchanged, including seam links.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ContDiff ComplexConjugate Matrix.Norms.Elementwise
namespace YMCS.Curvature.Block.Wilson
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open Continuation.Combined.Axial.RegularCover
open YMCS.Variation YMCS.Ward
variable {N : Shape}
open Matrix YMCS.Marked.Reversal

lemma sum_shift (U : Field N) (i : Axis) (x y : Site N) (c d : Color) :
    (∑ v, Torus.shift (Rigid.slide v (rearrange U)) i x y c d) =
    ∑ v, Torus.shift (Rigid.slide v U) i x y c d := by
  let e : Site N ≃ Site N := ((Equiv.addLeft x).trans sitesRev).trans
    (Equiv.addRight (-Pi.single i 1 - x))
  refine Fintype.sum_equiv e _ _ fun v => ?_
  have a : x + e v = start (x+v) i := by
    change x + (rev (x+v) + (-Pi.single i 1 - x)) = _
    unfold start
    abel
  unfold Torus.shift
  have b : Rigid.slide v (rearrange U) (x,i) = Rigid.slide (e v) U (x,i) :=
    congrArg (fun z => U (z,i)) a.symm
  rw [b]

lemma sum_operator (U : Field N) :
    (∑ v, Torus.dirac (Rigid.slide v (rearrange U))) =
    ∑ v, Torus.dirac (Rigid.slide v U) := by
  ext a b
  simp only [Matrix.sum_apply,Torus.dirac,Matrix.of_apply,sum_sub_distrib]
  congr 1
  rw [sum_comm,sum_comm (f:=fun v i => hop (Rigid.slide v U) i a b)]
  apply sum_congr rfl
  intro i _
  simp only [hop,sum_add_distrib,← Finset.mul_sum,Complex.star_def,← map_sum,sum_shift]

theorem single_rearrange (U : Field N) : single (rearrange U) = single U := by
  have e := congrArg (fun M => ((free N)⁻¹ * M).trace) (sum_operator U)
  simp only [Matrix.mul_sum,Matrix.trace_sum] at e
  change (∑ v, single (Rigid.slide v (rearrange U))) = ∑ v, single (Rigid.slide v U) at e
  simp only [single_slide,sum_const,card_univ,nsmul_eq_mul] at e
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (Site N):ℂ) ≠ 0) e

theorem single_adjoint (U : Field N) : single U⁻¹ = conj (single U) := by
  have e : rearrange U⁻¹ = pull U := rfl
  rw [← single_rearrange U⁻¹,e,single_invert]

def contact (u : Vars N) := (dressed u).trace.im

theorem contact_odd (u : Vars N) : contact (-u) = -contact u := by
  have r : Vacuum.lift (assemble N (-u)) = (Vacuum.lift (assemble N u))⁻¹ := by
    funext e
    exact Link.opposite (fun i => u (e,i)) 1
  change (single (Vacuum.lift (assemble N (-u)))).im = -(single (Vacuum.lift (assemble N u))).im
  rw [r,single_adjoint,Complex.conj_im]

#print axioms sum_operator
#print axioms single_adjoint
#print axioms contact_odd
end YMCS.Curvature.Block.Wilson
end
