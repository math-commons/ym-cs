import ParityFlowForm
import JetLawMeanPrice
/-!
# The inherited insertion against the same effective quadratic form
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


def meanMoment :=
  let f := lead v.mixed v.P BoundMarks.tag (Resolution.jointFactors a) v.spare
  cov (gaussian (Free s.l s.M ⊕ Fin 1) v.P) (form s T v.P) (f 0)

def restMean :=
  let y := Resolution.jointFactors a
  let u := v.mixed
  let B := Response.drift u v.P BoundMarks.tag y v.spare
  let A := fun X => (fourth u v.P BoundMarks.tag y v.spare X).im +
    (U u v.P BoundMarks.tag y v.spare 1 X).re * B X
  Response.oddMean (gaussian (Free s.l s.M ⊕ Fin 1) v.P) A B
    (lead u v.P BoundMarks.tag y v.spare 0) (cubic u v.P BoundMarks.tag y v.spare 0)

def allMean := meanResponse v.mixed v.P BoundMarks.tag (Resolution.jointFactors a) v.spare 0
def matrixMean := meanResponse v.mixed v.P BoundMarks.tag (chosen v) v.spare 0

variable (re : ∀ i U V, (a.field i U).im = (a.field i V).im)
include re
set_option maxHeartbeats 1200000 in
theorem mean_formula : (allMean v).im - meanMoment v T = restMean v := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 1) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ b v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P b v.H a.q t.radius v.carry.1)
  have disk := BoundMarks.origin_disk s.p.s₂ b a.q
  have q := v.quiet v.carry a.wp (fun i => (a.valid i).2)
  have r := v.real_inherited re
  let u := v.mixed
  let y := Resolution.jointFactors a
  have f := moments u v.P BoundMarks.tag y v.spare row disk q r 0 0
  have z := kernel_moments u v.P BoundMarks.tag y v.spare row disk r 0 0
  have e := subtract_mean _ _ _ _ _ _ f.vacuum z.vacuum f.first (by simpa using z.first)
  have g : (allMean v).im =
      Response.oddMean (gaussian (Free s.l s.M ⊕ Fin 1) v.P)
        (curvature u v.P BoundMarks.tag y v.spare) (Response.drift u v.P BoundMarks.tag y v.spare)
        (lead u v.P BoundMarks.tag y v.spare 0) (cubic u v.P BoundMarks.tag y v.spare 0) :=
    r.inherited row disk q 0
  rw [g,meanMoment,← mean_phase v T]
  refine e.trans ?_
  simp only [remove_quadratic u v.P BoundMarks.tag y v.spare row disk]
  rfl

set_option maxHeartbeats 1200000 in
theorem mean_selected : (matrixMean v).im = meanMoment v T := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 1) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ b v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P b v.H a.q t.radius v.carry.1)
  have disk := BoundMarks.origin_disk s.p.s₂ b a.q
  have h := v.real_inherited re
  have ok (x) : ‖chosen v x‖ ≤ 1 := by
    rw [chosen,Response.keep]
    split
    · exact disk x
    simp
  let y := Resolution.jointFactors a
  have r := keep_real v.mixed v.P BoundMarks.tag y v.spare h
  have t := r.inherited row ok (keep_quiet v.mixed BoundMarks.tag y) 0
  dsimp only [meanMoment]
  rw [← mean_phase v T,← keep_lead v.mixed v.P BoundMarks.tag (Resolution.jointFactors a) v.spare 0]
  exact t

theorem mean_identity :
    v.densityMean = a.w 0 * (meanMoment v T + restMean v) := by
  rw [← v.mean_response re,← mean_formula v T re,add_sub_cancel,Resolution.carryResponse,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  rfl

#print axioms mean_formula
#print axioms mean_selected
#print axioms mean_identity
end YMCS.Torus.ParityClover.Flow
end
