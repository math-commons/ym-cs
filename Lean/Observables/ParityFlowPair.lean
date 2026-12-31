import ParityFlowForm
/-!
# The effective matrix contribution to the two-mark density response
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


def pairMoment :=
  let f := lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare
  third (gaussian (Free s.l s.M ⊕ Fin 2) v.P) (form s T v.P) (f 0) (f 1)

variable (re : ∀ i U V, (s.φ i U).im = (s.φ i V).im)
include re

set_option maxHeartbeats 1200000 in
theorem pair_formula :
    (fullPair v).im - pairMoment v T = quarticAndDrift v := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ b v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P b v.D s.q t.radius v.pair.1)
  have disk := BoundMarks.origin_disk s.p.s₂ b s.q
  have r : RealMarks v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare :=
    v.real_probe s re
  have f := moments v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare row disk
    v.stationary r 0 1
  have z := kernel_moments v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare
    row disk r 0 1
  have h := subtract_phase _ _ _ _ _ _ _ _ f z
  have e : (fun Y =>
      curvature v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare Y -
        phase v.probes v.P BoundMarks.tag (Response.keep v.probes BoundMarks.tag (Resolution.factors s)) v.spare Y) = higherDensity v := by
    funext Y
    exact remove_quadratic v.probes v.P BoundMarks.tag (Resolution.factors s)
      v.spare row disk Y
  have g : (fullPair v).im =
      Response.oddPair (gaussian (Free s.l s.M ⊕ Fin 2) v.P)
        (curvature v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare)
        (drift v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare)
        (lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 0)
        (cubic v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 0)
        (lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 1)
        (cubic v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 1) :=
    r.direct row disk v.stationary 0 1
  rw [g,pairMoment,← pair_phase v T]
  exact h.trans (by rw [show _ = higherDensity v from e]; rfl)

set_option maxHeartbeats 1200000 in
theorem pair_selected :
    (selectedPair v).im = pairMoment v T := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ b v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P b v.D s.q t.radius v.pair.1)
  have disk := BoundMarks.origin_disk s.p.s₂ b s.q
  have h := v.real_probe s re
  have ok (x) : ‖selected v x‖ ≤ 1 := by
    rw [Bare.selected,Response.keep]
    split
    · exact disk x
    simp
  have r := keep_real v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare h
  have t := r.direct row ok (keep_quiet v.probes BoundMarks.tag (Resolution.factors s)) 0 1
  dsimp only [pairMoment]
  rw [← pair_phase v T,← keep_lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 0,
    ← keep_lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 1]
  exact t

theorem pair_identity :
    v.densityResponse = s.weight * (pairMoment v T + quarticAndDrift v) := by
  rw [← v.phase_response re,← pair_formula v T re,add_sub_cancel,Resolution.directResponse,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  rfl

theorem pair_bounds : |pairMoment v T| ≤ layerPrice s ∧ |quarticAndDrift v| ≤ layerPrice s := by
  obtain ⟨a,b⟩ := selected_bounds v
  rw [← pair_formula v T re,← pair_selected v T re,← Complex.sub_im]
  exact ⟨(Complex.abs_im_le_norm _).trans a,(Complex.abs_im_le_norm _).trans b⟩

#print axioms pair_identity
#print axioms pair_bounds
end YMCS.Torus.ParityClover.Flow
end
