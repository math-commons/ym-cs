import ParityFlowMean
/-!
# Separate bounds on the effective mean covariance and its complement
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


def carryPrice (s : PairStep 1) :=
  (YMCS.Curvature.Jet.coefficient 4 / s.p.ε * s.ε)^4

set_option maxHeartbeats 1200000 in
theorem mean_bounds (re : ∀ i U V, (a.field i U).im = (a.field i V).im) :
    |meanMoment v T| ≤ carryPrice s ∧ |restMean v| ≤ carryPrice s := by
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
  have h := one_kernel_prices v.mixed v.P v.spare row YMCS.Marked.Rows.right BoundMarks.tag
    (YMCS.Marked.Rows.support _ _ _) disk q 0
  dsimp only at h
  rw [v.width,v.temp] at h
  rw [← mean_formula v T re,← mean_selected v T re,← Complex.sub_im]
  exact ⟨(Complex.abs_im_le_norm _).trans h.1,(Complex.abs_im_le_norm _).trans h.2⟩

#print axioms mean_bounds
end YMCS.Torus.ParityClover.Flow
end
