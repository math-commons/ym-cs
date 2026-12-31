import JetKernelBudget
import ParityWilsonCumulant
/-!
# The two parts of the order-six signal obey the same spatial estimate
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)

open YMCS.Marked.Rows YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open Real
open YMCS.Curvature.Jet.Response

def layerPrice (s : PairStep 1) :=
  exp (-s.separation) * (YMCS.Curvature.Jet.coefficient 6 / s.p.ε * s.ε)^6

def fullPair := pairResponse v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 0 1

set_option maxHeartbeats 1200000 in
theorem selected_bounds :
    ‖selectedPair v‖ ≤ layerPrice s ∧ ‖fullPair v - selectedPair v‖ ≤ layerPrice s := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ b v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P b v.D s.q t.radius v.pair.1)
  have r₀ : 0 ≤ rateOut s.p.s₂ - s.p.s₂.r := by
    have e : (2:ℝ) ≤ s.l.val := by exact_mod_cast s.hl
    rw [rateOut]
    nlinarith [s.p.s₂.disk.data.pos]
  let ρ := rateOut s.p.s₂ - s.p.s₂.r
  have h (x) : ‖Resolution.factors s x‖ * exp (ρ * BoundMarks.width b s.q x) ≤ 1 := by
    have a : ρ ≤ rateOut s.p.s₂ := sub_le_self _ s.p.s₂.disk.data.pos.le
    have t := exp_le_exp.mpr (mul_le_mul_of_nonneg_right a (BoundMarks.nn b s.q x))
    refine le_trans (mul_le_mul_of_nonneg_left t (norm_nonneg _)) ?_
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      (BoundMarks.allowance s.p.s₂ b s.q x)
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((YMCS.Occurrence.character (fun _ : AngleSlot s.M => 0) (by simp)).le _))
  have q := kernel_prices v.probes v.P v.spare row YMCS.Marked.Rows.right BoundMarks.tag
    (YMCS.Marked.Rows.support _ _ _) (BoundMarks.nn b s.q)
    (BoundMarks.includes s.p.s₂ b v.D s.q v.G) (BoundMarks.span b s.q) h r₀ v.stationary
  rw [v.temp,v.width] at q
  exact q

#print axioms selected_bounds
end YMCS.Torus.ParityClover.Bare
end
