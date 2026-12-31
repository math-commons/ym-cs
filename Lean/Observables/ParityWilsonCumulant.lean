import ParityWilsonBox
import JetQuadraticRead
/-!
# The pure quadratic bulk contribution is a Wilson phase cumulant

This is the same conditioned Gaussian as in the exact direct update.
There is no passage of a limit or derivative through an integral.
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

open YMCS.Curvature.Jet.Response

def clippedPhase (v : Resolution a) (T : CoreForm s.E s.p.t 0)
    (Y : Free s.l s.M ⊕ Fin 2 → Colour.Triple) :=
  wilsonKernel s T (BoundMarks.highClip v.P Y)

def selected := keep v.probes BoundMarks.tag (Resolution.factors s)

theorem clipped_eq (bare : s.laws = Laws.start _ s.β 1) :
    phase v.probes v.P BoundMarks.tag (selected v) v.spare = clippedPhase v T := by
  funext Y
  rw [clippedPhase,kernel_eq v T _ bare (BoundMarks.highClip_mem v.P Y)]
  exact congrArg Complex.im
    (BoundMarks.quadratic_read s.p.s₂ v.P (TwoFields.corners s.l s.M) v.D s.q v.G v.spare Y)

def phaseCumulant :=
  let y := lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare
  third (gaussian (Free s.l s.M ⊕ Fin 2) v.P) (clippedPhase v T) (y 0) (y 1)

def selectedPair :=
  pairResponse v.probes v.P BoundMarks.tag (selected v) v.spare 0 1

theorem cumulant (bare : s.laws = Laws.start _ s.β 1)
    (re : ∀ i U V, (s.φ i U).im = (s.φ i V).im) :
    (selectedPair v).im = phaseCumulant v T := by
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
  have h : RealMarks v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare := v.real_probe s re
  have ok (x) : ‖selected v x‖ ≤ 1 := by
    rw [selected,Response.keep]
    split
    · exact disk x
    simp
  have r := keep_real v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare h
  have t := r.direct row ok (keep_quiet v.probes BoundMarks.tag (Resolution.factors s)) 0 1
  dsimp only [phaseCumulant]
  rw [← clipped_eq v T bare]
  rw [← keep_lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 0,
    ← keep_lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 1]
  exact t

#print axioms clipped_eq
#print axioms cumulant
end YMCS.Torus.ParityClover.Bare
end
