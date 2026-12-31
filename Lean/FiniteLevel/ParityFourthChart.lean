import ParityFourthBackground
import ParityMeanDrift
/-!
# The two signed prefixes as normalized expectations on actual moving charts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk


open YMCS.Degrees YMCS.MeanSeries
namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet YMCS.Curvature.Scales
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)

open YMCS.Marked.Rows YMCS.Occurrence
variable {u : AngleSlot s.M → ℝ} (b : ‖u‖ ≤ s.p.c)

def directPolynomial (u : AngleSlot s.M → ℝ) :=
  (s.weight:ℂ) * (Response.backgroundTwo v.probes v.P BoundMarks.tag (hereFactors s u) v.spare +
    Response.backgroundFour v.probes v.P BoundMarks.tag (hereFactors s u) v.spare)

def carryFactors (a : Inherited s) (u : AngleSlot s.M → ℝ) :=
  TaylorLog.decorate BoundMarks.lowPart (fun j => (u j:ℂ))
    (BoundMarks.factor s.p.s₂ (TwoFields.corners s.l s.M) a.q)

def carriedPolynomial (u : AngleSlot s.M → ℝ) :=
  (a.w 0:ℂ) * ∫ X, Response.meanTwo v.mixed v.P BoundMarks.tag (carryFactors a u) v.spare 0 X
    ∂gaussian (Free s.l s.M ⊕ Fin 1) v.P

include b

set_option maxHeartbeats 1100000 in
theorem direct_polynomial : v.directAt 6 u = v.directPolynomial u := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let p := TwoFields.corners s.l s.M
  let t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ p v.G v.anchor t
  have row := attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P p v.D s.q t.radius v.pair.1)
  have disk : ∀ j, ‖(u j:ℂ)‖ ≤ 1 := by
    intro j
    simpa using unit_box (b.trans (chart_small s.p).le) j
  have paid (k) : ‖hereFactors s u k‖ ≤ 1 := by
    have h := BoundMarks.allowance s.p.s₂ p s.q k
    have le := one_le_exp_iff.mpr (mul_nonneg (rate_pos s.p.s₂).le (BoundMarks.nn p s.q k))
    have y := (le_mul_of_one_le_right (norm_nonneg _) le).trans h
    exact (norm_mul_le _ _).trans (mul_le_one₀
      ((character (fun j => (u j:ℂ)) disk).le _) (norm_nonneg _) y)
  exact congrArg ((s.weight:ℂ) * ·) (Response.background_six v.probes v.P BoundMarks.tag
    (BoundMarks.factor s.p.s₂ p s.q) v.spare row YMCS.Marked.Rows.right
    (YMCS.Marked.Rows.support _ _ _) BoundMarks.lowPart _ disk paid)

set_option maxHeartbeats 1100000 in
theorem carried_polynomial : v.passedAt 4 u = v.carriedPolynomial u := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 1) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let p := TwoFields.corners s.l s.M
  let t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ p v.G v.anchor t
  have row := attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P p v.H a.q t.radius v.carry.1)
  have disk : ∀ j, ‖(u j:ℂ)‖ ≤ 1 := by
    intro j
    simpa using unit_box (b.trans (chart_small s.p).le) j
  have paid (k) : ‖carryFactors a u k‖ ≤ 1 := by
    have h := BoundMarks.allowance s.p.s₂ p a.q k
    have le := one_le_exp_iff.mpr (mul_nonneg (rate_pos s.p.s₂).le (BoundMarks.nn p a.q k))
    have y := (le_mul_of_one_le_right (norm_nonneg _) le).trans h
    exact (norm_mul_le _ _).trans (mul_le_one₀
      ((character (fun j => (u j:ℂ)) disk).le _) (norm_nonneg _) y)
  exact congrArg ((a.w 0:ℂ) * ·) (Response.background_mean v.mixed v.P BoundMarks.tag
    (BoundMarks.factor s.p.s₂ p a.q) v.spare row YMCS.Marked.Rows.right
    (YMCS.Marked.Rows.support _ _ _) BoundMarks.lowPart _ disk paid 0)

#print axioms direct_polynomial
#print axioms carried_polynomial
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
