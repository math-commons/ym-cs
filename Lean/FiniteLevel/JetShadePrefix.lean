import JetShadeRay
/-!
# Reality of the full pair prefix on an arbitrary retained chart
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

namespace PairStep.Inherited.Resolution
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s} (v : Resolution a)
    {u : AngleSlot s.M → ℝ}

open YMCS.Marked.Rows YMCS.Occurrence

def onBackground (u : AngleSlot s.M → ℝ) :=
  BoundMarks.pairBelow s.p.s₂ v.P (TwoFields.corners s.l s.M)
    v.D s.q v.G v.spare 4 (fun j => (u j:ℂ))

def tangentCovariance (u : AngleSlot s.M → ℝ) :=
  YMCS.Curvature.Jet.covariance (gaussian (Free s.l s.M ⊕ Fin 2) v.P)
        (Response.Y v.probes v.P BoundMarks.tag (hereFactors s u) v.spare 0 1)
        (Response.Y v.probes v.P BoundMarks.tag (hereFactors s u) v.spare 1 1)

set_option maxHeartbeats 900000 in
theorem tangent_formula (b : ‖u‖ ≤ s.p.c) :
    v.onBackground u = v.tangentCovariance u := by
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
  exact background_pair v.probes v.P YMCS.Marked.Rows.right BoundMarks.tag
      (BoundMarks.factor s.p.s₂ p s.q) v.spare row (YMCS.Marked.Rows.support _ _ _)
      BoundMarks.lowPart (fun j => (u j:ℂ)) disk paid

theorem real_prefix (r : ∀ i U V, (s.φ i U).im = (s.φ i V).im)
    (b : ‖u‖ ≤ s.p.c) : (v.onBackground u).im = 0 := by
  have g := v.tangent_formula b
  unfold tangentCovariance at g
  have e (i : Fin 2) (X) :
      conj (Response.Y v.probes v.P BoundMarks.tag (hereFactors s u) v.spare i 1 X) =
        Response.Y v.probes v.P BoundMarks.tag (hereFactors s u) v.spare i 1 X := by
    apply Complex.ext
    · simp
    rw [Complex.conj_im,v.background_real r b i X,neg_zero]
  have f : conj (v.onBackground u) = v.onBackground u := by
    simp only [g,YMCS.Curvature.Jet.covariance,map_mul,map_sub,← integral_conj,e]
  have y := congrArg Complex.im f
  rw [Complex.conj_im] at y
  exact neg_eq_self.mp y

#print axioms tangent_formula
#print axioms real_prefix
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
