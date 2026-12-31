import JetShadeTrace
/-!
# Direct and inherited high-order tails at a general retained field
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
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s} (v : Resolution a)

open YMCS.Curvature.Scales
variable {u : AngleSlot s.M → ℝ}

def directAt (N : ℕ) (u : AngleSlot s.M → ℝ) := (s.weight:ℂ) *
  BoundMarks.pairBelow s.p.s₂ v.P (TwoFields.corners s.l s.M) v.D s.q v.G v.spare N
    (fun j => (u j:ℂ))

def passedAt (N : ℕ) (u : AngleSlot s.M → ℝ) := (a.w 0:ℂ) *
  BoundMarks.meanBelow s.p.s₂ v.P (TwoFields.corners s.l s.M) v.H a.q v.G v.spare 0 N
    (fun j => (u j:ℂ))

def markAt (i : Fin 2) (N : ℕ) (u : AngleSlot s.M → ℝ) := (s.w i:ℂ) *
  BoundMarks.meanBelow s.p.s₂ v.P (TwoFields.corners s.l s.M) v.D s.q v.G v.spare i N
    (fun j => (u j:ℂ))

lemma direct_origin (N : ℕ) : v.directAt N 0 = v.pairPrefix N := by
  simp only [directAt,pairPrefix,Pi.zero_apply,Complex.ofReal_zero]

lemma passed_origin (N : ℕ) : v.passedAt N 0 = v.meanPrefix N := by
  simp only [passedAt,meanPrefix,Pi.zero_apply,Complex.ofReal_zero]

set_option maxHeartbeats 1500000 in
theorem direct_estimate (b : ‖u‖ ≤ s.p.c) (N : ℕ) :
    ‖s.covariance (expPoint s.p.t u) - v.directAt (2*N) u‖ ≤
      s.weight * exp (-s.separation) * (powerPrice s.p.ε (2*N) / s.output^N) := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have r₀ : 0 ≤ rateOut s.p.s₂ - s.p.s₂.r := by
    have e : (2:ℝ) ≤ s.l.val := by exact_mod_cast s.hl
    rw [rateOut]
    nlinarith [s.p.s₂.disk.data.pos]
  have z := unit_box (b.trans (chart_small s.p).le)
  obtain ⟨T,c,field⟩ := v.pair.2 u b
  obtain ⟨org,scale⟩ := v.density u b T
  obtain ⟨X,price,y⟩ := BoundMarks.joint_tail s.p.s₂ v.P (TwoFields.corners s.l s.M)
    v.D s.q v.G (2*N) v.spare v.anchor v.ok.toTuning v.pair.1 s.p.s₂.disk.data.pos.le r₀ (by ring)
  have e := read_pair s.cut s.pos b T v.temp v.width v.ok v.anchor v.pair.1 s.valid z org scale field
  rw [y (fun j => (u j:ℂ)) (fun j => by simpa using z j),← Complex.ofReal_mul,← weight] at e
  rw [covariance,directAt,e,mul_add,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos s.wp',mul_assoc]
  rw [v.temp,v.width,s.order_cost N] at price
  exact mul_le_mul_of_nonneg_left
    ((Evaluation.contract _ _).trans ((SpatialCost.boundNorm _ _).trans price)) s.wp'.le

#print axioms direct_estimate
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
