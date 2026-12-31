import JetRelayField
/-!
# An estimate for both the marked drift and the inherited connected contribution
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

set_option maxHeartbeats 1400000 in
lemma mean_estimate {n : ℕ} {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ} {w : Fin n → ℝ}
    {D : Fin n → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))}
    {q : Fin n → Site (Cells.fine s.l s.M)} (valid : regularMarks φ) (wp : ∀ i, 0 < w i)
    (rows : JointRows s.p s.E s.ε φ w D q) (b : ‖u‖ ≤ s.p.c) (i : Fin n) (N : ℕ) :
    ‖s.conditional (φ i) (expPoint s.p.t u) - φ i (s.E.center (expPoint s.p.t u)) -
      (w i:ℂ) * BoundMarks.meanBelow s.p.s₂ v.P (TwoFields.corners s.l s.M) D q v.G
        v.spare i (2*N) (fun j => (u j:ℂ))‖ ≤ w i * (powerPrice s.p.ε (2*N) / s.output^N) := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have z := unit_box (b.trans (chart_small s.p).le)
  obtain ⟨T,c,field⟩ := rows.2 u b
  obtain ⟨org,scale⟩ := v.density u b T
  obtain ⟨X,price,y⟩ := BoundMarks.mean_below s.p.s₂ v.P (TwoFields.corners s.l s.M)
    D q v.G (2*N) v.spare v.anchor v.ok.toTuning rows.1 i
  have e := read_correction s.cut s.pos b T v.temp v.width v.ok v.anchor rows.1 valid z org scale field i
  rw [y (fun j => (u j:ℂ)) (fun j => by simpa using z j)] at e
  rw [center_word v.P T v.temp v.width q field i]
  change ‖averageMark s.window.cut (heat s.τ s.ε) s.laws φ i _ - _ - _‖ ≤ _
  rw [e,mul_add,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wp i)]
  rw [v.temp,v.width,s.order_cost N] at price
  exact mul_le_mul_of_nonneg_left
    ((Evaluation.contract _ _).trans ((SpatialCost.boundNorm _ _).trans price)) (wp i).le

theorem passed_estimate (b : ‖u‖ ≤ s.p.c) (N : ℕ) :
    ‖s.conditional (a.field 0) (expPoint s.p.t u) -
      a.field 0 (s.E.center (expPoint s.p.t u)) - v.passedAt (2*N) u‖ ≤
      a.w 0 * (powerPrice s.p.ε (2*N) / s.output^N) :=
  v.mean_estimate a.valid a.wp v.carry b 0 N

theorem mark_estimate (b : ‖u‖ ≤ s.p.c) (i : Fin 2) (N : ℕ) :
    ‖s.conditional (s.φ i) (expPoint s.p.t u) -
      s.φ i (s.E.center (expPoint s.p.t u)) - v.markAt i (2*N) u‖ ≤
      s.w i * (powerPrice s.p.ε (2*N) / s.output^N) :=
  v.mean_estimate s.valid s.wp v.pair b i N

#print axioms passed_estimate
#print axioms mark_estimate
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
