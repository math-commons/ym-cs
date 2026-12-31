import ParityPairTaylor
/-!
# A single analytic pair remainder on the whole retained chart

Keep the series supplied by the joint tail theorem, so that its
quadratic part inherits the same spatial cost.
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

def retainedPrice (s : PairStep 1) :=
  BoundMarks.sitePrice (TwoFields.corners s.l s.M) s.p.s₂.r (s.q 0) s.p.s₂.disk.data.pos.le

def retainedBudget (s : PairStep 1) (N : ℕ) :=
  s.weight * exp (-s.separation) * (powerPrice s.p.ε (2*N) / s.output^N)

set_option maxHeartbeats 1500000 in
theorem analytic_error (N : ℕ) :
    ∃ F : Series (AngleSlot s.M),
      SpatialCost.cost (retainedPrice s) F ≤ retainedBudget s N ∧
      ∀ u : AngleSlot s.M → ℝ, ∀ b : ‖u‖ ≤ s.p.c,
        s.covariance (expPoint s.p.t u) - v.directAt (2*N) u =
          evaluate (unitPoint u (unit_box (b.trans (chart_small s.p).le))) F := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have r₀ : 0 ≤ rateOut s.p.s₂ - s.p.s₂.r := by
    have e : (2:ℝ) ≤ s.l.val := by exact_mod_cast s.hl
    rw [rateOut]
    nlinarith [s.p.s₂.disk.data.pos]
  obtain ⟨X,price,y⟩ := BoundMarks.joint_tail s.p.s₂ v.P (TwoFields.corners s.l s.M)
    v.D s.q v.G (2*N) v.spare v.anchor v.ok.toTuning v.pair.1 s.p.s₂.disk.data.pos.le r₀ (by ring)
  refine ⟨s.weight • X,?_,?_⟩
  · rw [v.temp,v.width,s.order_cost N] at price
    rw [SpatialCost.scaleCost,abs_of_pos s.wp',retainedBudget,mul_assoc]
    exact mul_le_mul_of_nonneg_left price s.wp'.le
  intro u b
  have z := unit_box (b.trans (chart_small s.p).le)
  obtain ⟨T,c,field⟩ := v.pair.2 u b
  obtain ⟨org,scale⟩ := v.density u b T
  have e := read_pair s.cut s.pos b T v.temp v.width v.ok v.anchor v.pair.1 s.valid z org scale field
  rw [y (fun j => (u j:ℂ)) (fun j => by simpa using z j),← Complex.ofReal_mul,← weight] at e
  rw [covariance,directAt,e,mul_add,add_sub_cancel_left,map_smul,Complex.real_smul]
  rfl

#print axioms analytic_error
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
