import ParityPairResidual
/-!
# The second-order part of the retained error has no differentiation loss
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
open Carry

theorem second_error (N : ℕ) :
    ∃ F : Series (AngleSlot s.M), degreePart 2 F = F ∧
      SpatialCost.cost (retainedPrice s) F ≤ retainedBudget s N ∧
      ∀ u : AngleSlot s.M → ℝ, (∀ i, |u i| ≤ 1) →
        Tendsto (fun t => Probe.second (fun r : ℝ => s.covariance (expPoint s.p.t (r • u))) t -
          Probe.second (fun r : ℝ => v.directAt (2*N) (r • u)) t)
          (𝓝[≠] 0) (𝓝 (Degrees.ray u F 1)) := by
  obtain ⟨F,p,e⟩ := v.analytic_error N
  refine ⟨degreePart 2 F,?_,(select_bound _ _ F).trans p,?_⟩
  · apply Degrees.same
    intro j
    by_cases d : deg j = 2 <;> simp [degreePart,select_entry,d]
  intro u k
  have d : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  have eq : (fun t : ℝ => s.covariance (expPoint s.p.t (t • u)) - v.directAt (2*N) (t • u))
      =ᶠ[𝓝 0] Degrees.ray u F := by
    filter_upwards [d.eventually (Metric.closedBall_mem_nhds 0 s.p.room.live)] with t h
    have ht : ‖t • u‖ ≤ s.p.c := by simpa using h
    rw [e _ ht,on_ray u F t (unit_box (ht.trans (chart_small s.p).le))]
  refine (Probe.series_second F u k).congr' ?_
  filter_upwards [probe_germ eq] with t a
  rw [Probe.second_sub]
  exact a.symm

#print axioms second_error
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
