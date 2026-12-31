import ParityMeanResidual
/-!
# Cost of the retained quadratic term of a conditional mean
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
variable {n : ℕ} {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ} {w : Fin n → ℝ}
    {D : Fin n → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))}
    {q : Fin n → Site (Cells.fine s.l s.M)} (valid : regularMarks φ) (wp : ∀ i, 0 < w i)
    (rows : JointRows s.p s.E s.ε φ w D q)

open Carry

include valid wp rows in
theorem mean_second (i : Fin n) (N : ℕ) :
    ∃ F : Series (AngleSlot s.M), degreePart 2 F = F ∧
      SpatialCost.cost (meanPrice s (q i)) F ≤ meanBudget s (w i) N ∧
      ∀ u : AngleSlot s.M → ℝ, (∀ i, |u i| ≤ 1) →
        Tendsto (fun t => Probe.second (fun r : ℝ => meanChange s (φ i) (expPoint s.p.t (r • u))) t -
          Probe.second (fun r : ℝ => v.meanPart D q w i N (r • u)) t)
          (𝓝[≠] 0) (𝓝 (Degrees.ray u F 1)) := by
  obtain ⟨F,p,e⟩ := v.mean_residual valid wp rows i N
  refine ⟨degreePart 2 F,?_,(select_bound _ _ F).trans p,?_⟩
  · apply Degrees.same
    intro j
    by_cases d : deg j = 2 <;> simp [degreePart,select_entry,d]
  intro u k
  have d : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  have eq : (fun t : ℝ => meanChange s (φ i) (expPoint s.p.t (t • u)) - v.meanPart D q w i N (t • u))
      =ᶠ[𝓝 0] Degrees.ray u F := by
    filter_upwards [d.eventually (Metric.closedBall_mem_nhds 0 s.p.room.live)] with t h
    have ht : ‖t • u‖ ≤ s.p.c := by simpa using h
    rw [e _ ht,on_ray u F t (unit_box (ht.trans (chart_small s.p).le))]
  refine (Probe.series_second F u k).congr' ?_
  filter_upwards [probe_germ eq] with t a
  rw [Probe.second_sub]
  exact a.symm

#print axioms mean_second
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
