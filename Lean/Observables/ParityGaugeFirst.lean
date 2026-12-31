import ParityGaugeAxis
import AnalyticTail
/-!
# Gauge-invariant charged rows have no retained linear coefficient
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

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open YMCS.Degrees YMCS.MeanSeries
namespace Retained
variable {c t : ℝ} {f : Field N → ℂ} {F : Series (AngleSlot N)}

theorem axis_entry (F : Series (AngleSlot N)) (i : AngleSlot N) :
    Degrees.ray (axisLine i) (degreePart 1 F) 1 = entry (Finsupp.single i 1) F := by
  unfold Degrees.ray
  rw [tsum_eq_single (Finsupp.single i 1)]
  · simp [degreePart,select_entry,degree_count,YMCS.Occurrence.power,
      Finsupp.prod_single_index,axisLine]
  intro m ne
  by_cases d : deg m = 1
  · obtain ⟨j,rfl⟩ := single_slot d
    have n : i ≠ j := by rintro rfl; exact ne rfl
    simp [YMCS.Occurrence.power,Finsupp.prod_single_index,axisLine,n]
  simp [degreePart,select_entry,d]

variable {z : ℂ} (hc : 0 < c) (g : GaugeFixed f)
  (v : FieldSeries t c (fun U => f U - z) F)
include hc g v

theorem impulse_vanish (i : AngleSlot N) : entry (Finsupp.single i 1) F = 0 := by
  let a := axisLine i
  let q := Degrees.ray a F
  have near : ∀ᶠ s : ℝ in 𝓝 0, q s = f (expPoint t (s • a)) - z := by
    have u : Tendsto (fun s : ℝ => s • a) (𝓝 0) (𝓝 0) := by
      simpa using (ray_linear a).continuousAt.tendsto
    filter_upwards [u.eventually (Metric.closedBall_mem_nhds 0 hc),
      Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one] with s hs h
    have p := inside a (axis_unit i) (x:=s) (by simpa using h)
    exact (on_ray a F s p).trans (v _ (by simpa using hs) p)
  have n : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg : Continuous (fun t : ℝ => -t)).tendsto 0
  have eq : q =ᶠ[𝓝 0] fun s => q (-s) := by
    filter_upwards [near,n.eventually near] with s b d
    exact b.trans ((congrArg (· - z) (axis_even (t:=t) g i s)).symm.trans d.symm)
  have b : HasDerivAt q (entry (Finsupp.single i 1) F) 0 := by
    rw [← axis_entry]
    exact ray_derivative a (axis_unit i) F
  have b₁ : HasDerivAt q (entry (Finsupp.single i 1) F) (-(0:ℝ)) := by simpa
  have h := b₁.scomp 0 (hasDerivAt_id' (0:ℝ)).neg
  have d : HasDerivAt (fun s => q (-s)) (-entry (Finsupp.single i 1) F) 0 := by
    simpa [Function.comp_def] using! h
  exact neg_eq_self.mp (d.unique (b.congr_of_eventuallyEq eq.symm))

theorem no_retained_linear : degreePart 1 F = 0 := by
  apply Degrees.same
  intro m
  have z : entry m (0:Series (AngleSlot N)) = 0 := map_zero (AbsoluteSeries.projection m)
  rw [degreePart,select_entry,z]
  split
  next d =>
    obtain ⟨i,rfl⟩ := single_slot d
    exact impulse_vanish hc g v i
  rfl

#print axioms axis_entry
#print axioms no_retained_linear
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
