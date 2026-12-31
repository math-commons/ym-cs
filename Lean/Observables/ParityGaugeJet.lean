import ParityGaugeChart
/-!
# Canonical second response of a gauge-invariant analytic observable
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
open YMCS.SeriesGradient
open Torus.WilsonLoop.Marked.Ball.Slot
variable {V : ℝ → Field N} {A : Fields N}

def jet (f : Field N → ℂ) (A : Fields N) : ℂ :=
  limUnder (𝓝[≠] (0:ℝ)) (Probe.second (fun r => f (Wilson.path A r)))

theorem symmetric_limit {w : ℂ} (a : V 0 = 1)
    (d : Tendsto (fun r : ℝ => (f (V r) - f 1)/(r:ℂ)^2) (𝓝[≠] 0) (𝓝 w)) :
    Tendsto (Probe.second (fun r => f (V r))) (𝓝[≠] 0) (𝓝 w) := by
  have k : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
      (continuous_neg : Continuous (fun t : ℝ => -t)).tendsto 0),
      by filter_upwards [self_mem_nhdsWithin] with t e; exact neg_ne_zero.mpr e⟩
  have h := (d.add (d.comp k)).div_const 2
  rw [show (w+w)/2 = w by ring] at h
  refine h.congr' ?_
  filter_upwards with r
  simp only [Probe.second,a,Function.comp_apply,Complex.ofReal_neg,div_eq_mul_inv,← inv_pow]
  ring

variable {b : ℂ} (ht : 0 < t) (hc : 0 < c) (bc : c ≤ 1)
  (g : GaugeFixed f) (d : FieldSeries t c (fun U => f U - b) F)

include ht hc bc g d in
theorem jet_eq (A : Fields N) :
    jet f A = evaluateReal (degreePart 2 F) (direction t A) :=
  (symmetric_limit (Wilson.path_origin A) (chart_jet ht hc bc g d (Clover.path_tangent A))).limUnder_eq

variable {x : Site N} {B : ℝ} (live : 0 < p.t) (a : Rated p x f B)

include live g a in
theorem jet_read (v : atIdentity V (vel (asSpace A))) :
    Tendsto (Probe.second (fun r => f (V r))) (𝓝[≠] 0) (𝓝 (jet f A)) := by
  obtain ⟨b,F,_,d⟩ := a
  rw [jet_eq live p.room.live (chart_small p).le g d]
  exact symmetric_limit (zero_of_jet v) (chart_jet live p.room.live (chart_small p).le g d v)

include live g a in
theorem jet_scale (A : Fields N) (r : ℝ) :
    jet f (r • A) = (r:ℂ)^2 * jet f A := by
  obtain ⟨b,F,_,d⟩ := a
  have e : direction p.t (r • A) = r • direction p.t A := by
    funext i
    simp [direction,asSpace]
    ring
  rw [jet_eq live p.room.live (chart_small p).le g d,e,at_degree,
    jet_eq live p.room.live (chart_small p).le g d]

#print axioms jet_eq
#print axioms jet_read
#print axioms jet_scale
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
