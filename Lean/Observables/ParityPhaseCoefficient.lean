import ParityPhaseExtract
/-!
# Exact residual for the odd quadratic coefficient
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
namespace Phase
open scoped ContDiff
open Torus.Vacuum.Germ Torus.WilsonLoop.Marked.Ball.Slot
local notation "phaseOf" => Torus.ParityClover.Bare.turn
variable {V : ℝ → Field N} {A : Fields N}
variable {d : Frame r X z} {J : Laws d.grid} {m : d.Response}
open Retained Flow
variable (F : Account d) (B : Fields d.grid)

theorem quotient (c : Tracks F J m) (live : 0 < p.t) (large : r.a ≤ d.scale) :
    Tendsto (fun t => Flow.phaseQuotient J.a B t / t^2) (𝓝[≠] 0)
      (𝓝 (m.H B - m.H 0 + F.jetSum B)) := by
  obtain ⟨f,h,e⟩ := c _ B (Clover.path_tangent B) (smooth_path B)
  let g (t : ℝ) := F.total (Wilson.path B t) - F.total 1
  have w : Tendsto (fun t => (f t + (g t).im) / t^2) (𝓝[≠] 0)
      (𝓝 (m.H B - m.H 0 + F.jetSum B)) := by
    simp only [add_div]
    exact h.add (total_limit F B live large)
  refine w.congr' ?_
  filter_upwards [e,small_second _ _ w] with t i b
  unfold Flow.phaseQuotient
  rw [cancel_ratio _ _ (F.total (Wilson.path B t)) (F.total 1)]
  unfold Account.reduced at i
  rw [i,turn_exp,← Complex.exp_add]
  have k : 2 * (f t:ℂ) * Complex.I + 2 * ((g t).im:ℂ) * Complex.I =
      2 * ((f t + (g t).im:ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [k,read_small _ b]

theorem residual (c : Tracks F J m) (live : 0 < p.t) (large : r.a ≤ d.scale) :
    Tendsto (Flow.logVariation J.a B) (𝓝[≠] 0)
      (𝓝 (m.H B - m.H 0 + F.jetSum B)) := by
  have h := quotient F B c live large
  have k : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
      (continuous_neg : Continuous (fun t : ℝ => -t)).tendsto 0),
      by filter_upwards [self_mem_nhdsWithin] with t e; exact neg_ne_zero.mpr e⟩
  have w := (h.add (h.comp k)).div_const 2
  rw [add_self_div_two] at w
  refine w.congr' ?_
  filter_upwards with t
  simp only [Flow.logVariation,Function.comp_apply,neg_sq]
  ring

#print axioms quotient
#print axioms residual
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
