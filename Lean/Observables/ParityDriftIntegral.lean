import ParityDriftMeasure
/-!
# Product of the phase and clover cross terms under the cutoff law
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Curvature.Jet
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : ℝ → Ω → ℂ} {x y : Ω → ℂ}

theorem MarkLimit.im_re (a : MarkLimit μ f x) (b : MarkLimit μ g y) :
    Tendsto (fun t => ∫ ω, (f t ω).im * (g t ω).re ∂μ)
      (𝓝 0) (𝓝 (∫ ω, (x ω).im * (y ω).re ∂μ)) := by
  obtain ⟨C,c⟩ := a.bounded
  obtain ⟨D,d⟩ := b.bounded
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C*D) _ _ (integrable_const _)
  · filter_upwards [a.converges,b.converges] with ω h k
    exact ((Complex.continuous_im.tendsto _).comp h).mul ((Complex.continuous_re.tendsto _).comp k)
  · filter_upwards [a.measurable,b.measurable] with t h k
    exact (Complex.continuous_im.comp_aestronglyMeasurable h).mul
      (Complex.continuous_re.comp_aestronglyMeasurable k)
  filter_upwards [c,d] with t h k
  filter_upwards [h,k] with ω u v
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul ((Complex.abs_im_le_norm _).trans u)
    ((Complex.abs_re_le_norm _).trans v) (abs_nonneg _) ((norm_nonneg _).trans u)

#print axioms MarkLimit.im_re
end YMCS.Curvature.Jet
end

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
open ScoreRows.Propagation
namespace Retained
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0)
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M)
open scoped ContDiff
open Torus.Vacuum.Germ
open Phase
local notation "phaseOf" => YMCS.Torus.ParityClover.Bare.turn
local notation "physicalSource" => YMCS.Torus.Vacuum.Slice.Continuation.response
variable {f : Fields (Cells.fine s.l s.M) → ℝ} (e : MeasuresPhase s.laws.a f)
variable (c : v.Shared) (hu : Propagation.Box u)
    (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
open YMCS.Curvature.Jet Flow Drift
variable (i : Fin 2) {g : Fields (Cells.fine s.l s.M) → ℝ} (b : ReferenceLead (s.φ i) g α)
    (r : ∀ i U V, (s.φ i U).im = (s.φ i V).im)

def mixedRay (t : ℝ) :=
  ∫ Y, (mixedSlope v u Y t).im * (scaledHigh v u i t Y).re ∂cutLaw s

def mixedIntegral (f g : Fields (Cells.fine s.l s.M) → ℝ) :=
  ∫ Y, crossed T u f Y * crossed T u g Y ∂cutLaw s

include old ht e c hu b in
theorem mixed_limit :
    Tendsto (mixedRay v u i) (𝓝 0) (𝓝 (α * mixedIntegral T u f g)) := by
  letI := cut_prob s
  have d : disk (atLow u) := by intro j; simpa [atLow] using hu j
  have k := (slope_dominated v u hu).im_re (scaled_limit v old ht T u i b d)
  suffices α * mixedIntegral T u f g = ∫ Y, (mixedSlope v u Y 0).im *
      (((α * crossed T u g Y:ℝ):ℂ)).re ∂cutLaw s by rw [this]; exact k
  rw [mixedIntegral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [cut_ae s] with Y y
  rw [phase_cross v old ht T u Y e c hu y,Complex.ofReal_re]
  unfold crossed
  ring

#print axioms mixed_limit
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
