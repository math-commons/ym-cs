import ParityDriftIntegral
/-!
# Two factors of the ray parameter in the generated imaginary mark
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
    (realMarks : ∀ i U V, (s.φ i U).im = (s.φ i V).im)

include c hu realMarks in
theorem mark_factor {t : ℝ} (ht : |t| ≤ 1) (z : ‖t • u‖ ≤ s.p.c) :
    (v.markAt i 4 (t • u)).im = t^2 * mixedRay v u i t := by
  let F := fun Y => (mixedSlope v u Y t).im * (scaledHigh v u i t Y).re
  have m : mixedRay v u i t =
      ∫ X : WithTags s.l s.M 2, F (BoundMarks.highClip v.P X)
        ∂gaussian (Free s.l s.M ⊕ Fin 2) v.P := by
    rw [clip_integral]
    simp only [F,mixedRay,YMCS.Curvature.Jet.gaussian,cutLaw,v.temp,v.width]
  rw [m,v.drift_formula realMarks z i,high_eq,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  let Y := BoundMarks.highClip v.P X
  have k := congrArg Complex.re (congrFun (load_linear v u i t) Y)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at k
  rw [v.drift_scaled X c hu ht]
  change s.w i * (t * (mixedSlope v u Y t).im * (linearHigh v (t • u) i Y).re) =
    t^2 * ((mixedSlope v u Y t).im * (scaledHigh v u i t Y).re)
  linear_combination t * (mixedSlope v u Y t).im * k

lemma imag_second (f : ℝ → ℂ) (t : ℝ) :
    Probe.second (fun a => ((f a).im:ℂ)) t = ((Probe.second f t).im:ℂ) := by
  rw [Probe.second,Probe.second,show 2*(t:ℂ)^2 = ((2*t^2:ℝ):ℂ) by push_cast; rfl,
    Complex.div_ofReal_im,Complex.sub_im,Complex.add_im,Complex.mul_im]
  simp

include old ht e c hu b realMarks in
theorem mark_second :
    Tendsto (fun t => (Probe.second (fun t : ℝ => v.markAt i 4 (t • u)) t).im)
      (𝓝[≠] 0) (𝓝 (α * mixedIntegral T u f g)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (mixed_limit v old ht T u e c hu i b)
  have n : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  have d := second_factor (a:=fun t : ℝ => ((v.markAt i 4 (t • u)).im:ℂ))
    (b:=fun _ => 0) (w:=1) h (by
      filter_upwards [n.eventually (Metric.closedBall_mem_nhds 0 s.p.room.live),
        Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one] with t a₀ b₀
      rw [sub_zero,one_mul,mark_factor v u c hu i realMarks (by simpa using b₀) (by simpa using a₀),
        Complex.ofReal_mul,Complex.ofReal_pow]
      rfl)
  have z (t : ℝ) : Probe.second (fun _ => 0) t = 0 := by simp [Probe.second]
  have y := (Complex.continuous_re.tendsto _).comp d
  simpa only [Function.comp_def,imag_second,z,sub_zero,one_mul,Complex.ofReal_re] using y

#print axioms mark_factor
#print axioms mark_second
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
