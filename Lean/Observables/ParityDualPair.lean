import ParityDualLinear
/-!
# The order-two retained-field coefficient of the leading real pair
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
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M) (i : Fin 2)
    {m : Fields (Cells.fine s.l s.M) → ℝ} (b : ReferenceLead (s.φ i) m α)
open YMCS.Curvature.Jet
open Torus.ParityClover.Flow
local notation "jcov" => YMCS.Curvature.Jet.covariance

def rayPair (t : ℝ) := jcov (cutLaw s) (scaledHigh v u 0 t) (scaledHigh v u 1 t)

lemma direct_factor {t : ℝ} (ht : ‖t • u‖ ≤ s.p.c) :
    v.directAt 4 (t • u) = (t:ℂ)^2 * rayPair v u t := by
  have h := v.gaussian_background ht
  rw [v.passed_below,zero_add,tangent_law,PairStep.weight,Complex.ofReal_mul,
    ← covariance_scale,load_linear,load_linear,covariance_scale,← pow_two] at h
  exact h

lemma from_real {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (x y : Ω → ℝ) (a : ℝ) :
    jcov μ (fun ω => ((a*x ω:ℝ):ℂ)) (fun ω => ((a*y ω:ℝ):ℂ)) =
      ((a^2 * Response.cov μ x y:ℝ):ℂ) := by
  simp only [Complex.ofReal_mul]
  rw [covariance_scale]
  simp only [YMCS.Curvature.Jet.covariance,Response.cov,← Complex.ofReal_mul,
    integral_complex_ofReal,← Complex.ofReal_sub,pow_two]

variable {f g : Fields (Cells.fine s.l s.M) → ℝ}
  (a₁ : ReferenceLead (s.φ 0) f α) (a₂ : ReferenceLead (s.φ 1) g α) (hu : disk (atLow u))

include old ht a₁ a₂ hu in
theorem ray_limit :
    Tendsto (rayPair v u) (𝓝 0)
      (𝓝 ((α^2 * Response.cov (cutLaw s) (crossed T u f) (crossed T u g) : ℝ):ℂ)) := by
  letI := cut_prob s
  rw [← from_real]
  exact (scaled_limit v old ht T u 0 a₁ hu).cov (scaled_limit v old ht T u 1 a₂ hu)

include old ht a₁ a₂ hu in
theorem direct_second :
    Tendsto (Probe.second (fun t : ℝ => v.directAt 4 (t • u))) (𝓝[≠] 0)
      (𝓝 ((α^2 * Response.cov (cutLaw s) (crossed T u f) (crossed T u g) : ℝ):ℂ)) := by
  have e : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  have y := second_factor (a:=fun t : ℝ => v.directAt 4 (t • u)) (b:=fun _ => 0) (w:=1)
    (ray_limit v old ht T u a₁ a₂ hu) (by
      filter_upwards [e.eventually (Metric.closedBall_mem_nhds 0 s.p.room.live)] with t h
      rw [sub_zero,one_mul,direct_factor v u (by simpa using h)])
  have z (t : ℝ) : Probe.second (fun _ => 0) t = 0 := by simp [Probe.second]
  simpa only [z,sub_zero,one_mul] using y

#print axioms direct_factor
#print axioms ray_limit
#print axioms direct_second
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
