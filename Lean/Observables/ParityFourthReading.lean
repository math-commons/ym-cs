import ParityFourthChart
import ParityTraceTests
/-!
# Evaluating the unit-field test with no infinite high-order series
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
open ScoreRows.Propagation Retained
namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ)
    (u : AngleSlot v.w.M → ℝ)
    {f g : v.first.Tangent → ℝ}
open Phase YMCS.Curvature.Jet.Response
variable (a : Reference v.first) (m : v.first.Response)
    (b : Paired a m α) (y : RealBond v.first)
    (q : (v.w.splitTests v.d a y).Terms) (shared : q.Shared)
    (F : Account v.first) (tracks : Phase.Tracks F v.w.J m) (e : m.Quadratic) (i : Fin 2)
open YMCS.Degrees YMCS.SeriesGradient
open PairStep.Inherited.Resolution

variable (v₀ : (v.w.old v.d).Resolution)


open YMCS.MeanSeries

def polynomialProbe (x : ℝ) :=
  Probe.second (fun t => v₀.carriedPolynomial (t • u) + v₀.directPolynomial (t • u)) x

theorem same_probe :
    v.polynomialProbe u v₀ =ᶠ[𝓝[≠] 0] v.prefixProbe u v₀ := by
  have d : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  have e : (fun t : ℝ => v₀.carriedPolynomial (t • u) + v₀.directPolynomial (t • u)) =ᶠ[𝓝 0]
      (fun t => v₀.passedAt 4 (t • u) + v₀.directAt 6 (t • u)) := by
    filter_upwards [d.eventually (Metric.closedBall_mem_nhds 0 p.room.live)] with t a
    have b : ‖t • u‖ ≤ p.c := by simpa using a
    exact congrArg₂ (· + ·) (v₀.carried_polynomial b).symm (v₀.direct_polynomial b).symm
  filter_upwards [probe_germ e] with x h
  refine h.trans ?_
  unfold prefixProbe Probe.second
  ring

include ht in
theorem evaluate_prefix (hu : ∀ i, |u i| ≤ 1) :
    Tendsto (v.polynomialProbe u v₀) (𝓝[≠] 0) (𝓝 (v.prefixValue u v₀)) :=
  (v.prefix_control ht u v₀ hu).1.congr' (v.same_probe u v₀).symm

theorem polynomial_test (α δ : ℝ) :
    v.connectedTest T ht m v₀ α δ ↔
    let K := (v.edgeOf ht (v.form T)).K
    ∀ u : AngleSlot v.w.M → ℝ, (∀ i, |u i| ≤ 1) →
      ∃ c : ℂ, Tendsto (v.polynomialProbe u v₀) (𝓝[≠] 0) (𝓝 c) ∧
        |c.im - α^2 * (m.coupled K none (coarse (v.w.step v.d) u) - m.coupled K none 0)| ≤ δ := by
  constructor
  · exact fun h u hu => ⟨_,v.evaluate_prefix ht u v₀ hu,h u hu⟩
  intro h u hu
  obtain ⟨c,f,e₀⟩ := h u hu
  rw [tendsto_nhds_unique f (v.evaluate_prefix ht u v₀ hu)] at e₀
  exact e₀

#print axioms same_probe
#print axioms evaluate_prefix
#print axioms polynomial_test
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
