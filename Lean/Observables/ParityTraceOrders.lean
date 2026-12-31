import ParityTraceProbe
/-!
# The mean below order four and covariance below order six suffice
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

variable (hu : ∀ i, |u i| ≤ 1)

include hu in
theorem probe_error :
    ∃ c : ℂ, ‖c‖ ≤ r.error 1 z v.w.x ∧
      Tendsto (fun t => v.exactProbe u t - v.prefixProbe u v₀ t) (𝓝[≠] 0) (𝓝 c) := by
  let s := v.w.step v.d
  let o := v.w.old v.d
  obtain ⟨G,_,g,h⟩ := v₀.mean_second o.valid o.wp v₀.carry 0 2
  obtain ⟨H,_,a,w⟩ := v₀.second_error 3
  refine ⟨Degrees.ray u G 1 + Degrees.ray u H 1,?_,?_⟩
  · rw [Degrees.unit u hu,Degrees.unit u hu]
    have d := v.w.mean_pay v.d 1 (by decide)
    have e := v.w.pair_pay v.d 1 (by decide)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Evaluation.contract _ _).trans
        ((SpatialCost.boundNorm _ _).trans (g.trans d))
    · exact (Evaluation.contract _ _).trans
        ((SpatialCost.boundNorm _ _).trans (a.trans e))
  refine ((h u hu).add (w u hu)).congr ?_
  intro t
  exact (v.probe_algebra u v₀ t).symm

def prefixValue := limUnder (𝓝[≠] (0:ℝ)) (v.prefixProbe u v₀)

include ht hu in
theorem prefix_control :
    Tendsto (v.prefixProbe u v₀) (𝓝[≠] 0) (𝓝 (v.prefixValue u v₀)) ∧
    ‖Retained.jet (v.generated none) (coarse (v.w.step v.d) u) - v.prefixValue u v₀‖ ≤
      r.error 1 z v.w.x := by
  obtain ⟨c,b,j⟩ := v.probe_error u v₀ hu
  have e := (v.probe_exact ht u).sub j
  simp only [sub_sub_cancel] at e
  unfold prefixValue
  rw [e.limUnder_eq,sub_sub_cancel]
  exact ⟨e,b⟩

#print axioms probe_error
#print axioms prefix_control
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
