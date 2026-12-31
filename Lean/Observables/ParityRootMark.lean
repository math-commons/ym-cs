import ParityRootSign
import ParityBondHigh
/-!
# The actual real readings meet the quadratic test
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

open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Phase
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData ScoreRows.Propagation
open Retained
variable {γ D : ℝ} (v : Passage r X z ρ) (T : v.Core)
variable (s : Spatial p γ D)
open YMCS.Degrees
variable {f : Field (Cells.fine l v.w.M) → ℂ} {x : Site (Cells.fine l v.w.M)}
  {B : ℝ} (g : GaugeFixed f) (a : Rated p x f B)

include g a in
lemma even_jet (Y : Modes l v.w.M) :
    Flow.evenPart (v.w.step v.d) T f Y = (jet f (v.high T Y)).re := by
  let s₀ := v.w.step v.d
  have e : s₀.explore T f Y = fun t => f (Wilson.path (v.high T Y) t) := by
    funext t
    exact congrArg f (high_path (s:=s₀) T Y t)
  have b := jet_read (p:=p) g (has_gate s₀.move).pos a (Clover.path_tangent (v.high T Y))
  change Flow.evenPart s₀ T f Y = _
  erw [Flow.evenPart,Flow.coefficient,e,(b.mono_left (nhdsGT_le_nhdsNE 0)).limUnder_eq]

def testCost (p : Setup l τ 1) (D C x : ℝ) := highConstant p D ^ 2 * C * x^3

include s g a in
theorem test_mark {C : ℝ} (h : 0 ≤ B) (c : B ≤ C * units z v.w.F) :
    Signs.Test (Flow.evenPart (v.w.step v.d) T f) (testCost p D C v.w.x) := by
  have t := (has_gate (v.w.step v.d).move).pos
  constructor
  · have k := (quad_jet (p:=p) t g a).pull
      (YMCS.Curvature.Block.Route.highMap (v.form T))
    have d (Y : Space2 l v.w.M) : v.high T Y.ofLp =
        YMCS.Curvature.Block.Route.highMap (v.form T) Y := v.high_match T Y.ofLp
    have u : Signs.pull (Flow.evenPart (v.w.step v.d) T f) = fun Y : Space2 l v.w.M =>
        (jet f (YMCS.Curvature.Block.Route.highMap (v.form T) Y)).re := by
      funext Y
      rw [Signs.pull,even_jet v T g a,d]
    rw [u]
    exact k
  intro Y
  rw [even_jet v T g a]
  refine (Complex.abs_re_le_norm _).trans ((jet_bound (p:=p) t g a _).trans ?_)
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (high_norm s.pos s.plain v T Y) 2)
    c h (sq_nonneg _)).trans_eq ?_
  have i : v.w.F * v.w.ε^2 = 1 := (v.w.step v.d).scale
  unfold testCost units Layer.x
  linear_combination (norm := ring!) (highConstant p D ^ 2 * C * (z*v.w.F)^3 * ‖Y‖^2)*i

#print axioms even_jet
#print axioms test_mark
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
