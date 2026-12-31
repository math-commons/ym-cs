import ParityMomentSchur
/-!
# The three remaining fourth moments use the actual phase on the same high coordinates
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


open YMCS.Curvature
variable (hu : Propagation.Box u)


def highDifference (f : v.first.Tangent → ℝ) (Y : Modes l v.w.M) :=
  f (v.high T Y) - f 0

def localInsertion (f g h : v.first.Tangent → ℝ) :=
  let s := v.w.step v.d
  cov (Flow.cutLaw s) (v.highDifference T f) (fun Y =>
    crossed (s:=s) T u g Y * crossed (s:=s) T u h Y)

def localThird (h f g : v.first.Tangent → ℝ) :=
  v.localInsertion T u h f g + v.localInsertion T u f h g + v.localInsertion T u g h f

include tracks q in
theorem phase_reading :
    Flow.law_colourForm (v.w.step v.d) T = v.highDifference T (F.actual m) := by
  funext Y
  have d := Phase.residual F (v.high T Y) tracks (has_gate (v.w.step v.d).move).pos
    (r.threshold_floor.trans v.w.start)
  have k := tendsto_nhds_unique (Flow.phase_limit (s:=v.w.step v.d) T q.realMean Y) d
  rw [k,highDifference,Account.actual,Account.actual,jetSum_zero]
  ring

private lemma cov_both {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g h : Ω → ℝ) (c : ℝ) :
    cov μ (fun X => c * f X) (fun X => g X * (c * h X)) =
      c^2 * cov μ f (fun X => g X * h X) := by
  have y (X : Ω) : g X * (c * h X) = c * (g X * h X) := by ring
  have z (X : Ω) : c*f X * (c * (g X * h X)) = c^2 * (f X * (g X * h X)) := by ring
  simp only [cov,y,z,integral_const_mul]
  ring

private lemma cov_twice {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g h : Ω → ℝ) (c : ℝ) :
    cov μ f (fun X => c * g X * (c * h X)) =
      c^2 * cov μ f (fun X => g X * h X) := by
  have y (X : Ω) : c*g X * (c * h X) = c^2 * (g X * h X) := by ring
  have z (X : Ω) : f X * (c^2 * (g X * h X)) = c^2 * (f X * (g X * h X)) := by ring
  simp only [cov,y,z,integral_const_mul]
  ring

set_option maxHeartbeats 1000000 in
include b tracks q in
theorem direct_reading :
    referenceResponse T u (v.w.splitTests v.d a y) α (F.actual m) m.X m.Y =
      α^2 * v.localThird T u (F.actual m) m.X m.Y := by
  let s := v.w.step v.d
  let x := fun f => crossed (s:=s) T u f
  let H := F.actual m
  let μ := Flow.cutLaw s
  change cov μ (Flow.law_colourForm s T) (fun X => α * x m.X X * (α * x m.Y X)) +
    cov μ (Flow.evenPart s T (a.φ 0)) (fun X => x H X * (α * x m.Y X)) +
    cov μ (Flow.evenPart s T (a.φ 1)) (fun X => x H X * (α * x m.X X)) = _
  have a₀ : Flow.evenPart s T (a.φ 0) = fun X => α * v.highDifference T m.X X :=
    funext fun X => ReferenceLead.high s _ _ b.left T X
  have a₁ : Flow.evenPart s T (a.φ 1) = fun X => α * v.highDifference T m.Y X :=
    funext fun X => ReferenceLead.high s _ _ b.right T X
  rw [localThird,mul_add,mul_add]
  erw [a₀,a₁,v.phase_reading T a m y q F tracks,cov_twice,cov_both μ (v.highDifference T m.X) (x H) (x m.Y) α,
    cov_both μ (v.highDifference T m.Y) (x H) (x m.X) α]
  rfl

#print axioms phase_reading
#print axioms direct_reading
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
