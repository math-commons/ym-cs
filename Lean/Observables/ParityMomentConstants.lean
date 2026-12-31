import ParityMomentVolume
import ParityMomentTruncate
/-!
# Both mark weights and the anchor bound in a common high-mode estimate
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
attribute [local instance] cutMeasure cutBorel
open YMCS.Conditioned

variable {h : v.first.Tangent → ℝ}


def leafCost := Carry.weight (r.leaf z v.w.β)

set_option maxHeartbeats 1800000 in
include ht b shared tracks hu e in
theorem mixed_constants :
    v.MixedBound T u m.X α v.leafCost ∧
    v.MixedBound T u m.Y α v.leafCost ∧
    v.MixedBound T u (F.actual m) 1 (phaseBox q.realPair) := by
  obtain ⟨C,k⟩ := v.w.edge.solved
  let s := v.w.step v.d
  let b₀ := (v.w.splitTests v.d a y).ref
  let s' := s.other (b₀.fixed 0) (b₀.fixed 1)
  have c := measures F tracks (has_gate s.move).pos (r.threshold_floor.trans v.w.start)
  refine ⟨⟨⟨m.x,e.x⟩,(s'.wp 0).le,?_⟩,⟨⟨m.y,e.y⟩,(s'.wp 1).le,?_⟩,
    ⟨v.actual_quad m F e,(Retained.slope_nn q.realPair).trans (Retained.price_bound _),?_⟩⟩
  · intro Y d
    exact Retained.mark_unit (s:=s') q.realPair k ht T u Y hu d 0 b.left
  · intro Y d
    exact Retained.mark_unit (s:=s') q.realPair k ht T u Y hu d 1 b.right
  intro Y d
  rw [linearRead,one_mul]
  exact (Retained.phase_unit (s:=s') q.realPair k ht T u Y hu c d shared.pair).trans (Retained.price_bound _)

set_option maxHeartbeats 1500000 in
include b q tracks in
theorem high_constants :
    YMCS.Conditioned.Growth (fun Y => α * v.highDifference T m.X Y) v.leafCost 1 ∧
    YMCS.Conditioned.Growth (fun Y => α * v.highDifference T m.Y Y) v.leafCost 1 ∧
    YMCS.Conditioned.Growth (fun Y => 1 * v.highDifference T (F.actual m) Y)
      (owners (v.w.step v.d)) 1 := by
  let s := v.w.step v.d
  let b₀ := (v.w.splitTests v.d a y).ref
  let s' := s.other (b₀.fixed 0) (b₀.fixed 1)
  have a₀ : Flow.evenPart s T (a.φ 0) = fun X => α * v.highDifference T m.X X :=
    funext fun X => ReferenceLead.high s _ _ b.left T X
  have a₁ : Flow.evenPart s T (a.φ 1) = fun X => α * v.highDifference T m.Y X :=
    funext fun X => ReferenceLead.high s _ _ b.right T X
  simp only [one_mul]
  rw [← a₀,← a₁,← v.phase_reading T a m y q F tracks]
  have k := Flow.both_mark (s:=s') T q.realPair
  exact ⟨(k 0).1,(k 1).1,Flow.phase_growth (s:=s) T q.realMean⟩

#print axioms mixed_constants
#print axioms high_constants
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
