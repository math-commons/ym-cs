import ParityFieldColumn
/-!
# A uniform displacement bound for the entire physical quadratic phase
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

open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
variable {γ D K : ℝ} (s₀ : Phase.Spatial p γ D) (a₀ : 0 ≤ K) (c₀ : BoundedLift l τ K)
variable (wide : 2 * radialCost p ≤ v.w.F)
local notation "LiftR" => YMCS.Curvature.Block.Route.highMap (v.form T)
local notation "LiftL" => YMCS.Curvature.Block.Route.lowMap v.w.D
local notation "Low" => localLow (v.w.step v.d) u
local notation "Chart" => coarse (v.w.step v.d) u


def pushHigh (f : v.first.Tangent → ℝ) (d : QuadPoly f) (u : AngleSlot v.w.M → ℝ) :=
  LiftR (Matching.projected LiftR d (localLow (v.w.step v.d) u))

set_option maxHeartbeats 1300000 in
include ht tracks q shared hu in
theorem phase_project :
    ‖(Matching.projected LiftR (v.actual_quad m F e) Low).ofLp‖ ≤ v.w.ε / p.ε := by
  have w := v.w.he
  have d := p.room.scale
  apply Signs.single_norm _ (by positivity)
  intro Y j single h
  let s := v.w.step v.d
  let b₀ := (v.w.splitTests v.d a y).ref
  let s' := s.other (b₀.fixed 0) (b₀.fixed 1)
  have c := measures F tracks (has_gate s.move).pos (r.threshold_floor.trans v.w.start)
  obtain ⟨C,k⟩ := v.w.edge.solved
  have t : Jet.Sparse.pulse {j} Y.ofLp := by
    refine ⟨fun i => ?_,fun i h => single i (by simpa using h)⟩
    by_cases m : i = j
    · subst i; exact h
    simp [single i m]
  have b := phase_sparse (s:=s') q.realPair k ht T u Y.ofLp hu c t shared.pair
  erw [Finset.card_singleton,Nat.cast_one,one_mul] at b
  rw [projection_pair]
  have z : LiftR Y = v.high T Y.ofLp := (v.high_match T Y.ofLp).symm
  rw [z]
  exact b

include ht tracks shared hu s₀ in
theorem phase_push :
    ‖Retained.direction p.t (v.pushHigh T (F.actual m) (v.actual_quad m F e) u)‖ ≤
      (highConstant p D / p.ε) / v.w.F := by
  let Y := Matching.projected LiftR (v.actual_quad m F e) Low
  have h : v.pushHigh T (F.actual m) (v.actual_quad m F e) u =
      v.high T Y.ofLp := (v.high_match T Y.ofLp).symm
  have f := v.w.fp
  have d := p.room.scale
  have g := v.w.he
  have c : 0 ≤ highConstant p D := mul_nonneg (abs_nonneg _) s₀.pos.le
  rw [h]
  refine (high_norm s₀.pos s₀.plain v T Y.ofLp).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (v.phase_project T ht u a m y q shared F tracks e hu) g.le) c).trans_eq ?_)
  have z : v.w.F * v.w.ε^2 = 1 := (v.w.step v.d).scale
  field_simp
  ring_nf at z ⊢
  nlinarith [congrArg (highConstant p D * ·) z]

#print axioms phase_project
#print axioms phase_push
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
