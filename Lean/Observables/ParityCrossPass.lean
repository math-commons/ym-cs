import ParityPairExpansion
import ParityCrossSlots
import ParityCrossLinear
import ParityPolarStage
/-!
# A single radial variance factor for the physical leading pair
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

def coarse (s : PairStep 1) (u : AngleSlot s.M → ℝ) : Fields s.M :=
  fun c y j => atField (s.p.t/2) u (y,j) c

def radius := p.ε / v.w.ε

theorem high_match (Y : Modes l v.w.M) :
    Bare.highField (s:=v.w.step v.d) T Y =
      YMCS.Curvature.Block.Route.highMap (v.form T) (WithLp.toLp 2 Y) := by
  have e := (v.accepts T).choose_spec.2 0 (WithLp.toLp 2 Y)
  rw [map_zero,map_zero,zero_add,zero_add] at e
  exact e

local instance polarMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance polarBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩

theorem cutoff_formula (a : YMCS.Curvature.Block.Matching.Poly f) (b : QuadraticPart f) (c : YMCS.Curvature.Block.Matching.Poly g) (d : QuadraticPart g) :
    let K := (v.edgeOf ht (v.form T)).K
    let s := v.w.step v.d
    cutoffPair (s:=s) T u f g =
      Ball.factor v.radius * (K.pair f g (coarse s u) - K.pair f g 0) := by
  let L := YMCS.Curvature.Block.Route.lowMap v.w.D
  let H := YMCS.Curvature.Block.Route.highMap (v.form T)
  let s := v.w.step v.d
  let A := L (coarse s u)
  let i := (crossLinear a b A).comp H
  let j := (crossLinear c d A).comp H
  have q := Ball.product_factor (div_pos p.room.scale v.w.he) i j
  have e : cutoffPair (s:=s) T u f g = Ball.factor v.radius *
      (Average.pushed H 0).eval (Average.mixed f g A) := by
    unfold cutoffPair crossed
    simp only [s,v.high_match,Average.pushed,zero_add]
    exact q
  exact e.trans (congrArg (Ball.factor v.radius * ·)
    (pair_difference L H a b c d (coarse s u)).symm)

#print axioms high_match
#print axioms cutoff_formula
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
