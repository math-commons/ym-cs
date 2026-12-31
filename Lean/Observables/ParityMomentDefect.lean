import ParityMomentUncut
/-!
# Four retained-field differences are the entire remaining unconditioned comparison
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


def fieldDefect (α : ℝ) :=
  let A := coarse (v.w.step v.d) u
  let K := (v.edgeOf ht (v.form T)).K
  let D := fun h => K.triple h m.X m.Y A - K.triple h m.X m.Y 0
  let P := fun f g => K.pair f g A - K.pair f g 0
  let H := F.actual m
  α^2 * (D H - D m.H) +
    (P H (realJet y.ψ) - α^2 * P m.H m.XY) +
    α * (P m.X (v.retainedMark (some 1)) - α * P m.X m.HY) +
    α * (P m.Y (v.retainedMark (some 0)) - α * P m.Y m.HX)

set_option maxHeartbeats 1000000 in
theorem uncut_defect (α : ℝ) :
    let A := coarse (v.w.step v.d) u
    let K := (v.edgeOf ht (v.form T)).K
    v.uncut T ht u m y F α - α^2 * (m.coupled K none A - m.coupled K none 0) =
      v.fieldDefect T ht u m y F α := by
  simp only [uncut,incomingAt,ResponseState.coupled,fieldDefect]
  ring

def fieldTest (α δ : ℝ) :=
  escape (v.w.step v.d) ≤ 1 ∧
  ∀ u : AngleSlot v.w.M → ℝ, (∀ j, |u j| ≤ 1) →
    v.releasePrice T ht u m y F α + |v.fieldDefect T ht u m y F α| ≤ δ

include b shared tracks e in
theorem fields_suffice {δ : ℝ} (c : v.fieldTest T ht m y F α δ) :
    v.scalarTest T ht a m y F α δ := by
  rw [v.moment_iff T ht a m b y q F tracks e δ]
  intro u d
  refine (abs_sub_le _ (v.uncut T ht u m y F α) _).trans ?_
  rw [v.uncut_defect]
  exact (add_le_add_left (v.uncut_error T ht u a m b y q shared F tracks e d c.1) _).trans (c.2 u d)

#print axioms uncut_defect
#print axioms fields_suffice
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
