import ParityMomentDirect
/-!
# One conditioned third variation plus three exact Gaussian pair variations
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

def momentFormula (α : ℝ) :=
  α^2 * v.localThird T u (F.actual m) m.X m.Y +
    Ball.factor v.radius * v.incomingAt T ht u m y F α

include b tracks q e hu in
theorem response_formula :
    v.responseAt T u a m y F α = v.momentFormula T ht u m y F α := by
  rw [responseAt,scalarResponse,add_left_comm,
    v.read_incoming T ht u a m b y q F e hu,v.direct_reading T u a m b y q F tracks]
  rfl

def momentTest (α δ : ℝ) :=
  let K := (v.edgeOf ht (v.form T)).K
  ∀ u : AngleSlot v.w.M → ℝ, (∀ j, |u j| ≤ 1) →
    |v.momentFormula T ht u m y F α - α^2 *
      (m.coupled K none (coarse (v.w.step v.d) u) - m.coupled K none 0)| ≤ δ

include b tracks q e in
theorem moment_iff (δ : ℝ) :
    v.scalarTest T ht a m y F α δ ↔ v.momentTest T ht m y F α δ := by
  constructor
  · intro h u c
    rw [← v.response_formula T ht u a m b y q F tracks e c]
    exact h u c
  intro h u c
  rw [v.response_formula T ht u a m b y q F tracks e c]
  exact h u c

include b tracks shared e hu in
theorem signed_moments :
    |(Retained.jet (v.generated none) (coarse (v.w.step v.d) u)).im -
      v.momentFormula T ht u m y F α| ≤ scalarCharge r * z := by
  rw [← v.response_formula T ht u a m b y q F tracks e hu]
  exact v.compare_actual T ht u a m b y q shared F tracks hu

#print axioms response_formula
#print axioms moment_iff
#print axioms signed_moments
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
