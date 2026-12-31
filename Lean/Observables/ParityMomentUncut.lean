import ParityMomentUniform
import ParityMomentRemoval
/-!
# Unconditioned Gaussian expression on the actual retained fields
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


def uncut (α : ℝ) :=
  let A := coarse (v.w.step v.d) u
  let K := (v.edgeOf ht (v.form T)).K
  α^2 * (K.triple (F.actual m) m.X m.Y A - K.triple (F.actual m) m.X m.Y 0)
    + v.incomingAt T ht u m y F α

def releasePrice (α : ℝ) :=
  v.fourthCharge (phaseCap (v.w.step v.d)) +
    radialCost p / v.w.F * |v.incomingAt T ht u m y F α|

theorem fourth_cap :
    v.fourthCharge (phaseBox q.realPair) ≤ v.fourthCharge (phaseCap (v.w.step v.d)) := by
  have c : phaseBox q.realPair ≤ phaseCap (v.w.step v.d) := phase_cap q.realPair
  have z : 0 ≤ escape (v.w.step v.d) := YMCS.Conditioned.radius_pos _ _ _
  unfold fourthCharge
  dsimp only
  gcongr

set_option maxHeartbeats 1000000 in
include b shared tracks e hu in
theorem uncut_error (small : escape (v.w.step v.d) ≤ 1) :
    |v.momentFormula T ht u m y F α - v.uncut T ht u m y F α| ≤
      v.releasePrice T ht u m y F α := by
  have d := v.fourth_remove T ht u a m b y q shared F tracks e hu small
  have j := (le_div_iff₀ v.w.fp).mpr v.radial_cost
  rw [abs_sub_comm] at j
  unfold momentFormula uncut releasePrice
  dsimp only
  rw [add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add (d.trans (v.fourth_cap a y q)) ?_)
  rw [← sub_one_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right j (abs_nonneg _)

include b shared tracks e hu in
theorem generated_uncut (small : escape (v.w.step v.d) ≤ 1) :
    |(Retained.jet (v.generated none) (coarse (v.w.step v.d) u)).im -
      v.uncut T ht u m y F α| ≤ scalarCharge r * z + v.releasePrice T ht u m y F α :=
  (abs_sub_le _ _ _).trans (add_le_add (v.signed_moments T ht u a m b y q shared F tracks e hu)
    (v.uncut_error T ht u a m b y q shared F tracks e hu small))

#print axioms fourth_cap
#print axioms uncut_error
#print axioms generated_uncut
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
