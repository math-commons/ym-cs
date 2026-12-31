import ParityFieldPair
import ParityFieldOdd
/-!
# The cost of removing the variance factor is independent of the number of high modes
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
open Retained
variable {γ D K : ℝ} (s₀ : Phase.Spatial p γ D) (a₀ : 0 ≤ K) (c₀ : BoundedLift l τ K)
variable (wide : 2 * radialCost p ≤ v.w.F)
local notation "LiftR" => YMCS.Curvature.Block.Route.highMap (v.form T)
local notation "LiftL" => YMCS.Curvature.Block.Route.lowMap v.w.D
local notation "Low" => localLow (v.w.step v.d) u
local notation "Chart" => coarse (v.w.step v.d) u


def incomingPrice (D K : ℝ) :=
  phaseFactor p D K * v.bondSize + 2 * v.couplingFactor D K * v.oddSize

def variancePrice (D K : ℝ) :=
  v.fourthCharge (phaseCap (v.w.step v.d)) + radialCost p / v.w.F * v.incomingPrice D K

include b tracks shared e hu a₀ c₀ s₀ in
theorem incoming_bound :
    |v.incomingAt T ht u m y F α| ≤ v.incomingPrice D K := by
  have j := v.incoming_bond T ht u a m y q shared F tracks e hu s₀ a₀ c₀
  have x := v.incoming_odd T ht u a m b e 0 hu s₀ a₀ c₀ 1
  have w := v.incoming_odd T ht u a m b e 1 hu s₀ a₀ c₀ 0
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add j x)) w).trans_eq ?_)
  unfold incomingPrice
  ring

include b tracks shared e hu a₀ c₀ s₀ in
theorem variance_bound :
    v.releasePrice T ht u m y F α ≤ v.variancePrice D K :=
  add_le_add_right (mul_le_mul_of_nonneg_left
    (v.incoming_bound T ht u a m b y q shared F tracks e hu s₀ a₀ c₀)
    (div_nonneg (radial_pos p).le v.w.fp.le)) _

def fieldPrice (γ D K C : ℝ) :=
  v.variancePrice D K + (v.thirdPrice γ D K + v.secondPrice γ D K C) / v.w.F

def pairedError (α : ℝ) :=
  v.crossedGap T ht u m α 0 1 + v.crossedGap T ht u m α 1 0

lemma field_split (α : ℝ) :
    v.fieldDefect T ht u m y F α =
      v.tripleGap T ht u m F α + v.realGap T ht u m y F α + v.pairedError T ht u m α := by
  rw [fieldDefect]
  dsimp only
  rw [add_assoc (_ + _)]
  rfl

include b tracks shared e hu a₀ c₀ s₀ in
theorem local_cost {C : ℝ} (h : v.SmallGap (pairGap y m α) C) :
    v.releasePrice T ht u m y F α +
      |v.fieldDefect T ht u m y F α - v.pairedError T ht u m α| ≤
        v.fieldPrice γ D K C := by
  rw [v.field_split,add_sub_cancel_right,fieldPrice,add_div]
  exact add_le_add (v.variance_bound T ht u a m b y q shared F tracks e hu s₀ a₀ c₀)
    ((abs_add_le _ _).trans (add_le_add (v.triple_rate T ht u a m b F e hu s₀ a₀ c₀)
      (v.real_rate T ht u a m y q shared F tracks e hu s₀ a₀ c₀ h)))

#print axioms incoming_bound
#print axioms variance_bound
#print axioms field_split
#print axioms local_cost
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
