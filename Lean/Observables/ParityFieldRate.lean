import ParityFieldMark
import ParityFieldTriple
/-!
# The phase mismatch in the new connected insertion gains a full inverse coupling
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


def projectedCost (r : Rule p) (γ D x y B : ℝ) :=
  (x + y * rowBound r γ D)^2 * B

include s₀ in
lemma project_price {A B : v.first.Tangent} {x y C : ℝ}
    (h : AngularBound p.t f α (v.w.F * C))
    (a : ‖Retained.direction p.t A‖ ≤ x)
    (w : ‖Retained.direction p.t B‖ ≤ y) :
    |α * crossTerm f A (Matching.kick LiftR (v.correction_quad F) B)| ≤
      projectedCost r γ D x y C / v.w.F := by
  have l := v.w.fp
  have z := (displaced_bound v T s₀ F B).trans
    (mul_le_mul_of_nonneg_right w row_pos.le)
  refine (h.priced (pow_pos l _) a z).trans_eq ?_
  unfold projectedCost
  field_simp

def impulse (D K : ℝ) := markFactor p D K * v.markSize

def thirdPrice (γ D K : ℝ) :=
  projectedCost r γ D K (v.impulse D K) v.markSize +
    2 * projectedCost r γ D (v.impulse D K) K v.markSize

def tripleGap (α : ℝ) :=
  let R := (v.edgeOf ht (v.form T)).K
  α^2 * ((R.triple (F.actual m) m.X m.Y Chart - R.triple (F.actual m) m.X m.Y 0) -
    (R.triple m.H m.X m.Y Chart - R.triple m.H m.X m.Y 0))

set_option maxHeartbeats 1600000 in
include b e hu s₀ a₀ c₀ in
theorem triple_rate :
    |v.tripleGap T ht u m F α| ≤ v.thirdPrice γ D K / v.w.F := by
  have x : AngularBound p.t m.X α (v.w.F * v.markSize) := v.mark_bound a m b e 0
  have y : AngularBound p.t m.Y α (v.w.F * v.markSize) := v.mark_bound a m b e 1
  have l := v.low_le u hu a₀ c₀
  have i := v.mark_push T u hu s₀ a₀ c₀ x
  have j := v.mark_push T u hu s₀ a₀ c₀ y
  have d₀ := v.project_price T F s₀ x l j
  have d₁ := v.project_price T F s₀ x j l
  have d₂ := v.project_price T F s₀ y i l
  have z := triple_change LiftR LiftL (h:=m.H) (j:=F.actual m) (d:=F.jetSum) (fun _ => rfl) ⟨m.h,e.h⟩
    (v.actual_quad m F e) (v.correction_quad F) x.1 y.1 Chart α
  dsimp only at z
  refine (congrArg abs z).le.trans ?_
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add d₀ d₁)) d₂).trans_eq ?_)
  unfold thirdPrice impulse
  ring

#print axioms project_price
#print axioms triple_rate
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
