import ParityMomentConstants
/-!
# Removing the cutoff from the connected fourth-order term on an actual passage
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


def fourthCharge (Q : ℝ) :=
  let s := v.w.step v.d
  4 * escape s * ((owners s + 2 * Q) * v.leafCost^2) *
    (owners s * YMCS.Conditioned.base Colour.Triple)^2

private lemma three_prices (x y z : ℝ) (Q : ℝ)
    (a : |1 * α * α * x| ≤ insertPrice (v.w.step v.d) (owners (v.w.step v.d)) v.leafCost v.leafCost)
    (b : |α * 1 * α * y| ≤ insertPrice (v.w.step v.d) v.leafCost Q v.leafCost)
    (c : |α * 1 * α * z| ≤ insertPrice (v.w.step v.d) v.leafCost Q v.leafCost) :
    |α^2 * (x + y + z)| ≤ v.fourthCharge Q := by
  rw [show α^2 * (x + y + z) = 1*α*α*x + α*1*α*y + α*1*α*z by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a b)) c).trans_eq ?_)
  unfold insertPrice fourthCharge
  ring

set_option maxHeartbeats 1200000 in
include b shared tracks e hu in
theorem fourth_remove (small : escape (v.w.step v.d) ≤ 1) :
    let A := coarse (v.w.step v.d) u
    let K := (v.edgeOf ht (v.form T)).K
    |α^2 * (v.localThird T u (F.actual m) m.X m.Y -
      (K.triple (F.actual m) m.X m.Y A - K.triple (F.actual m) m.X m.Y 0))| ≤
      v.fourthCharge (phaseBox q.realPair) := by
  obtain ⟨x,y₀,h⟩ := v.mixed_constants T ht u a m b y q shared F tracks e hu
  obtain ⟨X,Y,H⟩ := v.high_constants T a m b y q F tracks
  have hr : 0 < v.radius := zero_lt_one.trans_le (Flow.contains_unit q.realMean)
  have d₀ := v.insert_error T u H x y₀ hr small
  have d₁ := v.insert_error T u X h y₀ hr small
  have d₂ := v.insert_error T u Y h x hr small
  have d := v.free_third T ht u (v.actual_quad m F e) ⟨m.x,e.x⟩ ⟨m.y,e.y⟩
  dsimp only at d ⊢
  rw [← d,localThird,add_sub_add_comm,add_sub_add_comm]
  exact v.three_prices _ _ _ _ d₀ d₁ d₂

#print axioms fourth_remove
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
