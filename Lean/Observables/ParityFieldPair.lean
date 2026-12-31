import ParityFieldReading
/-!
# The inherited real pair costs one inverse coupling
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


def phaseFactor (p : Setup l τ 1) (D K : ℝ) := (K + highConstant p D / p.ε)^2
def secondPrice (γ D K C : ℝ) :=
  phaseFactor p D K * C + projectedCost r γ D K K (v.bondSize + C)

include ht tracks shared e hu a₀ c₀ s₀ in
theorem phase_price {C : ℝ} (h : AngularBound p.t f 1 C) :
    |v.pairAt T ht u (F.actual m) f| ≤ phaseFactor p D K * C / v.w.F := by
  have z := dir_size v.w.fp (v.phase_push T ht u a m y q shared F tracks e hu s₀)
  rw [v.pair_at T ht u (v.actual_quad m F e) h.1,← one_mul (crossTerm _ _ _)]
  exact h.priced v.w.fp (v.low_le u hu a₀ c₀) z

include tracks shared e hu a₀ c₀ s₀ in
theorem real_rate {C : ℝ} (h : v.SmallGap (pairGap y m α) C) :
    |v.realGap T ht u m y F α| ≤ v.secondPrice γ D K C / v.w.F := by
  have l := v.low_le u hu a₀ c₀
  have d := v.pair_gap_size m y e h
  have k := v.phase_price T ht u a m y q shared F tracks e hu s₀ a₀ c₀ d
  rw [v.pair_at T ht u (v.actual_quad m F e) d.1] at k
  rw [v.real_read T ht u m y F e α,secondPrice,add_div]
  exact (abs_add_le _ _).trans (add_le_add k
    (v.project_price T F s₀ (v.free_bond_size m y e h) l l))

include ht tracks shared e hu a₀ c₀ s₀ in
theorem incoming_bond :
    |v.pairAt T ht u (F.actual m) (realJet y.ψ)| ≤ phaseFactor p D K * v.bondSize := by
  have g := v.w.fp
  exact (v.phase_price T ht u a m y q shared F tracks e hu s₀ a₀ c₀
    (v.signed_bond y)).trans_eq (by field_simp)

#print axioms phase_price
#print axioms real_rate
#print axioms incoming_bond
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
