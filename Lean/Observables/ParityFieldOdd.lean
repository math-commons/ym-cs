import ParityFieldReading
/-!
# The only unsuppressed errors are the two incoming odd clovers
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


def couplingFactor (D K : ℝ) := (K + v.impulse D K)^2

include b e hu s₀ a₀ c₀ in
theorem clover_price {C : ℝ} (h : AngularBound p.t f 1 C) :
    |crossTerm f Low (α • v.pushHigh T _ (v.insertion_quad m e i) u)| ≤
      v.couplingFactor D K * C := by
  rw [← one_mul (crossTerm _ _ _)]
  refine (h.cross _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add (v.low_le u hu a₀ c₀)
      (v.mark_push T u hu s₀ a₀ c₀ (v.mark_bound a m b e i))) 2) h.2.1

include b e hu s₀ a₀ c₀ in
theorem odd_rate (j : Fin 2) {C : ℝ} (h : v.SmallGap (mixedGap (D:=v.first) m α (some j)) C) :
    |v.crossedGap T ht u m α i j| ≤ v.couplingFactor D K * C := by
  rw [v.odd_read T ht u m e i α j]
  have k : AngularBound p.t (mixedGap (D:=v.first) m α (some j)) 1 C := by
    refine ⟨v.mixed_poly m e α _,h.1,fun A => ?_⟩
    rw [one_mul,show mixedGap (D:=v.first) m α (some j) 0 = 0 by
      simp [mixedGap,jet_vanish],sub_zero]
    exact h.2 A
  exact v.clover_price T u a m b e i hu s₀ a₀ c₀ k

include b e hu s₀ a₀ c₀ in
theorem incoming_odd (j : Fin 2) :
    |α * v.pairAt T ht u (v.insertionMark m i) (v.retainedMark (some j))| ≤
      v.couplingFactor D K * v.oddSize := by
  have h := v.signed_odd j
  have d := v.clover_price T u a m b e i hu s₀ a₀ c₀ h
  erw [← cross_linear h.1.1 h.1.2,map_smul,smul_eq_mul,cross_linear] at d
  rw [v.pair_at T ht u (v.insertion_quad m e i) h.1]
  exact d

#print axioms clover_price
#print axioms odd_rate
#print axioms incoming_odd
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
