import ParityFieldNorm
/-!
# Uniform displacement bounds for a physically weighted clover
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


def markSize := r.K * v.w.x^3
def markFactor (p : Setup l τ 1) (D K : ℝ) :=
  highConstant p D * (K + highConstant p D)^2

include hu a₀ c₀ in
lemma low_le : ‖Retained.direction p.t Low‖ ≤ K := by
  have c : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => by rw [Real.norm_eq_abs]; exact hu i)
  have z := norm_lift a₀ c₀ v Chart
  erw [show Retained.direction p.t Chart = u from direction_coarse _ _] at z
  exact z.trans (mul_le_of_le_one_right a₀ c)

include b e in
theorem mark_bound : AngularBound p.t (v.insertionMark m i) α (v.w.F * v.markSize) := by
  have t : r.K * units z v.w.F = v.w.F * v.markSize := by
    unfold markSize units Layer.x
    ring
  rw [← t]
  exact ⟨v.insertion_quad m e i,(mul_pos r.K_pos (units_pos v.w.hz v.w.fp)).le,
    v.real_cost a m b i⟩

include s₀ in
lemma right_le (Y : Space2 l v.w.M) :
    ‖Retained.direction p.t (LiftR Y)‖ ≤ highConstant p D * (v.w.ε * ‖Y.ofLp‖) := by
  rw [show LiftR Y = v.high T Y.ofLp from (v.high_match T Y.ofLp).symm]
  exact high_norm s₀.pos s₀.plain v T Y.ofLp

set_option maxHeartbeats 900000 in
include s₀ a₀ c₀ hu in
theorem mark_push {B : ℝ} (d : AngularBound p.t f α (v.w.F * B)) :
    ‖Retained.direction p.t (α • v.pushHigh T f d.1 u)‖ ≤ markFactor p D K * B := by
  let U := α • Matching.projected LiftR d.1 Low
  have h : 0 ≤ highConstant p D := mul_nonneg (abs_nonneg _) s₀.pos.le
  have g := v.w.he
  have w : ‖U.ofLp‖ ≤ (K + highConstant p D)^2 * (v.w.F * B) / v.w.ε⁻¹ := by
    have := d.2.1
    apply Signs.single_norm _ (by positivity)
    intro Y j y t
    have c : ‖Y.ofLp‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      by_cases k : i = j
      · subst i; exact t
      simp [y i k]
    have r : ‖Retained.direction p.t (v.w.ε⁻¹ • LiftR Y)‖ ≤ highConstant p D := by
      apply dir_size (inv_pos.mpr g)
      rw [div_inv_eq_mul]
      exact (v.right_le T s₀ Y).trans
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right g.le c) h)
    unfold U
    rw [real_inner_smul_left,projection_pair]
    exact d.priced (inv_pos.mpr g) (v.low_le u hu a₀ c₀) r
  have y := v.right_le T s₀ U
  rw [show α • v.pushHigh T f d.1 u = LiftR U from (map_smul LiftR α _).symm]
  refine y.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w g.le) h).trans_eq ?_)
  have t : v.w.F * v.w.ε^2 = 1 := (v.w.step v.d).scale
  rw [div_inv_eq_mul,markFactor]
  linear_combination (highConstant p D * (K + highConstant p D)^2 * B) * t

#print axioms low_le
#print axioms mark_bound
#print axioms mark_push
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
