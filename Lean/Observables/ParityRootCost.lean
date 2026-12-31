import ParityRootTouch
/-!
# Two inverse powers of the current output coupling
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

open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Phase
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData ScoreRows.Propagation
open Retained
variable {γ D : ℝ} (v : Passage r X z ρ) (T : v.Core)
variable (s : Spatial p γ D)

def responseCost (r : Rule p) (γ D : ℝ) :=
  4 * oneStep r * (highConstant p D)^2 * RootCount.price 4 (γ / l.val) 0

def rowBound (r : Rule p) (γ D : ℝ) := 1 + |responseCost r γ D|

theorem row_pos : 0 < rowBound r γ D := by unfold rowBound; positivity

theorem radius_cost :
    radius v γ D ≤ rowBound r γ D / v.w.F^2 := by
  have q : v.w.F * v.w.ε^2 = 1 := (v.w.step v.d).scale
  have u := v.w.fp
  have i : (l.val:ℝ) * v.w.F = v.w.β := v.ratio
  have a : 1 ≤ (l.val:ℝ) := by exact_mod_cast l.pos
  rw [le_div_iff₀ (by positivity)]
  have d : radius v γ D * v.w.F^2 = responseCost r γ D / (l.val:ℝ) := by
    unfold radius budget gain responseCost
    rw [← i,mul_pow,show v.w.ε^2 = 1/v.w.F by
      exact (eq_div_iff u.ne').mpr ((mul_comm _ _).trans q)]
    field_simp
    ring
  rw [d]
  exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
    ((div_le_self (abs_nonneg _) a).trans (le_add_of_nonneg_left zero_le_one))

#print axioms row_pos
#print axioms radius_cost
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
