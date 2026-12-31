import ParityDriftColumn
/-!
# The high covariance applied to the phase error is small in the uniform norm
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
variable (F : Account v.first) (A : v.first.Tangent)
variable (Y : Space2 l v.w.M) (j : Free l v.w.M)
    (e : ∀ i, i ≠ j → Y i = 0) (b : ‖Y j‖ ≤ 1)
local notation "H" => YMCS.Curvature.Block.Route.highMap (v.form T)

local instance projectMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance projectBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩

def phaseDisplacement := H (Matching.projected H (v.correction_quad F) A)

include s in
theorem displaced_bound :
    ‖direction p.t (v.w.F^2 • phaseDisplacement v T F A)‖ ≤
      ‖direction p.t A‖ * rowBound r γ D := by
  let z := Matching.projected H (v.correction_quad F) A
  have f := v.w.fp
  have d : 0 < gain v D := by
    have h := (has_gate (v.w.step v.d).move).pos
    have a : 0 < p.t := h
    exact mul_pos (mul_pos (abs_pos.mpr (inv_ne_zero (by positivity))) s.pos) v.w.he
  have k := row_pos (r:=r) (γ:=γ) (D:=D)
  have c : ‖z.ofLp‖ ≤ (‖direction p.t A‖ * (rowBound r γ D / v.w.F^2)) / gain v D := by
    apply Signs.single_norm z (by positivity)
    intro y j e b
    unfold z
    rw [le_div_iff₀ d,mul_comm,projection_pair]
    exact (phase_column v T s F A y j e b).trans
      (mul_le_mul_of_nonneg_left (radius_cost (γ:=γ) (D:=D) v) (norm_nonneg _))
  have a : ‖direction p.t (phaseDisplacement v T F A)‖ ≤ gain v D * ‖z.ofLp‖ := by
    have eq : phaseDisplacement v T F A = v.high T z.ofLp := (v.high_match T z.ofLp).symm
    rw [eq,gain,mul_assoc]
    exact high_norm s.pos s.plain v T z.ofLp
  have u : direction p.t (v.w.F^2 • phaseDisplacement v T F A) =
      v.w.F^2 • direction p.t (phaseDisplacement v T F A) := by
    funext j
    exact map_smul (directionMap p.t j) _ _
  rw [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left
    (a.trans (mul_le_mul_of_nonneg_left c d.le)) (sq_nonneg _)).trans_eq ?_
  field_simp

#print axioms displaced_bound
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
