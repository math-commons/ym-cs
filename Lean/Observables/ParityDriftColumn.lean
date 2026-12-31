import ParityDriftVector
import ParityDriftVariance
import ParityRootCost
/-!
# Testing a local phase row against an unrestricted field and one high column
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

include s e b in
theorem local_column (x : Site (Cells.fine l v.w.M)) :
    gain v D * |crossTerm (fun B => (jet (F.field x) B).im) A (H Y)| ≤
      ‖direction p.t A‖ * (budget r v.w.β * (2 * gain v D ^ 2) *
        exp (-(γ / l.val) * dist (locate x) (locate j.val.1))) := by
  obtain ⟨c,G,k,d⟩ := (F.localCost x).rated (r.threshold_floor.trans v.w.start)
  have u : (fun B => (jet (F.field x) B).im) = RootJet.form G (directionMap p.t) := by
    funext B
    rw [jet_eq (has_gate (v.w.step v.d).move).pos p.room.live (chart_small p).le
      (F.localCost x).fixed d]
    rfl
  rw [u]
  have g := gain_nn v s.pos.le
  let y := exp (-(γ / l.val) * dist (locate x) (locate j.val.1))
  have z : 0 < y := exp_pos _
  refine (mul_le_mul_of_nonneg_left (RootJet.mixed G (directionMap p.t)
    (siteCost p.s₂.r p.s₂.disk.data.pos.le x) (norm_nonneg (direction p.t A))
    (show 0 ≤ gain v D * y by positivity) ?_ ?_) g).trans ?_
  · exact fun i => norm_le_pi_norm (direction p.t A) i
  · intro m i h
    have w : H Y = v.high T Y.ofLp := (v.high_match T Y.ofLp).symm
    rw [w]
    exact column v T s Y.ofLp j e b x m i h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k (by positivity)) g).trans_eq ?_
  rw [show v.first.scale = v.w.β from rfl]
  unfold y
  ring

include s e b in
theorem phase_column :
    gain v D * |crossTerm F.jetSum A (H Y)| ≤ ‖direction p.t A‖ * radius v γ D := by
  have c := budget_nn (r:=r) v.w.prev.pos
  have g := gain_nn v s.pos.le
  have h := mul_le_mul_of_nonneg_left (site_sum j.val.1 s.rate.1)
    (show 0 ≤ budget r v.w.β * (2 * gain v D ^ 2) by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [crossTerm,Account.jetSum,Account.jetSum,Account.jetSum,Account.jetSum,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,mul_sum,mul_sum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) g).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun x _ => local_column v T s F A Y j e b x

#print axioms local_column
#print axioms phase_column
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
