import ParityRootPull
/-!
# A volume-independent row bound for the phase difference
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
variable (F : Account v.first)
variable (Z Y : Space2 l v.w.M) (j : Free l v.w.M)
  (a : ‖Z.ofLp‖ ≤ 1) (e : ∀ i, i ≠ j → Y i = 0) (b : ‖Y j‖ ≤ 1)

def radius (v : Passage r X z ρ) (γ D : ℝ) :=
  budget r v.w.β * (2 * gain v D ^ 2) * RootCount.price 4 (γ / l.val) 0

include s a e b

theorem local_touch (x : Site (Cells.fine l v.w.M)) :
    |crossTerm (localPhase v T F x) Z Y| ≤ budget r v.w.β * (2 * gain v D ^ 2) *
      exp (-(γ / l.val) * dist (locate x) (locate j.val.1)) := by
  obtain ⟨H,q,o⟩ := local_form v T F x
  rw [o]
  have g := gain_nn v s.pos.le
  let u := exp (-(γ / l.val) * dist (locate x) (locate j.val.1))
  have t : 0 < u := exp_pos _
  refine (RootJet.mixed H (slot v T) (siteCost p.s₂.r p.s₂.disk.data.pos.le x)
    g (show 0 ≤ gain v D * u by positivity) ?_ ?_).trans ?_
  · intro i
    rw [slot_at]
    exact high_test v T s Z.ofLp a i
  · intro m i h
    rw [slot_at]
    exact column v T s Y.ofLp j e b x m i h
  · refine (mul_le_mul_of_nonneg_right q (by positivity)).trans_eq ?_
    unfold u
    ring

theorem touch : |crossTerm (errorForm v T F) Z Y| ≤ radius v γ D := by
  have g := budget_nn (r:=r) v.w.prev.pos
  have h := site_sum j.val.1 s.rate.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (show 0 ≤ budget r v.w.β * (2 * gain v D ^ 2) by positivity))
  have q : errorForm v T F = fun X => ∑ x, localPhase v T F x X := rfl
  rw [q,crossTerm,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => local_touch v T s F Z Y j a e b x)

#print axioms local_touch
#print axioms touch
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
