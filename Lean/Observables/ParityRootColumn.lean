import ParityRootMetric
import ParityRootMixed
import ParitySignJet
/-!
# Evaluation of a single-link probe against a spatially charged row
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
variable (Y : Modes l v.w.M) (j : Free l v.w.M)
    (e : ∀ i, i ≠ j → Y i = 0) (b : ‖Y j‖ ≤ 1)

def gain (v : Passage r X z ρ) (D : ℝ) := highConstant p D * v.w.ε

lemma gain_nn (h : 0 ≤ D) : 0 ≤ gain v D :=
  mul_nonneg (mul_nonneg (abs_nonneg _) h) v.w.he.le

include s e b in
theorem column (x : Site (Cells.fine l v.w.M)) (m : AngleSlot (Cells.fine l v.w.M) →₀ ℕ)
    (i : AngleSlot (Cells.fine l v.w.M)) (u : i ∈ m.support) :
    |direction p.t (v.high T Y) i| ≤
      gain v D * exp (-(γ / l.val) * dist (locate x) (locate j.val.1)) *
        (siteCost p.s₂.r p.s₂.disk.data.pos.le x).val m := by
  let w := siteCost p.s₂.r p.s₂.disk.data.pos.le x
  have a := gain_nn v s.pos.le
  have c := YMCS.SpatialCost.pos w m
  rw [Retained.direction,abs_mul]
  change |(p.t/2)⁻¹| * |fill (Slice.offset T v.w.ε Y) i.1 i.2| ≤ _
  rw [fill]
  split
  · rw [Pi.zero_apply,abs_zero,mul_zero]
    exact mul_nonneg (mul_nonneg a (exp_pos _).le) c
  next h =>
    let k : Free l v.w.M := ⟨i.1,h⟩
    have t := (PiLp.norm_apply_le (Slice.offset T v.w.ε Y k) i.2).trans
      (root_fall v T s Y j e b k)
    rw [Real.norm_eq_abs] at t
    refine (mul_le_mul_of_nonneg_left t (abs_nonneg _)).trans ?_
    have q := mul_le_mul_of_nonneg_left (decay_charge s x k j m i.2 u) a
    unfold gain highConstant at q ⊢
    convert q using 1 <;> ring

include s in
theorem high_test (Z : Modes l v.w.M) (a : ‖Z‖ ≤ 1) (i : AngleSlot (Cells.fine l v.w.M)) :
    |direction p.t (v.high T Z) i| ≤ gain v D := by
  refine (norm_le_pi_norm (direction p.t (v.high T Z)) i).trans
    ((high_norm s.pos s.plain v T Z).trans ?_)
  rw [← mul_assoc]
  exact mul_le_of_le_one_right (gain_nn v s.pos.le) a

#print axioms column
#print axioms high_test
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
