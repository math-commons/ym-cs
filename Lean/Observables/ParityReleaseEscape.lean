import ParityReleaseWeight
/-!
# Escape probability using only the instantaneous temperature and volume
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
open Torus.ParityClover.Flow YMCS.Conditioned
variable {β C : ℝ}
namespace Release
def factor (C : ℝ) := 2*(C * tailConstant Colour.Triple + 1)
def rate (p : Setup l τ 1) := p.ε^2 / (8 * (l.val:ℝ))
def threshold (p : Setup l τ 1) (C : ℝ) := factor C * YMCS.Curvature.Scales.price (rate p) 4

lemma factor_pos (a : 0 ≤ C) : 0 < factor C := by
  have := tail_nonneg (E:=Colour.Triple)
  unfold factor
  positivity

lemma rate_pos (p : Setup l τ 1) : 0 < rate p := by
  have := p.room.scale
  unfold rate
  positivity

variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (a : 0 ≤ C) (vol : owners (w.step d) ≤ C*w.β^3)
include vol

theorem loss_bound :
    escape (w.step d) ≤ factor C * (w.β^3 * exp (-(rate p*w.β))) := by
  have hb := r.threshold_one.trans w.start
  have eq : (w.ε^2)⁻¹ = w.β / (l.val:ℝ) := by
    apply (eq_div_iff (by positivity : (l.val:ℝ) ≠ 0)).mpr
    have := w.he
    rw [← w.sq,mul_left_comm,inv_mul_cancel₀ (by positivity),mul_one]
  have h : -((p.ε/w.ε)^2)/8 = -(rate p*w.β) := by
    rw [div_pow,div_eq_mul_inv _ (w.ε^2),eq,rate]
    field_simp
  have c := tail_nonneg (E:=Colour.Triple)
  have a₀ := mul_nonneg (show 0 ≤ owners (w.step d) by unfold owners; positivity) c
  have f : Real.sqrt (owners (w.step d) * tailConstant Colour.Triple) ≤
      (C * tailConstant Colour.Triple + 1) * w.β^3 := by
    have u := Real.sq_sqrt a₀
    have q := mul_le_mul_of_nonneg_right vol c
    have v := one_le_pow₀ hb (n:=3)
    nlinarith [sq_nonneg (Real.sqrt (owners (w.step d) * tailConstant Colour.Triple)-1)]
  change 2 * Real.sqrt (owners (w.step d) * tailConstant Colour.Triple) *
    exp (-((p.ε/w.ε)^2)/8) ≤ _
  rw [h,factor,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

include a in
theorem loss_small (big : threshold p C ≤ w.β) : escape (w.step d) ≤ 1 := by
  have b := (monomial (rate_pos p) w.prev.pos.le 4)
  have v := mul_le_mul_of_nonneg_left b (factor_pos a).le
  refine (loss_bound w d vol).trans ?_
  apply le_of_mul_le_mul_right _ w.prev.pos
  rw [one_mul]
  exact (show _ = factor C * (w.β^4 * exp (-(rate p*w.β))) by ring).trans_le (v.trans big)

#print axioms loss_bound
#print axioms loss_small
end Release
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
