import EnergyTube
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

def floorLog (M : Shape) (C d D u : ℝ) :=
  -(C+48*d)*count M + (2*count M + 1)*(-D - 3*log u)

def roofLog (M : Shape) (C D u : ℝ) :=
  C*count M + 2*Fintype.card (Node M)*(D - 3*log u)

theorem Envelope.lower (v : Wide M) (a : Prices c D) (e : Envelope F B r C (t+2*c^2) d)
    (s : 0 ≤ d) (h : 1 ≤ u) (b : B = u^2) (j : 16 ≤ r*B)
    (p : ∀ U, 0 ≤ F U) (m : Integrable F (prior M))
    (g : ∀ k U, F (rotate k U) = F U) :
    F 1 * exp (floorLog M C d D u) ≤ ∫ U, F U ∂prior M := by
  have z := a.lower u h
  have w : exp (-D - 3 * log u) ≤ ∫ z, ball ((u⁻¹)^2) z ∂haar := by rw [ball_test]; exact z
  let n := 2 * Fintype.card (Site M) + 1
  have y := tree_lower v (weight_ball _) ((exp_pos _).trans_le w) m p g (e.tube s h b j (p 1))
  refine le_trans ?_ y
  rw [floorLog,exp_add,← mul_assoc,show 2*count M + 1 = (n:ℝ) by unfold n count; push_cast; rfl,
    Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le w n)
    (mul_nonneg (p 1) (exp_pos _).le)

def tilted (F : Field M → ℝ) (t B : ℝ) (V : Field M) :=
  F V * exp (energyWeight t B V)

theorem Envelope.point (e : Envelope F B r C (t+2*c^2) d)
    (b : B = u^2) (p : 0 ≤ F 1) (U : Field M) :
    tilted F t B U ≤ F 1 * exp (C*count M) * gauge (2*(c*u)^2) U := by
  by_cases z : F U = 0
  · rw [tilted,z,zero_mul,gauge]
    positivity
  refine (mul_le_mul_of_nonneg_right (e.outer U z) (exp_pos (energyWeight t B U)).le).trans_eq ?_
  rw [mul_assoc _ (gauge _ _),gauge,gauge,← exp_add,energyWeight,b]
  congr 2
  ring

theorem Envelope.upper (v : Wide M) (a : Prices c D) (e : Envelope F B r C (t+2*c^2) d)
    (h : 1 ≤ u) (b : B = u^2) (p : ∀ U, 0 ≤ F U) (m : Integrable F (prior M)) :
    Integrable (tilted F t B) (prior M) ∧
    (∫ U, tilted F t B U ∂prior M) ≤ F 1 * exp (roofLog M C D u) := by
  have hi : Continuous (fun U : Field M => exp (energyWeight t B U)) :=
    Real.continuous_exp.comp (continuous_const.mul energy_continuous)
  have lo := mul_nonneg (p 1) (exp_pos (C*count M)).le
  have g := (gauge_integrable (N := M) (2*(c*u)^2)).const_mul (F 1 * exp (C*count M))
  have y : Integrable (tilted F t B) (prior M) := by
    refine g.mono' (m.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (Eventually.of_forall fun U => ?_)
    rw [tilted,Real.norm_of_nonneg (mul_nonneg (p U) (exp_pos _).le)]
    exact e.point b (p 1) U
  refine ⟨y,(integral_mono y g (e.point b (p 1))).trans ?_⟩
  rw [integral_const_mul,roofLog,exp_add,← mul_assoc]
  refine mul_le_mul_of_nonneg_left ((wilson_upper v (sq_nonneg _)).trans ?_) lo
  have k := pow_le_pow_left₀ (normal_pos _).le (a.upper u h) (2 * Fintype.card (Node M))
  rw [← exp_nat_mul] at k
  push_cast at k
  exact k

end
end YMCS.Torus.Vacuum.Forest
