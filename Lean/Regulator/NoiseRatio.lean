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

variable {N : Shape} {W : Laws N} {X Y : Laws M}
open Prediction
variable {l : ℕ+} {s ρ : ℝ}

lemma normal_lower {u : ℝ} (h : 0 < u) :
    exp (-1)*smallMass ((u⁻¹)^2) ≤ normal (u^2) := by
  let p := weight_ball ((u⁻¹)^2)
  let q := weight_factor (sq_nonneg u)
  rw [← ball_test,← integral_const_mul,normal]
  refine integral_mono ((unit_int p.measurable p.range).const_mul _)
    (unit_int q.measurable q.range) ?_
  intro g
  dsimp only [ball]
  split
  next b =>
    rw [mul_one,factor,exp_le_exp,neg_le_neg_iff]
    refine (mul_le_mul_of_nonneg_left b (sq_nonneg u)).trans_eq ?_
    rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 h.ne')]
  · rw [mul_zero]
    exact (exp_pos _).le

lemma normal_ratio (p : Prices c D) (g : 0 < u) (j : 1 ≤ u) :
    normal ((c*u)^2) / normal (u^2) ≤ exp (2*D+1) := by
  rw [div_le_iff₀ (normal_pos _)]
  refine (p.upper u j).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (p.lower u j)
    (exp_pos (-1)).le).trans (normal_lower g)) (exp_pos _).le)
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith

theorem uniform_noise : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → normal (s/2)/normal s ≤ C := by
  obtain ⟨D,p⟩ := prices (c := √(1/2)) (by positivity)
  refine ⟨exp (2*D+1),exp_pos _,fun s h => ?_⟩
  have x : 0 ≤ s := zero_le_one.trans h
  have a := normal_ratio p (sqrt_pos.mpr (zero_lt_one.trans_le h)) (one_le_sqrt.mpr h)
  rw [mul_pow,sq_sqrt x,sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),
    show (1:ℝ)/2*s = s/2 by ring] at a
  exact a

end
end YMCS.Torus.Vacuum.Forest
