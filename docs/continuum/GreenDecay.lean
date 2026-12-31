import BandVolume
/-!
# Uniform position-space estimates for two to four differences
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {m : ℕ+}
open YMCS.Curvature.Block.Wilson.Differences (extent extent_cost extent_zero)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.CloverTail

open Filter

lemma band_cost_pos : 0 < bandCost := by norm_num [bandCost,polynomialCost]

lemma band_strength {w : List Move} {q : ℕ} (l : w.length = 2+q) (hq : q ≤ 2)
    (j : ℕ) (x : Point m) :
    ‖delta w (synthesis (fun r => (band j r:ℂ))) x‖ * dyadic j^(q+1) ≤ bandCost := by
  have z := dyadic_pos j
  rw [delta_synthesis,synthesis,norm_div,norm_pow,Complex.norm_natCast,div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (norm_sum_le _ _) (by positivity)) (by positivity)).trans ?_
  simp only [sum_mul,Finset.sum_div,norm_mul,char_unit,mul_one]
  exact (show (∑ r : Mode m, ‖(band j r:ℂ)‖ * ‖multiplier w r‖ *
    dyadic j^(q+1) / (m.val:ℝ)^3) ≤ bandCost by
    simpa only [normed,norm_mul] using band_volume l hq j m)

def greenCost : ℝ := 2 * 21^3 * bandCost
lemma green_pos : 0 < greenCost := mul_pos (by norm_num) band_cost_pos

lemma geometric_tail {f : ℕ → ℂ} {z : ℂ} {r : ℝ} {q : ℕ} (hq : q ≤ 2)
    (h : HasSum f z) (p : 0 ≤ r)
    (cut : ∀ j, 20 * dyadic j < r → f j = 0)
    (u : ∀ j, ‖f j‖ * dyadic j^(q+1) ≤ bandCost) :
    ‖z‖ * (1+r)^(q+1) ≤ greenCost := by
  have ex : ∃ j : ℕ, r ≤ 20 * dyadic j := by
    obtain ⟨j,g⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop r) |>.exists
    exact ⟨j,by unfold dyadic; linarith⟩
  let i := Nat.find ex
  have a : r ≤ 20 * dyadic i := Nat.find_spec ex
  have e : ∑ j ∈ range i, f j = 0 := sum_eq_zero fun j hj =>
    cut j (lt_of_not_ge (Nat.find_min ex (mem_range.mp hj)))
  have t := (hasSum_nat_add_iff' i).mpr h
  rw [e,sub_zero] at t
  have d := dyadic_pos i
  have b := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).mul_left
    (bandCost / dyadic i^(q+1))
  have k (n : ℕ) : ‖f (n+i)‖ ≤ bandCost / dyadic i^(q+1) * (2⁻¹:ℝ)^n := by
    rw [inv_pow,← div_eq_mul_inv,div_div]
    have e : dyadic i^(q+1) * 2^n ≤ dyadic (n+i)^(q+1) := by
      unfold dyadic
      rw [pow_add _ n i,mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_right
        (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (Nat.succ_ne_zero _)) (by positivity)
    exact (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left e (norm_nonneg _)).trans (u _))
  have v := t.norm_le_of_bounded b k
  have y : 1+r ≤ 21 * dyadic i := by
    have : 1 ≤ dyadic i := one_le_pow₀ (by norm_num)
    linarith
  have x : (21:ℝ)^(q+1) ≤ 21^3 := pow_le_pow_right₀ (by norm_num) (by omega)
  have w := (pow_le_pow_left₀ (by linarith : 0 ≤ 1+r) y (q+1)).trans_eq (mul_pow _ _ _)
  have g := band_cost_pos
  refine (mul_le_mul v (w.trans (mul_le_mul_of_nonneg_right x (by positivity))) (by positivity)
    (by norm_num; positivity)).trans_eq ?_
  unfold greenCost
  norm_num
  field_simp
  ring

theorem green_decay {w : List Move} {q : ℕ} (l : w.length = 2+q) (hq : q ≤ 2) (x : Point m) :
    ‖delta w square x‖ * (1+rad x)^(q+1) ≤ greenCost :=
  geometric_tail hq (delta_sum (by intro e; simp [e] at l; omega : w ≠ []) x) (rad_pos _)
    (fun j => band_support w (by omega) j x) (fun j => band_strength l hq j x)

#print axioms band_strength
#print axioms green_decay

end YMCS.Torus.ParityClover.Grid.Cube
end
