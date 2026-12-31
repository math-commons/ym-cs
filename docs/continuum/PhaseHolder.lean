import PhaseDecay
/-!
# Weighted half-Hölder estimate on the folded torus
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

open YMCS.CloverTail.Convolution (power)
open Spatial (order)
variable {f : Point m → ℝ} {C : ℝ}

lemma size_pair (h : KernelBounds C f) (x y : Point m) (r : rad x ≤ rad y) :
    |f x - f y| * (1+rad x)^2 ≤ 2*C := by
  have a := rad_pos x
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
  rw [add_mul,two_mul]
  exact add_le_add (h.size x)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right r 1) 2)
      (abs_nonneg _)).trans (h.size y))

lemma grad_pair (hc : 0 < C) (h : KernelBounds C f) (x y : Point m) (r : rad x ≤ rad y) :
    |f x - f y| * (1+rad x)^3 ≤ 8*C*sep x y := by
  have a := rad_pos x
  have b := Spatial.nonneg x y
  by_cases t : 1+rad x ≤ 2*sep x y
  · rw [pow_succ,← mul_assoc]
    refine (mul_le_mul (size_pair h x y r) t (by positivity) (by positivity)).trans ?_
    nlinarith [mul_nonneg hc.le b]
  rw [← le_div_iff₀ (by positivity),mul_comm (8*C),mul_div_assoc,← Real.norm_eq_abs]
  apply telescope
  intro z hz p
  have d := rad_pos z
  have u : 1+rad x ≤ 2*(1+rad z) := by linarith [radial_tri x z]
  rw [Real.norm_eq_abs,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u 3) (abs_nonneg _)).trans ?_
  rw [mul_pow, mul_left_comm, show (2:ℝ)^3 = 8 by norm_num]
  exact mul_le_mul_of_nonneg_left (h.grad p z) (by norm_num)

lemma interp {d a R : ℝ} (hd : 0 ≤ d) (hc : 0 < C) (ha : 0 ≤ a) (hr : 0 < R)
    (b : a * R^2 ≤ 2*C) (g : a * R^3 ≤ 8*C*d) :
    a * R^order ≤ 4*C*√d := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Spatial.order_eq hr,mul_pow,mul_pow,Real.sq_sqrt hr.le,mul_pow (4*C),Real.sq_sqrt hd]
  convert mul_le_mul b g (by positivity) (by positivity) using 1 <;> ring

lemma holder_min (hc : 0 < C) (h : KernelBounds C f) (x y : Point m) (r : rad x ≤ rad y) :
    |f x - f y| ≤ 4*C*√(sep x y) * (power order (rad x) + power order (rad y)) := by
  have a := rad_pos x
  have b := rad_pos y
  have c := Spatial.nonneg x y
  unfold power
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact interp c hc (abs_nonneg _) (by positivity) (size_pair h x y r) (grad_pair hc h x y r)

theorem holder (hc : 0 < C) (h : KernelBounds C f) (x y : Point m) :
    |f x - f y| ≤ 4*C*√(sep x y) * (power order (rad x) + power order (rad y)) := by
  rcases le_total (rad x) (rad y) with r|r
  · exact holder_min hc h x y r
  rw [abs_sub_comm,Spatial.symm x y,add_comm]
  exact holder_min hc h y x r

#print axioms holder

end YMCS.Torus.ParityClover.Grid.Cube
end
