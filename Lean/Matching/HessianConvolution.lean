import PeriodicWalk
import BubbleTrace
import GreenDecay
/-!
# Cancellation against the double Green kernel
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

def diff1 (p : Move) (f : Point m → ℝ) (x : Point m) := f x - f (x+shift m p)

def Decays (C : ℝ) (k : ℕ) (f : Point m → ℝ) :=
  ∀ x, |f x| * (1+rad x)^k ≤ C

lemma radial_tri (x y : Point m) : rad x ≤ rad y + sep x y := by
  rw [Spatial.symm]
  exact Spatial.tri 0 y x

lemma step_size {C : ℝ} {k : ℕ} {J : Point m → ℝ}
    (h : ∀ p, Decays C k (diff1 p J)) (x z : Point m) :
    |J (x-z) - J x| * (1+rad x)^k ≤ rad z * (C * (1+rad z)^k) := by
  have e : sep x (x-z) = rad z := by rw [sep_sub,sub_sub_cancel]
  have a := rad_pos x
  have b := rad_pos z
  have c := telescope x (x-z) J (C*(1+rad z)^k/(1+rad x)^k)
  rw [e] at c
  rw [abs_sub_comm,← Real.norm_eq_abs,← le_div_iff₀ (by positivity),mul_div_assoc]
  apply c
  intro y hy p
  have v := rad_pos y
  have u : 1+rad x ≤ (1+rad y)*(1+rad z) := by
    nlinarith [radial_tri x y,mul_nonneg v b]
  rw [Real.norm_eq_abs,le_div_iff₀ (by positivity)]
  change |diff1 p J y| * _ ≤ _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u k) (abs_nonneg _)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h p y) (by positivity)

lemma cancel_decay {D C : ℝ} {H J : Point m → ℝ} {k : ℕ}
    (hz : ∑ z, H z = 0) (hd : ∑ z, |H z| * (1+rad z)^4 ≤ D)
    (hc : 0 < C) (hk : k ≤ 3) (h : ∀ p, Decays C k (diff1 p J)) :
    Decays (D*C) k (combine H J) := by
  intro x
  have e : combine H J x = ∑ z, H z * (J (x-z) - J x) := by
    simp only [combine,mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]
  have a := rad_pos x
  rw [e]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd hc.le)
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro z _
  rw [abs_mul,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have b := rad_pos z
  refine (step_size h x z).trans ?_
  calc
    _ ≤ (1+rad z) * (C * (1+rad z)^k) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (1+rad z)^(k+1) * C := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hc.le

lemma combine_diff (p : Move) (H J : Point m → ℝ) :
    diff1 p (combine H J) = combine H (diff1 p J) := by
  funext x
  simp only [diff1,combine,← sum_sub_distrib,mul_sub]
  exact sum_congr rfl fun z _ => by rw [show x+shift m p-z = x-z+shift m p by abel]

#print axioms cancel_decay

end YMCS.Torus.ParityClover.Grid.Cube
end
