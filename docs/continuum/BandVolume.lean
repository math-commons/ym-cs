import BandWeight
/-!
# A uniform rational majorant for the frequency sum, including scales above m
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

def profile (u : ℝ) (n : ℕ) := if n = 0 then 0 else u / (1+u*n)^2

lemma profile_nonneg {u : ℝ} (hu : 0 < u) (n : ℕ) : 0 ≤ profile u n := by
  unfold profile
  split <;> positivity

lemma profile_sum {u : ℝ} (hu : 0 < u) (S : Finset ℕ) : ∑ n ∈ S, profile u n ≤ 1 := by
  let N := S.sup id
  have a : S ⊆ range (N+1) := fun i h => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) h))
  refine (sum_le_sum_of_subset_of_nonneg a (fun i _ _ => profile_nonneg hu i)).trans ?_
  let f := fun i : ℕ => 1 / (1+u*i)
  rw [sum_range_succ',show profile u 0 = 0 by simp [profile],add_zero]
  calc
    _ ≤ ∑ i ∈ range N, (f i - f (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      simp only [profile,Nat.succ_ne_zero,if_false,f,Nat.cast_add,Nat.cast_one]
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [show (1:ℝ) * (1+u*(i+1)) - (1+u*i)*1 = u by ring]
      exact div_le_div_of_nonneg_left hu.le (by positivity)
        (by rw [sq]; gcongr; linarith)
    _ ≤ 1 := by
      have e := sum_range_sub f N
      rw [sum_sub_distrib] at *
      have b : 0 ≤ f N := by unfold f; positivity
      have g : f 0 = 1 := by simp [f]
      linarith only [b,e,g]

lemma scale_identity {M s n w : ℝ} (hm : 0 < M) (hs : 0 < s) (hn : 0 < n)
    {q : ℕ} (hq : q ≤ 2) :
    (w * (M/n)^(2-q)) * s^(q+1) / M^3 =
      (s*n/M)^q * (1+s*n/M)^2 * w * ((s/M) / (1+s/M*n)^2) / n^2 := by
  rw [div_mul_eq_mul_div]
  interval_cases q <;> norm_num <;> field_simp

def normed (j q : ℕ) (w : List Move) (r : Mode m) :=
  ‖(band j r:ℂ) * multiplier w r‖ * dyadic j^(q+1) / (m.val:ℝ)^3

variable {w : List Move} {q : ℕ} (l : w.length = 2+q) (hq : q ≤ 2)
include l hq

theorem mode_profile (j : ℕ) (r : Mode m) :
    normed j q w r ≤ polynomialCost * profile (dyadic j / m.val) (extent r) / (extent r:ℝ)^2 := by
  have z := dyadic_pos j
  by_cases e : r = 0
  · subst r
    have t : w ≠ [] := by intro h; simp [h] at l; omega
    simp only [normed,origin_zero t,mul_zero,norm_zero,zero_mul,zero_div]
    exact div_nonneg (mul_nonneg (by norm_num [polynomialCost])
      (profile_nonneg (by positivity) _)) (by positivity)
  have ne := mt (extent_zero r).mp (stiff_pos r e).ne'
  have hn : 0 < (extent r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ne
  unfold normed
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mode_majorant r e w j l hq)
      (show 0 ≤ dyadic j^(q+1) by positivity)) (by positivity : 0 ≤ (m.val:ℝ)^3)).trans ?_
  rw [scale_identity (by positivity) z hn hq,profile,if_neg ne]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (rational_weight j r hq) (by positivity)) (by positivity)

def bandCost : ℝ := 32 * polynomialCost

theorem shell_profile (j : ℕ) (m : ℕ+) (n : ℕ) :
    ∑ r : Mode m with extent r = n, normed j q w r ≤
      bandCost * profile (dyadic j / m.val) n := by
  let P := profile (dyadic j / m.val) n
  have p : 0 ≤ P := profile_nonneg (div_pos (dyadic_pos j) (by positivity)) n
  have a : 0 < polynomialCost := by norm_num [polynomialCost]
  calc
    _ ≤ ∑ _r ∈ univ.filter (fun r : Mode m => extent r = n), polynomialCost * P / (n:ℝ)^2 := by
      apply sum_le_sum
      intro r hr
      exact (mode_profile l hq j r).trans_eq (by rw [(mem_filter.mp hr).2])
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      by_cases h : n = 0
      · simp [h,profile]
      have b : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have z : (↑(#{r : Mode m | extent r = n}):ℝ) ≤ 32 * (n:ℝ)^2 :=
        le_trans (by exact_mod_cast frequency_count m n :
          (↑(#{r : Mode m | extent r = n}):ℝ) ≤ 8 * ((n:ℝ)+1)^2) (by nlinarith)
      refine (mul_le_mul_of_nonneg_right z (show 0 ≤ polynomialCost * P / (n:ℝ)^2 by positivity)).trans_eq ?_
      change _ = bandCost * P
      have r : 0 < (n:ℝ) := by linarith
      unfold bandCost
      field_simp

theorem band_volume (j : ℕ) (m : ℕ+) :
    ∑ r : Mode m, normed j q w r ≤ bandCost := by
  let S := univ.image (@extent m)
  rw [← sum_fiberwise_of_maps_to (t:=S) (g:=extent) (fun i h => mem_image_of_mem _ h)]
  refine (sum_le_sum (fun n _ => shell_profile l hq j m n)).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by norm_num [bandCost,polynomialCost])
    (profile_sum (div_pos (dyadic_pos j) (by positivity)) _)

#print axioms profile_sum
#print axioms band_volume

end YMCS.Torus.ParityClover.Grid.Cube
end
