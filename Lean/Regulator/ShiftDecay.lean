import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A holomorphic bound on a discrete Fourier row

The average at complex translated grid points is an eigenfunction
of the real grid shift. Cauchy on disks of fixed radius contracts
its sup bound by half on each narrower strip. The number of disks
is proportional to the periodic distance. No Fourier inversion of
an infinite series and no limiting grid are used.
-/

namespace YMCS.ShiftDecay

open Finset Complex Metric

variable {f : ℂ → ℂ} {h s r M : ℝ} {u : ℂ}

theorem chord {t : ℝ} (ht : |t| ≤ Real.pi) :
    2 * |t| / Real.pi ≤ ‖exp (I * t) - 1‖ := by
  rw [norm_exp_I_mul_ofReal_sub_one,norm_mul]
  have hh : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have m := Real.mul_abs_le_abs_sin hh
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at m
  norm_num [Real.norm_eq_abs]
  rw [show 2 * |t| / Real.pi = 2 * (2 / Real.pi * (|t| / 2)) by ring]
  exact mul_le_mul_of_nonneg_left m (by norm_num)

theorem half (hr : 0 < r) (hm : 0 ≤ M) (hu : 0 < ‖u-1‖)
    (gap : 2 * |h| ≤ r * ‖u-1‖)
    (hf : ∀ z : ℂ, |z.im| ≤ s+r → DifferentiableAt ℂ f z)
    (bound : ∀ z : ℂ, |z.im| ≤ s+r → ‖f z‖ ≤ M)
    (shift : ∀ z : ℂ, f (z+h) = u*f z)
    (z : ℂ) (hz : |z.im| ≤ s) : ‖f z‖ ≤ M / 2 := by
  let L := {w : ℂ | w.im = z.im}
  have cv : Convex ℝ L := by
    intro x hx y hy a b _ _ hab
    change x.im = z.im at hx
    change y.im = z.im at hy
    change (a • x + b • y).im = z.im
    rw [add_im,smul_im,smul_im,hx,hy]
    simp only [smul_eq_mul]
    linear_combination z.im * hab
  have small (w : ℂ) (hw : w ∈ L) : |w.im| ≤ s := by
    change w.im = z.im at hw
    rwa [hw]
  have derivBound (w : ℂ) (hw : w ∈ L) : ‖deriv f w‖ ≤ M / r := by
    have inside (a : ℂ) (ha : a ∈ closedBall w r) : |a.im| ≤ s+r := by
      rw [mem_closedBall,dist_eq_norm] at ha
      have ab := (abs_im_le_norm (a-w)).trans ha
      rw [sub_im] at ab
      rw [show a.im = w.im + (a.im-w.im) by ring]
      exact (abs_add_le _ _).trans (add_le_add (small _ hw) ab)
    apply norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · have diff : DifferentiableOn ℂ f (closedBall w r) :=
        fun a ha => (hf a (inside a ha)).differentiableWithinAt
      exact diff.diffContOnCl_ball (Set.Subset.refl _)
    · exact fun a ha => bound a (inside a (sphere_subset_closedBall ha))
  have m := cv.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hf w ((small w hw).trans (by linarith))) derivBound
    (show z ∈ L from rfl) (show z+h ∈ L by simp [L])
  rw [shift,← sub_one_mul,norm_mul, add_sub_cancel_left, norm_real, Real.norm_eq_abs] at m
  apply le_of_mul_le_mul_left _ hu
  exact m.trans (by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith [mul_le_mul_of_nonneg_left gap hm])


theorem many (hr : 0 < r) (hm : 0 ≤ M) (hu : 0 < ‖u-1‖)
    (gap : 2 * |h| ≤ r * ‖u-1‖)
    (hf : ∀ z : ℂ, |z.im| ≤ s → DifferentiableAt ℂ f z)
    (bound : ∀ z : ℂ, |z.im| ≤ s → ‖f z‖ ≤ M)
    (shift : ∀ z : ℂ, f (z+h) = u*f z)
    (n : ℕ) (z : ℂ) (hz : |z.im| ≤ s - n*r) : ‖f z‖ ≤ M / 2^n := by
  induction n generalizing z with
  | zero => simpa using bound z (by simpa using hz)
  | succ n ih =>
    have eq : s - ↑(n+1)*r + r = s - (n : ℝ)*r := by push_cast; ring
    rw [pow_succ,← div_div]
    apply half hr (by positivity) hu gap _ _ shift z hz
    · intro w hw
      rw [eq] at hw
      exact hf _ (hw.trans (sub_le_self _ (by positivity)))
    · intro w hw
      rw [eq] at hw
      exact ih _ hw

theorem decay (hs : 0 < s) (hm : 0 ≤ M) (hh : 0 < h)
    (hf : ∀ z : ℂ, |z.im| ≤ s → DifferentiableAt ℂ f z)
    (bound : ∀ z : ℂ, |z.im| ≤ s → ‖f z‖ ≤ M)
    {d : ℝ} (cycle : |h*d| ≤ Real.pi)
    (shift : ∀ z : ℂ, f (z+h) = exp (I * ↑(h*d))*f z) :
    Real.exp (|d| * s/Real.pi*Real.log 2) * ‖f 0‖ ≤ 2*M := by
  by_cases hd : d = 0
  · have u := bound 0 (by simp [hs.le])
    simp only [hd,abs_zero,zero_mul,zero_div,Real.exp_zero,one_mul]
    linarith
  have dp := abs_pos.mpr hd
  let r := Real.pi / |d|
  have rp : 0 < r := by unfold r; positivity
  let x := |d| * s/Real.pi
  have xp : 0 < x := by unfold x; positivity
  have prod : x*r = s := by unfold x r; field_simp
  have lo := chord cycle
  rw [abs_mul, abs_of_pos hh] at lo
  have hu := lt_of_lt_of_le (by positivity) lo
  have gap : 2 * |h| ≤ r * ‖exp (I*↑(h*d))-1‖ := by
    rw [abs_of_pos hh]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lo rp.le)
    unfold r
    field_simp
  let n := ⌊x⌋₊
  have hn : (n : ℝ) * r ≤ s :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le xp.le) rp.le).trans_eq prod
  have w := many rp hm hu gap hf bound shift n 0 (by simp [sub_nonneg.mpr hn])
  have lim : Real.exp (x * Real.log 2) ≤ (2 : ℝ)^n * 2 := by
    have e := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le
        (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    rw [add_mul,one_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num)] at e
    exact e
  refine (mul_le_mul lim w (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

end YMCS.ShiftDecay
