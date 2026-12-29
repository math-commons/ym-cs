import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset Real
/-! Strip estimates for a history of total dilation n, in the normalization
of the symmetric block map. No constants depend on n or the Fourier mesh. -/

namespace YMCS.AliasStrip
noncomputable section

/-- A component of a lifted momentum on an enlarged chart. Both choices
at a tie and both signs in a complex trigonometric polynomial are allowed. -/
structure Lift (n : ℕ) (m : ℤ) (z : ℂ) : Prop where
  size : 2 ≤ (n : ℝ)
  index : |(m : ℝ)| ≤ (n : ℝ) / 2
  real : |n * z.re - 2 * π * m| ≤ 9 * π / 8
  imag : n * |z.im| ≤ 1 / 16

variable {n : ℕ} {m : ℤ} {z : ℂ}

lemma Lift.neg (h : Lift n m z) : Lift n (-m) (-z) := by
  refine ⟨h.size, ?_, ?_, ?_⟩
  · simpa using h.index
  · rw [Complex.neg_re, Int.cast_neg, mul_neg, mul_neg, ← neg_sub', abs_neg]
    exact h.real
  · simpa using h.imag

lemma Lift.small (h : Lift n m z) : |z.im| ≤ 1 := by
  nlinarith [h.size, h.imag, abs_nonneg z.im]

lemma Lift.range (h : Lift n m z) : |z.re| ≤ 25*π/16 := by
  have e := abs_sub_abs_le_abs_sub (↑n * z.re) (2 * π * ↑m)
  rw [abs_mul (↑n) z.re, abs_mul (2 * π) ↑m, abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity),
    abs_of_nonneg (show 0 ≤ 2 * π by positivity)] at e
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by linarith [h.size])
  linarith [mul_le_mul_of_nonneg_left h.index pi_pos.le,
    mul_le_mul_of_nonneg_left h.size pi_pos.le, h.real]

lemma separation (hr : |n * z.re - 2 * π * m| ≤ 9 * π / 8) : 21/8 * |(m : ℝ)| ≤ n * |z.re| := by
  by_cases hm : m = 0
  · simp only [hm, Int.cast_zero, abs_zero, mul_zero]
    positivity
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have e := abs_sub_abs_le_abs_sub (2 * π * ↑m) (↑n * z.re)
  rw [abs_mul (↑n) z.re, abs_mul (2 * π) ↑m, abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity),
    abs_of_nonneg (show 0 ≤ 2 * π by positivity), abs_sub_comm] at e
  linarith [mul_le_mul_of_nonneg_left h1 pi_pos.le,
    mul_le_mul_of_nonneg_right pi_gt_three.le (abs_nonneg (m : ℝ)), hr]

lemma Lift.separated (h : Lift n m z) : 21/8 * |(m : ℝ)| ≤ n * |z.re| :=
  separation h.real

lemma sine_small {x : ℝ} (hx : |x| ≤ π) : |x|/2 ≤ |2 * sin (x / 2)| := by
  have he : |x/2| = |x|/2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_abs_le_abs_sin (x := x/2) (by linarith)
  have t : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).2 (by linarith [pi_le_four])
  linarith [mul_le_mul_of_nonneg_right t (abs_nonneg (x/2))]

lemma sine {x : ℝ} (hx : |x| ≤ 25*π/16) : |x|/8 ≤ |2 * sin (x / 2)| := by
  by_cases h : |x| ≤ π
  · linarith [sine_small h, abs_nonneg x]
  have h' := sine_small (x := 2*π - |x|) (by rw [abs_le]; constructor <;> linarith [pi_pos])
  rw [show (2*π - |x|)/2 = π - |x|/2 by ring, sin_pi_sub,
    abs_of_nonneg (show 0 ≤ 2*π - |x| by linarith [pi_pos])] at h'
  rcases le_total 0 x with e | e
  · rw [abs_of_nonneg e] at *
    linarith
  · rw [abs_of_nonpos e] at *
    rw [neg_div, sin_neg, mul_neg, abs_neg] at h'
    linarith

def t (z : ℂ) := 2 - Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))

lemma t_lower (z : ℂ) (hs : |z.im| ≤ 1) :
    |2 * sin (z.re / 2)|^2 - 2 * z.im^2 ≤ (t z).re := by
  have e₁ := (abs_le.mp (abs_exp_sub_one_sub_id_le hs)).2
  have e₂ := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := -z.im) (by simpa using hs))).2
  have e : |exp z.im + exp (-z.im) - 2| ≤ 2 * z.im^2 := by
    rw [abs_le]
    have e₃ := (abs_le.mp (abs_exp_sub_one_sub_id_le hs)).1
    have e₄ := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := -z.im) (by simpa using hs))).1
    constructor <;> linarith
  have b := (abs_le.mp (show |(exp z.im + exp (-z.im) - 2) * cos z.re| ≤ 2 * z.im^2 by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _) |>.trans e)).2
  have c := cos_two_mul_eq_one_sub (z.re / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at c
  simp only [t, Complex.sub_re, show (2:ℂ).re = 2 by norm_num, Complex.exp_re, Complex.I_mul_re,
    Complex.I_mul_im, Complex.neg_re, Complex.neg_im, neg_neg, cos_neg, sq_abs]
  linarith

lemma component (hx : |z.re| ≤ 25*π/16) (hy : |z.im| ≤ 1)
    (hs : 21/8 * |(m:ℝ)| ≤ ↑n * |z.re|) (ht : n * |z.im| ≤ 1/16) :
    (21/64)^2 * (m:ℝ)^2 - 2 * (1/16)^2 ≤ (n : ℝ)^2 * (t z).re := by
  have hs : 21/64 * |(m:ℝ)| ≤ ↑n * |2 * sin (z.re / 2)| := by
    linarith [hs, mul_le_mul_of_nonneg_left (sine hx)
      (show (0:ℝ) ≤ n by positivity)]
  have e := pow_le_pow_left₀ (by positivity) hs 2
  have f := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow, mul_pow, sq_abs (m:ℝ)] at e
  rw [mul_pow, sq_abs] at f
  linarith [mul_le_mul_of_nonneg_left (t_lower z hy) (sq_nonneg (n:ℝ))]

/-- Real part of the Wilson denominator on the full enlarged chart. -/
theorem sum_bound (m : Fin 3 → ℤ) (p : Fin 3 → ℂ)
    (hp : ∀ i, (21/64)^2 * (m i:ℝ)^2 - 2 * (1/16)^2 ≤ (n : ℝ)^2 * (t (p i)).re)
    (hne : ∃ i, m i ≠ 0) :
    (∑ i, (m i : ℝ)^2) / 16 ≤ ((n:ℂ)^2 * ∑ i, t (p i)).re := by
  obtain ⟨i, hi⟩ := hne
  have h1 : (1 : ℝ) ≤ |(m i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have h2 : (1 : ℝ) ≤ ∑ i, (m i : ℝ)^2 := by
    refine le_trans ?_ (single_le_sum (f := fun i => (m i : ℝ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
    simpa using pow_le_pow_left₀ (by norm_num) h1 2
  have b := sum_le_sum (s := univ) fun i _ => hp i
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum univ _ ((n:ℝ)^2), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at b
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_sum]
  norm_num at b
  linarith

theorem denominator (m : Fin 3 → ℤ) (p : Fin 3 → ℂ)
    (hp : ∀ i, Lift n (m i) (p i)) (hne : ∃ i, m i ≠ 0) :
    (∑ i, (m i : ℝ)^2) / 16 ≤ ((n:ℂ)^2 * ∑ i, t (p i)).re :=
  sum_bound m p (fun i => component (hp i).range (hp i).small
    (hp i).separated (hp i).imag) hne

def u (z : ℂ) := Complex.exp (Complex.I * z)

lemma u_shift (z : ℂ) (h : |z.im| ≤ 1) :
    ‖u z - u z.re‖ ≤ 2 * |z.im| := by
  have e : Complex.I * z = (↑(-z.im) : ℂ) + Complex.I * ↑z.re := by
    apply Complex.ext <;> simp
  unfold u
  rw [e, Complex.exp_add, ← sub_one_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
    ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  simpa using abs_exp_sub_one_le (x := -z.im) (by simpa using h)

lemma powers (i : ℕ) (hs : i * |z.im| ≤ 1) :
    ‖u z ^ i - u z.re ^ i‖ ≤ 2 * (i * |z.im|) := by
  have he : ((i : ℂ) * z).re = (i : ℝ) * z.re := by simp
  have hi : |((i : ℂ) * z).im| = i * |z.im| := by
    simp [abs_mul]
  have b := u_shift ((i : ℂ) * z) (by rwa [hi])
  rw [he, hi, Complex.ofReal_mul, Complex.ofReal_natCast] at b
  unfold u at b ⊢
  rw [mul_left_comm, mul_left_comm Complex.I (i:ℂ) (↑z.re),
    Complex.exp_nat_mul, Complex.exp_nat_mul] at b
  exact b

lemma Lift.pow_le (h : Lift n m z) {i : ℕ} (hi : i ≤ n) : ‖u z ^ i‖ ≤ 2 := by
  have e : i * |z.im| ≤ 1/16 := le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hi) (abs_nonneg _)) h.imag
  have b := (norm_sub_norm_le _ _).trans (powers i (by linarith : i * |z.im| ≤ 1))
  rw [norm_pow (u (↑z.re)), show u (↑z.re) = Complex.exp (Complex.I * z.re) from rfl, Complex.norm_exp_I_mul_ofReal, one_pow] at b
  linarith

lemma Lift.k_lower (h : Lift n m z) (hm : m ≠ 0) :
    (1 + |(m:ℝ)|)/10 ≤ n * ‖u z - 1‖ := by
  have e := norm_sub_norm_le (u z.re - 1) (u z - 1)
  rw [sub_sub_sub_cancel_right, norm_sub_rev (u (↑z.re)) (u z),
    show ‖u (↑z.re) - 1‖ = |2 * sin (z.re/2)| by
      rw [u, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]] at e
  have h1 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have b := e.trans (u_shift z h.small)
  have h0 : (0 : ℝ) ≤ n := by positivity
  linarith [h.imag, h.separated, mul_le_mul_of_nonneg_left b h0,
    mul_le_mul_of_nonneg_left (sine h.range) h0]

def digit (n : ℕ) (z : ℂ) := (∑ i ∈ Finset.range n, u z ^ i) / (n : ℂ)

lemma digit_geom (n : ℕ) (z : ℂ) :
    ‖digit n z‖ * (n * ‖u z - 1‖) = ‖u z ^ n - 1‖ := by
  by_cases hn : n = 0
  · simp [hn]
  rw [digit, norm_div, Complex.norm_natCast, ← mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast hn), ← norm_mul, geom_sum_mul]

/-- Uniform summable decay after taking the powers of the offset factors. -/
theorem digit_le (h : Lift n m z) : ‖digit n z‖ ≤ 30 / (1 + |(m:ℝ)|) := by
  by_cases hm : m = 0
  · have h0 : 0 < (n : ℝ) := by linarith [h.size]
    have b := norm_sum_le_of_le (Finset.range n) (f := fun i => u z ^ i)
      (n := fun _ => (2:ℝ)) (fun i hi => h.pow_le (mem_range.mp hi).le)
    rw [sum_const, card_range, nsmul_eq_mul] at b
    rw [hm, Int.cast_zero, abs_zero, add_zero, div_one, digit, norm_div,
      Complex.norm_natCast, div_le_iff₀ h0]
    linarith
  rw [le_div_iff₀ (by positivity)]
  have e := mul_le_mul_of_nonneg_left (h.k_lower hm) (norm_nonneg (digit n z))
  rw [digit_geom] at e
  linarith [(norm_sub_le (u z ^ n) 1).trans
    (add_le_add (h.pow_le le_rfl) (norm_one (α := ℂ)).le)]

/-- Principal digit on the real centered cube, including the removable zero. -/
theorem principal (n : ℕ) (hn : 0 < (n:ℝ)) (x : ℝ) (hx : ↑n * |x| ≤ π) :
    2/π ≤ ‖digit n x‖ := by
  by_cases h0 : x = 0
  · have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [h0, digit, u, h]
    rw [div_le_iff₀ pi_pos]
    linarith [pi_gt_three]
  have k : ‖u x - 1‖ ≤ |x| := by
    simpa [u] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
  have e := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k hn.le)
    (norm_nonneg (digit n x)))
  rw [digit_geom, u, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at e
  have hy : |(n:ℝ)*x/2| = ↑n * |x| / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hn, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have t := mul_abs_le_abs_sin (x := ↑n*x/2) (by linarith)
  rw [hy] at t
  apply le_of_mul_le_mul_right _ (mul_pos hn (abs_pos.mpr h0))
  linarith

theorem principal_complex (h : Lift n 0 z) (hz : n * |z.re| ≤ π) :
    3/8 ≤ ‖digit n z‖ := by
  have h0 : 0 < (n:ℝ) := by linarith [h.size]
  have e : ‖digit n z - digit n z.re‖ ≤ 1/8 := by
    rw [digit, digit, ← sub_div, norm_div, Complex.norm_natCast,
      div_le_iff₀ h0, ← sum_sub_distrib]
    have b := norm_sum_le_of_le (Finset.range n)
      (f := fun i => u z ^ i - u z.re ^ i) (n := fun _ => (1/8:ℝ))
      (by
        intro i hi
        have hi' : (i:ℝ) ≤ n := by exact_mod_cast (mem_range.mp hi).le
        have he := (mul_le_mul_of_nonneg_right hi' (abs_nonneg _)).trans h.imag
        exact (powers i (by linarith : i * |z.im| ≤ 1)).trans (by linarith))
    rw [sum_const, card_range, nsmul_eq_mul] at b
    linarith
  rw [norm_sub_rev] at e
  have t : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).2 (by linarith [pi_le_four])
  linarith [principal n h0 z.re hz, (norm_sub_norm_le _ _).trans e]

end
end YMCS.AliasStrip
