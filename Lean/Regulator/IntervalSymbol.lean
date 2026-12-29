import AliasStrip
import Aliases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

open Finset Real YMCS.AliasStrip YMCS.Aliases

/-! Separation on an arbitrary subinterval of a Wilson history.
Here b is the later product, n the entire earlier product. -/

namespace YMCS.IntervalSymbol
noncomputable section

def idx (m : Index) : Fin 3 → ℤ := ![m.1,m.2.1,m.2.2]

variable {b n : ℕ} {m : ℤ} {z : ℂ}

lemma winding (h : |(m : ℝ)| ≤ (b : ℝ) / 2) (j : ℤ) :
    |(m : ℝ)| ≤ |((m + b*j : ℤ) : ℝ)| := by
  by_cases hj : j = 0
  · simp [hj]
  have e : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have q := abs_sub_abs_le_abs_sub (↑b * (j:ℝ)) (-(m : ℝ))
  rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul, abs_of_nonneg
    (show (0:ℝ) ≤ b by positivity)] at q
  push_cast
  linarith [mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ b by positivity)]

/-- The real frequency may be reduced independently at every earlier alias.
The total angular displacement records that reduction with a single integer. -/
structure Earlier (n b : ℕ) (m : ℤ) (z : ℂ) : Prop where
  prior : 1 ≤ (n:ℝ)
  later : 2 ≤ (b:ℝ)
  centered : |(m:ℝ)| ≤ (b:ℝ)/2
  domain : |z.re| ≤ 25*π/16
  angle : ∃ j : ℤ, |((n*b : ℕ) : ℝ)*z.re - 2*π*↑(m + b*j : ℤ)| ≤ 9*π/8
  strip : ((n*b : ℕ) : ℝ)*|z.im| ≤ 1/16

lemma Earlier.component_bound (h : Earlier n b m z) :
    (21/64)^2 * (m:ℝ)^2 - 2*(1/16)^2 ≤ ((n*b : ℕ) : ℝ)^2 * (t z).re := by
  obtain ⟨j,hj⟩ := h.angle
  have h0 : (1 : ℝ) ≤ ↑(n*b : ℕ) := by
    rw [Nat.cast_mul]
    nlinarith [h.prior,h.later]
  exact component h.domain (by nlinarith [abs_nonneg z.im, h.strip])
    (le_trans (mul_le_mul_of_nonneg_left (winding h.centered j) (by norm_num))
      (separation hj)) h.strip

lemma nat_abs (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

lemma length_bound (m : Index) (hm : ∃ i, idx m i ≠ 0) :
    length m ^ 2 ≤ 8 * ∑ i, ((idx m i):ℝ)^2 := by
  have h : (1 : ℝ) ≤ ∑ i, ((idx m i):ℝ)^2 := by
    obtain ⟨i,hi⟩ := hm
    have h1 : (1:ℝ) ≤ |(idx m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    refine le_trans ?_ (single_le_sum (f := fun j => (idx m j:ℝ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
    simpa using pow_le_pow_left₀ (by norm_num) h1 2
  have c (a b c : ℝ) : (1+a+b+c)^2 ≤ 4*(1+a^2+b^2+c^2) := by
    linarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c), sq_nonneg (1-a),
      sq_nonneg (1-b), sq_nonneg (1-c)]
  rw [Fin.sum_univ_three] at h ⊢
  simp [idx] at h ⊢
  unfold length
  simp only [nat_abs]
  have d := c |(m.1:ℝ)| |(m.2.1:ℝ)| |(m.2.2:ℝ)|
  simp only [sq_abs] at d
  linarith

abbrev Modes := Fin 3 → ℂ

def omega (z : Modes) := ∑ i, t (z i)

/-- No regular-chart lower bound at a distance shrinking like 1/b is assumed. -/
theorem earlier_inverse (m : Index) (z : Modes) (hm : ∃ i, idx m i ≠ 0)
    (h : ∀ i, Earlier n b (idx m i) (z i)) :
    ‖((n : ℂ)^2 * omega z)⁻¹‖ ≤ 128 * (b:ℝ)^2 / length m ^ 2 := by
  have H := sum_bound (idx m) z (fun i => (h i).component_bound) hm
  have e := le_trans H (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  rw [Nat.cast_mul, mul_comm (n:ℂ), mul_pow, mul_assoc, norm_mul, norm_pow,
    Complex.norm_natCast] at e
  have h1 : length m ^ 2 ≤ 128 * (b : ℝ)^2 * ‖(n : ℂ)^2 * omega z‖ := by
    unfold omega
    linarith [length_bound m hm]
  have hj := length_pos m
  have hp : 0 < ‖(n : ℂ)^2 * omega z‖ := by
    by_contra! bad
    have hf := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 128 * (b:ℝ)^2) bad
    linarith [sq_pos_of_pos hj]
  rw [norm_inv, ← one_div, div_le_div_iff₀ hp (sq_pos_of_pos hj), one_mul]
  exact h1

/-- Full symmetric symbol, including four offset digits. -/
def symbol (n : ℕ) (z : Modes) (i : Fin 3) : ℂ :=
  (digit n (z i)) * (∏ d, digit n (z d) * digit n (-z d))^2 / n

def Chart (n : ℕ) (m : Index) (z : Modes) : Prop :=
  (n = 1 ∧ m = (0,0,0)) ∨ (∀ i, Lift n (idx m i) (z i))

lemma Chart.neg {m : Index} {z : Modes} (h : Chart n m z) :
    Chart n (-m.1,-m.2.1,-m.2.2) (fun i => -z i) := by
  rcases h with ⟨rfl,rfl⟩ | h
  · exact Or.inl (by simp)
  right
  intro i
  have hh : idx (-m.1,-m.2.1,-m.2.2) i = -idx m i := by fin_cases i <;> rfl
  rw [hh]
  exact (h i).neg

def A : ℝ := 30^13

lemma symbol_le (m : Index) (z : Modes) (i : Fin 3) (h : Chart n m z) :
    ‖symbol n z i‖ ≤ A * (W m)^2 / n := by
  rcases h with ⟨rfl,rfl⟩ | h
  · norm_num [symbol, digit, W, w, A]
  have e (j) : ‖digit n (z j) * digit n (-z j)‖ ≤ 30^2 * w (idx m j) := by
    rw [norm_mul]
    refine (mul_le_mul (digit_le (h j)) (digit_le (h j).neg)
      (norm_nonneg _) (by positivity)).trans ?_
    simp only [Int.cast_neg, abs_neg, w, nat_abs]
    exact le_of_eq (by field_simp)
  have g : ‖digit n (z i)‖ ≤ 30 := (digit_le (h i)).trans (by
    rw [div_le_iff₀ (by positivity)]
    linarith [abs_nonneg (idx m i:ℝ)])
  rw [symbol, norm_div, Complex.norm_natCast, norm_mul, norm_pow, Fin.prod_univ_three,
    norm_mul, norm_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e0 : 0 ≤ 30^2 * w (idx m 0) := (norm_nonneg _).trans (e 0)
  have e1 : 0 ≤ 30^2 * w (idx m 1) := (norm_nonneg _).trans (e 1)
  have v := mul_le_mul (mul_le_mul (e 0) (e 1) (norm_nonneg _) e0) (e 2)
    (norm_nonneg _) (mul_nonneg e0 e1)
  refine (mul_le_mul g (pow_le_pow_left₀ (by positivity) v 2) (by positivity)
    (by norm_num)).trans ?_
  simp [idx,W,A]
  exact le_of_eq (by ring)

lemma W_le (m : Index) : W m ^ 2 * W m ^ 2 ≤ W m := by
  have hw (x : ℤ) : 0 < w x ∧ w x ≤ 1 := by
    constructor
    · unfold w; positivity
    · unfold w
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) x.natAbs]
  have h : 0 ≤ W m := by unfold W w; positivity
  have h1 : W m ≤ 1 := by
    have mul1 (x y : ℝ) (hx : 0 ≤ x) (ex : x ≤ 1) (ey : y ≤ 1) : x*y ≤ 1 :=
      (mul_le_of_le_one_right hx ey).trans ex
    exact mul1 _ _ (mul_nonneg (hw _).1.le (hw _).1.le)
      (mul1 _ _ (hw _).1.le (hw _).2 (hw _).2) (hw _).2
  have g : W m ^ 2 ≤ W m := by nlinarith
  exact (mul_le_of_le_one_right (sq_nonneg _) (g.trans h1)).trans g

lemma pair_le (m : Index) (z : Modes) (i : Fin 3) (h : Chart n m z) :
    ‖symbol n z i * symbol n (fun d => -z d) i‖ ≤ A^2 / (n:ℝ)^2 * W m := by
  have e := symbol_le _ _ i h.neg
  simp only [W,w,Int.natAbs_neg] at e
  rw [norm_mul]
  refine (mul_le_mul (symbol_le m z i h) e (norm_nonneg _)
    (by unfold A; positivity)).trans ?_
  change A * W m ^ 2 / ↑n * (A * W m ^ 2 / ↑n) ≤ _
  have f := mul_le_mul_of_nonneg_left (W_le m) (by positivity : 0 ≤ A^2 / (n:ℝ)^2)
  rw [div_mul_div_comm, ← sq, ← sq, mul_pow, div_mul_eq_mul_div]
  rw [← sq, div_mul_eq_mul_div, div_mul_eq_mul_div] at f
  exact f

structure Fiber (n : ℕ) where
  labels : Finset Index
  lifts : Index → Modes
  valid : ∀ m ∈ labels, Chart n m (lifts m)

def pair (f : Fiber n) (m : Index) (i : Fin 3) :=
  symbol n (f.lifts m) i * symbol n (fun d => -f.lifts m d) i

theorem noise_bound (f : Fiber n) (i : Fin 3) :
    ‖∑ m ∈ f.labels, pair f m i‖ ≤ 27 * A^2 / (n:ℝ)^2 := by
  refine (norm_sum_le_of_le f.labels
    (n := fun m => A^2 / (n:ℝ)^2 * W m)
    (fun m hm => pair_le m _ i (f.valid m hm))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (cube _) (by positivity)).trans
    (le_of_eq (by ring))

/-- Estimate the entire contribution prior to the interval, without
multiplying the number of aliases by a bound for an individual term. -/
theorem bare_bound (m : Index) (hm : ∃ i, idx m i ≠ 0) (f : Fiber n) (i : Fin 3)
    (earlier : ∀ j ∈ f.labels, ∀ d, Earlier n b (idx m d) (f.lifts j d)) :
    ‖∑ j ∈ f.labels, pair f j i * (omega (f.lifts j))⁻¹‖ ≤
      27 * A^2 * (128 * (b:ℝ)^2 / length m^2) := by
  have h (j) (hj : j ∈ f.labels) :
      ‖pair f j i * (omega (f.lifts j))⁻¹‖ ≤
      (A^2 * (128 * (b:ℝ)^2 / length m^2)) * W j := by
    have he := earlier_inverse _ _ hm (earlier j hj)
    rw [mul_inv, norm_mul, norm_inv ((n:ℂ)^2), norm_pow, Complex.norm_natCast] at he
    rw [norm_mul]
    have g := mul_le_mul_of_nonneg_right (pair_le j _ i (f.valid j hj))
      (norm_nonneg (omega (f.lifts j))⁻¹)
    have hw : 0 ≤ W j := by unfold W w; positivity
    refine g.trans ?_
    convert mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A^2 * W j) using 1 <;> ring
  refine (norm_sum_le_of_le f.labels h).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (cube _) (by positivity)).trans (le_of_eq (by ring))

lemma geom (d : ℕ) : ∑ j ∈ Finset.range d, ((1:ℝ)/4)^j ≤ 4/3 := by
  have e := geom_sum_mul ((1:ℝ)/4) d
  linarith [show (0:ℝ) ≤ (1/4)^d by positivity]

theorem noises (d : ℕ) (a : ℕ → ℕ) (f : ∀ j, Fiber (a j))
    (ha : ∀ j ∈ Finset.range d, (2:ℝ)^j ≤ a j) (i : Fin 3) :
    ‖∑ j ∈ Finset.range d, ∑ m ∈ (f j).labels, pair (f j) m i‖ ≤ 36 * A^2 := by
  refine (norm_sum_le_of_le (Finset.range d)
    (n := fun j => 27 * A^2 * ((1:ℝ)/4)^j) (fun j hj => ?_)).trans ?_
  · refine (noise_bound _ _).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (ha j hj) 2)).trans ?_
    rw [div_pow, one_pow, div_eq_mul_one_div]
    rw [← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (geom _) (by positivity)).trans (le_of_eq (by ring))

lemma length_le (m : Index) (hb : (2:ℝ) ≤ b)
    (hc : ∀ i, |(idx m i:ℝ)| ≤ (b:ℝ)/2) : length m ≤ 2 * (b:ℝ) := by
  unfold length
  simp only [nat_abs]
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp [idx] at h0 h1 h2
  linarith

theorem covariance (m : Index) (hm : ∃ i, idx m i ≠ 0) (f : Fiber n)
    (earlier : ∀ j ∈ f.labels, ∀ k, Earlier n b (idx m k) (f.lifts j k))
    (hb : (2:ℝ) ≤ b) (hc : ∀ i, |(idx m i:ℝ)| ≤ (b:ℝ)/2)
    (d : ℕ) (a : ℕ → ℕ) (g : ∀ j, Fiber (a j))
    (ha : ∀ j ∈ Finset.range d, (2:ℝ)^j ≤ a j) (τ : ℂ) (i : Fin 3) :
    ‖(∑ j ∈ f.labels, pair f j i * (omega (f.lifts j))⁻¹) +
       τ * ∑ j ∈ Finset.range d, ∑ m ∈ (g j).labels, pair (g j) m i‖ ≤
      (3456 + 144 * ‖τ‖) * A^2 * (b:ℝ)^2 / length m^2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (bare_bound _ hm f i earlier)
    (mul_le_mul_of_nonneg_left (noises d a g ha i) (norm_nonneg _))).trans ?_
  have e := pow_le_pow_left₀ (length_pos m).le (length_le m hb hc) 2
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos (length_pos m)), add_mul,
    div_mul_cancel₀ _ (sq_pos_of_pos (length_pos m)).ne']
  linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ ‖τ‖ * A^2 by positivity)]

end
end YMCS.IntervalSymbol
