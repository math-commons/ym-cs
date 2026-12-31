import JetScaleFactor
/-!
# Localizing the scale sum to a finite interval about unit separation

Within the interval a ≤ x ≤ 1/a the number of scales is logarithmic
in 1/a. The sum outside gains one factor a at every positive degree
with at least two powers of x.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Classical
namespace YMCS.Curvature.Scales
variable {J : ℕ} {x : ℕ → ℝ} {c a : ℝ}

def band (J : ℕ) (x : ℕ → ℝ) (a : ℝ) :=
  univ.filter (fun i : Fin J => a ≤ x i ∧ a * x i ≤ 1)

def outsidePrice (c : ℝ) (n : ℕ) := reserve c n + reserve c (n+2)

theorem outside (h : Cascade J x) (hc : 0 < c) (ha : 0 ≤ a) (n : ℕ) :
    (∑ i ∈ (band J x a)ᶜ, x i ^ (n+2) * exp (-(c*x i))) ≤ a * outsidePrice c n := by
  have b i : 0 ≤ x (i:Fin J) := h.nn i i.isLt.le
  let f (p : ℕ) (i : Fin J) := x i ^ (p+1) * exp (-(c*x i))
  have nn (p i) : 0 ≤ f p i := mul_nonneg (pow_nonneg (b i) _) (exp_pos _).le
  have w : (∑ i ∈ (band J x a)ᶜ, a * (f n i + f (n+2) i)) ≤ a * outsidePrice c n := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg ha (add_nonneg (nn _ i) (nn _ i))).trans ?_
    rw [← mul_sum,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (fin_scales h hc n)
      (fin_scales h hc (n+2))) ha
  refine le_trans (sum_le_sum fun i hi => ?_) w
  have hx := b i
  have u : ¬(a ≤ x i ∧ a * x i ≤ 1) := by simpa [band] using hi
  rw [mul_add]
  rcases lt_or_ge (x i) a with d|d
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg ha (nn _ i))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right d.le (nn n i))
    unfold f
    ring
  refine le_add_of_nonneg_of_le (mul_nonneg ha (nn _ i)) ?_
  have r := le_of_lt (lt_of_not_ge fun p => u ⟨d,p⟩)
  refine (le_mul_of_one_le_left (by positivity) r).trans_eq ?_
  unfold f
  ring

theorem spread (h : Cascade J x) (i n : ℕ) (t : i+n ≤ J) :
    2^n * x (i+n) ≤ x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h.gap (i+n) (by omega))
      (by positivity : (0:ℝ) ≤ 2^n)).trans (ih (by omega))

theorem band_card (h : Cascade J x) (ha : 0 < a) (N : ℕ) (cut : 1 < 2^N * a^2) :
    (band J x a).card ≤ N := by
  rcases (band J x a).eq_empty_or_nonempty with z|ne
  · simp [z]
  let i := (band J x a).min' ne
  have hi : i ∈ band J x a := min'_mem _ ne
  have low (j : Fin J) (hj : j ∈ band J x a) : i.val ≤ j.val := min'_le _ _ hj
  apply card_le_card_of_injOn (fun j : Fin J => j.val-i.val) (t:=range N) _ _
    |>.trans (card_range N).le
  · intro j hj
    refine mem_range.mpr (lt_of_not_ge fun d => ?_)
    have le := low j hj
    have s := spread h i (j.val-i.val) (by omega)
    rw [Nat.add_sub_of_le le] at s
    have u := (mem_filter.mp hj).2.1
    have q := (mem_filter.mp hi).2.2
    apply not_le_of_gt cut
    have e := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) d) u ha.le
      (by positivity)
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left (e.trans s) ha.le).trans q)
  intro j hj k hk e
  have := low j hj
  have := low k hk
  apply Fin.ext
  dsimp only at e
  omega

#print axioms outside
#print axioms band_card
end YMCS.Curvature.Scales
end
