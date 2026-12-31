import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Three contraction labels in a Gaussian remainder

The hypotheses are pointwise geometric bounds on the summands. This file
does not identify the labeled sum with the integrated Wilson response.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace YMCS.CloverTail

def gap (x y : ℕ) := x-y + (y-x)

lemma gap_comm (x y : ℕ) : gap x y = gap y x := Nat.add_comm _ _

variable {q K : ℝ}

lemma shells (f : ℕ → ℝ) (a : ∀ T : Finset ℕ, ∑ i ∈ T, f i ≤ K)
    (S : Finset ℕ) (w : ℕ) : ∑ i ∈ S, f (gap i w) ≤ K + K := by
  classical
  have b (T : Finset ℕ) (d : Set.InjOn (fun i => gap i w) T) :
      ∑ i ∈ T, f (gap i w) ≤ K := by
    rw [← sum_image d]
    exact a _
  rw [← sum_filter_add_sum_filter_not S (fun i => i ≤ w)]
  apply add_le_add <;> apply b <;> intro x hx y hy e <;>
    simp only [SetLike.mem_coe,mem_filter,gap] at hx hy e <;> omega

def weight (q : ℝ) (y b x : ℕ) := q ^ gap (gap x y) b

def mass (q : ℝ) := 4 * (1-q)⁻¹

lemma weight_sum (p : 0 ≤ q) (h : q < 1) (S : Finset ℕ) (y b : ℕ) :
    ∑ i ∈ S, weight q y b i ≤ mass q := by
  have a (T : Finset ℕ) : ∑ i ∈ T, q^i ≤ (1-q)⁻¹ :=
    ((summable_geometric_of_lt_one p h).sum_le_tsum T (fun i _ => pow_nonneg p i)).trans_eq
      (tsum_geometric_of_lt_one p h)
  refine (shells (fun i => q ^ gap i b) (fun T => shells _ a T b) S y).trans_eq ?_
  unfold mass
  ring

def shifted (q : ℝ) (w d b n a c e : ℕ) :=
  weight q w d a * (weight q w b c * weight q c n e)

abbrev side (q : ℝ) (w : ℕ) := shifted q w 0

theorem side_sum (p : 0 ≤ q) (h : q < 1) (S : Finset ℕ) (w d n : ℕ) (b : ℕ → ℕ) :
    ∑ a ∈ S, ∑ c ∈ S, ∑ e ∈ S, shifted q w d (b a) n a c e ≤ mass q ^ 3 := by
  have m : 0 ≤ mass q := by unfold mass; have := sub_pos.mpr h; positivity
  have z (i j k) : 0 ≤ weight q i j k := pow_nonneg p _
  rw [pow_succ',pow_two]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_sum p h S w d) (mul_nonneg m m))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  simp only [shifted,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (z _ _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_sum p h S w (b a)) m)
  rw [sum_mul]
  exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (weight_sum p h S c n) (z _ _ _)

/-- The four rows of the proposed Wick expansion. The three arguments
    a,c,e denote XY,HX,HY. The test a ≠ k excludes the old XY edge. -/
def omitted (w b n r a c e : ℕ) : Prop :=
  let h := max c e
  let j := max a h
  let i := max (min c e) (min a h)
  let k := min a (min c e)
  (j < w-b ∨ w+b ≤ j) ∨
    i < j-n ∨
    (i = j ∧ k < j-n ∧ a ≠ k) ∨
    (j-n ≤ i ∧ i < j ∧ k < i-r ∧ a ≠ k)

theorem separation {w b n r a c e : ℕ} (d : omitted w b n r a c e) :
    min b (min n r) ≤ gap a w + gap (max c e) w ∨ min b (min n r) ≤ gap e c := by
  have u : gap e c = max c e - min c e := by unfold gap; omega
  rw [u]
  unfold omitted at d
  dsimp only at d
  have b₁ : a ≤ w + gap a w := by unfold gap; omega
  have b₂ : w ≤ a + gap a w := by unfold gap; omega
  have b₃ : max c e ≤ w + gap (max c e) w := by unfold gap; omega
  have b₄ : w ≤ max c e + gap (max c e) w := by unfold gap; omega
  omega

def fee (q : ℝ) (w t a c e : ℕ) :=
  side q w (t - gap a w) 0 a c e + side q w 0 t a c e

lemma fee_nonneg (p : 0 ≤ q) (w t a c e : ℕ) : 0 ≤ fee q w t a c e := by
  unfold fee side shifted weight
  positivity

lemma fee_sum (p : 0 ≤ q) (h : q < 1) (S : Finset ℕ) (w t : ℕ) :
    ∑ a ∈ S, ∑ c ∈ S, ∑ e ∈ S, fee q w t a c e ≤ mass q ^ 3 + mass q ^ 3 := by
  simp only [fee,sum_add_distrib]
  exact add_le_add (side_sum p h S w 0 0 (fun a => t-gap a w)) (side_sum p h S w 0 t (fun _ => 0))

lemma shifted_gap {x y : ℕ} (h : y ≤ x) : gap x y = x-y := by unfold gap; omega

lemma one_side (p : 0 ≤ q) (h : q < 1) (w t a c e : ℕ)
    (d : t ≤ gap a w + gap c w ∨ t ≤ gap e c) :
    q^(2 * gap a w + gap c w + gap e c) ≤ q^t * fee q w t a c e := by
  have z (b n) : 0 ≤ side q w b n a c e := by unfold side shifted weight; positivity
  unfold fee
  rw [mul_add]
  rcases d with u|u
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (pow_nonneg p _) (z _ _))
    unfold side shifted weight
    simp only [← pow_add]
    apply pow_le_pow_of_le_one p h.le
    rw [shifted_gap (show t-gap a w ≤ gap c w by omega)]
    simp only [shifted_gap (Nat.zero_le _),Nat.sub_zero]
    omega
  · refine le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg p _) (z _ _)) ?_
    unfold side shifted weight
    simp only [← pow_add]
    apply pow_le_pow_of_le_one p h.le
    rw [shifted_gap u]
    simp only [shifted_gap (Nat.zero_le _),Nat.sub_zero]
    omega

def exponent (w a c e : ℕ) := 2 * gap a w + gap (max c e) w + gap e c

theorem two_sides (p : 0 ≤ q) (h : q < 1) {w b n r a c e : ℕ}
    (d : omitted w b n r a c e) :
    let t := min b (min n r)
    q^(exponent w a c e) ≤ q^t * (fee q w t a c e + fee q w t a e c) := by
  have k := separation d
  dsimp only
  rw [mul_add,exponent]
  rcases le_total e c with s|s
  · rw [max_eq_left s] at k ⊢
    exact le_add_of_le_of_nonneg (one_side p h _ _ _ _ _ k)
      (mul_nonneg (pow_nonneg p _) (fee_nonneg p _ _ _ _ _))
  · rw [max_eq_right s,gap_comm e c] at k ⊢
    exact le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg p _) (fee_nonneg p _ _ _ _ _))
      (one_side p h _ _ _ _ _ k)

def edgeFee (q : ℝ) (w u a c e : ℕ) :=
  shifted q w u 0 0 a c e + shifted q w 0 u 0 a c e

lemma edgeFee_sum (p : 0 ≤ q) (h : q < 1) (S : Finset ℕ) (w u : ℕ) :
    ∑ a ∈ S, ∑ c ∈ S, ∑ e ∈ S, edgeFee q w u a c e ≤ mass q ^ 3 + mass q ^ 3 := by
  simp only [edgeFee,sum_add_distrib]
  exact add_le_add (side_sum p h S w u 0 (fun _ => 0)) (side_sum p h S w 0 0 (fun _ => u))

def endExponent (w u a c e : ℕ) :=
  (if a = w+u then 0 else gap a w) +
  (if a = w+u then gap (max c e) w else 0) + gap e c

lemma end_side (p : 0 ≤ q) (w u a c e : ℕ) (d : max a c = w+u) :
    q ^ ((if a = w+u then 0 else gap a w) + (if a = w+u then gap c w else 0) + gap e c) ≤
      edgeFee q w u a c e := by
  have z (b n) : 0 ≤ shifted q w b n 0 a c e := by unfold shifted weight; positivity
  have x : gap (w+u) w = u := by unfold gap; omega
  have y : gap u u = 0 := by unfold gap; omega
  unfold edgeFee
  by_cases i : a = w+u
  · refine le_add_of_le_of_nonneg ?_ (z _ _)
    subst a
    simp only [shifted,weight,if_true,x,y,shifted_gap (Nat.zero_le _),
      Nat.sub_zero,← pow_add,add_assoc,le_refl]
  · have j : c = w+u := by omega
    subst c
    refine le_add_of_nonneg_of_le (z _ _) ?_
    simp only [shifted,weight,if_neg i,x,y,shifted_gap (Nat.zero_le _),
      Nat.sub_zero,← pow_add,add_assoc,le_refl]

lemma end_two (p : 0 ≤ q) {w u a c e : ℕ} (d : max a (max c e) = w+u) :
    q^endExponent w u a c e ≤ edgeFee q w u a c e + edgeFee q w u a e c := by
  have z (c e) : 0 ≤ edgeFee q w u a c e := by unfold edgeFee shifted weight; positivity
  unfold endExponent
  rcases le_total e c with s|s
  · rw [max_eq_left s] at d ⊢
    exact le_add_of_le_of_nonneg (end_side p _ _ _ _ _ d) (z _ _)
  · rw [max_eq_right s] at d ⊢
    rw [gap_comm e c]
    exact le_add_of_nonneg_of_le (z _ _) (end_side p _ _ _ _ _ d)

lemma twice {S : Finset ℕ} {f : ℕ → ℕ → ℕ → ℝ}
    (b : ∑ a ∈ S, ∑ c ∈ S, ∑ e ∈ S, f a c e ≤ mass q ^ 3 + mass q ^ 3) :
    ∑ a ∈ S, ∑ c ∈ S, ∑ e ∈ S, (f a c e + f a e c) ≤ 4 * mass q ^ 3 := by
  have k (a : ℕ) : ∑ c ∈ S, ∑ e ∈ S, f a e c = ∑ c ∈ S, ∑ e ∈ S, f a c e :=
    sum_comm
  simp only [sum_add_distrib,k]
  linarith only [b]

/-- A finite geometric majorant for the four rows, uniform in the total number
    of labels. W is zero off the omitted set. B includes the terminal factor,
    typically a fixed stopping-grid constant times ℓ^(-2u). -/
theorem scale_sum {A B : ℝ} (p : 0 ≤ q) (h : q < 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (w b n r u : ℕ) (S : Finset ℕ) (W : ℕ → ℕ → ℕ → ℝ)
    (support : ∀ a ∈ S, ∀ c ∈ S, ∀ e ∈ S, W a c e ≠ 0 → omitted w b n r a c e)
    (high : ∀ a ∈ S, ∀ c ∈ S, ∀ e ∈ S, max a (max c e) ≠ w+u →
      |W a c e| ≤ A * q^exponent w a c e)
    (last : ∀ a ∈ S, ∀ c ∈ S, ∀ e ∈ S, max a (max c e) = w+u →
      |W a c e| ≤ B * q^endExponent w u a c e) :
    ∑ a ∈ S, ∑ c ∈ S, ∑ e ∈ S, |W a c e| ≤
      (A * (q^b + q^n + q^r) + B) * (4 * mass q ^ 3) := by
  let t := min b (min n r)
  have m : q^t ≤ q^b + q^n + q^r := by
    have x := pow_nonneg p b
    have y := pow_nonneg p n
    have z := pow_nonneg p r
    have d : t = b ∨ t = n ∨ t = r := by unfold t; omega
    rcases d with d|d|d <;> rw [d] <;> linarith
  have bound (a : ℕ) (da : a ∈ S) (c : ℕ) (dc : c ∈ S) (e : ℕ) (de : e ∈ S) :
      |W a c e| ≤ A * q^t * (fee q w t a c e + fee q w t a e c) +
        B * (edgeFee q w u a c e + edgeFee q w u a e c) := by
    have i (c e) : 0 ≤ edgeFee q w u a c e := by unfold edgeFee shifted weight; positivity
    have j := mul_nonneg (mul_nonneg ha (pow_nonneg p t))
      (add_nonneg (fee_nonneg p w t a c e) (fee_nonneg p w t a e c))
    by_cases d : max a (max c e) = w+u
    · exact le_add_of_nonneg_of_le j
        ((last a da c dc e de d).trans (mul_le_mul_of_nonneg_left (end_two p d) hb))
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hb (add_nonneg (i _ _) (i _ _)))
    by_cases y : W a c e = 0
    · rw [y,abs_zero]; exact j
    rw [mul_assoc]
    exact (high a da c dc e de d).trans (mul_le_mul_of_nonneg_left
      (two_sides p h (support a da c dc e de y)) ha)
  refine (sum_le_sum fun a da => sum_le_sum fun c dc =>
    sum_le_sum (fun e de => bound a da c dc e de)).trans ?_
  simp only [sum_add_distrib,← mul_sum]
  have hf := mul_le_mul_of_nonneg_left (twice (fee_sum p h S w t)) (mul_nonneg ha (pow_nonneg p t))
  have he := mul_le_mul_of_nonneg_left (twice (edgeFee_sum p h S w u)) hb
  simp only [sum_add_distrib] at hf he
  rw [add_mul]
  have v : 0 ≤ mass q := by unfold mass; have := sub_pos.mpr h; positivity
  exact add_le_add (hf.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left m ha) (by positivity))) he

#print axioms separation
#print axioms two_sides
#print axioms scale_sum
end YMCS.CloverTail
end
