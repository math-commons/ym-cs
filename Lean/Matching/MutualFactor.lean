import ScaleRatios
/-!
# Geometric price of the pair of legs meeting the Wilson kernel
-/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical Matrix
namespace YMCS.CloverTail.Spatial
open Convolution
open YMCS.Torus
open YMCS.AnalyticHistory.Powers (Face feet)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.Ward.Path (offset locate)
variable {N : Shape}

variable {l : ℕ+} {a w i j : ℕ} {A B c : ℝ} {C D K : Kernel N}

def indirect (A B c : ℝ) := 5^order * both A B c
lemma mutual_pos (ha : 0 < A) (hc : 0 < c) (hb : 0 < B) : 0 < indirect A B c :=
  mul_pos (by positivity) (both_pos ha hc hb)

lemma ratio_weight {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    r^2 * √s ≤ (max r t)^order *
      ((if r ≤ t then √r / √t * (√s / √t) else √t / √r * (√s / √t))) := by
  split_ifs with h
  · rw [max_eq_right h,order_eq ht]
    have a := Real.sqrt_le_sqrt h
    have p := Real.sqrt_pos.mpr ht
    have b := pow_le_pow_left₀ (Real.sqrt_nonneg r) a 3
    have e : r^2 ≤ t * √t * √r := by
      have z := mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg r)
      rw [pow_succ _ 2,pow_succ _ 2,Real.sq_sqrt hr.le,Real.sq_sqrt ht.le] at z
      nlinarith [show r * √r * √r = r^2 by rw [mul_assoc,Real.mul_self_sqrt hr.le]; ring]
    refine (mul_le_mul_of_nonneg_right e (Real.sqrt_nonneg s)).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt ht.le]
  · rw [max_eq_left (le_of_not_ge h),order_eq hr]
    have := Real.sqrt_pos.mpr ht
    have := Real.sqrt_pos.mpr hr
    exact le_of_eq (by field_simp)

lemma weighted_ratio (l : ℕ+) (ij : i ≤ j) (w : ℕ) :
    len l w ^ 2 * √(len l i) ≤ (max (len l w) (len l j))^order *
        rate l ^ (gap j w + gap j i) := by
  rw [mutual_ratio l ij]
  have a := ratio_weight (len_pos l i) (len_pos l j) (len_pos l w)
  split_ifs with h
  · rwa [if_pos (len_mono l h)] at a
  · by_cases d : len l w ≤ len l j
    · have b := le_antisymm d (len_mono l (le_of_not_ge h))
      rw [if_pos d,b] at a
      rwa [b]
    · rwa [if_neg d] at a

theorem mutual_ordered (ha : 0 < A) (hc : 0 < c) (hb : 0 < B)
    (u : Cov A c (len l i) C) (v : Cov A c (len l j) D) (k : Regular B K)
    (x y : Face N) (ij : i ≤ j) (h : len l w ≤ sep (feet x) (feet y) + 4) :
    len l w ^ 2 * |(C*K*D) x y| ≤ indirect A B c * rate l ^ (gap j w + gap j i) := by
  have st : l.val^i ≤ l.val^j := Nat.pow_le_pow_right l.property ij
  have z (a : ℕ) : (↑(l.val^a) : ℝ) = len l a := by simp [len]
  have m := two_legs (s:=l.val^i) (t:=l.val^j) ha hc hb (pow_pos l.property _) st
    (by rwa [z]) (by rwa [z]) k x y
  rw [z,z] at m
  let d := sep (feet x) (feet y)
  let p := max (len l w) (len l j)
  have dn : 0 ≤ d := nonneg _ _
  have z₀ : 0 < p := lt_of_lt_of_le (len_pos _ _) (le_max_left _ _)
  have up : p ≤ 5 * (len l j + d) := max_le (by linarith [len_one l j,(show len l w ≤ d+4 from h)])
    (by linarith [len_one l j])
  have e := Real.rpow_le_rpow z₀.le up order_pos.le
  rw [Real.mul_rpow (by norm_num) (by linarith [len_one l j])] at e
  have a : p^order * |(C*K*D) x y| ≤ indirect A B c * √(len l i) := by
    refine (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans ?_
    rw [mul_assoc (5^order),indirect,mul_assoc (5^order) (both A B c)]
    exact mul_le_mul_of_nonneg_left m (by positivity)
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos z₀ order)
  calc
    _ = len l w ^ 2 * (p^order * |(C*K*D) x y|) := by ring
    _ ≤ len l w ^ 2 * (indirect A B c * √(len l i)) :=
      mul_le_mul_of_nonneg_left a (by positivity)
    _ = indirect A B c * (len l w ^ 2 * √(len l i)) := by ring
    _ ≤ _ := by
      rw [mul_left_comm (p^order)]
      exact mul_le_mul_of_nonneg_left (weighted_ratio l ij w) (mutual_pos ha hc hb).le

theorem mutual_bound (ha : 0 < A) (hc : 0 < c) (hb : 0 < B)
    (u : Cov A c (len l i) C) (v : Cov A c (len l j) D) (k : Regular B K)
    (sym : Kᵀ = K) (x y : Face N) (h : len l w ≤ sep (feet x) (feet y) + 4) :
    len l w ^ 2 * |(C*K*D) x y| ≤ indirect A B c * rate l ^ (gap (max i j) w + gap j i) := by
  rcases le_total i j with e|e
  · rw [max_eq_right e]
    exact mutual_ordered ha hc hb u v k x y e h
  · have z : (C*K*D) x y = (D*K*C) y x := by
      change (C*K*D)ᵀ y x = _
      rw [Matrix.transpose_mul,Matrix.transpose_mul,u.sym,v.sym,sym,Matrix.mul_assoc]
    rw [z,max_eq_left e,gap_comm j i]
    rw [Spatial.symm] at h
    exact mutual_ordered ha hc hb v u k y x e h

#print axioms weighted_ratio
#print axioms mutual_bound

end YMCS.CloverTail.Spatial
end
