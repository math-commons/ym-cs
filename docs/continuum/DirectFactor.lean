import ScaleRatios
/-!
# The direct covariance between clovers, including the leaf displacements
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

variable {l : ℕ+} {a w : ℕ} {A c : ℝ} {F : Kernel N}

def direct (A c : ℝ) := A * exp (4*c) * envelope c
lemma direct_pos (ha : 0 < A) (hc : 0 < c) : 0 < direct A c :=
  mul_pos (mul_pos ha (exp_pos _)) (envelope_pos hc)

lemma direct_large {r s d : ℝ} (hc : 0 < c) (hs : 1 ≤ s) (hr : 0 < r)
    (h : r ≤ d+4) :
    (r/s)^4 * exp (-c*(d/s)) ≤ exp (4*c) * envelope c := by
  have sp : 0 < s := by linarith
  have z : 0 ≤ r/s := by positivity
  have g : -c*(d/s) ≤ 4*c + -c*(r/s) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h hc.le]
  have k := polynomial hc z
  have e : exp (-(c/2)*(r/s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) z)
  calc
    _ ≤ (1+r/s)^4 * exp (4*c + -c*(r/s)) := by gcongr; linarith
    _ = exp (4*c) * (exp (-c*(r/s)) * (1+r/s)^4) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (k.trans
      (mul_le_of_le_one_right (envelope_pos hc).le e)) (exp_pos _).le

lemma direct_small {r s d : ℝ} (hc : 0 < c) (hs : 1 ≤ s) (hr : 0 < r)
    (hd : 0 ≤ d) (h : r ≤ s) :
    (r/s)^3 * exp (-c*(d/s)) ≤ exp (4*c) * envelope c * (r/s) := by
  have sp : 0 < s := by linarith
  have z : 0 ≤ r/s := by positivity
  have b : r/s ≤ 1 := (div_le_one sp).mpr h
  have e : exp (-c*(d/s)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have a : 1 ≤ envelope c := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have t : 1 ≤ exp (4*c) := Real.one_le_exp_iff.mpr (by positivity)
  exact (mul_le_of_le_one_right (by positivity) e).trans
    ((pow_le_of_le_one z b (by decide : 3 ≠ 0)).trans
      (le_mul_of_one_le_left z (one_le_mul_of_one_le_of_one_le t a)))

theorem direct_bound (ha : 0 < A) (hc : 0 < c) (f : Cov A c (len l a) F)
    (x y : Face N) (h : len l w ≤ sep (feet x) (feet y) + 4) :
    len l w ^ 3 * |F x y| ≤ direct A c * rate l ^ (2 * gap a w) := by
  let R := len l w
  let s := len l a
  let D := sep (feet x) (feet y)
  have hp : 0 < s := len_pos l a
  have rp : 0 < R := len_pos l w
  have q : R^3 * |F x y| ≤ A * ((R/s)^3 * exp (-c*(D/s))) := by
    refine (mul_le_mul_of_nonneg_left (f.decay x y) (show 0 ≤ R^3 by positivity)).trans_eq ?_
    change R^3 * (A/s^3 * exp (-c*(D/s))) = _
    ring
  refine q.trans ?_
  rw [direct,mul_assoc A,mul_assoc A]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rcases le_total a w with j|j
  · rw [direct_ratio l j]
    change _ ≤ exp (4*c) * envelope c * (s/R)
    have k := direct_large hc (len_one l a) rp h
    calc
      _ = ((R/s)^4 * exp (-c*(D/s))) * (s/R) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right k (by positivity)
  · rw [gap_comm a w,direct_ratio l j]
    exact direct_small hc (len_one _ _) rp (nonneg _ _) (len_mono l j)

#print axioms direct_bound

end YMCS.CloverTail.Spatial
end
