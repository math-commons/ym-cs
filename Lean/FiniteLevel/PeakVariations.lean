import PeakVariation
/-!
# Two amplitudes turn a one-sided quartic comparison into approximate stability
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Peak

variable {x y z w t u K : ℝ}

def action (x y z w t : ℝ) := 2*t*x + t^2*y + 2*t^3*z + t^4*w

theorem slope (a : 0 < t) (b : t ≤ 1) (p : 0 ≤ K)
    (j : |y| ≤ K) (k : |z| ≤ K) (l : w ≤ K)
    (e : -K*t^2 ≤ action x y z w t) (f : -K*t^2 ≤ action x y z w (-t)) :
    |x| ≤ 3*K*t := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mp j).2 (sq_nonneg t)
  have m := mul_le_mul_of_nonneg_left (abs_le.mp k).2 (by positivity : 0 ≤ t^3)
  have n := mul_le_mul_of_nonneg_left (abs_le.mp k).1 (by positivity : 0 ≤ t^3)
  have s := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ t^4)
  have r := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one a.le b (show (2:ℕ) ≤ 3 by decide)) p
  have q := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one a.le b (show (2:ℕ) ≤ 4 by decide)) p
  unfold action at e f
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ a <;>
    linarith only [h,m,n,s,r,q,e,f,mul_nonneg p (sq_nonneg t)]

theorem stability (a : 0 < t) (l : w ≤ K)
    (e : -K*t^4 ≤ action x y z w t) (f : -K*t^4 ≤ action x y z w (-t)) :
    -(2*K*t^2) ≤ y := by
  have s := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ t^4)
  unfold action at e f
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos a)
  linarith only [s,e,f]

theorem test (a : 0 < t) (b : t ≤ 1) (p : 0 ≤ K)
    (j : |y| ≤ K) (k : |z| ≤ K) (l : w ≤ K)
    (h : ∀ u, |u| ≤ 1 → -K*t^32 ≤ action x y z w u) :
    |x| ≤ 3*K*t^16 ∧ -(2*K*t^16) ≤ y := by
  have e (n : ℕ) : |t^n| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ a.le b
  constructor
  · apply slope (pow_pos a _) (pow_le_one₀ a.le b) p j k l
    · rw [← pow_mul]
      exact h _ (e _)
    rw [← pow_mul]
    exact h _ (by rw [abs_neg];exact e _)
  rw [show t^16=(t^8)^2 by ring]
  apply stability (pow_pos a _) l
  · rw [← pow_mul]
    exact h _ (e _)
  rw [← pow_mul]
  exact h _ (by rw [abs_neg];exact e _)

#print axioms slope
#print axioms stability
#print axioms test

end YMCS.Peak
