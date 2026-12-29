import StripHolder
set_option autoImplicit false
open Real Finset Filter
namespace YMCS.StripPrice
noncomputable section

variable {I J : Type} {z : I → ℝ} {p q r s a b x y n : ℝ}

/-- Log convexity in the length. Endpoints need only be available
at actual transfer lengths. -/
theorem NormAt.between (u : NormAt z p x) (v : NormAt z q y) (m : NormAt z r a)
    (w : ℝ) (h : 0 ≤ w) (g : w ≤ 1) (e : r = w*p+(1-w)*q) (hr : 0 < r) :
    r*a ≤ w*(p*x)+(1-w)*(q*y) := by
  rw [← le_div_iff₀' hr]
  refine m.le hr ?_
  intro F
  have id (i : I) :
      r*(z i - (w*(p*x)+(1-w)*(q*y))/r) =
        w*(p*(z i-x))+(1-w)*(q*(z i-y)) := by
    rw [mul_sub,mul_div_cancel₀ _ hr.ne',e]
    ring
  simp_rw [id]
  refine (sum_le_sum (s := F) (fun i _ => exp_weight h g _ _)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (u.unit F) h,
    mul_le_mul_of_nonneg_left (v.unit F) (sub_nonneg.mpr g)]

theorem NormAt.secant (u : NormAt z 1 x) (v : NormAt z s y) (m : NormAt z q a)
    (h : 2 ≤ q) (g : q ≤ s) :
    (s-1)*q*a ≤ (s-q)*x + (q-1)*s*y := by
  have e : 0 < s-1 := by linarith
  let w := (s-q)/(s-1)
  have t : q = w*1+(1-w)*s := by unfold w; field_simp; ring
  have k := u.between v m w (div_nonneg (sub_nonneg.mpr g) e.le)
    ((div_le_one e).mpr (by linarith)) t (by linarith)
  have rw₀ : (s-1)*w = s-q := mul_div_cancel₀ _ e.ne'
  have rw₁ : (s-1)*(1-w) = q-1 := by linarith only [rw₀]
  have l := mul_le_mul_of_nonneg_left k e.le
  rw [mul_add,← mul_assoc (s-1) w,rw₀,← mul_assoc (s-1) (1-w),rw₁] at l
  linarith only [l]

/-- Lengths are in cell units. Only lattice lengths are included.
Coordinates can be permuted provided the original law allows it. -/
structure ThermalGrid (n : ℝ) where
  allowed : ℝ → Prop
  one : allowed 1
  two : allowed 2
  pressure : ℝ → ℝ → ℝ → ℝ
  swap : ∀ s a b, allowed s → allowed a → allowed b →
    pressure s a b = pressure a s b
  cycle : ∀ s a b, allowed s → allowed a → allowed b →
    pressure s a b = pressure b s a
  I : ℝ → ℝ → Type
  logs : ∀ a b, I a b → ℝ
  spectrum : ∀ s a b, allowed s → allowed a → allowed b →
    NormAt (logs a b) s (a*b*pressure s a b)
  heat : n = 8*(pressure 1 2 2 - pressure 2 2 2)

end
end YMCS.StripPrice
