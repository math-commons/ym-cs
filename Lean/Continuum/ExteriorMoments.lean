import ExteriorCurvature
/-! A slope-adjusted three-point fit controls all positive integer moments.
Only the measured positive real trace enters the constants. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {w : ℕ → ℝ} {s : Finset ℕ} {i m : ℕ}

variable {X : ℕ → ℝ} {f : ℝ → ℝ} {d z : ℝ}

lemma exp_close (hd : 0 < d) (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (h : |x-log d| ≤ ε) : |exp x - d| ≤ 2*d*ε := by
  have t := abs_le.mp h
  have b := exp_le_exp.mpr t.2
  have u := b.trans (exp_estimate he hs)
  have l := add_one_le_exp (x-log d)
  rw [exp_sub,exp_log hd] at u l
  have v := (div_le_iff₀ hd).mp u
  have w := (le_div_iff₀ hd).mp (show 1-ε ≤ exp x/d by linarith)
  rw [abs_le]
  constructor <;> nlinarith only [v,w,mul_nonneg hd.le he]

lemma adjusted (a : HeatList f X) (z : ℝ) (m : ℕ) (hm : 0 < m) :
    HasSum (fun i => (X i / exp z)^m) (exp (f m - m*z)) := by
  have v := a.2.2 m (by exact_mod_cast hm)
  simp only [rpow_natCast] at v
  simp only [div_pow,exp_sub,exp_nat_mul]
  exact v.div_const _

theorem integer_fit (a : HeatList f X) (hd : 0 < d) (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → |f m - (log d + m*z)| ≤ ε)
    (m : ℕ) (hm : 0 < m) :
    |exp (f m - m*z) - d| ≤ (2*d+7)^(m-1) * (2*d*ε) := by
  have b (i : ℕ) (p : 1 ≤ i) (q : i ≤ 3) :
      |exp (f i - i*z) - d| ≤ 2*d*ε := by
    apply exp_close hd he hs
    rw [show f i - i*z - log d = f i - (log d + i*z) by ring]
    exact h i p q
  have u : exp (f (1:ℕ) - (↑(1:ℕ):ℝ)*z) ≤ 2*d := by
    nlinarith [(abs_le.mp (b 1 le_rfl (by decide))).2]
  have e := moment_spread (P := fun i : ℕ => exp (f i - i*z))
    (fun i j => adjusted a z i j) (fun i => div_nonneg (a.1 i) (exp_pos _).le)
    u (by positivity) (by positivity) b (m-1)
  simpa only [Nat.sub_add_cancel hm] using e.1

end Exterior
end YMCS.Five
end
