import ExteriorMoments
import ExteriorOffset
/-! A common integer fit on the initial interval extends to real lengths
up to twice the exterior degree. Only the last integer moment is used. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {D d m : ℕ} {M z b s : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

def span (r : ℕ) := 2*(r+1)
def amp (r : ℕ) : ℝ := 2*(2*(r:ℝ)+7)^(span r) + 2*(span r:ℝ) + 1

lemma span_eq (r : ℕ) : (span r:ℝ) = 2*degree r := by
  simp [span,degree]

lemma amp_one (r : ℕ) : 1 ≤ amp r := by
  unfold amp
  exact le_add_of_nonneg_left (by positivity)

lemma amp_slope (r : ℕ) : 2*(span r:ℝ) ≤ amp r := by
  unfold amp
  linarith only [show 0 ≤ (2*(r:ℝ)+7)^(span r) by positivity]

lemma end_bound (a : HeatList f X) (hd : 0 < b) (dr : b ≤ r) (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → |f m - (log b + m*z)| ≤ ε) :
    f (span r) - (log b + (span r:ℝ)*z) ≤ amp r * ε := by
  have l := (abs_le.mp (integer_fit a hd he hs h (span r) (by unfold span; omega))).2
  have v := add_one_le_exp (f (span r) - (span r:ℝ)*z-log b)
  rw [exp_sub,exp_log hd] at v
  have u := (le_div_iff₀ hd).mp v
  have j : (2*b+7)^(span r-1) ≤ (2*(r:ℝ)+7)^(span r) :=
    (pow_le_pow_left₀ (by positivity) (show 2*b+7 ≤ 2*(r:ℝ)+7 by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have w : 2*(2*b+7)^(span r-1) ≤ amp r := by
    unfold amp
    linarith [Nat.cast_nonneg (α := ℝ) (span r)]
  apply le_of_mul_le_mul_left _ hd
  linarith only [l,u,mul_le_mul_of_nonneg_right w (mul_nonneg hd.le he)]

lemma real_fit (a : HeatList f X) (hd : 0 < b) (dr : b ≤ r) (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (h : ∀ x ∈ band, |f x - (log b + x*z)| ≤ ε)
    (t : ℝ) (ht : t ∈ Set.Icc 1 (2*degree r)) :
    |f t - (log b + t*z)| ≤ amp r * ε := by
  rw [← span_eq] at ht
  obtain ⟨i,j⟩ := ht
  have e := le_mul_of_one_le_left he (amp_one r)
  rcases le_or_gt t 3 with y|y
  · exact (h _ ⟨i,y⟩).trans e
  have u := end_bound a hd dr he hs (z := z)
    (fun m p q => h _ ⟨by exact_mod_cast p,by exact_mod_cast q⟩)
  have c := heat_convex a
  have v := abs_le.mp (h 1 b1)
  have w := abs_le.mp (h 2 b2)
  have a₁ : (1:ℝ) ∈ Set.Ioi (0:ℝ) := Set.mem_Ioi.mpr one_pos
  rw [abs_le]
  constructor
  · have g := c.secant_mono_aux1 a₁ (show t ∈ Set.Ioi (0:ℝ) from one_pos.trans_le i)
      (show (1:ℝ) < 2 by norm_num) (by linarith)
    have m := mul_le_mul_of_nonneg_left v.2 (show 0 ≤ t-2 by linarith)
    have n := mul_le_mul_of_nonneg_left w.1 (show 0 ≤ t-1 by linarith)
    have r₁ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 2)).trans (amp_slope r)) he
    linarith only [g,m,n,r₁,he]
  rcases j.eq_or_lt with rfl|j
  · exact u
  have g := c.secant_mono_aux1 a₁ (show (span r:ℝ) ∈ Set.Ioi (0:ℝ) from
    (one_pos.trans_le i).trans j) (show 1 < t by linarith) j
  have m := mul_le_mul_of_nonneg_left (v.2.trans e) (sub_nonneg.mpr j.le)
  have n := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr i)
  apply le_of_mul_le_mul_left _ (show 0 < (span r:ℝ)-1 by linarith)
  linarith only [g,m,n]

end Exterior
end YMCS.Five
end
