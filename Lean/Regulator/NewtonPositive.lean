import NewtonReal
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}
variable {X Y H : ℝ}
variable {U : Family}

open Bridge.Chart ObservationGrid
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Slice.Continuation.Combined.Axial RegularCover
variable {l : ℕ+} {K : ℤ} {X₀ Y₀ Z : ℕ} {M : Shape}
variable {τ γ D V : ℝ} {p : Setup l τ K} {cen : ℝ → ℕ → Vacuum.Forest.LawIndex → ℂ}
variable {w₀ : ℝ → ℕ → ℝ}

lemma restores_real (e : |exp x-y| ≤ ε) (b : |x| ≤ B) (q : ε * exp B ≤ 1/2) :
    Adjacent (2*(ε*exp B)) (y:ℂ) (Complex.exp (x:ℂ)) := by
  have c : ‖1-(y:ℂ)/Complex.exp (x:ℂ)‖ ≤ ε*exp B := by
    rw [← Complex.ofReal_exp,← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    rw [show 1-y/exp x = (exp x-y)/exp x by field_simp,abs_div,abs_of_pos (exp_pos _),
      div_eq_mul_inv,← exp_neg]
    exact mul_le_mul e (exp_le_exp.mpr ((neg_le_abs x).trans b)) (exp_pos _).le
      ((abs_nonneg _).trans e)
  obtain ⟨u,f,v⟩ := Adjacent.from_one c q
  exact ⟨u,f,by rw [one_mul] at v; rw [(div_eq_iff (Complex.exp_ne_zero _)).mp v,mul_comm]⟩

lemma cost_real (a : 0 < c) (B : ℝ) :
    ∀ᶠ F : ℝ in atTop, exp (-(c*F)) * exp B ≤ 1/2 ∧
      2 * (exp (-(c*F)) * exp B) ≤ exp (-(c/2*F)) := by
  filter_upwards [reduce_rate a B,eventually_gt_atTop (0:ℝ)] with F h e
  have b := exp_le_one_iff.mpr (show -(c/2*F) ≤ 0 by linarith only [mul_pos a e])
  constructor <;> linarith only [h,b]

end
end YMCS.Torus.ShortTrace
