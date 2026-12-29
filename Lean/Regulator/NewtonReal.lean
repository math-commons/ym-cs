import NewtonHeat
import UnitIntegral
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

lemma read_real {z : ℂ} (h : Adjacent ε z (Complex.exp (x:ℂ))) (a : ε ≤ 1)
    (b : x ≤ B) : |exp x-z.re| ≤ exp B*(2*ε) := by
  obtain ⟨u,g,e⟩ := h
  have t := Complex.norm_exp_sub_one_le (g.trans a)
  have v : |exp x-z.re| ≤ ‖z-Complex.exp (x:ℂ)‖ := by
    rw [abs_sub_comm,← Complex.ofReal_re (exp x),Complex.ofReal_exp,← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  apply v.trans
  rw [e,show Complex.exp (x:ℂ)*Complex.exp u-Complex.exp x =
    Complex.exp (x:ℂ)*(Complex.exp u-1) by ring,norm_mul,Complex.norm_exp,Complex.ofReal_re]
  exact mul_le_mul (exp_le_exp.mpr b) (by linarith only [g,t])
    (norm_nonneg _) (exp_pos _).le

lemma reduce_rate (a : 0 < c) (B : ℝ) : ∀ᶠ F : ℝ in atTop,
    exp B * (2*exp (-(c*F))) ≤ exp (-(c/2*F)) := by
  filter_upwards [eventually_ge_atTop ((2*(B+log 2))/c)] with F h
  nth_rw 1 [← exp_log (by norm_num : (0:ℝ)<2)]
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [(div_le_iff₀ a).mp h]

end
end YMCS.Torus.ShortTrace
