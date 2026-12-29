import TerminalConstants
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
variable {p : Budget} {K J H L v : ℝ} {U : Field M}
variable {ζ : ℂ}

variable {a : ℝ} {e : Local Y B p.v p.L p.K}

/-- One terminal inverse-coupling threshold works simultaneously for
every bounded count, all prefixes and all allowed loss budgets. -/
theorem alignment_threshold (n : ℝ) (b : 0 ≤ A) (u : 0 < a) (s : 0 < S) :
    ∀ᶠ B : ℝ in atTop, ∀ {M : Shape} {Y : Laws M} {p : Budget} {ζ : ℂ}
      {e : Local Y B p.v p.L p.K}, count M ≤ n → p.large B →
      Constants e S A a → Sector ζ Y S → Alignment p e ζ S := by
  filter_upwards [log_threshold (6*A+2*log 32) u,eventually_ge_atTop (48*n/S)]
    with B k v
  intro M Y p ζ e m h y i
  have t := headroom e.laws.scale b k y.prices.1 y.cost.1 y.prices.2 y.cost.2
  exact ⟨i,(mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 48)).trans
    ((div_le_iff₀ s).mp v),half_lost h,t.1,t.2⟩

theorem Alignment.calibrate (h : Alignment p e ζ S) (r : Grid p W X Y B) :
    0 < ‖W.trace‖ ∧ log (W.scale Y/‖W.trace‖) ≤ log 8 + e.penalty S := by
  have z := h.lower r
  have u := Laws.scale_pos r.positive Y
  have q : 0 < ‖W.trace‖ := (by positivity : 0 < W.scale Y * exp (-(e.penalty S)) / 8).trans_le z
  have t := log_le_log (by positivity : 0 < W.scale Y * exp (-(e.penalty S)) / 8) z
  rw [log_div (mul_pos u (exp_pos _)).ne' (by norm_num),
    log_mul u.ne' (exp_pos _).ne',log_exp] at t
  rw [log_div u.ne' q.ne']
  exact ⟨q,by linarith only [t]⟩

end
end YMCS.Torus.Vacuum.Forest
