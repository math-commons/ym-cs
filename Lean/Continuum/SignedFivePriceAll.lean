import SignedFiveRatio
/-! A single power estimate for every arrangement of a fixed number of marks. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

variable {l c : ℝ}

lemma price_drop (p : 0 < l) (d : 0 < c) (w : 0 < n) (B : ℝ) (j : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ v : ℝ, c * MarkFlow.radius (β/l) ≤ v →
      n * jointPrice n B β v ≤ (4/β)^j := by
  let H := (n:ℝ) * 4^n
  have t : 0 < H := by unfold H; positivity
  let K := |Real.log H + n*B|
  have g : 0 ≤ K := abs_nonneg _
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ)),radius_large p (div_pos d (by positivity : 0 < (n:ℝ)))
      (K+j)] with β b e h v a
  have y : c / n * MarkFlow.radius (β/l) ≤ v/n := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right a (by positivity)
  have z : (K+j)*Real.log β ≤ β*(v/n)/16 := h.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left y b.le) (by norm_num))
  rw [jointPrice,← mul_assoc,show (n:ℝ)*4^n = H from rfl,← Real.exp_log t,← Real.exp_add]
  have r : Real.log H + (n*B - β*(v/n)/16) ≤ -((j:ℝ)*Real.log β) := by
    have u := (le_abs_self (Real.log H + n*B)).trans (le_mul_of_one_le_right g e)
    linarith only [u,z]
  refine (Real.exp_le_exp.mpr r).trans ?_
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log b,← inv_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by rw [← one_div]; exact div_le_div_of_nonneg_right (by norm_num) b.le) _

end YMCS.Marked.Shell.LocalPhase
end
