import CloverShellInteriorStandard
/-! A growing product of real standardized balls contains the core under two row bounds and a precise center estimate. The spread itself needs no center assumption. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)
variable {U : Field (fine l M)} {V : Field M} {δ ε : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series

lemma fit_power (l : ℕ+) (C D L : ℝ) (h : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, D * (L * (6 * reach l C B)) ≤ B^ε * (√B)⁻¹ := by
  filter_upwards [pay_log (D*L*logCost l C) h,eventually_gt_atTop 1] with B u b
  rw [← div_eq_mul_inv,le_div_iff₀ (sqrt_pos.mpr (zero_lt_one.trans b))]
  linear_combination u + D*L * scale_reach l C b

theorem fit_core (l : ℕ+) (a : 0 ≤ C) (D : ℝ) {L : ℝ} (h : 0 < ε) (z : 0 ≤ L) :
    ∀ᶠ B : ℝ in atTop, ∀ {M : Shape} {U : Field (fine l M)} {V : Field M}
      {T : Field (fine l M)} {P : Space2 l M → ℝ} {Z : Form P} {γ α : ℝ},
      (coreCut l M B).accept U V ≠ 0 → NearSpread T V C B →
      Moment (anchor l M) Z.op γ D →
      Moment (anchor l M) (HighForm.root Z.symm) α L → 0 ≤ γ → 0 ≤ α →
      ∃ X ∈ Window.balls l M (B^ε),
        displace l M T (offset Z (√B)⁻¹ X).ofLp = project l M U := by
  filter_upwards [relative_coords l a,fit_power l C D L h,eventually_gt_atTop 1]
    with B y w u M U V T P Z γ α e g i j da db
  obtain ⟨Y,b,t⟩ := y e g
  have p := inv_pos.mpr (sqrt_pos.mpr (zero_lt_one.trans u))
  have m : 0 ≤ 6 * reach l C B :=
    mul_nonneg (by norm_num) (mul_nonneg (by positivity) (free_pos l u).le)
  obtain ⟨X,s,k⟩ := reverse_whiten i j da db p z m w Y b
  rw [mul_div_cancel_right₀ _ p.ne'] at s
  exact ⟨X,s,by rw [k,t]⟩

end
end YMCS.Torus.Vacuum.Forest
