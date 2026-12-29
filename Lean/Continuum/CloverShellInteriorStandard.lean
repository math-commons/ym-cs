import CloverShellInteriorRelative
/-! After multiplication by the square root of the coupling, each displacement has logarithmic size. Every positive power dominates this bound. -/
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

def logCost (l : ℕ+) (C : ℝ) := 6 * (2+C) * (spreadCost l * √2)

lemma scale_reach (l : ℕ+) (C : ℝ) (h : 1 < B) :
    √B * (6 * reach l C B) = logCost l C * log B := by
  rw [reach,logCost]
  linear_combination 6 * (2+C) * scale_free l h

theorem spread_log (l : ℕ+) :
    ∀ᶠ B : ℝ in atTop, ∀ {M : Shape} {U : Field (fine l M)} {V : Field M},
      (coreCut l M B).accept U V ≠ 0 →
      ∃ Y : Space2 l M, (∀ i, √B * ‖Y i‖ ≤ logCost l 0 * log B) ∧
        displace l M (spread l V) Y.ofLp = project l M U := by
  filter_upwards [relative_coords l (le_refl 0),eventually_gt_atTop 1] with B b j M U V u
  obtain ⟨Y,g,y⟩ := b u (spread_center l V B)
  exact ⟨Y,fun i => (mul_le_mul_of_nonneg_left (g i) (sqrt_nonneg B)).trans_eq
    (scale_reach l 0 j),y⟩

lemma pay_log (A : ℝ) (h : 0 < ε) : ∀ᶠ B : ℝ in atTop, A * log B ≤ B^ε := by
  have u := (isLittleO_log_rpow_atTop h).tendsto_div_nhds_zero.const_mul A
  rw [mul_zero] at u
  filter_upwards [eventually_gt_atTop 0,u.eventually (gt_mem_nhds zero_lt_one)] with B b e
  rw [← mul_div_assoc] at e
  exact ((div_le_iff₀ (rpow_pos_of_pos b ε)).mp e.le).trans_eq (one_mul _)

end
end YMCS.Torus.Vacuum.Forest
