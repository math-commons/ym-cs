import CloverShellStationWeighted
/-! One coupling threshold gives suitable frames at every site of every admissible output rectangle. -/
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
open YMCS.Ward.Path (offset close changes unchanged)
variable {o x y : Site M} {i : Axis}
open YMCS.Ward.Path (actualGrid locate)
local notation "δ₁" => Prediction.d

lemma local_budget (p : 0 < r) (j : 0 < K) (a : 0 < d) (u : 0 < t) :
    ∀ᶠ B : ℝ in atTop, ∀ n : ℕ, d*B ≤ n →
      (2*horizon r B+1)*frameCost K B n < t := by
  have b : 0 < 3 + 2/r := by positivity
  filter_upwards [frame_price K j a (div_pos u b),tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with B v h n i
  have f : 0 ≤ frameCost K B n := by unfold frameCost; positivity
  have m : 2*horizon r B+1 ≤ log B * (3+2/r) := by
    unfold horizon
    rw [div_eq_mul_inv,div_eq_mul_inv]
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right m f).trans_lt ?_
  rw [mul_right_comm]
  exact (lt_div_iff₀ b).mp (v n i)

theorem patch_frames (p : 0 < r) (a : 0 < d) (u : 0 < t) :
    ∀ᶠ B : ℝ in atTop, ∀ (M : Shape) (n : ℕ), 0 < n → Tall n M → d*B ≤ n →
      ∀ V : Field M, flat (radius B) V → ∀ o : Site M, ∃ g : Frames M,
        Small t (rotate g V) ∧ ∀ x i, op.d (rotate g V (x,i)) 1 ≤
          (viewPrice r * √(2*radius B))*exp (r*separation x o) := by
  obtain ⟨K,k,y⟩ := core_gauge
  filter_upwards [local_budget p k a (lt_min u zero_lt_one),horizon_budget a p,
    eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with B e b v h M n j w f V r₀ o
  obtain ⟨g,z⟩ := y M n j w B (zero_lt_one.trans v) V r₀
  let g₀ := truncated (rotate g V) o (horizon r B)
  have q := truncated_small o (by have _ := log_pos v; unfold horizon; positivity)
    (by unfold frameCost; positivity) z (e n f)
  have m : rotate (g₀*g) V = rotate g₀ (rotate g V) := by
    funext i
    simp only [rotate,Pi.mul_apply,_root_.mul_inv_rev,mul_assoc]
  refine ⟨g₀*g,?_⟩
  rw [m]
  exact ⟨small_mono q (min_le_left _ _),truncated_weight p h v (b.trans f) w
    ((flat_frame _ _ _).mpr r₀) (small_mono q (min_le_right _ _))⟩

end
end YMCS.Torus.Vacuum.Forest
