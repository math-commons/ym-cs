import CloverShellStationGain
/-! Uniform over all rectangular grids with a fixed positive side floor in physical units. -/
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

lemma frame_price (K : ℝ) (p : 0 < K) (a : 0 < d) (h : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ n : ℕ, d*B ≤ n → log B * frameCost K B n < ε := by
  have t := frame_gain.add (isLittleO_log_id_atTop.tendsto_div_nhds_zero.div_const d)
  have w := t.const_mul K
  rw [zero_div,add_zero,mul_zero] at w
  filter_upwards [eventually_gt_atTop 1,w.eventually (gt_mem_nhds h)] with B b u n j
  refine lt_of_le_of_lt ?_ u
  have v := zero_lt_one.trans b
  have z := one_div_le_one_div_of_le (mul_pos a v) j
  change log B * frameCost K B n ≤ K * (log B * √(√(2*radius B)) + log B / B / d)
  rw [frameCost,mul_left_comm,mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) p.le
  exact (mul_le_mul_of_nonneg_left z (log_pos b).le).trans_eq (by ring)

end
end YMCS.Torus.Vacuum.Forest
