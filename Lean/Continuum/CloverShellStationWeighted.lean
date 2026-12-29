import CloverShellStationScale
/-! For each selected site the actual rotated field lies in the small chart with an exponential spatial weight and the square root of the face threshold. -/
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

lemma truncated_weight (p : 0 < r) (h : 1 ≤ log B) (v : 1 < B)
    (b : 2*horizon r B ≤ n) (w : Tall n M) (f : flat (radius B) V)
    (l₀ : Small 1 (rotate (truncated V o (horizon r B)) V)) (x : Site M) (i : Axis) :
    op.d (rotate (truncated V o (horizon r B)) V (x,i)) 1 ≤
      (viewPrice r * √(2*radius B)) * exp (r * separation x o) := by
  by_cases u : separation x o + 1 ≤ horizon r B
  · refine (truncated_inside (horizon_close x o u b w i) u f).trans ?_
    exact (mul_le_mul_of_nonneg_right (interior_price _ dist_nonneg p)
      (sqrt_nonneg _)).trans_eq (by ring)
  have q : 1 ≤ viewPrice r := one_le_pow₀ (by linarith only [show 0 < 4/r by positivity])
  have t := distant_price _ p h v u
  exact (l₀ _).le.trans (t.trans (by rw [mul_assoc]; exact le_mul_of_one_le_left (zero_le_one.trans t) q))

lemma horizon_budget (a : 0 < d) (p : 0 < r) :
    ∀ᶠ B : ℝ in atTop, 2*horizon r B ≤ d*B := by
  have k := isLittleO_log_id_atTop.def (show 0 < d*r/4 by positivity)
  filter_upwards [k,eventually_gt_atTop 1,eventually_ge_atTop (4/d)] with B u v y
  simp only [id,norm_eq_abs,abs_of_pos (zero_lt_one.trans v),abs_of_pos (log_pos v)] at u
  have e := (div_le_iff₀ a).mp y
  rw [horizon]
  field_simp
  linarith only [u,mul_le_mul_of_nonneg_right e p.le]

end
end YMCS.Torus.Vacuum.Forest
