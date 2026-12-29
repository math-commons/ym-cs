import RootSlot
/-! Count the possible fine roots when fixing one final output slot.
This is the only volume factor needed. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory
namespace RootGauge
variable {l : ℕ+} {M N : Shape} {r a b V : ℝ}
    (o x : Site (fine l M)) (A : Links (fine l M) (Row M))

open YMCS.AnalyticHistory.Powers
variable {β τ D Z : ℝ} {F : Field (fine l M) → ℝ} {B : Branch l M β τ F}
    {P : Potential l M} {S : EdgeRows l M}

variable {t : ℝ} (f : AngleSlot M) (e i : AngleSlot (fine l M))

open VacuumDensity

def shellPrice (r : ℝ) := 9 * (1+12/r)^3

lemma line_majorant (hr : 0 < r) :
    (1+exp (-r))/(1-exp (-r)) ≤ 1+2/r := by
  have h : r ≤ exp r - 1 := by linarith [Real.add_one_le_exp r]
  have b : 0 < exp r - 1 := hr.trans_le h
  have p := exp_pos r
  rw [exp_neg]
  have k : 1-(exp r)⁻¹ = (exp r-1)/exp r := by field_simp
  rw [k,div_div_eq_mul_div]
  refine le_trans (le_of_eq ?_) (add_le_add (le_refl (1:ℝ)) (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 2) hr h))
  field_simp
  ring

lemma volume_majorant (l : ℕ+) (hr : 0 < r) :
    Mixed.volume (r/2/l.val) ≤ shellPrice r * l.val^3 := by
  let q := r/2/l.val/3
  have hq : 0 < q := by unfold q; positivity
  have k := line_majorant hq
  have u : 0 ≤ 1-exp (-q) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have t : 1+2/q ≤ (1+12/r)*l.val := by
    rw [add_mul,one_mul,show 2/q = (12/r)*l.val from by unfold q; field_simp; ring]
    exact add_le_add_left (positive_block l) _
  have a := pow_le_pow_left₀ (by positivity) (k.trans t) 3
  unfold Mixed.volume RootCount.price shellPrice
  rw [mul_zero,exp_zero,neg_div]
  push_cast
  exact (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 9)).trans_eq (by ring)
    |>.trans' (le_of_eq (by unfold q; ring))

lemma root_shell (l : ℕ+) (hr : 0 < r) (f : AngleSlot M) :
    ∑ e : AngleSlot (fine l M), exp (-(r/2)*travel l f e) ≤ shellPrice r * l.val^3 := by
  refine le_trans (le_of_eq ?_) ((Mixed.single (show 0 < r/2/l.val by positivity)
    (Cells.start l f.1.1)).trans (volume_majorant l hr))
  apply sum_congr rfl
  intro j _
  rw [travel,rawMark,Slice.corner,scaledSite,scaledSite,Ward.Path.scaled (by positivity),dist_comm]
  unfold Mixed.point
  change exp _ = exp (_ * dist (locate (Cells.start l f.1.1)) (locate j.1.1))
  congr 1
  ring

variable {p : ℕ}

lemma root_factor (s : Representative B P S r (Z/l.val))
    (hr : 0 < r) (hp : p ≤ 4) :
    |lin S e f| * exp (r/8 * travel l f e)^p ≤
      Z/l.val * exp (-(r/2)*travel l f e) := by
  have h : exp (r*travel l f e) * |lin S e f| ≤ Z/l.val :=
    (single_le_sum (f := fun j => exp (r*travel l j e)*|lin S e j|)
      (fun _ _ => by positivity) (mem_univ f)).trans (s.row _ _)
  have k : exp (r/8 * travel l f e)^p ≤ exp (r*travel l f e) * exp (-(r/2)*travel l f e) := by
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    have g := mul_nonneg hr.le (travel_nn f e)
    have b : (p : ℝ) ≤ 4 := by exact_mod_cast hp
    nlinarith only [g,mul_le_mul_of_nonneg_right b g]
  refine (mul_le_mul_of_nonneg_left k (abs_nonneg _)).trans ?_
  rw [← mul_assoc,mul_comm |lin S e f|]
  exact mul_le_mul_of_nonneg_right h (exp_pos _).le

theorem fixed_root (s : Representative B P S r (Z/l.val))
    (hr : 0 < r) (hz : 0 ≤ Z) (hp : p ≤ 4) :
    ∑ e, |lin S e f| * exp (r/8 * travel l f e)^p ≤
      Z*shellPrice r*l.val^2 := by
  refine (sum_le_sum fun i _ => root_factor f i s hr hp).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (root_shell _ hr _) (by positivity :
    0 ≤ Z/l.val)).trans_eq (by field_simp)

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
