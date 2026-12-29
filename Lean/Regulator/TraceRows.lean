import TraceDisk

open Matrix Finset Filter
open scoped Classical
noncomputable section
namespace YMCS.TraceSeries
open KernelRows SpatialCost AbsoluteSeries
variable {I M : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid M]
    {g : Geometry I M} {X Y : Matrix I I (A M)} {q e : ℝ}

def logs (X : Matrix I I (A M)) := ∑' n : ℕ, coeff n • X^(n+1)

theorem sum_log (h : Rows g X q) (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    HasSum (fun n : ℕ => coeff n • X^(n+1)) (logs X) ∧ Rows g (logs X) (2*q) := by
  obtain ⟨V,hv,b⟩ := KernelRows.series
    ((hasSum_geometric_of_lt_one lo (by linarith : q < 1)).mul_right q)
    (T := fun n => coeff n • X^(n+1)) (g := g) (fun n => by
      refine mono (scale (power h lo (n+1)) _) ?_
      rw [abs_of_nonneg (coeff_nonneg _),pow_succ]
      exact mul_le_of_le_one_left (by positivity) (coeff_small n))
  unfold logs
  rw [hv.tsum_eq]
  refine ⟨hv,mono b ?_⟩
  apply mul_le_mul_of_nonneg_right _ lo
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-q)]
  linarith

lemma delta (h : Rows g X q) (k : Rows g Y q) (lo : 0 ≤ q)
    (d : Rows g (Y-X) e) (he : 0 ≤ e) (n : ℕ) :
    Rows g (coeff n • Y^(n+1) - coeff n • X^(n+1)) (e*q^n) := by
  rw [← smul_sub]
  have w {B : Matrix I I (A M)} (hb : Rows g B q) (m : ℕ) : Rows g (B^m) (1*q^m) :=
    by rw [one_mul]; exact power hb lo m
  refine mono (scale (PowerRows.change (by norm_num) lo he (w h) (w k) d n) _) ?_
  rw [abs_of_nonneg (coeff_nonneg _),coeff]
  exact le_of_eq (by field_simp)

theorem log_lip (h : Rows g X q) (k : Rows g Y q) (lo : 0 ≤ q) (hi : q ≤ 1/4)
    (d : Rows g (Y-X) e) (he : 0 ≤ e) : Rows g (logs Y - logs X) (2*e) := by
  obtain ⟨V,hv,b⟩ := KernelRows.series
    ((hasSum_geometric_of_lt_one lo (by linarith : q < 1)).mul_left e) (delta h k lo d he)
  have u := hv.unique (((sum_log k lo hi).1).sub (sum_log h lo hi).1)
  rw [u] at b
  refine mono b ?_
  rw [mul_comm e]
  apply mul_le_mul_of_nonneg_right _ he
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-q)]
  linarith

theorem resolvent_rows (h : Rows g X q) (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    ∃ R, R*(1-X) = 1 ∧ (1-X)*R = 1 ∧ Rows g R 2 := by
  obtain ⟨V,hv,b⟩ := KernelRows.series
    (hasSum_geometric_of_lt_one lo (by linarith : q < 1)) (power h lo)
  have u := hv.summable.tsum_pow_mul_one_sub
  have v := hv.summable.one_sub_mul_tsum_pow
  rw [hv.tsum_eq] at u v
  refine ⟨V,u,v,mono b ?_⟩
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-q)]
  linarith

end YMCS.TraceSeries
end
