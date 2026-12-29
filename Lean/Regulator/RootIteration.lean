import JacobianConsequences

open Matrix Finset Filter Topology
open scoped Classical
namespace YMCS.Jacobian
noncomputable section
open AbsoluteSeries SpatialCost KernelRows
variable {I M : Type} [Fintype I] [AddCommMonoid M]
  {g : Geometry I M} {X Y Z : Matrix I I (A M)} {q e : ℝ}

def approx (X : Matrix I I (A M)) : ℕ → Matrix I I (A M)
  | 0 => 0
  | n+1 => (1/2:ℝ) • (X + approx X n * approx X n)

theorem approx_rows (h : Rows g X q) (lo : 0 ≤ q) (hi : q ≤ 1/4) (n : ℕ) :
    Rows g (approx X n) q := by
  induction n with
  | zero => exact mono (KernelRows.zero g) lo
  | succ n ih =>
    rw [approx]
    apply mono (scale (pair h (product ih ih lo)) _)
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    nlinarith

lemma difference (hy : Rows g Y q) (hz : Rows g Z q) (lo : 0 ≤ q)
    (d : Rows g (Y-Z) e) (a : 0 ≤ e) :
    Rows g ((1/2:ℝ) • (X + Y*Y) - (1/2:ℝ) • (X + Z*Z)) (e*q) := by
  rw [← smul_sub,add_sub_add_left_eq_sub,show Y*Y-Z*Z = (Y-Z)*Y+Z*(Y-Z) by
    rw [sub_mul,mul_sub]; abel]
  apply mono (scale (pair (product d hy lo) (product hz d a)) _)
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact le_of_eq (by ring)

theorem speed (h : Rows g X q) (lo : 0 ≤ q) (hi : q ≤ 1/4) (n : ℕ) :
    Rows g (approx X (n+1) - approx X n) ((1/2)*q*q^n) := by
  induction n with
  | zero =>
    simp only [approx,mul_zero,add_zero,sub_zero,pow_zero,mul_one]
    simpa using scale h (1/2)
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact difference (approx_rows h lo hi _) (approx_rows h lo hi _) lo ih (by positivity)

end
end YMCS.Jacobian
