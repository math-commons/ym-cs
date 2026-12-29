import RootPull
/-! Convert the new rooted norm back to the original physical
ordered derivatives. The distinguished slot is numbered zero. -/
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
open VacuumDensity Mixed
variable {p : ℕ} {K : ℝ}

variable {L : Field N → ℝ}
def coeff (p : ℕ) (β : ℝ) (L : Field N → ℝ) : Tensor N p :=
  fun u v => Mixed.derivative β L (prepend u v)

lemma radial (u : AngleSlot N) (v : ListOf N p) (j : Fin (p+1)) :
    apart u (prepend u v j) ≤ ∑ k, apart u (v k) := by
  unfold prepend
  cases j using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero,apart,gap,dist_self]
    exact sum_nonneg fun _ _ => dist_nonneg
  | succ j =>
    rw [Fin.cons_succ]
    exact single_le_sum (fun _ _ => apart_nn _ _) (mem_univ j)

lemma by_root (hp : 0 < p) (u : AngleSlot N) (v : ListOf N p) :
    (diameter (prepend u v) : ℝ) ≤ 2*∑ k, apart u (v k) := by
  let b := prepend u v
  obtain ⟨i,j,_,e⟩ := farthest (by omega) b
  rw [← e,two_mul]
  refine (span_distance (b j) (b i)).trans ((dist_triangle _ (locate u.1.1) _).trans ?_)
  rw [dist_comm (locate u.1.1)]
  exact add_le_add (radial u v j) (radial u v i)

lemma dominates (ht : 0 ≤ t) (hp : 0 < p) (u : AngleSlot N) (v : ListOf N p) :
    exp (t/2 * diameter (prepend u v)) ≤ weightAt t u v := by
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by_root hp u v) (by positivity))).trans ?_
  rw [show t/2*(2*∑ k, apart u (v k)) = ∑ k, t*apart u (v k) by rw [← mul_sum];ring,
    Real.exp_sum]
  exact prod_le_prod (fun _ _ => (exp_pos _).le) (fun k _ =>
    le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (by linarith [apart_nn u (v k)])))

lemma to_decay (ht : 0 ≤ t) (hp : 0 < p) (h : Bounded t K (coeff p β L)) :
    Mixed.Decay (p+1) (t/2) K β L := by
  intro b
  let u := b 0
  let v : ListOf N p := fun i => b i.succ
  have eq : prepend u v = b := by funext j; cases j using Fin.cases <;> rfl
  rw [← eq,neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  refine (mul_le_mul_of_nonneg_right (dominates ht hp u v) (abs_nonneg _)).trans ?_
  exact (single_le_sum (f := fun y => weightAt t u y * |coeff p β L u y|)
    (fun _ _ => mul_nonneg (w_pos _ _ _) (abs_nonneg _)) (mem_univ v)).trans (h u)

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
