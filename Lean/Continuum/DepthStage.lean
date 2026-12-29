import DepthAction
import BranchStages

/-! Fixed-dilation Wilson histories from BranchStages have a unique
vacuum quadratic limit. This is a statement about the actual classical
branches through their second variations. -/
set_option autoImplicit false
open Finset Filter
open scoped Topology
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Inputs
open Cells Schur.Depth
noncomputable section

variable {M : Shape} {l : ℕ+} {β τ : ℝ} {n : ℕ}
variable {C : Schur.Cov M} {A : Field M → ℝ}

theorem Stage.covariance (w : Stage l τ n M β C A) : C = iter l τ n M := by
  induction w with
  | start => rfl
  | step _ _ _ ih => rw [iter,ih]

theorem Stage.quadratic (w : Stage l τ n M β C A) :
    expands A β (iter l τ n M) := by
  rw [← w.covariance]
  exact (tower_properties (Slice.data (solved w)).2.1).2.2.2

theorem stage_exists (h : 2 ≤ l.val) (ht : 0 < τ)
    (n : ℕ) (M : Shape) (b : 0 < β) : ∃ A, Stage l τ n M β (iter l τ n M) A := by
  induction n generalizing M β with
  | zero => exact ⟨_,Stage.start _ b⟩
  | succ n ih =>
    have lp : 0 < (l.val : ℝ) := by exact_mod_cast l.pos
    obtain ⟨A,g⟩ := ih (fine l M) (mul_pos b lp)
    obtain ⟨B,s,_⟩ := next_solution (solved g) ht h
    have z := Stage.step g B s
    rw [mul_div_cancel_right₀ _ lp.ne'] at z
    exact ⟨_,z⟩

def linkSize (v : Tangent M) := ∑ i, Schur.links (Vacuum.components v i)

theorem Stage.price (w : Stage l τ (n+1) M β C A) (h : 2 ≤ l.val)
    (t : 0 < τ) (b : 0 < β) (v : Tangent M) :
    |form β (Schur.Depth.limit l τ M) v - form β C v| ≤
      error l τ (n+1)/τ^2 * (β * linkSize v) := by
  rw [w.covariance,form,form,← sum_sub_distrib,linkSize,mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  exact value_bound t (limit_above h t) (iter_above t l M n).2
    (limit_bound h τ _) (error_nonneg l τ _) b.le _

theorem quadratic_limit (h : 2 ≤ l.val) (t : 0 < τ) (b : 0 < β)
    {F : ℕ → Field M → ℝ} {Q : ℕ → Schur.Cov M}
    (family : ∀ n, Stage l τ n M β (Q n) (F n)) (v : Tangent M) :
    Tendsto (fun n => form β (Q n) v) atTop (𝓝 (form β (Schur.Depth.limit l τ M) v)) := by
  have e := ((error_zero h τ).div_const (τ^2)).mul_const (β * linkSize v)
  rw [zero_div,zero_mul] at e
  refine Metric.tendsto_nhds.mpr fun ε a => ?_
  filter_upwards [eventually_ge_atTop 1,e.eventually (gt_mem_nhds a)] with n p z
  cases n with
  | zero => omega
  | succ n =>
    rw [Real.dist_eq,abs_sub_comm]
    exact ((family (n+1)).price h t b v).trans_lt z

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Inputs
