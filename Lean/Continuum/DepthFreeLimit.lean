import DepthFree
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform convergence of the Schur covariance on all finite shapes
at the same time. No division by the lowest nonzero momentum occurs
in the error bound. -/
set_option autoImplicit false
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Schur.Depth
open YMCS.TreeQuotient YMCS.Torus.Cells
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {p : Mode (fine l M)}

open Filter
open scoped Topology

def iter (l : ℕ+) (τ : ℝ) : ℕ → (M : Shape) → Cov M
  | 0, M => wilson M
  | n+1, M => step l M τ (iter l τ n (fine l M))

def factor (l : ℕ+) := 1/(l.val:ℝ)^2

def error (l : ℕ+) (τ : ℝ) (n : ℕ) := factor l ^ n * (2*firstCost l τ)

lemma factor_pos (l : ℕ+) : 0 < factor l := by
  have a : 0 < (l.val:ℝ) := by exact_mod_cast l.pos
  unfold factor
  positivity

lemma factor_le (h : 2 ≤ l.val) : factor l ≤ 1/4 := by
  have u : (2:ℝ) ≤ l.val := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith : (4:ℝ) ≤ (l.val:ℝ)^2)

lemma error_nonneg (l : ℕ+) (τ : ℝ) (n : ℕ) : 0 ≤ error l τ n := by
  have := factor_pos l
  unfold error firstCost
  positivity

lemma error_zero (h : 2 ≤ l.val) (τ : ℝ) : Tendsto (error l τ) atTop (𝓝 0) := by
  unfold error
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (factor_pos l).le
    ((factor_le h).trans_lt (by norm_num))).mul_const (2*firstCost l τ)

theorem iter_gap (h : 2 ≤ l.val) (τ : ℝ) (n : ℕ) (q : Mode M) (i : Axis) :
    |iter l τ n M q i - wilson M q i| ≤ 2*firstCost l τ := by
  have b : 0 ≤ firstCost l τ := by unfold firstCost; positivity
  induction n generalizing M i with
  | zero => rw [iter,sub_self,abs_zero]; positivity
  | succ n ih =>
    rw [iter]
    have g := step_contract l (C := iter l τ n (fine l M)) (D := wilson (fine l M))
      (by positivity : 0 ≤ 2*firstCost l τ) ih τ q i
    have r := g.trans (mul_le_mul_of_nonneg_right (factor_le h) (by positivity))
    exact (abs_sub_le _ _ _).trans ((add_le_add r (first_step l τ q i)).trans
      (by linarith only [b]))

theorem iter_tail (h : 2 ≤ l.val) (τ : ℝ) {n j : ℕ} (u : n ≤ j) (q : Mode M) (i : Axis) :
    |iter l τ j M q i - iter l τ n M q i| ≤ error l τ n := by
  induction n generalizing M j i with
  | zero =>
    simpa only [iter,error,pow_zero,one_mul] using iter_gap h τ j q i
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [iter,iter,error,pow_succ',mul_assoc]
      exact step_contract l (error_nonneg l τ n) (ih (Nat.le_of_succ_le_succ u)) τ q i

lemma iter_above {τ : ℝ} (p : 0 < τ) (l : ℕ+) (M : Shape) (n : ℕ) :
    Positive (iter l τ n M) ∧
    ∀ q i, τ ≤ iter l τ (n+1) M q i := by
  have g (n : ℕ) (M : Shape) : Positive (iter l τ n M) := by
    induction n generalizing M with
    | zero => rw [iter]; exact wilson_pos M
    | succ n ih => rw [iter]; exact pos_step p (ih _)
  refine ⟨g _ _,fun q i => ?_⟩
  rw [iter,step]
  exact le_add_of_nonneg_right (sum_nonneg fun z _ =>
    mul_nonneg (Complex.normSq_nonneg _) (g n _ z i).le)

theorem iter_cauchy (h : 2 ≤ l.val) (τ : ℝ) (q : Mode M) (i : Axis) :
    CauchySeq (fun n => iter l τ n M q i) := by
  refine Metric.cauchySeq_iff'.mpr ?_
  intro ε e
  obtain ⟨n,g⟩ := ((error_zero h τ).eventually (gt_mem_nhds e)).exists
  refine ⟨n,fun j u => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (iter_tail h τ u q i) g

def limit (l : ℕ+) (τ : ℝ) (M : Shape) : Cov M :=
  fun q i => limUnder atTop (fun n => iter l τ n M q i)

theorem to_limit (h : 2 ≤ l.val) (τ : ℝ) (q : Mode M) (i : Axis) :
    Tendsto (fun n => iter l τ n M q i) atTop (𝓝 (limit l τ M q i)) := by
  obtain ⟨x,w⟩ := cauchySeq_tendsto_of_complete (iter_cauchy h τ q i)
  rw [limit,w.limUnder_eq]
  exact w

theorem limit_bound (h : 2 ≤ l.val) (τ : ℝ) (n : ℕ) (q : Mode M) (i : Axis) :
    |limit l τ M q i - iter l τ n M q i| ≤ error l τ n := by
  exact le_of_tendsto ((to_limit h τ q i).sub_const (iter l τ n M q i)).abs
    ((eventually_ge_atTop n).mono fun _ u => iter_tail h τ u q i)

theorem limit_above (h : 2 ≤ l.val) {τ : ℝ} (p : 0 < τ) (q : Mode M) (i : Axis) :
    τ ≤ limit l τ M q i := by
  apply ge_of_tendsto (to_limit h τ q i)
  filter_upwards [eventually_ge_atTop 1] with n hn
  cases n with
  | zero => omega
  | succ n => exact (iter_above p l M n).2 q i

theorem limit_step (h : 2 ≤ l.val) (τ : ℝ) (M : Shape) :
    limit l τ M = step l M τ (limit l τ (fine l M)) := by
  funext q i
  have g := (to_limit h τ q i).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique g
  simp only [Function.comp_def,iter,step]
  exact tendsto_const_nhds.add (tendsto_finsetSum _ fun p _ =>
    (to_limit h τ p i).const_mul _)

end
end YMCS.Torus.Schur.Depth
