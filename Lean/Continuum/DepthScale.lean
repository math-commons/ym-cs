import DepthLiftLimit
import TreeSpectrum

/-! Removal of an arbitrary inverse coupling from the linear response,
and uniform two-sided bounds for the limiting vertical quadratic form. -/
set_option autoImplicit false
open Finset Filter
open scoped Classical ComplexConjugate Topology
namespace YMCS.Torus.Schur.Depth
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
variable {M : Shape} {l : ℕ+} {τ β : ℝ}

lemma current_scaled (C : Cov M) (a : Data M) (z : ℂ) (q : Mode M) (i : Axis) :
    current C (fun p j => z*a p j) q i = z*current C a q i := by
  by_cases e : q = 0
  · simp [e,current]
  have b : moment (h C q) (k q) (fun j => z*a q j) = z * moment (h C q) (k q) (a q) := by
    rw [moment,moment,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [current,if_neg e,force,adjust,b]
  ring

lemma value_scaled (b : 0 ≤ β) (C : Cov M) (u : Angle M) :
    value β C u = β*value 1 C u := by
  have f : normalized β u = fun p i => (Real.sqrt β : ℂ) * normalized 1 u p i := by
    funext p i
    rw [normalized,normalized,Real.sqrt_mul b,one_mul,Complex.ofReal_mul,mul_assoc]
  rw [value,value,action,action,f,cost,cost,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [current_scaled,map_mul,Complex.normSq_ofReal,Real.mul_self_sqrt b]
  ring

lemma unit_solution (hb : 0 < β) (ht : 0 < τ) {C : Cov (fine l M)}
    (hc : Positive C) {v : Angle M} {u : Angle (fine l M)}
    (s : (grid l M).slice u)
    (e : block β τ C v u = value (β/l.val) (step l M τ C) v) :
    u = liftAt l 1 τ C (normalized (1/l.val) v) := by
  have p : 0 < (l.val:ℝ) := by exact_mod_cast l.pos
  apply is_lift zero_lt_one ht hc s
  rw [← physical zero_lt_one ht]
  change block 1 τ C v u = value (1/l.val) _ v
  rw [block,value_scaled hb.le,value_scaled (show 0 ≤ β/l.val by positivity)] at e
  rw [block,value_scaled (show 0 ≤ (1:ℝ)/l.val by positivity)]
  apply mul_left_cancel₀ hb.ne'
  linear_combination e

theorem iter_orbit (hl : 2 ≤ l.val) (τ : ℝ) (n : ℕ) (M : Shape) (hb : 0 < β) :
    Orbit τ M β (iter l τ n M) := by
  induction n generalizing M β with
  | zero => exact .start M hb
  | succ n ih =>
    have lp : 0 < (l.val:ℝ) := by exact_mod_cast l.pos
    have z := (ih (fine l M) (mul_pos hb lp)).advance hl
    rw [mul_div_cancel_right₀ _ lp.ne'] at z
    exact z

lemma block_limit (hl : 2 ≤ l.val) (ht : 0 < τ) (hb : 0 < β)
    (v : Angle M) (u : Angle (fine l M)) :
    Tendsto (fun n => block β τ (iter l τ n (fine l M)) v u) atTop
      (𝓝 (block β τ (limit l τ (fine l M)) v u)) := by
  apply Filter.Tendsto.add_const
  have e := ((error_zero hl τ).div_const (τ^2)).mul_const (β*links u)
  rw [zero_div,zero_mul] at e
  refine Metric.tendsto_nhds.mpr fun ε a => ?_
  filter_upwards [eventually_ge_atTop 1,e.eventually (gt_mem_nhds a)] with n p z
  cases n with
  | zero => omega
  | succ n =>
    rw [Real.dist_eq,abs_sub_comm]
    exact (value_bound ht (limit_above hl ht) (iter_above ht l _ n).2
      (limit_bound hl τ _) (error_nonneg l τ _) hb.le u).trans_lt z

theorem limit_spectrum (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (M : Shape) (β : ℝ), 0 < β →
      ∀ u : Angle (fine l M), (grid l M).slice u →
        c*(β*links u) ≤ block β τ (limit l τ (fine l M)) 0 u ∧
        block β τ (limit l τ (fine l M)) 0 u ≤ K*(β*links u) := by
  obtain ⟨c,K,a,b,f⟩ := Estimate.free l ht
  refine ⟨c,K,a,b,?_⟩
  intro M β g u s
  have h (n : ℕ) := f _ _ _ (iter_orbit hl τ n _ g) u s
  have z := block_limit hl ht g 0 u
  exact ⟨ge_of_tendsto z (Eventually.of_forall fun n => (h n).1),
    le_of_tendsto z (Eventually.of_forall fun n => (h n).2)⟩

end
end YMCS.Torus.Schur.Depth
