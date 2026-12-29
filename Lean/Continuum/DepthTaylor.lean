import DepthPair
import Mathlib.Analysis.Normed.Group.Tannery

/-! Uniform convergence on smaller balls from convergence in each order.
Only sufficiently high coefficients need an a priori bound. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace YMCS.Variation.Depth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c B : ℝ}

abbrev Terms (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ∀ n, Multi E ℂ n

def expansionAt (p : Terms E) (v : E) : ℂ := ∑' n, p n (fun _ => v)

def Represents (f : E → ℂ) (p : Terms E) :=
  ∀ v, ‖v‖ < 1 → HasSum (fun n => p n (fun _ => v)) (f v)

lemma summable_bound {a : ℕ → ℕ → ℝ} (h : ∀ k, BddAbove (Set.range fun i => a i k))
    (p : ℕ) (b : ∀ i k, p ≤ k → a i k ≤ B*c^k) (hc : 0 ≤ c) (e : c < 1) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ i k, a i k ≤ g k := by
  choose d z using h
  refine ⟨fun k => if p ≤ k then B*c^k else d k,?_,?_⟩
  · apply ((summable_geometric_of_lt_one hc e).mul_left B).congr_atTop
    filter_upwards [eventually_ge_atTop p] with k hk
    exact (if_pos hk).symm
  intro i k
  dsimp only
  split
  · exact b i k ‹_›
  · exact z k ⟨i,rfl⟩

variable {P : ℕ → Terms E} {Q : Terms E}

lemma norm_sum_limit (s : ∀ k, Tendsto (fun i => P i k) atTop (𝓝 (Q k)))
    (p : ℕ) (b : ∀ i k, p ≤ k → ‖P i k‖ ≤ B) (hc : 0 ≤ c) (e : c < 1) :
    let d := fun i k => ‖Q k - P i k‖ * c^k
    (∀ i, Summable (d i)) ∧ Tendsto (fun i => ∑' k, d i k) atTop (𝓝 0) := by
  let d := fun i k => ‖Q k - P i k‖ * c^k
  have t (k) : Tendsto (fun i => d i k) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using
      ((tendsto_const_nhds (x := Q k)).sub (s k)).norm.mul_const (c^k)
  have w (i k) (hk : p ≤ k) : d i k ≤ (B+B)*c^k := by
    have q := le_of_tendsto (s k).norm (Eventually.of_forall fun i => b i k hk)
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add q (b i k hk)))
      (by positivity)
  obtain ⟨g,u,z⟩ := summable_bound (fun k => (t k).bddAbove_range) p w hc e
  have m (i k) : ‖d i k‖ ≤ g k := by
    rw [Real.norm_of_nonneg (show 0 ≤ d i k by unfold d; positivity)]
    exact z i k
  refine ⟨fun i => u.of_norm_bounded (m i),?_⟩
  simpa using tendsto_tsum_of_dominated_convergence (f := d) (g := fun _ => 0) u t
    (Eventually.of_forall m)

lemma series_limit {f : ℕ → E → ℂ} (r : ∀ i, Represents (f i) (P i))
    (s : ∀ k, Tendsto (fun i => P i k) atTop (𝓝 (Q k)))
    (p : ℕ) (b : ∀ i k, p ≤ k → ‖P i k‖ ≤ B) (hc : 0 ≤ c) (e : c < 1) :
    TendstoUniformlyOn f (expansionAt Q) atTop (Metric.closedBall 0 c) := by
  obtain ⟨m,u⟩ := norm_sum_limit s p b hc e
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [u.eventually (gt_mem_nhds he)] with i hi
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right] at hv
  have z (k) : ‖Q k (fun _ => v) - P i k (fun _ => v)‖ ≤ ‖Q k - P i k‖ * c^k := by
    refine ((Q k - P i k).le_opNorm (fun _ => v)).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv k) (norm_nonneg _)
  have y := r i v (hv.trans_lt e)
  have t := (m i).of_norm_bounded z
  have k : Summable (fun n => Q n (fun _ => v)) := by
    simpa using t.add y.summable
  rw [dist_eq_norm,expansionAt,← y.tsum_eq,← k.tsum_sub y.summable]
  exact (tsum_of_norm_bounded (m i).hasSum z).trans_lt hi

end YMCS.Variation.Depth
end
