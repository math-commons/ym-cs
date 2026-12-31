import JetLocalBound
/-!
# Scalar passage from an even Taylor bound to a second variation
-/
set_option autoImplicit false
open Filter
open scoped Topology
namespace YMCS.Curvature.Jet.Sparse

lemma scalar_bound {x y q : ℂ} {r K : ℝ}
    (t : ‖x + y - 2*(r:ℂ)^2*q‖ ≤ 2*|r|^4*K) :
    |(x.im + y.im)/2 - r^2*q.im| ≤ r^4*K := by
  have e := (Complex.abs_im_le_norm _).trans t
  have w : (2:ℂ)*(r:ℂ)^2 = ((2*r^2:ℝ):ℂ) := by simp
  have j : |r|^4 = r^4 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
  rw [w,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero,j,abs_le] at e
  rw [abs_le]
  constructor <;> linarith only [e.1,e.2]

lemma limit {f : ℝ → ℝ} {A K : ℝ}
    (h : ∀ r : ℝ, |r| ≤ 1 → |f r - r^2*A| ≤ r^4*K) :
    Tendsto (fun r : ℝ => f r / r^2) (𝓝[≠] 0) (𝓝 A) := by
  have l : Tendsto (fun r : ℝ => r^2 * K) (𝓝[≠] 0) (𝓝 0) := by
    have d : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((d.pow 2).mul_const K)
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [l.eventually (gt_mem_nhds e),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with r er ne u
  have d : r ≠ 0 := ne
  have p : 0 < r^2 := by positivity
  have a := h r (by simpa using u)
  rw [Real.dist_eq,div_sub' p.ne',abs_div,abs_of_pos p]
  refine lt_of_le_of_lt ((div_le_div_of_nonneg_right a p.le).trans_eq ?_) er
  field_simp

#print axioms limit
end YMCS.Curvature.Jet.Sparse
