import LoopMarkedSlots

/-!
# Exact bilinear contraction of arbitrary real or complex response rows
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι] {𝕜 : Type} [RCLike 𝕜]

def form (w : ι × Axis → 𝕜) (X : ι → T) : 𝕜 :=
  ∑ i, w i * (X i.1 i.2 : 𝕜)

theorem continuous_form (w : ι × Axis → 𝕜) : Continuous (form w) := by
  unfold form
  fun_prop

include hr

theorem mean_zero (w : ι × Axis → 𝕜) : (∫ X, form w X ∂product ι r) = 0 := by
  unfold form
  rw [integral_finsetSum _ (fun i _ => integrable_product hr (by fun_prop))]
  simp only [integral_const_mul,integral_ofReal,slot_mean hr,RCLike.ofReal_zero,mul_zero,
    sum_const_zero]

theorem covariance (w v : ι × Axis → 𝕜) :
    (∫ X, form w X * form v X ∂product ι r) =
      (factor r : 𝕜) * ∑ i, w i*v i := by
  unfold form
  simp_rw [sum_mul,mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_product hr (by fun_prop))]
  refine sum_congr rfl ?_
  intro i _
  rw [integral_finsetSum _ (fun j _ => integrable_product hr (by fun_prop))]
  have e (j : ι × Axis) (X : ι → T) :
      w i*(X i.1 i.2 : 𝕜)*(v j*(X j.1 j.2 : 𝕜)) =
        w i*v j*((X i.1 i.2 * X j.1 j.2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_mul]
    ring
  simp only [e,integral_const_mul,integral_ofReal,slot_cov hr]
  rw [sum_eq_single i]
  · simp [mul_comm]
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem covariance_loss (s δ : ℝ) (a : 0 < s) (b : 0 < δ) (e : r = δ/s) :
    |1 - factor r| ≤ (64 / (3*δ^2)) * s^2 := by
  refine (factor_bounds hr).2.2.2.trans (le_of_eq ?_)
  rw [e]
  field_simp

#print axioms mean_zero
#print axioms covariance
#print axioms covariance_loss
end YMCS.Torus.WilsonLoop.Marked.Ball

