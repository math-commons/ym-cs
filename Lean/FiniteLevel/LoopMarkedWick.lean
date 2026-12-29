import LoopMarkedReinsert

/-!
# Exact Wick formula for two squared norms of linear responses to independent clipped triples
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)

variable {ι : Type} [Fintype ι]
open scoped RealInnerProductSpace
variable (a b : ι → ℝ) (s : Finset ι)

include hr

theorem pair_insert {i : ι} (h : i ∉ s) :
    (∫ X, ‖draw a (insert i s) X‖^2 * ‖draw b (insert i s) X‖^2 ∂product ι r) =
      (∫ X, ‖draw a s X‖^2 * ‖draw b s X‖^2 ∂product ι r) +
       ((b i)^2 * (3*factor r*overlap a a s) + (a i)^2 * (3*factor r*overlap b b s)) *
          (3*factor r) + (4*a i*b i) * (factor r * (3*factor r*overlap a b s)) +
          ((a i)^2*(b i)^2) * (15*(factor r)^2 + kurtosis r) := by
  letI : IsProbabilityMeasure (product ι r) := YMCS.Gibbs.prob_cube ι _ hr
  rw [resample_integral hr i (by unfold draw; fun_prop)]
  simp_rw [draw_insert a s h,draw_insert b s h,pair_translate hr]
  rw [integral_add (integrable_product hr (by unfold draw; fun_prop)) (integrable_const _),
    integral_add (integrable_product hr (by unfold draw; fun_prop))
      (integrable_product hr (by unfold draw; fun_prop)),
    integral_add (integrable_product hr (by unfold draw; fun_prop))
      (integrable_product hr (by unfold draw; fun_prop)),
    integral_mul_const,
    integral_add (integrable_product hr (by unfold draw; fun_prop))
      (integrable_product hr (by unfold draw; fun_prop)),integral_const]
  simp only [integral_const_mul,draw_inner hr,draw_square hr]
  simp

theorem wick :
    (∫ X, ‖draw a s X‖^2 * ‖draw b s X‖^2 ∂product ι r) =
      (factor r)^2 * (9 * overlap a a s * overlap b b s + 6 * (overlap a b s)^2) +
        kurtosis r * diagonal a b s := by
  induction s using Finset.induction_on with
  | empty => simp [draw,overlap,diagonal]
  | @insert i s h ih =>
    rw [pair_insert hr a b s h,ih]
    simp only [overlap,diagonal,sum_insert h]
    ring

#print axioms pair_insert
#print axioms wick
end YMCS.Torus.WilsonLoop.Marked.Ball
