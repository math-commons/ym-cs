import LoopMarkedTranslate

/-!
# Adding one pulse to a color sum and integrating its exact covariance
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

def draw (X : ι → T) := ∑ i ∈ s, a i • X i

def overlap := ∑ i ∈ s, a i * b i

def diagonal := ∑ i ∈ s, (a i)^2 * (b i)^2

omit [Fintype ι] in
lemma draw_cont : Continuous (draw a s) := by unfold draw; fun_prop

omit [Fintype ι] in
lemma draw_insert {i : ι} (h : i ∉ s) (X : ι → T) (x : T) :
    draw a (insert i s) (Function.update X i x) = draw a s X + a i • x := by
  rw [draw,draw,sum_insert h,Function.update_self,add_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (show j ≠ i from fun g => h (g ▸ hj))]

include hr

lemma cross_insert {i : ι} (h : i ∉ s) :
    (∫ X, ⟪draw a (insert i s) X,draw b (insert i s) X⟫ ∂product ι r) =
      (∫ X, ⟪draw a s X,draw b s X⟫ ∂product ι r) + a i*b i*(3*factor r) := by
  letI : IsProbabilityMeasure (product ι r) := YMCS.Gibbs.prob_cube ι _ hr
  rw [resample_integral hr i (by unfold draw; fun_prop)]
  simp_rw [draw_insert a s h,draw_insert b s h,cross_translate hr]
  rw [integral_add (integrable_product hr (by unfold draw; fun_prop)) (integrable_const _),
    integral_const]
  simp

theorem draw_inner :
    (∫ X, ⟪draw a s X,draw b s X⟫ ∂product ι r) = 3 * factor r * overlap a b s := by
  induction s using Finset.induction_on with
  | empty => simp [draw,overlap]
  | @insert i s h ih =>
    rw [cross_insert hr a b s h,ih,overlap,overlap,sum_insert h]
    ring

theorem draw_square :
    (∫ X, ‖draw a s X‖^2 ∂product ι r) = 3 * factor r * overlap a a s := by
  simpa only [real_inner_self_eq_norm_sq] using draw_inner hr a a s

#print axioms draw_insert
#print axioms cross_insert
#print axioms draw_inner
#print axioms draw_square
end YMCS.Torus.WilsonLoop.Marked.Ball
