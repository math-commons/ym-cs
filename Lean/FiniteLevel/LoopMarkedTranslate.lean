import LoopMarkedInner

/-!
# One-step recursion of second and fourth moments under a translated shared triple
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

variable (v w : T) (a b : ℝ)
include hr

lemma cross_translate :
    (∫ x, ⟪v + a • x,w + b • x⟫ ∂cube r) = ⟪v,w⟫ + (a*b)*(3*factor r) := by
  letI : IsProbabilityMeasure (cube r) := YMCS.Conditioned.prob (volume : Measure T) hr
  rw [even_part hr (g:=fun x => ⟪v,w⟫ + (a*b)*‖x‖^2) (by fun_prop) (by
    intro x
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      inner_neg_left,inner_neg_right,real_inner_self_eq_norm_sq]
    ring)]
  rw [integral_add (integrable_const _) (integrable_triple hr (by fun_prop)),
    integral_const_mul,second_exact hr,integral_const]
  simp

lemma norm_translate :
    (∫ x, ‖v + a • x‖^2 ∂cube r) = ‖v‖^2 + (a^2)*(3*factor r) := by
  simpa only [real_inner_self_eq_norm_sq,pow_two] using cross_translate hr v v a a

omit hr in
def pairEven (x : T) :=
  ‖v‖^2 * ‖w‖^2 + (b^2 * ‖v‖^2 + a^2 * ‖w‖^2) * ‖x‖^2 +
    (4*a*b) * (⟪v,x⟫ * ⟪w,x⟫) + (a^2*b^2)*‖x‖^4

omit hr in
lemma even_expand (x : T) :
    ‖v + a • x‖^2 * ‖w + b • x‖^2 + ‖v + a • (-x)‖^2 * ‖w + b • (-x)‖^2 =
      2 * pairEven v w a b x := by
  simp only [pairEven,norm_add_sq_real,real_inner_smul_right,norm_smul,norm_neg,mul_pow,
    Real.norm_eq_abs,sq_abs,inner_neg_right]
  ring

theorem pair_translate :
    (∫ x, ‖v + a • x‖^2 * ‖w + b • x‖^2 ∂cube r) =
      ‖v‖^2 * ‖w‖^2 + (b^2 * ‖v‖^2 + a^2 * ‖w‖^2) * (3*factor r) +
        (4*a*b) * (factor r * ⟪v,w⟫) + (a^2*b^2)*(15*(factor r)^2 + kurtosis r) := by
  letI : IsProbabilityMeasure (cube r) := YMCS.Conditioned.prob (volume : Measure T) hr
  rw [even_part hr (by fun_prop) (even_expand v w a b)]
  unfold pairEven
  rw [integral_add (integrable_triple hr (by fun_prop)) (integrable_triple hr (by fun_prop)),
    integral_add (integrable_triple hr (by fun_prop)) (integrable_triple hr (by fun_prop)),
    integral_add (integrable_const _) (integrable_triple hr (by fun_prop)),integral_const,
    integral_const_mul,integral_const_mul,integral_const_mul,second_exact hr,packed_inner hr]
  simp [kurtosis]

#print axioms cross_translate
#print axioms norm_translate
#print axioms even_expand
#print axioms pair_translate
end YMCS.Torus.WilsonLoop.Marked.Ball
