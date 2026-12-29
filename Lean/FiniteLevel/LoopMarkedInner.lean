import LoopMarkedKurtosis
import LoopMarkedResample

/-!
# Single-field isotropic contractions and the odd-part elimination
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

lemma unpack (v x : T) : ⟪v,x⟫ = ∑ i, v i * x i := by
  simp [PiLp.inner_apply,mul_comm]

lemma reflect (r : ℝ) (f : T → ℝ) : (∫ x, f (-x) ∂cube r) = ∫ x, f x ∂cube r :=
  isotropic r (LinearIsometryEquiv.neg ℝ) f

include hr

lemma packed_inner (v w : T) :
    (∫ x, ⟪v,x⟫ * ⟪w,x⟫ ∂cube r) = factor r * ⟪v,w⟫ := by
  have e (x : T) :
      ⟪v,x⟫ * ⟪w,x⟫ = ∑ i, ∑ j, (v i * w j) * (x i * x j) := by
    rw [unpack,unpack,sum_mul]
    refine sum_congr rfl (fun _ _ => ?_)
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  simp only [e]
  rw [integral_finsetSum _ (fun _ _ => integrable_triple hr (by fun_prop)),unpack,mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun _ _ => integrable_triple hr (by fun_prop))]
  simp_rw [integral_const_mul,coordinate hr]
  simp [mul_comm]

lemma second_exact : (∫ x, ‖x‖^2 ∂cube r) = 3*factor r :=
  total_variance (volume : Measure T) Slice.triple_dim hr

theorem even_part {f g : T → ℝ} (hf : Continuous f) (h : ∀ x, f x + f (-x) = 2 * g x) :
    (∫ x, f x ∂cube r) = ∫ x, g x ∂cube r := by
  have e : (∫ x, f x + f (-x) ∂cube r) = ∫ x, 2 * g x ∂cube r :=
    integral_congr_ae (Eventually.of_forall h)
  rw [integral_add (integrable_triple hr hf)
    (integrable_triple hr (f:=fun x => f (-x)) (hf.comp continuous_neg)),reflect,integral_const_mul] at e
  linarith

#print axioms unpack
#print axioms reflect
#print axioms packed_inner
#print axioms second_exact
#print axioms even_part
end YMCS.Torus.WilsonLoop.Marked.Ball
