import LoopMarkedCoordinate
import Mathlib.Probability.Independence.Integration

/-!
# Full covariance on the independent clipped color triples
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)

def product (ι : Type) [Fintype ι] (r : ℝ) :=
  YMCS.Conditioned.product (ι:=ι) (volume : Measure T) r

variable {ι : Type} [Fintype ι]
include hr

theorem integrable_product {D : Type} [NormedAddCommGroup D] {f : (ι → T) → D}
    (h : Continuous f) : Integrable f (product ι r) := by
  letI : IsProbabilityMeasure (product ι r) := YMCS.Gibbs.prob_cube ι _ hr
  have t := YMCS.Gibbs.cube (I:=ι) (volume : Measure T) hr
  have z := h.continuousOn.integrableOn_compact (μ:=product ι r) t.compact
  unfold IntegrableOn at z
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂product ι r, _ from t.full)] at z
  exact z

theorem marginal (i : ι) {f : T → ℝ} (hf : Continuous f) :
    (∫ X, f (X i) ∂product ι r) = ∫ x, f x ∂cube r := by
  letI : IsProbabilityMeasure (cube r) := YMCS.Conditioned.prob (volume : Measure T) hr
  have h : MeasurePreserving (fun X : ι → T => X i) (product ι r) (cube r) :=
    measurePreserving_eval (fun _ : ι => cube r) i
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

theorem slot_mean (i : ι) (a : Axis) :
    (∫ X, X i a ∂product ι r) = 0 :=
  (marginal hr i (f:=fun x => x a) (by fun_prop)).trans (coord_mean _ _)

theorem slot_cov (i j : ι × Axis) :
    (∫ X, X i.1 i.2 * X j.1 j.2 ∂product ι r) = if i=j then factor r else 0 := by
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  simp only [Prod.mk.injEq]
  by_cases h : i = j
  · subst j
    rw [marginal hr i (f:=fun x => x a*x b) (by fun_prop),coordinate hr]
    simp
  rw [if_neg (by simp [h])]
  letI : IsProbabilityMeasure (cube r) := YMCS.Conditioned.prob (volume : Measure T) hr
  have hp : ProbabilityTheory.iIndepFun (fun i (X : ι → T) => X i) (product ι r) :=
    ProbabilityTheory.iIndepFun_pi (μ:=fun _ : ι => cube r)
      (X:=fun _ => id) (fun _ => aemeasurable_id)
  have hh : ProbabilityTheory.IndepFun (fun X : ι → T => X i a) (fun X => X j b)
      (product ι r) :=
    (hp.indepFun h).comp (φ:=fun x : T => x a) (ψ:=fun x : T => x b)
      (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))
  have d := hh.integral_mul_eq_mul_integral
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.aestronglyMeasurable (by fun_prop))
  rw [slot_mean hr i a,zero_mul] at d
  exact d

#print axioms integrable_product
#print axioms marginal
#print axioms slot_mean
#print axioms slot_cov
end YMCS.Torus.WilsonLoop.Marked.Ball

