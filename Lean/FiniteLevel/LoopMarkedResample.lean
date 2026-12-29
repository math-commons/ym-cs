import LoopMarkedSlots

/-!
# Resampling a single clipped triple preserves the product law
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

include hr

lemma resample (i : ι) :
    MeasurePreserving (fun p : (ι → T) × T => Function.update p.1 i p.2)
      ((product ι r).prod (cube r)) (product ι r) := by
  letI : IsProbabilityMeasure (cube r) := YMCS.Conditioned.prob (volume : Measure T) hr
  letI : IsProbabilityMeasure (product ι r) := YMCS.Gibbs.prob_cube ι _ hr
  let f : (ι → T) × T → ι → T := fun p => Function.update p.1 i p.2
  have m : Measurable f := measurable_update'
  refine ⟨m,?_⟩
  change Measure.map f _ = Measure.pi (fun _ : ι => cube r)
  refine (Measure.pi_eq fun s hs => ?_).symm
  let u := fun j => if j = i then Set.univ else s j
  have e : f ⁻¹' Set.univ.pi s = (Set.univ.pi u) ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_prod]
    constructor
    · intro h
      refine ⟨?_,by simpa [f] using h i⟩
      intro j
      by_cases a : j = i
      · simp [u,a]
      simpa [u,f,a] using h j
    rintro ⟨h,v⟩ j
    by_cases a : j = i
    · simpa [a,f]
    simpa [u,f,a] using h j
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs),e,Measure.prod_prod]
  change Measure.pi (fun _ : ι => cube r) (Set.univ.pi u) * cube r (s i) = _
  rw [Measure.pi_pi,← Finset.prod_erase_mul _ (fun j => cube r (u j)) (mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => cube r (s j)) (mem_univ i)]
  have b : cube r (u i) = 1 := by simp [u]
  rw [b,mul_one]
  congr 1
  exact prod_congr rfl (fun j hj => by simp [u,(mem_erase.mp hj).1])

theorem resample_integral (i : ι) {f : (ι → T) → ℝ} (hf : Continuous f) :
    (∫ X, f X ∂product ι r) =
      ∫ X, (∫ x, f (Function.update X i x) ∂cube r) ∂product ι r := by
  letI : IsProbabilityMeasure (cube r) := YMCS.Conditioned.prob (volume : Measure T) hr
  letI : IsProbabilityMeasure (product ι r) := YMCS.Gibbs.prob_cube ι _ hr
  have h := resample hr i
  have j := h.integrable_comp_of_integrable (integrable_product hr hf)
  conv_lhs => rw [← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ j

#print axioms resample
#print axioms resample_integral
end YMCS.Torus.WilsonLoop.Marked.Ball
