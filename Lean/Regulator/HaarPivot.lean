import ExactBlocking
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

variable {J : Type}

def hit (j : J) (z : SU) (U : J → SU) := fun i => if i = j then z * U i else U i

lemma hit_self (j : J) (z : SU) (U : J → SU) : hit j z U j = z * U j := if_pos rfl

lemma hit_off {i j : J} (d : i ≠ j) (z : SU) (U : J → SU) : hit j z U i = U i := if_neg d

lemma hit_meas (j : J) :
    Measurable (Function.uncurry (hit j)) := by
  apply measurable_pi_lambda
  intro i
  by_cases e : i = j
  · simp only [Function.uncurry,hit,e,if_true]
    exact measurable_fst.mul ((measurable_pi_apply j).comp measurable_snd)
  · simp only [Function.uncurry,hit,if_neg e]
    exact (measurable_pi_apply i).comp measurable_snd

variable [Fintype J]

lemma hit_preserves (j : J) (z : SU) : MeasurePreserving (hit j z) (law J) (law J) := by
  let a : J → SU := fun i => if i = j then z else 1
  have e : hit j z = fun U => a * U * (1:J → SU) := by
    funext U i
    simp [hit,a,ite_mul]
  rw [e]
  exact fixed_frame _ _

lemma unit_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (h : Measurable f) (v : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : Integrable f μ :=
  Integrable.of_bound h.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (v x).1]; exact (v x).2)

theorem integrate_hit (j : J) {F : (J → SU) → ℝ} (h : Measurable F)
    (v : ∀ U, F U ∈ Set.Icc (0:ℝ) 1) :
    (∫ U, F U ∂law J) = ∫ U, ∫ z, F (hit j z U) ∂haar ∂law J := by
  have a : Integrable (Function.uncurry fun z U => F (hit j z U)) (haar.prod (law J)) :=
    unit_int (h.comp (hit_meas j)) (fun _ => v _)
  rw [← integral_integral_swap a]
  have e (z : SU) : (∫ U, F (hit j z U) ∂law J) = ∫ U, F U ∂law J := by
    have k := hit_preserves j z
    have m := integral_map k.measurable.aemeasurable
      (h.aestronglyMeasurable (μ := Measure.map (hit j z) (law J)))
    rw [k.map_eq] at m
    exact m.symm
  simp only [e,integral_const,probReal_univ,one_smul]

lemma shift (f : SU → ℝ) (h : Measurable f) (a b : SU) :
    (∫ z, f (a*z*b) ∂haar) = ∫ z, f z ∂haar := by
  letI := right_haar
  have k : MeasurePreserving (fun z => a*z*b) haar haar :=
    (measurePreserving_mul_right _ b).comp (measurePreserving_mul_left _ a)
  have m := integral_map k.measurable.aemeasurable
    (h.aestronglyMeasurable (μ := Measure.map (fun z => a*z*b) haar))
  rw [k.map_eq] at m
  exact m.symm

end
end YMCS.Torus.Vacuum.Forest
