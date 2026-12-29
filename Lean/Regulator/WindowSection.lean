import TreeWindow
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

namespace Window
variable (D : Window l M) {F : Field (fine l M) → ℂ}

/-- The Haar integral with the retained indicator includes the exact
kernel normalizer. It is a set integral over free links. -/
theorem section_eq (h : Admitted F) (s : ℝ) (V : Field M) :
    D.cut.applyK s F V =
      ∫ z in D.fiber V, kernel l M s (restore l M z) V • F (restore l M z)
        ∂law (Free l M) := by
  let f := fun z => kernel l M s (restore l M z) V • F (restore l M z)
  have m : Measurable f := ((meas_kernel l M s).comp
    ((measurable_restore l M).prodMk measurable_const)).smul
      (h.meas.comp (measurable_restore _ _))
  have a := (m.indicator (D.measurable_fiber V)).aestronglyMeasurable
    (μ := Measure.map (takeFree l M) (prior (fine l M)))
  have e := integral_map (free_law l M).measurable.aemeasurable a
  rw [(free_law l M).map_eq,integral_indicator (D.measurable_fiber V)] at e
  rw [Cut.applyK,show (fun z => kernel l M s (restore l M z) V • F (restore l M z)) = f
    from rfl,e]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    simp only [Set.indicator,fiber,Set.mem_setOf_eq,f,restored,
      Cut.K,cut,kernel,same_prediction,show F (project l M U) = F U from h.inv _ _]
    split <;> simp

theorem closed (h : Admitted F) (hs : 0 ≤ s) : Admitted (D.cut.applyK s F) := by
  refine ⟨D.cut.meas_apply s h.meas,D.cut.int_apply hs h.int,?_⟩
  intro g V
  have hm : Measurable (fun U => D.cut.K s U (rotate g V) • F U) :=
    ((D.cut.measK s).comp (measurable_id.prodMk measurable_const)).smul h.meas
  rw [Cut.applyK,Cut.applyK,change_variables (expand l M g) hm]
  exact integral_congr_ae (Eventually.of_forall fun U => by simp only [D.rotate_K,h.inv])

lemma cast (D : Window l M) (s : ℝ) (F : Field (fine l M) → ℝ) :
    (fun V => ((D.cut.applyK s F V:ℝ):ℂ)) =
      D.cut.applyK s (fun U => (F U:ℂ)) := by
  funext V
  simp only [Cut.applyK,smul_eq_mul,← integral_complex_ofReal,Complex.ofReal_mul,
    Complex.real_smul]

theorem real_section {F : Field (fine l M) → ℝ} (h : Admitted (fun U => (F U:ℂ)))
    (s : ℝ) (V : Field M) :
    D.cut.applyK s F V =
      ∫ z in D.fiber V, kernel l M s (restore l M z) V * F (restore l M z)
        ∂law (Free l M) := by
  apply Complex.ofReal_injective
  have e := congrFun (D.cast s F) V
  rw [e,D.section_eq h]
  simp only [← integral_complex_ofReal,Complex.ofReal_mul,Complex.real_smul]

end Window

end
end YMCS.Torus.Vacuum.Comparison
