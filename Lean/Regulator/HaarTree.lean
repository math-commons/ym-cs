import HaarSections
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}


open MeasureTheory
open scoped Classical
namespace Slice
open Cells Schur.Estimate LatticePaths

def takeFree (l : ℕ+) (M : Shape) (U : Field (fine l M)) : Moving l M :=
  fun e => project l M U e.val

lemma frame_cont (l : ℕ+) (M : Shape) (x : Site (fine l M)) :
    Continuous (fun U => frame l M U x) := along_continuous _ _

lemma cont_project (l : ℕ+) (M : Shape) : Continuous (project l M) := by
  refine continuous_pi (fun e => ?_)
  exact ((frame_cont l M e.1).mul (continuous_apply e)).mul
    (frame_cont l M (step e.1 e.2)).inv

lemma measurable_free (l : ℕ+) (M : Shape) : Measurable (takeFree l M) :=
  measurable_pi_lambda _ (fun e => (measurable_pi_apply e.val).comp (cont_project l M).measurable)

theorem free_law (l : ℕ+) (M : Shape) :
    MeasurePreserving (takeFree l M) (prior (fine l M)) (law (Free l M)) := by
  let g := takeFree l M ∘ (separate l M).symm
  have hg : Measurable g := (measurable_free _ _).comp (separate l M).symm.measurable
  have h (t : Held l M) : ∃ a b : Moving l M, ∀ z, g (t,z) = a * z * b := by
    let W := (separate l M).symm (t,1)
    refine ⟨fun e => frame l M W e.val.1,
      fun e => (frame l M W (step e.val.1 e.val.2))⁻¹,fun z => ?_⟩
    have e : frame l M ((separate l M).symm (t,z)) = frame l M W :=
      frame_depends (fun i => (fixed_value t z i).trans (fixed_value t 1 i).symm)
    funext i
    simp only [g,Function.comp_apply,takeFree,project,rotate,e,Pi.mul_apply]
    rw [← show i.val = (i:Edge l M) from rfl,free_value t z i]
  have k := (release g hg h).comp (split_measure l M)
  rw [show g ∘ separate l M = takeFree l M from funext fun U =>
    congrArg (takeFree l M) ((separate l M).symm_apply_apply U)] at k
  exact k

theorem restored (l : ℕ+) (M : Shape) (U : Field (fine l M)) :
    restore l M (takeFree l M U) = project l M U := by
  apply (separate l M).injective
  rw [restore,MeasurableEquiv.apply_symm_apply]
  exact Prod.ext (funext fun i => (tree_iff.mp (on_project l M U) i).symm) rfl

lemma measurable_restore (l : ℕ+) (M : Shape) : Measurable (restore l M) :=
  (separate l M).symm.measurable.comp (measurable_const.prodMk measurable_id)

/-- Gauge fixing for any complex integrand invariant under these
root-fixing changes of frame. No positivity assumption. -/
theorem discard (l : ℕ+) (M : Shape) {F : Field (fine l M) → ℂ} (hf : Measurable F)
    (hinv : ∀ U, F (project l M U) = F U) :
    (∫ U, F U ∂prior (fine l M)) = ∫ z, F (restore l M z) ∂law (Free l M) := by
  have h := free_law l M
  have a := (hf.comp (measurable_restore l M)).aestronglyMeasurable
    (μ := Measure.map (takeFree l M) (prior (fine l M)))
  have e := integral_map h.measurable.aemeasurable a
  rw [h.map_eq] at e
  simpa only [Function.comp_apply,restored,hinv] using e.symm

end Slice

end
end YMCS.Torus.Vacuum
