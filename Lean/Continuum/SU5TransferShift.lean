import SU5TransferLocal
import CloverTranslation
/-! An arbitrary finite linear combination of local masks at unrelated anchor sites. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.Unpaired
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q : ι → Mesh 1}


def patch (x : Site N) (f : Probe) (U : Field N) : ℂ :=
  (f.f (input (slide x U)) : ℂ)

lemma patch_int (β : ℝ) (k : ℤ) (x : Site N) (f : Probe) :
    Integrable (fun U => density β k U * patch x f U) (prior N) := by
  have a := (slide_law x).measurable
  have b := Complex.continuous_ofReal.measurable.comp
    (f.meas.comp (input_cont.measurable.comp a))
  refine (density_integrable β k).norm.mono'
    (((density_continuous β k).measurable.mul b).aestronglyMeasurable) ?_
  refine .of_forall fun U => ?_
  change ‖density β k U * patch x f U‖ ≤ ‖density β k U‖
  rw [norm_mul,patch,Complex.norm_real,Real.norm_of_nonneg (f.pos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (f.hi _)

lemma patch_norm (β : ℝ) (k : ℤ) (x : Site N) (f : Probe) :
    ‖expectation β k (patch x f)‖ = readout β k N f := by
  have m := slide_law x
  rw [readout,expectation,expectation]
  have eq : (∫ U : Field N, density β k U * (f.f (input U) : ℂ) ∂prior N) =
      ∫ U, density β k U * patch x f U ∂prior N := by
    conv_lhs => rw [← m.map_eq]
    rw [integral_map m.measurable.aemeasurable]
    · simp only [density_slide,patch]
    rw [m.map_eq]
    exact ((density_continuous β k).measurable.mul
      (Complex.continuous_ofReal.measurable.comp (f.meas.comp input_cont.measurable))).aestronglyMeasurable
  rw [eq]

variable {n : ℕ}

def pieces (x : Fin n → Site N) (c : Fin n → ℂ) (f : Fin n → Probe) (U : Field N) :=
  ∑ j, c j * patch (x j) (f j) U

lemma pieces_eq (β : ℝ) (k : ℤ) (x : Fin n → Site N) (c : Fin n → ℂ) (f : Fin n → Probe) :
    expectation β k (pieces x c f) = ∑ j, c j * expectation β k (patch (x j) (f j)) := by
  have b : (fun U => density β k U * pieces x c f U) = fun U =>
      ∑ j, c j * (density β k U * patch (x j) (f j) U) := by
    funext U
    rw [pieces,mul_sum]
    exact sum_congr rfl (fun j _ => mul_left_comm _ _ _)
  rw [expectation,b,integral_finsetSum _ (fun j _ =>
    (patch_int β k (x j) (f j)).const_mul (c j)),Finset.sum_div]
  simp only [expectation,integral_const_mul,mul_div_assoc]

end YMCS.Marked.Shell.Unpaired
end
