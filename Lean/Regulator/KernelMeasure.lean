import HaarTree
import Mathlib.MeasureTheory.Integral.Pi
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

local instance : MeasurableSpace Block := borel Block
local instance : BorelSpace Block := ⟨rfl⟩
local instance : SecondCountableTopology Block := by
  change SecondCountableTopology (Color → Color → ℂ)
  infer_instance

/-- The global map can jump at the fallback surface. Only
measurability is used in exact Haar integrations. -/
lemma meas_prediction {J : Type} [Fintype J] (x : Site M) (w : J → ℂ)
    (p : J → List Dir) (b : List Dir) :
    Measurable (fun U : Field M => prediction U x w p b) := by
  let A (U : Field M) := avg w (fun j => ((links U).along x (p j)).val)
  have ha : Continuous A := by
    refine continuous_matrix (fun i j => ?_)
    exact continuous_finsetSum _ (fun r _ => continuous_const.mul
      ((along_continuous x (p r)).subtype_val.matrix_elem i j))
  have h : Continuous (fun U => Prediction.size (A U)) := cont_size.comp ha
  exact Measurable.ite (measurableSet_le measurable_const h.measurable)
    ((Complex.continuous_ofReal.comp h).measurable.inv.smul ha.measurable)
    (along_continuous x b).subtype_val.measurable

theorem meas_predict (l : ℕ+) (M : Shape) : Measurable (predict l M) := by
  apply measurable_pi_lambda
  rintro ⟨x,i⟩
  have h : MeasurableEmbedding (fun g : SU => g.val) :=
    by
      apply Topology.IsClosedEmbedding.measurableEmbedding
      exact su_compact.isClosed.isClosedEmbedding_subtypeVal
  apply h.measurable_comp_iff.mp
  exact (meas_prediction (start l x) (grid l M).w (fun r => staple l i r)
    (TreeQuotient.segment i l.val))

def factor (s : ℝ) (g : SU) := Real.exp (-(s * defect g))
def normal (s : ℝ) := ∫ g, factor s g ∂haar
def std (s : ℝ) (V : Field M) : ℝ := ∏ e, factor s (V e)
def kernel (l : ℕ+) (M : Shape) (s : ℝ) (U : Field (fine l M)) (V : Field M) :=
  std s (V * (predict l M U)⁻¹) / normal s ^ Fintype.card (Site M × Axis)

lemma cont_factor (s : ℝ) : Continuous (factor s) :=
  Real.continuous_exp.comp (continuous_const.mul defect_continuous).neg

lemma normal_pos (s : ℝ) : 0 < normal s :=
  integral_pos_of_integrable_nonneg_nonzero (x := 1) (cont_factor s)
    ((cont_factor s).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'

lemma cont_std (s : ℝ) : Continuous (std (M := M) s) :=
  continuous_finsetProd _ (fun _ _ => (cont_factor s).comp (continuous_apply _))

theorem kernel_mass (s : ℝ) (U : Field (fine l M)) :
    ∫ V, kernel l M s U V ∂prior M = 1 := by
  letI := right_haar
  have h : MeasurePreserving (fun V => V * (predict l M U)⁻¹) (prior M) (prior M) := by
    unfold prior
    exact measurePreserving_mul_right _ _
  have a := (cont_std s (M := M)).measurable.aestronglyMeasurable
    (μ := Measure.map (fun V => V * (predict l M U)⁻¹) (prior M))
  have e := integral_map h.measurable.aemeasurable a
  rw [h.map_eq] at e
  unfold kernel
  rw [integral_div,← e]
  have v : (∫ V : Field M, std s V ∂prior M) =
      normal s ^ Fintype.card (Site M × Axis) := integral_fintype_prod_eq_pow _
  rw [v,div_self (pow_ne_zero _ (normal_pos s).ne')]

theorem kernel_bound {s : ℝ} (hs : 0 ≤ s) (U : Field (fine l M)) (V : Field M) :
    ‖kernel l M s U V‖ ≤ 1 / normal s ^ Fintype.card (Site M × Axis) := by
  have hh (g) : factor s g ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hs (by unfold defect; linarith [trace_le g])))
  have a (V : Field M) : 0 ≤ std s V := prod_nonneg (fun _ _ => (Real.exp_pos _).le)
  have b := pow_pos (normal_pos s) (Fintype.card (Site M × Axis))
  rw [kernel,Real.norm_of_nonneg (div_nonneg (a _) b.le)]
  exact div_le_div_of_nonneg_right (prod_le_one (fun _ _ => (Real.exp_pos _).le)
    (fun _ _ => hh _)) b.le

theorem meas_kernel (l : ℕ+) (M : Shape) (s : ℝ) :
    Measurable (Function.uncurry (kernel l M s)) :=
  ((cont_std s).measurable.comp
    (measurable_snd.mul ((meas_predict l M).comp measurable_fst).inv)).div_const _

end Slice

end
end YMCS.Torus.Vacuum
