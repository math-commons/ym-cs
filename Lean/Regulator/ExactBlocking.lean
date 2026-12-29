import CornerCovariance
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

/-- No small-field restriction. The same operator acts on complex and
positive densities, and includes the normalization for every output. -/
def integrand (l : ℕ+) (M : Shape) (s : ℝ) (F : Field (fine l M) → ℂ)
    (U : Field (fine l M)) (V : Field M) := F U * (kernel l M s U V : ℂ)

def push (l : ℕ+) (M : Shape) (s : ℝ) (F : Field (fine l M) → ℂ) (V : Field M) :=
  ∫ U, integrand l M s F U V ∂prior (fine l M)

structure Admitted {M : Shape} (F : Field M → ℂ) : Prop where
  meas : Measurable F
  int : Integrable F (prior M)
  inv : ∀ g U, F (rotate g U) = F U

lemma rotations (g : Frames M) : MeasurePreserving (rotate g) (prior M) (prior M) := by
  let a : Field M := fun e => g e.1
  let b : Field M := fun e => (g (step e.1 e.2))⁻¹
  have e : rotate g = (fun U => a * U * b) := by funext U p; rfl
  rw [e]
  exact fixed_frame a b

lemma change_variables (g : Frames M) {F : Field M → ℂ} (h : Measurable F) :
    (∫ U, F U ∂prior M) = ∫ U, F (rotate g U) ∂prior M := by
  have e := integral_map (rotations g).measurable.aemeasurable
    (h.aestronglyMeasurable (μ := Measure.map (rotate g) (prior M)))
  rw [(rotations g).map_eq] at e
  exact e

namespace Admitted
variable {F : Field (fine l M) → ℂ} (hf : Admitted F)
include hf

lemma joint_meas (s : ℝ) : Measurable (Function.uncurry (integrand l M s F)) :=
  (hf.meas.comp measurable_fst).mul (Complex.continuous_ofReal.measurable.comp
    (meas_kernel l M s))

lemma joint_int {s : ℝ} (hs : 0 ≤ s) : Integrable (Function.uncurry (integrand l M s F))
    ((prior (fine l M)).prod (prior M)) := by
  refine (hf.int.comp_fst (prior M)).mul_bdd
    (Complex.continuous_ofReal.measurable.comp (meas_kernel l M s)).aestronglyMeasurable
    (c := 1 / normal s ^ Fintype.card (Site M × Axis)) ?_
  exact Eventually.of_forall fun p => by
    simp only [Complex.norm_real]
    exact kernel_bound hs _ _

theorem slice_formula (s : ℝ) (V : Field M) :
    push l M s F V =
      ∫ z, integrand l M s F (restore l M z) V ∂law (Free l M) := by
  refine discard l M (F := fun U => integrand l M s F U V)
    ((hf.joint_meas s).comp (measurable_id.prodMk measurable_const)) ?_
  intro U
  rw [integrand,integrand,kernel,kernel,same_prediction,project,hf.inv]

theorem closed {s : ℝ} (hs : 0 ≤ s) : Admitted (push l M s F) := by
  refine ⟨(hf.joint_meas s).stronglyMeasurable.integral_prod_left.measurable,
    (hf.joint_int hs).integral_prod_right,?_⟩
  intro g V
  let G : Frames (fine l M) := g ∘ parent l M
  have ge : cornersOf l M G = g := funext fun y => by simp [G,cornersOf,parent_start]
  rw [push,push,change_variables G (F := fun U => integrand l M s F U (rotate g V))
    ((hf.joint_meas s).comp (measurable_id.prodMk measurable_const))]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    simp only [integrand,hf.inv]
    rw [← ge,kernel_covariant]

theorem total {s : ℝ} (hs : 0 ≤ s) :
    (∫ V, push l M s F V ∂prior M) = ∫ U, F U ∂prior (fine l M) := by
  change (∫ V, ∫ U, integrand l M s F U V ∂prior (fine l M) ∂prior M) = _
  rw [← integral_integral_swap (hf.joint_int hs)]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    simp only [integrand,integral_const_mul,integral_complex_ofReal,kernel_mass,
      Complex.ofReal_one,mul_one]

end Admitted

end Slice

end
end YMCS.Torus.Vacuum
