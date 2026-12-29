import OrthogonalLaw
import PhysicalMask

namespace YMCS.OutputRow
open Finset Occurrence Masked RootSplit CountableRows Vertices MeasureTheory PatchLaw
noncomputable section

variable {ι α E : Type*} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (V : Input ι α E ℂ) (P : Parameters)

variable [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure]

/-- This is equality of the *exponentials* on the physical product of
balls. It concerns the unmasked integrand with its value at X=0 removed.
The orthogonal maps can depend on the pair of backgrounds. -/
def Rotated (v w : α → ℂ) : Prop :=
  ∃ R : ι → E ≃ₗᵢ[ℝ] E, ∀ X : ι → E, (∀ i, ‖X i‖ ≤ P.δ/P.t) →
    Complex.exp (exponent V P univ v X) =
    Complex.exp (exponent V P univ w (fun i => R i (X i)))

variable (physical : Physical V) {v w : α → ℂ} (same : Rotated V P v w)
include physical same

theorem all_masks (A : Finset ι) : actual V P μ A v = actual V P μ A w := by
  obtain ⟨R,h⟩ := same
  have comm (X : ι → E) : keep P A (fun i => R i (X i)) = fun i => R i (keep P A X i) := by
    funext i
    simp only [keep,Input.clip,LinearIsometryEquiv.norm_map]
    split_ifs <;> simp
  let ν := Conditioned.product (ι := ι) μ (P.δ/P.t)
  have pr := Conditioned.rotations μ (div_pos (P.tp.trans_le P.td) P.tp) R
  have g := integral_map (μ := ν) pr.measurable.aemeasurable
    (Complex.continuous_exp.measurable.comp (PatchLaw.meas V P A w)).aestronglyMeasurable
  unfold ν at g
  rw [pr.map_eq] at g
  change _ = ∫ X, Complex.exp (exponent V P A w X) ∂ν
  refine Eq.trans ?_ g.symm
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun X => ?_
  change Complex.exp (exponent V P A v X) =
    Complex.exp (exponent V P A w (fun i => R i (X i)))
  rw [masked V P physical,masked V P physical A w,comm,h _ (kept P A X)]

theorem roots (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) (hv : ∀ a, ‖v a‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1) :
    parts V P μ v = parts V P μ w := by
  funext x B
  apply invert _ B
  intro A
  rw [localSum V P μ dim row slack _ hv,localSum V P μ dim row slack _ hw]
  exact congrArg (fun f => delta f x A) (funext (all_masks V P μ physical same))

end
end YMCS.OutputRow
