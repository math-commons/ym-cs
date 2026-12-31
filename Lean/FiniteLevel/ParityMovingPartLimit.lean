import ParityFourthReal
import ParityDualCovariance
/-!
# Continuity in the moving angular background for every fixed high coefficient
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
open Torus.WilsonLoop.Marked
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (tag : α → Option (Fin 2)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin 2 ↪ ι) (hit : Support V j tag)

variable (w : ℝ → α → ℂ) (hw : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, ‖w t a‖ ≤ 1)
    (c : ∀ a, Tendsto (fun t => w t a) (𝓝 0) (𝓝 (v a)))
    (k : Option (Fin 2)) (d : ℕ)

include row hw c
theorem part_limit :
    MarkLimit (gaussian ι P) (fun t => part V P tag (w t) s k d)
      (part V P tag v s k d) := by
  let D := V.family (twice P s) (fixed _ _ row)
  have nn (a : α) : 0 ≤ D.sup a := mul_nonneg (D.Cnn a) (pow_nonneg D.Bnn _)
  let f := fun (t : ℝ) (a : α) (X : ι → Colour.Triple) =>
    if V.p a = d then item V (twice P s) tag (w t) k X a else 0
  have b : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a X, ‖f t a X‖ ≤ D.sup a := by
    filter_upwards [hw] with t h a X
    unfold f item
    split_ifs
    · rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (h a)).trans ((D.bound a X).trans ?_)
      apply mul_le_mul_of_nonneg_left _ (D.Cnn a)
      simpa using prod_le_prod (s := univ)
        (f := fun j => D.Q (X (D.slot a j))) (g := fun _ => D.B)
        (fun j _ => D.Qnn _) (fun j _ => D.top _)
    all_goals exact (norm_zero.trans_le (nn a))
  refine ⟨Eventually.of_forall fun t => ?_,⟨∑' a, D.sup a,?_⟩,Eventually.of_forall fun X => ?_⟩
  · apply Measurable.aestronglyMeasurable
    apply Measurable.tsum (f:=f t)
    intro a
    unfold f item
    split_ifs
    · exact measurable_const.mul (D.meas a)
    all_goals exact measurable_const
  · filter_upwards [b] with t h
    apply Eventually.of_forall
    intro X
    exact (Summable.of_norm_bounded D.abs (fun a => h a X)).hasSum.norm_le_of_bounded
      D.abs.hasSum (fun a => h a X)
  unfold part
  apply tendsto_tsum_of_dominated_convergence D.abs
  · intro a
    unfold item
    split_ifs
    · exact (c a).mul_const _
    all_goals exact tendsto_const_nhds
  filter_upwards [b] with t h a using h a X

#print axioms part_limit
end YMCS.Curvature.Jet.Response
end
