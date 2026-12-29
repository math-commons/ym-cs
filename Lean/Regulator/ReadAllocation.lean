import RotateMasks
import ReadReal

namespace YMCS.OutputRow
open Finset Occurrence Masked RootSplit CountableRows Vertices MeasureTheory PatchLaw
noncomputable section

variable {ι α E : Type*} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (V : Input ι α E ℂ) (P : Parameters)

variable [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure]

open AbsoluteSeries AbsoluteComposition Evaluation Ward

variable {J X : Type*} (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) (γ : α → J →₀ ℕ) {v : α → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1)
    (T : J → Series X) (ht : ∀ j, ‖T j‖ ≤ 1)

def background (u : X → ℝ) := fun j => Scalar.value (T j) u

def decorated (v : α → ℂ) (u : X → ℝ) := TaylorLog.decorate γ (background T u) v

include ht
lemma maps_ball (u : X → ℝ) (hu : Scalar.fitsUnit u) (j : J) :
    ‖background T u j‖ ≤ 1 := by
  rw [background,← Scalar.read u _ hu]
  exact (contract _ _).trans (ht _)

include hv
omit [Countable α] in
lemma admissible (u : X → ℝ) (hu : Scalar.fitsUnit u) (a : α) :
    ‖decorated γ T v u a‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ ((character _ (maps_ball T ht u hu)).le (γ a))
    (norm_nonneg _) (hv a))

include dim row slack
theorem individual (x : ι) (u : X → ℝ) (hu : Scalar.fitsUnit u) :
    Scalar.value (subst (output V P μ γ v x) T) u =
      part (parts V P μ (decorated γ T v u)) x := by
  let F := output V P μ γ v x
  let χ := Scalar.realTest u hu
  let z := character _ (maps_ball T ht u hu)
  have e (i) : evaluate χ (T i) = z.atM (Finsupp.single i 1) :=
    (Scalar.read u _ hu).trans (point _ (maps_ball T ht u hu) i).symm
  have h := (test χ).hasSum (exists_action T ht F).1.hasSum
  have r := (test z).hasSum (AbsoluteSeries.reconstruct F)
  have he : evaluate χ (subst F T) = evaluate z F :=
    h.unique (r.congr_fun fun m => reads F T χ z e m)
  rw [← Scalar.read u _ hu,he]
  exact value V P μ dim row slack γ hv x _ _

theorem equal (physical : Physical V) {u w : X → ℝ} (hu : Scalar.fitsUnit u)
    (hw : Scalar.fitsUnit w) (rot : Rotated V P (decorated γ T v u) (decorated γ T v w))
    (x : ι) :
    Scalar.value (subst (output V P μ γ v x) T) u =
    Scalar.value (subst (output V P μ γ v x) T) w := by
  rw [individual V P μ dim row slack γ hv T ht _ _ hu,
    individual V P μ dim row slack γ hv T ht _ _ hw,
    roots V P μ physical rot dim row slack (admissible γ hv T ht u hu) (admissible γ hv T ht w hw)]

end
end YMCS.OutputRow
