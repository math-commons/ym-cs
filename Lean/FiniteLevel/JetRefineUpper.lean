import JetRefineProbe
/-!
# An upper integral for probes evaluated with arbitrary chart representatives
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Probe
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Infimum over integrable pointwise majorants. This avoids any
measurability assumption on a choice of a retained representative.
On an integrable reading it agrees with the ordinary expectation. -/
def upper (f : Ω → ℝ) :=
  sInf {y : ℝ | ∃ g : Ω → ℝ, Integrable g μ ∧ (∀ X, f X ≤ g X) ∧ y = ∫ X, g X ∂μ}

variable [IsProbabilityMeasure μ] {f : Ω → ℝ}

theorem bracket {g : Ω → ℝ} (hg : Integrable g μ) {C : ℝ} (q : ∀ X, |g X - f X| ≤ C) :
    |(∫ X, g X ∂μ) - upper μ f| ≤ C := by
  let S := {y : ℝ | ∃ h : Ω → ℝ, Integrable h μ ∧ (∀ X, f X ≤ h X) ∧ y = ∫ X, h X ∂μ}
  have u : (∫ X, g X ∂μ) + C ∈ S := by
    refine ⟨fun X => g X + C,hg.add (integrable_const _),fun X => ?_,?_⟩
    · linarith [(abs_le.mp (q X)).1]
    rw [integral_add hg (integrable_const C),integral_const]
    simp
  have v : ∀ y ∈ S, (∫ X, g X ∂μ) - C ≤ y := by
    rintro y ⟨h,b,d,rfl⟩
    have a : ∀ X, g X - C ≤ h X := fun X =>
      (show g X - C ≤ f X by linarith [(abs_le.mp (q X)).2]).trans (d X)
    have k := integral_mono (hg.sub (integrable_const C)) b a
    simp only [Pi.sub_apply,integral_sub hg (integrable_const C),integral_const,
      probReal_univ,one_smul] at k
    exact k
  have l := le_csInf (s:=S) ⟨_,u⟩ v
  have w := csInf_le (s:=S) ⟨_,v⟩ u
  change |(∫ X, g X ∂μ) - sInf S| ≤ C
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem ordinary (hf : Integrable f μ) : upper μ f = ∫ X, f X ∂μ :=
  (sub_eq_zero.mp (abs_nonpos_iff.mp (bracket μ hf (f:=f) (C:=0) (by simp)))).symm

#print axioms bracket
#print axioms ordinary
end Probe
end YMCS.Marked.XJ.Match.Compatible
end
