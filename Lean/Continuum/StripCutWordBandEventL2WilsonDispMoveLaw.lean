import StripCutWordBandEventL2WilsonDispMoveWord
/-! Translation invariance for the real spatial probability, on every Borel set at every finite cutoff. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Spatial
open Rigid Rectangle
variable {β : ℝ} {A B : ℕ}

lemma shift_flag (z : Plane.Base N) (S : Set (Links N)) (h : MeasurableSet S) :
    shifted z (flag S h) = flag (shift z ⁻¹' S) ((shift_cont z).measurable h) := by
  have a : (shifted z (flag S h)).f =
      (flag (shift z ⁻¹' S) ((shift_cont z).measurable h)).f := by
    funext X
    by_cases b : shift z X ∈ S <;> simp [shifted, Mask.pull,flag,b]
  exact congrArg (fun f : Mask (Links N) => f) (by
    generalize shifted z (flag S h) = u at *
    generalize flag (shift z ⁻¹' S) _ = v at *
    cases u
    cases v
    simp only at a
    congr)

theorem law_shift (z : Plane.Base (dim 1 A B)) (p : 0 ≤ β) (k : ℤ) (m n : ℕ) :
    MeasurePreserving (shift z) (law β k A B m n) (law β k A B m n) := by
  haveI := law_probability p k A B m n
  refine ⟨(shift_cont z).measurable,Measure.ext fun S h => ?_⟩
  rw [Measure.map_apply (shift_cont z).measurable h]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (law β k A B m n).real _ = (law β k A B m n).real S
  rw [law_event p k m n ((shift_cont z).measurable h),law_event p k m n h,
    ← shift_flag,← slide_marked]

end Spatial

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
