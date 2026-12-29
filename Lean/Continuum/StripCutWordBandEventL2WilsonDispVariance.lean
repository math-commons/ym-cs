import StripCutWordBandEventL2WilsonDispSmear
/-! On any one-slice probability law the Laplace transform of total dispersion bounds four times the variance of the original smeared observable. -/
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
open Rectangle
variable {x : Plane.Base N} {e : Plane.Edge N}
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}

variable [IsProbabilityMeasure μ₀]

def damping (μ₀ : Measure (Links N)) (r : ℕ) (E : Finset (Plane.Edge N)) :=
  ∫ X, exp (-total r E X) ∂μ₀

lemma damping_int (r : ℕ) (E : Finset (Plane.Edge N)) :
    Integrable (fun X => exp (-total r E X)) μ₀ :=
  integrable_test ⟨_,Real.continuous_exp.comp (total_cont r E).neg⟩

lemma damping_le (r : ℕ) (E : Finset (Plane.Edge N)) : damping μ₀ r E ≤ 1 := by
  have h := integral_mono (damping_int (μ₀:=μ₀) r E) (integrable_const (1:ℝ))
    (fun X => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (total_nn r E X)))
  simpa only [damping,integral_const,probReal_univ,one_smul] using h

theorem variance_le {E : Finset (Plane.Edge N)} (u : Usable x m n E) (r : ℕ) :
    4 * Density.spread μ₀ (Rectangle.spread x m n r).f ≤ damping μ₀ r E := by
  let f := Rectangle.spread x m n r
  have q := affine_spread (ρ:=μ₀) f 2 (-1)
  rw [show (4:ℝ) = 2^2 by norm_num,← q, Density.spread]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (damping_int r E)
    (.of_forall (attenuate u r))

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
