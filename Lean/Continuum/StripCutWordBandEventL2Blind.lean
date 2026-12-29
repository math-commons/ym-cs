import StripCutWordBandEventL2Forest
/-! A mask supported on forest links averages to a constant, including when it was gauge dependent initially. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

variable {E : Finset (Plane.Edge N)}

def Uses (N : Shape) (E : Finset (Plane.Edge N)) (f : Mask (Links N)) :=
  ∀ x y, (∀ j ∈ E, x j = y j) → f.f x = f.f y

theorem constant_average (h : TreeSet N E) {f : Mask (Links N)} (a : Uses N E f)
    (x : Links N) : (averaged N f).f x = (averaged N f).f 1 := by
  obtain ⟨c⟩ := h.section_exists
  rw [← averaged_fixed N f (c.frame x) x]
  refine integral_congr_ae (.of_forall fun g => ?_)
  apply a
  intro j b
  change g (src j)*spin N (c.frame x) x j*(g (dst j))⁻¹ =
    g (src j)*1*(g (dst j))⁻¹
  rw [c.fixed x j b]

lemma fixed_constant (h : TreeSet N E) {f : Mask (Links N)} (a : Uses N E f)
    (q : FixedMask N f) (x : Links N) : f.f x = f.f 1 := by
  obtain ⟨c⟩ := h.section_exists
  rw [← q (c.frame x) x]
  exact a _ _ (c.fixed x)

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
