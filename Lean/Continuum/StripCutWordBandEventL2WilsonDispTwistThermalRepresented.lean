import StripCutWordBandEventL2WilsonDispTwistThermalLower
/-! A common interface for the actual gate approximation and all alternative factorizations of it. -/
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
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Thermal
open Conditional Block Fisher
variable {k : ℤ}

variable {A B l : ℕ}

def FromGate (β : ℝ) (k : ℤ) (A B j m l : ℕ) (H : Field (Conditional.box A B m l) → ℝ) :=
  ∃ (J I : Type) (_ : Fintype J) (_ : Fintype I)
    (O : Bridge.Open (SliceSpace A B) (Line (dim 1 A B)) J (upright (dim 1 A B)))
    (T : Gate O I), Encodes T β k j ∧ H = lift T m l

theorem present (g : 0 ≤ β) (k : ℤ) (A B j m l : ℕ) :
    ∃ H, FromGate β k A B j m l H := by
  obtain ⟨J,I,t,i,O,T,h⟩ := exists_gate g k A B j
  exact ⟨_,J,I,t,i,O,T,h,rfl⟩

theorem FromGate.ok {H} (a : FromGate β k A B j m l H) (g : 0 ≤ β) :
    DensityOK H ∧ ∀ f : SliceTest A B,
      (∫ U, f.f (atSlice A B m l U)*H U ∂prior (Conditional.box A B m l)) =
        approxMark β k j f m l := by
  obtain ⟨J,I,t,i,O,T,h,rfl⟩ := a
  exact ⟨good T h g _ _,fun f => exact_mask T h _ _ _⟩

end Thermal

end Twist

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
