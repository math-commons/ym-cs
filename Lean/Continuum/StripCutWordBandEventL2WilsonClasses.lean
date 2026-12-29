import StripCutWordBandEventL2WilsonIntertwine
import StripCutWordBandEventL2WilsonSection
/-! The normalized Wilson trace separates conjugacy classes. The endpoint cases use no choice of phase or eigenbasis. -/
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

theorem representative (A : SU) : ∃ g : SU, g*A*g⁻¹ = diagonal (halfTrace A) := by
  let B := diagonal (halfTrace A)
  have e : halfTrace A = halfTrace B := by
    rw [show halfTrace B = clamp (halfTrace A) from trace_diagonal _,clamp_id (half_bounds A)]
  have y : ∃ g : SU, g*A = B*g := by
    by_cases h : A = B⁻¹
    · exact ⟨exchange,by rw [h]; exact exchange_inv _⟩
    exact nonzero_case A B e h
  obtain ⟨g,a⟩ := y
  exact ⟨g,by rw [a,mul_inv_cancel_right]⟩

theorem same_class (A B : SU) :
    halfTrace A = halfTrace B ↔ ∃ g : SU, g*A*g⁻¹ = B := by
  constructor
  · intro h
    obtain ⟨a,x⟩ := representative A
    obtain ⟨b,y⟩ := representative B
    rw [h,← y] at x
    refine ⟨b⁻¹*a,?_⟩
    calc
      _ = b⁻¹*(a*A*a⁻¹)*b := by group
      _ = B := by rw [x]; group
  rintro ⟨g,rfl⟩
  exact (half_conj g A).symm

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
