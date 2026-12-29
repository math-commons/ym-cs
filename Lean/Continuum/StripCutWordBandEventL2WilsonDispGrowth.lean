import StripCutWordBandEventL2WilsonDispNeed
import StripCutWordBandEventL2WilsonDispEstimate
/-! For a label with at least one positive physical length, the number of perimeter edges and its three-halves power tend to infinity. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

theorem ticks_grow (w : Scales α R g L ψ φ) {b : ℝ} (p : 0 < b) :
    Tendsto (fun t => (ticksAt α R b (ψ t):ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  have h := ((tendsto_nhds_of_tendsto_nhdsWithin w.mesh).div_const R).mul_const c
  rw [zero_div,zero_mul] at h
  have q := h.eventually_lt (reading_limit w.pos w.mesh w.length p) p
  filter_upwards [w.mono.tendsto_atTop.eventually q] with t y
  exact (lt_of_mul_lt_mul_left y (div_nonneg (w.pos _).le w.length.le)).le

theorem perimeter_grow (w : Scales α R g L ψ φ) (p : 0 < P i ∨ 0 < Q i) :
    Tendsto (fun t => (perimeterSize α R P Q i (ψ t):ℝ)) atTop atTop := by
  rcases p with p|p
  · apply tendsto_atTop_mono _ (ticks_grow w p)
    intro t
    simp only [perimeterSize,Nat.cast_le]
    omega
  apply tendsto_atTop_mono _ (ticks_grow w p)
  intro t
  simp only [perimeterSize,Nat.cast_le]
  omega

theorem scale_grow (w : Scales α R g L ψ φ) (p : 0 < P i ∨ 0 < Q i) :
    Tendsto (fun t => scale3 (perimeterSize α R P Q i (ψ t))) atTop atTop :=
  (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (Real.tendsto_sqrt_atTop.comp (perimeter_grow w p))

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
