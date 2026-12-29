import StripCutWordBandEventL2WilsonDispTwistCondCompare
/-! Mass on a rare event forces quadratic divergence and a first-moment tail. -/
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
namespace Conditional
variable {k : ℤ}

variable {μ ν : Measure Y} {r : Y → ℝ} {S : Set Y} {u A D : ℝ}

def haarCost := 2 * (256 : ℝ)^3
lemma haarCost_pos : 0 < haarCost := by unfold haarCost; norm_num

structure Rare (μ ν : Measure Y) (S : Set Y) (u A : ℝ) : Prop where
  meas : MeasurableSet S
  amplitude : 0 < u
  scale : 0 ≤ A
  mass : u ≤ ν.real S
  small : A * (u * μ.real S) ≤ haarCost

def cutoff (u A : ℝ) := A * u^2 / (2 * haarCost)

lemma Rare.cost (h : Rare μ ν S u A) (b : 0 ≤ D) (e : (ν.real S)^2 ≤ μ.real S * D) :
    A * u^3 ≤ haarCost * D := by
  have t := (pow_le_pow_left₀ h.amplitude.le h.mass 2).trans e
  calc
    _ = A * u * u^2 := by ring
    _ ≤ A * u * (μ.real S * D) := mul_le_mul_of_nonneg_left t (mul_nonneg h.scale h.amplitude.le)
    _ = A * (u * μ.real S) * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.small b

lemma Rare.level (h : Rare μ ν S u A) : cutoff u A * μ.real S ≤ u/2 := by
  rw [cutoff,div_mul_eq_mul_div,div_le_iff₀ (mul_pos (by norm_num) haarCost_pos)]
  calc
    _ = A * (u * μ.real S) * u := by ring
    _ ≤ haarCost * u := mul_le_mul_of_nonneg_right h.small h.amplitude.le
    _ = _ := by ring

theorem Rare.tail_mass [IsFiniteMeasure μ] (h : Rare μ ν S u A) (d : Comparison μ ν r) :
    u/2 ≤ ν.real (S ∩ high r (cutoff u A)) := by
  have e := d.excess h.meas (b:=cutoff u A) (div_nonneg (mul_nonneg h.scale (sq_nonneg _))
    (mul_nonneg (by norm_num) haarCost_pos.le))
  linarith only [h.level,h.mass,e]

end Conditional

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
