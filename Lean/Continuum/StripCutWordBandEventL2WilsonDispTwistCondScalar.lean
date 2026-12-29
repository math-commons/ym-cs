import StripCutWordBandEventL2WilsonDispTwistCondDetect
/-! A single real-valued trace already incurs the full order of the necessary cost. -/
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


def zone (n : ℕ) (u : ℝ) := {x : ℝ | (n:ℝ)*(1-x) ≤ -16 * Real.log u}

lemma zone_meas (n : ℕ) (u : ℝ) : MeasurableSet (zone n u) :=
  measurableSet_le (measurable_const.mul (measurable_const.sub measurable_id)) measurable_const

structure Certificate (β : ℝ) (k : ℤ) (F : Field N → SU)
    (μ ν : Measure SU) (n : ℕ) (u H : ℝ) : Prop where
  amp : 0 < u
  unit : u ≤ ν.real (cap n (-16*Real.log u))
  lower : H * u^3 ≤ haarCost * bill β k (halfTrace ∘ F) (zone n u)
  density : ∃ r, Comparison (μ.map halfTrace) (ν.map halfTrace) r ∧
    ratioAt β k (halfTrace ∘ F) = r ∘ (halfTrace ∘ F) ∧
    u/2 ≤ (ν.map halfTrace).real (zone n u ∩ high r (cutoff u H))

theorem scalar {A B : ℕ} {q : SliceSpace A B → SU} {u H : ℝ} (p : 0 ≤ β)
    (k : ℤ) (m l : ℕ) (hq : Measurable q)
    (e : Rare (marginal β 0 m l q) (marginal β k m l q) (cap n (-16*Real.log u)) u H) :
    Certificate β k (readout m l q) (marginal β 0 m l q) (marginal β k m l q) n u H := by
  have t := push_rare continuous_half.measurable (zone_meas n u) e
  have f (j : ℤ) : (marginal β j m l q).map halfTrace =
      marginal β j m l (halfTrace ∘ q) := Measure.map_map continuous_half.measurable hq
  rw [f,f] at t
  have b := detect p k m l (continuous_half.measurable.comp hq) t
  refine ⟨e.amplitude,e.mass,b.1,?_⟩
  rw [f,f]
  exact b.2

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
