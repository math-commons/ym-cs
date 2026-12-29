import StripCutWordBandEventL2WilsonDispTwistProduct
/-! A straight row hits at most one link in each plaquette, including at periodic boundaries. -/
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
variable {p : ℕ → Site N × Axis} {V : SU} {x : Site N} {a : Axis}

def footprint (p : ℕ → Site N × Axis) (m : ℕ) :=
  (Finset.range m).image (fun i => (p i).1)

structure Straight (p : ℕ → Site N × Axis) (m : ℕ) (a : Axis) : Prop where
  simple : Simple p m
  parallel : ∀ j, (p j).2 = a
  separate : ∀ x ∈ footprint p m, ∀ b : Axis, b ≠ a → step x b ∉ footprint p m

lemma outside (V : SU) (U : Field N) (e : x ∉ footprint p m) (i : Axis) :
    bend p V m U (x,i) = U (x,i) := by
  apply bend_away
  intro j q h
  exact e (mem_image.mpr ⟨j,mem_range.mpr q,congrArg Prod.fst h⟩)

lemma cross (h : Straight p m a) (V : SU) (U : Field N) (x : Site N) {i : Axis} (e : i ≠ a) :
    bend p V m U (x,i) = U (x,i) := by
  apply bend_away
  intro j _ b
  exact e ((congrArg Prod.snd b).symm.trans (h.parallel j))

lemma rotor (h : Straight p m a) (V : SU) (U : Field N) (e : x ∈ footprint p m) :
    ∃ R : SU, halfTrace R = halfTrace V ∧
      bend p V m U (x,a) = R * U (x,a) ∧ bend p V⁻¹ m U (x,a) = R⁻¹ * U (x,a) := by
  obtain ⟨j,q,rfl⟩ := mem_image.mp e
  have b : ((p j).1,a) = p j := Prod.ext rfl (h.parallel j).symm
  rw [b,bend_on h.simple _ _ (mem_range.mp q),bend_on h.simple _ _ (mem_range.mp q),turn_inv]
  exact ⟨_,turn_half _ _ _ _,rfl,rfl⟩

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
