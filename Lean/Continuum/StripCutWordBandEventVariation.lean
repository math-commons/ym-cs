import StripCutWordBandEventSingle
import StripCutWordBandEventBinary
/-! The physical response on a single slice is half the total variation of an explicitly normalized, balanced signed measure. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

abbrev Slices (α : ℕ → ℝ) (R : ℝ) (L : ℕ → ℝ) := ListWords α R L (fun _ _ => 0)

variable {V : Slices α R L}

def atScale (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i r a t : ℕ) :=
  responseMeasure (Torus.beta g (α (ψ t))) k (V i (φ a) (ψ t))
    (reserve α R (L (φ a)-2*0-4) (2*r) (ψ t)) (ticksAt α R 1 (ψ t)) r

def halfTV (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i r a t : ℕ) :=
  tv (atScale g k V ψ φ i r a t) / 2

theorem halfTV_eq (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L)
    (i r a t : ℕ) :
    let D := halfTV g k V ψ φ i r a t
    let F := mixedSpeed g k V (fun _ => 0) ψ φ i r a t
    (∀ v, |F v| ≤ D) ∧ ∃ v, Events v ∧ F v = D := by
  obtain ⟨b,S,h,x⟩ := optimal_value (w.beta t) k (V i (φ a) (ψ t))
    (reserve α R (L (φ a)-2*0-4) (2*r) (ψ t)) r (positive_ticks α R 1 (ψ t))
  exact ⟨b,single _ _ (flag S h),fun _ => ⟨S,h,rfl⟩,x⟩

lemma tv_nonnegative (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i r a t : ℕ) :
    0 ≤ halfTV g k V ψ φ i r a t :=
  div_nonneg measureReal_nonneg (by norm_num)

theorem halfTV_square (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, halfTV g k V ψ φ i r a t ^ 2 ≤
      readout g k V (fun _ => 0) ψ φ i (2*r) energy a t := by
  filter_upwards [w.cross k V (fun _ => 0) i r] with a b
  filter_upwards [b] with t e
  obtain ⟨_,v,_,h⟩ := halfTV_eq w k V i r a t
  rw [← h]
  exact e v

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
