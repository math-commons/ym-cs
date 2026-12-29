import StripCutWordBandEventL2WilsonLoop
import StripCutWordBandEventL2LocalFace
/-! A one-dimensional sufficient observation on every physical face, simultaneously at each admissible cutoff. -/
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
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}

abbrev Interval := Set.Icc (-1:ℝ) 1

def coord (a : SU) : Interval := ⟨halfTrace a,abs_le.mp (half_bounds a)⟩

lemma coord_cont : Continuous coord := continuous_half.subtype_mk _

theorem coord_seen (e : Reynolds N μ₀ ν₀) {x : Plane.Base N} {L : Links N → SU}
    (m : Measurable L) (h : Based x L) :
    seen μ₀ ν₀ (coord ∘ L) = seen μ₀ ν₀ L := by
  refine le_antisymm (e.valid.process m coord_cont.measurable) ?_
  rw [← trace_seen e m h]
  exact e.valid.process (coord_cont.measurable.comp m)
    (show Measurable (fun z : Interval => z.val) from measurable_subtype_coe)

open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

theorem physical_face (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ Q,
    faceValue g k V ψ φ i r a t Q =
      localValue g k V ψ φ i r a t (coord ∘ Q.holonomy) := by
  filter_upwards [physical_symmetry w k V i r] with a b
  filter_upwards [b] with t e
  intro Q
  exact (e.face Q).trans (coord_seen e Q.meas (face_based Q)).symm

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
