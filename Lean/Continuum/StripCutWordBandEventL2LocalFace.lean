import StripCutWordBandEventL2Plaquette
import StripCutWordBandEventL2Cells
/-! At all sufficiently large cutoffs every four-link face response is completely determined by the table of its SU(2) holonomy, at arbitrary finite resolution. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

def faceValue (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i r a t : ℕ)
    (Q : Face (spatialShape α R (L (φ a)) (ψ t))) :=
  localValue g k V ψ φ i r a t
    (restrictTo (spatialShape α R (L (φ a)) (ψ t)) (Q.tree ∪ {Q.j}))

theorem local_face (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ Q,
      faceValue g k V ψ φ i r a t Q = localValue g k V ψ φ i r a t Q.holonomy ∧
      faceValue g k V ψ φ i r a t Q ≤ powerAt g k V ψ φ i r a t ∧
      ∀ c : ℝ, 0 ≤ c → (faceValue g k V ψ φ i r a t Q ≤ c ↔
        AllBins ((spatialLaw g k α R (L (φ a)) r (ψ t)).map Q.holonomy)
          ((atScale g k V ψ φ i r a t).map Q.holonomy) c) := by
  filter_upwards [physical_symmetry w k V i r] with a b
  filter_upwards [b] with t e
  intro Q
  exact ⟨e.face Q, (e.face Q).le.trans (e.valid.project Q.meas).2,
    fun _ h => (e.face_limit Q h).symm⟩

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
