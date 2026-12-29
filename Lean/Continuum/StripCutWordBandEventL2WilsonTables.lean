import StripCutWordBandEventL2WilsonRead
import StripCutWordBandEventL2WilsonHankel
/-! At the physical cutoffs the finite matrices can be read using only one-step comparisons and ordinary marked integrals on the same circle. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

def testAt {J : Type} (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i r a t : ℕ)
    (b : J → C(Sites α R (L (φ a)) (ψ t),ℝ)) :=
  readTable (Torus.beta g (α (ψ t))) k (V i (φ a) (ψ t))
    (reserve α R (L (φ a)-2*0-4) (2*(2*r)) (ψ t)) (ticksAt α R 1 (ψ t)) r b

theorem test_at (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ (J : Type) (b : J → C(Sites α R (L (φ a)) (ψ t),ℝ)) F d,
    testAt g k V ψ φ i r a t b F d =
      table b (spatialLaw g k α R (L (φ a)) r (ψ t)) (atScale g k V ψ φ i r a t) F d := by
  filter_upwards [w.room 0 (2*(2*r))] with a y
  filter_upwards [y] with j e
  intro J b F d
  dsimp only [atScale]
  rw [reserve_add _ _ _ _ _ e]
  exact read_table (w.beta j) k _ _ _ (positive_ticks _ _ _ _) b F d

def fullAt (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i r a t : ℕ) :=
  testAt g k V ψ φ i r a t (mon (entry (spatialShape α R (L (φ a)) (ψ t))))

theorem full_test (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ c,
    powerAt g k V ψ φ i r a t ≤ c ↔ ∀ F d, fullAt g k V ψ φ i r a t F d ≤ c := by
  filter_upwards [test_at w k V i r,live w k V i r] with a y z
  filter_upwards [y,z] with t h e
  intro c
  letI := e.1.prob
  simp only [fullAt,h]
  exact table_limit e.1 (mon_near (separates_entry _))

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
