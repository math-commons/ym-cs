import StripCutWordBandEventL2Bins
import StripCutWordBandEventL2Local
import StripCutWordBandEventL2Rate
/-! At each physical cutoff, project onto any measurable local statistic. Its information fits inside the same sum and pointwise bounds as the full slice. -/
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

abbrev Sites (α : ℕ → ℝ) (R l : ℝ) (t : ℕ) := Links (spatialShape α R l t)

def localValue (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i r a t : ℕ)
    (proj : Sites α R (L (φ a)) (ψ t) → Y) :=
  seen (spatialLaw g k α R (L (φ a)) r (ψ t)) (atScale g k V ψ φ i r a t) proj

theorem physical_symmetry (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
      Reynolds (spatialShape α R (L (φ a)) (ψ t))
        (spatialLaw g k α R (L (φ a)) r (ψ t)) (atScale g k V ψ φ i r a t) := by
  filter_upwards [w.room 0 (2*(2*r))] with a y
  filter_upwards [y] with j e
  dsimp only [atScale]
  rw [reserve_add _ _ _ _ _ e]
  exact reynolds (w.beta j) k _ _ _ (positive_ticks _ _ _ _)

theorem local_sum (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i n : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ f : ℕ → Sites α R (L (φ a)) (ψ t) → Y,
    (∀ r, Measurable (f r)) →
    payoff (fun r => localValue g k V ψ φ i r a t (f r)) n ≤
      sliceVar g k α R (L (φ a)) 0 (ψ t) (V i (φ a) (ψ t)) := by
  have q (r : ℕ) (_ : r ∈ Finset.range n) := physical_symmetry w k V i r
  rw [← eventually_all_finset] at q
  filter_upwards [series w k V i n,q] with a y b
  rw [← eventually_all_finset] at b
  filter_upwards [y,b] with t s e
  intro f h
  apply le_trans _ s
  refine sum_le_sum fun r j => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact ((e r j).valid.project (h r)).2

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
