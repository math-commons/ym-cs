import StripCutWordBandEventL2WilsonSpans
import StripCutWordBandEventL2WilsonLinks
/-! Finite moment tests are exhaustive for any dense linear span. No inverse or strict positivity of the Gram matrix is needed. -/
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
variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]

variable {ι : Type} {b : ι → C(X,ℝ)}

def table (b : ι → C(X,ℝ)) (ρ : Measure X) (ν : SignedMeasure X)
    (F : Finset ι) (d : ι → ℝ) :=
  quadraticForm F d (moment b ρ ν) (gram b ρ)

lemma table_le (e : Valid ρ ν) (F : Finset ι) (d : ι → ℝ) :
    table b ρ ν F d ≤ value ρ ν := by
  rw [table,← gain_form b F d e]
  exact gain_le e _

variable [NormalSpace X] [ρ.WeaklyRegular]

theorem table_limit (e : Valid ρ ν) (h : Near (sums b)) :
    value ρ ν ≤ c ↔ ∀ F d, table b ρ ν F d ≤ c := by
  rw [all_tests e h]
  constructor
  · intro a F d
    rw [table,← gain_form b F d e]
    exact a (F,d)
  · rintro a ⟨F,d⟩
    change gain ρ ν (linear b F d) ≤ c
    rw [gain_form b F d e]
    exact a F d

theorem table_witness (e : Valid ρ ν) (h : Near (sums b)) :
    c < value ρ ν ↔ ∃ F d, c < table b ρ ν F d := by
  simpa only [not_le,not_forall] using not_congr (table_limit (c:=c) e h)

theorem table_sup (e : Valid ρ ν) (h : Near (sums b)) :
    IsLUB {a | ∃ F d, a = table b ρ ν F d} (value ρ ν) := by
  constructor
  · rintro _ ⟨F,d,rfl⟩
    exact table_le e F d
  · exact fun _ y => (table_limit e h).mpr fun F d => y ⟨F,d,rfl⟩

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
