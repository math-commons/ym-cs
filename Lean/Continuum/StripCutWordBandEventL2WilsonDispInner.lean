import StripCutWordBandEventL2WilsonDispCluster
/-! For every sufficiently large selected volume, one weak limit of actual strip laws carries the same positive atom. -/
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

variable {a t : ℕ} {ζ₀ : ProbabilityMeasure SU}

theorem inner_atom (w : Scales α R g L ψ φ) (p : 0 < c)
    (q : 0 < P i ∨ 0 < Q i) (h : Hit g k α R L P Q Z ψ φ i c) :
    ∀ᶠ a in atTop, ∃ μ, Cluster (Candidate g k α R L Z ψ φ i a) μ ∧
      16*c^2 ≤ (μ : Measure SU).real {1} := by
  have d : Tendsto (fun t => perimeterSize α R P Q i (ψ t)) atTop atTop :=
    tendsto_natCast_atTop_iff (R:=ℝ) |>.mp (perimeter_grow w q)
  filter_upwards [witness w p h] with a e
  exact pick_cluster d e

lemma atom_le_response (μ : Measure SU) [IsFiniteMeasure μ] (n : ℕ) :
    μ.real {1} ≤ response μ n := by
  refine le_of_tendsto (atom μ) ?_
  filter_upwards [eventually_ge_atTop n] with j h
  exact integral_mono (profile_int μ j) (profile_int μ n) (fun A => profile_mono A h)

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
