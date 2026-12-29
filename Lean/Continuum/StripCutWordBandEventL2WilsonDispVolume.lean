import StripCutWordBandEventL2WilsonDispPacking
/-! A quantitative Haar-volume bound on the small half-trace cap, by summing disjoint translates of equal probability. -/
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

lemma patch_meas (n : ℕ) (B : ℝ) (s : Cube m) : MeasurableSet (patch n B s) :=
  (cap_meas n B).preimage (by fun_prop)

lemma patch_mass (n : ℕ) (B : ℝ) (s : Cube m) :
    Torus.haar.real (patch n B s) = Torus.haar.real (cap n B) := by
  rw [Measure.real,patch,measure_preimage_mul,Measure.real]

theorem grid_bound {B : ℝ} (q : 32*B*(m:ℝ)^2 < n) :
    (m:ℝ)^3 * Torus.haar.real (cap n B) ≤ 1 := by
  have h := measureReal_mono (μ:=Torus.haar)
    (Set.subset_univ (⋃ s : Cube m, patch n B s))
  rw [measureReal_iUnion_fintype (packing q) (patch_meas n B),probReal_univ] at h
  simp only [patch_mass,sum_const,card_univ,nsmul_eq_mul,Cube,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul] at h
  exact (by rw [show (m:ℝ)^3 = m*(m*(m:ℝ)) by ring]; exact h)

lemma haar_le_one (n : ℕ) (B : ℝ) : Torus.haar.real (cap n B) ≤ 1 := by
  simpa only [probReal_univ] using measureReal_mono (μ:=Torus.haar) (Set.subset_univ (cap n B))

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
