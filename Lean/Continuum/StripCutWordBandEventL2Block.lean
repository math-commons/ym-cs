import StripCutWordBandEventL2Blind
/-! Local observation on a finite set of oriented spatial edges. Fill every omitted link with the identity only when evaluating a test that ignores it. -/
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

variable {N : Shape} {E F : Finset (Plane.Edge N)}

abbrev Block (N : Shape) (E : Finset (Plane.Edge N)) := {j : Plane.Edge N // j ∈ E} → SU

def restrictTo (N : Shape) (E : Finset (Plane.Edge N)) (x : Links N) : Block N E :=
  fun j => x j.val

def pad (N : Shape) (E : Finset (Plane.Edge N)) (x : Block N E) : Links N :=
  fun j => if h : j ∈ E then x ⟨j,h⟩ else 1

lemma restrict_cont (N : Shape) (E : Finset (Plane.Edge N)) :
    Continuous (restrictTo N E) :=
  continuous_pi fun j => continuous_apply j.val

lemma pad_cont (N : Shape) (E : Finset (Plane.Edge N)) :
    Continuous (pad N E) := by
  apply continuous_pi
  intro j
  by_cases h : j ∈ E
  · simp only [pad,dif_pos h]
    exact continuous_apply _
  simp only [pad,dif_neg h]
  exact continuous_const

lemma padded (x : Links N) {j : Plane.Edge N} (a : j ∈ E) :
    pad N E (restrictTo N E x) j = x j := by
  rw [pad,dif_pos a]
  rfl

lemma local_average (f : Mask (Block N E)) :
    Uses N E (averaged N (f.pull (restrict_cont N E).measurable)) := by
  intro x y a
  refine integral_congr_ae (.of_forall fun g => ?_)
  change f.f (restrictTo N E (spin N g x)) = f.f (restrictTo N E (spin N g y))
  apply congrArg
  funext j
  simp only [restrictTo,spin,Bridge.rotate,a _ j.property]

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
