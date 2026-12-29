import StripCutWordBandEventL2WilsonCoordinates
import StripCutWordBandEventL2WilsonPhysical
import Mathlib.Topology.ContinuousMap.Weierstrass
/-! One real polynomial variable suffices for all information seen by one loop. -/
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

def singlePoly (p : Polynomial ℝ) : C(Interval,ℝ) := p.toContinuousMapOn _

lemma single_near : Near singlePoly :=
  exists_polynomial_near_continuousMap (-1) 1

def loopGain (μ₀ : Measure (Links N)) (ν₀ : SignedMeasure (Links N)) (L : Links N → SU)
    (p : Polynomial ℝ) :=
  gain (μ₀.map (coord ∘ L)) (ν₀.map (coord ∘ L)) (singlePoly p)

theorem loop_sup (e : Reynolds N μ₀ ν₀) {x : Plane.Base N} {L : Links N → SU}
    (m : Measurable L) (h : Based x L) :
    IsLUB (Set.range (loopGain μ₀ ν₀ L)) (seen μ₀ ν₀ L) := by
  rw [← coord_seen e m h]
  have a := (e.valid.project (coord_cont.measurable.comp m)).1
  letI := a.prob
  exact exact_sup a single_near

theorem face_sup (e : Reynolds N μ₀ ν₀) (Q : Face N) :
    IsLUB (Set.range (loopGain μ₀ ν₀ Q.holonomy))
      (seen μ₀ ν₀ (restrictTo N (Q.tree ∪ {Q.j}))) := by
  rw [e.face Q]
  exact loop_sup e Q.meas (face_based Q)

theorem loop_to_full (e : Reynolds N μ₀ ν₀) {x : Plane.Base N} {L : Links N → SU}
    (m : Measurable L) (h : Based x L) (p : Polynomial ℝ) :
    loopGain μ₀ ν₀ L p ≤ value μ₀ ν₀ :=
  ((loop_sup e m h).1 (Set.mem_range_self p)).trans (e.valid.project m).2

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
