import StripCutWordBandEventL2WilsonAverage
/-! Every measurable holonomy with a single base vertex has the same projected response as its normalized real trace. The statement holds at the exact signed cutoff. -/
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

def Based (x : Plane.Base N) (L : Links N → SU) :=
  ∀ (g : Line N) (u : Links N), L (spin N g u) = g x * L u * (g x)⁻¹

lemma average_based {x : Plane.Base N} {L : Links N → SU} (m : Measurable L)
    (h : Based x L) (f : Mask SU) :
    (averaged N (f.pull m)).f =
      fun u => (classMean x f).f (L u) := by
  funext u
  simp only [averaged,classMean,Mask.pull,h _ _]

theorem trace_seen (e : Reynolds N μ₀ ν₀) {x : Plane.Base N} {L : Links N → SU}
    (m : Measurable L) (h : Based x L) :
    seen μ₀ ν₀ (halfTrace ∘ L) = seen μ₀ ν₀ L := by
  apply e.equivalent m continuous_half.measurable
  intro f
  refine ⟨(classMean x f).pull diagonal_cont.measurable,?_⟩
  rw [average_based m h]
  funext u
  exact class_read x f (L u)

lemma face_based (Q : Face N) : Based (src Q.i) Q.holonomy := by
  intro g u
  simp only [Face.holonomy,spin,Bridge.rotate,Q.west,Q.south,Q.north,Q.east]
  group

theorem face_trace (e : Reynolds N μ₀ ν₀) (Q : Face N) :
    seen μ₀ ν₀ (restrictTo N (Q.tree ∪ {Q.j})) = seen μ₀ ν₀ (halfTrace ∘ Q.holonomy) :=
  (e.face Q).trans (trace_seen e Q.meas (face_based Q)).symm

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
