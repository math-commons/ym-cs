import StripCutWordBandEventL2WilsonLoop
import StripCutWordRectSmear
import StripCutWordRectMask
/-! The trace is sufficient for observing any one rectangular path, including each specified assignment of staple detours. -/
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

open Rectangle

lemma rectangle_based (x : Plane.Base N) (m n : ℕ) :
    Based x (fun u => loop u x m n) := fun g u => loop_gauge u x m n g

lemma staple_based (x : Plane.Base N) (m n : ℕ) (s : Choices N r) :
    Based x (fun u => loop (modify s u) x m n) := by
  intro g u
  simp only [spin,modify_gauge,loop_gauge]

theorem rectangle_seen (e : Reynolds N μ₀ ν₀) (x : Plane.Base N) (m n : ℕ) :
    seen μ₀ ν₀ (fun u => halfTrace (loop u x m n)) = seen μ₀ ν₀ (fun u => loop u x m n) :=
  trace_seen e (loop_cont x m n).measurable (rectangle_based x m n)

theorem staple_seen (e : Reynolds N μ₀ ν₀) (x : Plane.Base N) (m n : ℕ) (s : Choices N r) :
    seen μ₀ ν₀ (fun u => halfTrace (loop (modify s u) x m n)) =
      seen μ₀ ν₀ (fun u => loop (modify s u) x m n) :=
  trace_seen e ((loop_cont x m n).comp (modify_cont s)).measurable (staple_based x m n s)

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
