import StripCutWordBandEventL2WilsonDispTwistFisherRegular
import StripCutWordBandEventL2WilsonDispTwistFisherScalar
/-! Two cofinal tests on the original selections, using a positive representative or a scalar envelope. -/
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
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Fisher
open Conditional Block
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {o : Fin 2}
open Conditional
variable {M : ℕ} {u r s : ℝ}

variable {l : ℝ}

theorem local_tests (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (l : Tendsto L atTop atTop) (y : ∀ i, 0 < Z i) :
    ((Excited A₀ ∨ ¬ ScalarSpace A₀) → Necessary g k α R L P Q Z ψ φ) ∧
      ((Smooth g k α R L P Q Z ψ φ ∨ Sublinear g k α R L P Q Z ψ φ) →
        ¬ Excited A₀ ∧ ScalarSpace A₀ ∧ ∀ b : ℝ, 0 < b → ∀ i j,
          A₀.data b i j = scalarValue i * scalarValue j) := by
  obtain ⟨_,h⟩ := d.unified
  have w : Scales α R g L ψ φ := ⟨p,z,a,q,l,h.mesh,h.volume⟩
  have r := Fisher.selected w y d
  refine ⟨r,?_⟩
  intro t
  have f := t.elim (exclude_local w) (Fisher.exclude w)
  have v : ScalarSpace A₀ := by
    by_contra j
    exact f (r (.inr j))
  exact ⟨fun e => f (r (.inl e)),v,fun _ b => v.data d.invariant.1 d.invariant.2 b⟩

end Fisher

end Twist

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
