import StripCutWordBandEventL2WilsonDispTwistCondSingle
/-! Conditional likelihood tests detect deviations from the half-unit collapse even without a positive-energy signal. -/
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
namespace Conditional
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
theorem non_scalar (w : Scales α R g L ψ φ) (u : ∀ i, 0 < Z i)
    (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀) (h : ¬ ScalarSpace A₀) :
    ∃ i v, 0 < v ∧ ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ o,
      RequiredAt g k α R L P Q Z ψ φ i v a t o := by
  obtain ⟨i,c,p,r⟩ := survives w d h
  refine ⟨i,8*c^2,by positivity,?_⟩
  filter_upwards [forced_cap w (u i) p r] with a f
  filter_upwards [f] with t e
  intro o
  let m := leftTime α R (L (φ a)) (ψ t)
  let n := rightTime α R (ψ t)
  have z := (strip_cont (N:=spatialShape α R (L (φ a)) (ψ t)) (0,0) o
    (2^index α R (Z i) (ψ t))).measurable
  exact ⟨scalar (n:=edgeScale α R P Q i (ψ t) o) (w.beta t) k m n z (e o),
    trace_exact (w.beta t) k m n z (strip_based _ _ _),
    fun _ j => field_tail (w.beta t) k m n z (e o) j,bare_tail (w.beta t) k m n z (e o)⟩

end Conditional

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
