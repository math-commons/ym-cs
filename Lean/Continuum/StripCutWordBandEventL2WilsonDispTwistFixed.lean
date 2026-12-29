import StripCutWordBandEventL2WilsonDispTwistCollapse
import StripCutWordBandEventL2WilsonResult
/-! Every selected reconstruction from positive-width, positive-side labels is fixed at level zero. All centered gap bounds hold vacuously. -/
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
open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

open scoped NNReal

theorem stationary (b : ¬ Excited A₀) :
    (∀ f : Space A₀, center f = 0) ∧ (∀ s (f : Space A₀), T s f = f) ∧
      ∀ m : ℝ, Gap A₀ m := by
  have y (f : Space A₀) : center f = 0 := by
    by_contra q
    exact b ⟨center f,P_center f,norm_pos_iff.mpr q⟩
  refine ⟨y,?_,?_⟩
  · intro s f
    have e := y f
    unfold Reconstruct.center at e
    exact (fixed_iff f).mp (sub_eq_zero.mp e).symm s
  intro m s f
  simp [y f]

theorem original_fixed (d : Original g 0 (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (l : Tendsto L atTop atTop)
    (u : ∀ i, 0 < Z i) (v : ∀ i, 0 < P i ∨ 0 < Q i) :
    ¬ Excited A₀ ∧ (∀ f : Space A₀, center f = 0) ∧
      (∀ s (f : Space A₀), T s f = f) ∧ ∀ m : ℝ, Gap A₀ m := by
  obtain ⟨_,h⟩ := d.unified
  have w : Scales α R g L ψ φ := ⟨p,z,a,q,l,h.mesh,h.volume⟩
  have b := no_excitation w u v (Wilson.selected d p z q a l).2.1
  exact ⟨b,stationary b⟩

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
