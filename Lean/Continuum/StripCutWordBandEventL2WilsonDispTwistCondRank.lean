import StripCutWordBandEventL2WilsonDispTwistCondLine
/-! Exact rank one at zero level and a residual criterion at any integer level. -/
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

variable {C₀ : ℕ → Law}
open scoped NNReal InnerProductSpace

def ScalarSpace (A : Law) :=
  (∀ i, origin A (i+1) = (2:ℂ)⁻¹ • origin A 0) ∧
  Submodule.span ℂ ({origin A 0} : Set (Space A)) = ⊤ ∧ Module.finrank ℂ (Space A) = 1

theorem scalar_of_flat (w : Scales α R g L ψ φ)
    (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀)
    (f : Flat g k α R L P Q Z ψ φ) : ScalarSpace A₀ := by
  obtain ⟨_,y⟩ := d.unified
  obtain ⟨e,v⟩ := d.invariant
  have h := fun i => half_origin A₀ e v (i+1) (limiting_defect w y f i)
  exact ⟨h,unit_span A₀ v h,rank_one A₀ e v h⟩

theorem zero_rank (d : Original g 0 (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (l : Tendsto L atTop atTop)
    (u : ∀ i, 0 < Z i) (v : ∀ i, 0 < P i ∨ 0 < Q i) :
    ScalarSpace A₀ := by
  obtain ⟨_,h⟩ := d.unified
  have w : Scales α R g L ψ φ := ⟨p,z,a,q,l,h.mesh,h.volume⟩
  apply scalar_of_flat w d
  intro i ε e
  exact ((mean_square w (u i) (v i) e).mono fun _ t => t.frequently).frequently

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
