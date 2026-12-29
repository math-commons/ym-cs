import StripCutWordBandEventL2WilsonSignal
import StripCutWordBandEventL2WilsonExclusion
/-! On the same original extraction, the full-link tests, the one-path detection test, and the exceptional-fraction gap test all agree. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

theorem selected (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (l : Tendsto L atTop atTop) :
    MomentTests g k (ribbon α R L P Q Z) ψ φ A ∧
    Detection g k α R L P Q Z ψ φ A ∧
    ∀ m, 0 < m → Exponential g k α R L P Q Z ψ φ A m := by
  have h : ∀ _ : ℕ, Width α R (fun _ => 0) 0 := fun _ => by
    simpa [Width,duration] using (tendsto_nhds_of_tendsto_nhdsWithin z).div_const R
  obtain ⟨_,u⟩ := d.unified
  have w : Scales α R g L ψ φ := ⟨p,z,a,q,l,u.mesh,u.volume⟩
  have b := link_tests d p z q a l h
  have v := late_original d p z q a l h
  have f := tests d p z q a l
  exact ⟨criteria f w,detection w v b f,fun _ => exponential w v d.invariant.2 b f⟩

theorem rectangles (k : ℤ) (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (v : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (P Q Z : ℕ → ℝ) :
    ∃ ψ φ A, Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A ∧
      MomentTests g k (ribbon α R L P Q Z) ψ φ A ∧
      Detection g k α R L P Q Z ψ φ A ∧
      ∀ m, 0 < m → Exponential g k α R L P Q Z ψ φ A m := by
  obtain ⟨ψ,φ,A,d,_⟩ := Rectangle.physical k p z q a v l P Q Z
  exact ⟨ψ,φ,A,d,selected d p z q a l⟩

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
