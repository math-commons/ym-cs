import StripCutWordBandEventL2Transfer
/-! On the selected smeared-rectangle Hilbert space the squared density norm tests excitation and all proposed positive gaps. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

structure Tests (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (A : Law) : Prop where
  signal : Excited A ↔ ∃ i κ, 0 < κ ∧ Retains g k V ψ φ i κ
  norm : ∀ i κ, Retains g k V ψ φ i κ → 4*κ ≤ ‖center (origin A (i+1))‖^2
  gap : ∀ m, 0 < m → (Gap A m ↔ Drops g k V ψ φ m)

theorem tests (d : Original g k V (fun _ => 0) ψ φ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (l : Tendsto L atTop atTop) :
    Tests g k V ψ φ A := by
  have w : ∀ _ : ℕ, Width α R (fun _ => 0) 0 := fun _ => by
    simpa [Width,duration] using (tendsto_nhds_of_tendsto_nhdsWithin z).div_const R
  obtain ⟨_,u⟩ := d.unified
  have y : Scales α R g L ψ φ := ⟨p,z,a,q,l,u.mesh,u.volume⟩
  have v := late_original d p z q a l w
  have b := relative_tests d p z q a l
  refine ⟨b.signal.trans (response y),?_,fun m r => (b.gap m r).trans (decay y)⟩
  intro j c h
  apply v.lower_energy y
  filter_upwards [live y k V j 0,h] with x e u
  filter_upwards [e,u] with t b f
  exact f.trans b.2.1

theorem physical (k : ℤ) (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (v : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (X Y S : ℕ → ℝ) :
    let U := Rectangle.thick α R L X Y S
    ∃ ψ φ A, Original g k U (fun _ => 0) ψ φ A ∧ Tests g k U ψ φ A := by
  obtain ⟨ψ,φ,A,d,_⟩ := Rectangle.physical k p z q a v l X Y S
  exact ⟨ψ,φ,A,d,tests d p z q a l⟩

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
