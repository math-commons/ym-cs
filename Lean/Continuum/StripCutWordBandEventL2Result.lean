import StripCutWordBandEventL2LocalFace
import StripCutWordBandEventL2BinTests
import StripCutWordBandEventL2TreeFirst
import StripCutWordBandEventL2Remove
/-! A lower bound from one spatial square gives a quantitative nonzero state. The same selected law satisfies the density and finite-table criteria for every gap rate. -/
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

def FaceSignal (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i : ℕ) (c : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ Q, c ≤ faceValue g k V ψ φ i 0 a t Q

theorem face_signal (w : Scales α R g L ψ φ) (e : Tests g k V ψ φ A)
    (p : 0 < c) (h : FaceSignal g k V ψ φ i c) :
    Excited A ∧ 4*c ≤ ‖center (origin A (i+1))‖^2 := by
  have y : Retains g k V ψ φ i c := by
    filter_upwards [local_face w k V i 0,h] with a l q
    filter_upwards [l,q] with t d f
    obtain ⟨Q,x⟩ := f
    exact x.trans (d Q).2.1
  exact ⟨e.signal.mpr ⟨i,c,p,y⟩,e.norm i c y⟩

theorem rectangles (k : ℤ) (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (v : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (X Y S : ℕ → ℝ) :
    let U := Rectangle.thick α R L X Y S
    ∃ ψ φ A, Original g k U (fun _ => 0) ψ φ A ∧
      Tests g k U ψ φ A ∧ BinTests g k U ψ φ A ∧
      ∀ i c, 0 < c → FaceSignal g k U ψ φ i c →
        Excited A ∧ 4*c ≤ ‖center (origin A (i+1))‖^2 := by
  obtain ⟨ψ,φ,A,d,y⟩ := physical k p z q a v l X Y S
  obtain ⟨_,u⟩ := d.unified
  have w : Scales α R g L ψ φ := ⟨p,z,a,q,l,u.mesh,u.volume⟩
  exact ⟨ψ,φ,A,d,y,y.discrete w,fun _ _ => face_signal w y⟩

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
