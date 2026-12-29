import StripCutWordBandEventL2WilsonCofinal
/-! An exact cofinal criterion for nontriviality on the selected space, with positive density of witnessing paths along both tails. -/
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

structure Detection (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (A : Law) : Prop where
  mass : Excited A ↔ ∃ i c, 0 < c ∧ Often g k α R L P Q Z ψ φ i c
  one : Excited A ↔ ∃ i c, 0 < c ∧ Sometimes g k α R L P Q Z ψ φ i c
  table : Excited A ↔ ∃ i c, 0 < c ∧ PartialSignal g k α R L P Q Z ψ φ i c
  norm : ∀ i c, 0 < c → Sometimes g k α R L P Q Z ψ φ i c →
    16*c^2 ≤ ‖center (origin A (i+1))‖^2
  lower : ∀ i c, 0 < c → PartialSignal g k α R L P Q Z ψ φ i c →
    4*c ≤ ‖center (origin A (i+1))‖^2

theorem detection (w : Scales α R g L ψ φ)
    (v : Late g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A Nat.succ)
    (b : LinkTests g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A)
    (d : Tests g k (ribbon α R L P Q Z) ψ φ A) :
    Detection g k α R L P Q Z ψ φ A := by
  refine ⟨⟨often_of_excited w b,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,
    fun _ _ p h => (sometimes_excited w v p h).2,
    fun _ _ p h => (partial_excited w v p h).2⟩
  · rintro ⟨i,c,p,h⟩
    exact (hit_excited w d p (often_hit p h)).1
  · intro e
    obtain ⟨i,c,p,h⟩ := often_of_excited w b e
    exact ⟨i,c,p,((often_hit p h).mono fun _ q => q.frequently).frequently⟩
  · rintro ⟨i,c,p,h⟩
    exact (sometimes_excited w v p h).1
  · intro e
    obtain ⟨i,c,p,h⟩ := often_of_excited w b e
    have f := hit_signal w p (often_hit p h)
    exact ⟨i,4*c^2,by positivity,(f.mono fun _ q => q.frequently).frequently⟩
  · rintro ⟨i,c,p,h⟩
    exact (partial_excited w v p h).1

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
