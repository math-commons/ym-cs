import StripCutWordBandEventReplacement
/-! Exact replacement in both operator tests on the selected meshes of arbitrary word widths. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

def EventSignal (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (κ : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ V, Events V ∧ κ ≤ |mixedSpeed g k U H ψ φ i 0 a t V|

def EventTail (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i r, ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ j in atTop, ∀ V, Events V →
    |mixedSpeed g k U H ψ φ i r a j V| < exp (-m)^(2*r)+ε

lemma binary_signal (w : Scales α R g L ψ φ) :
    Flexible g k U H₀ ψ φ i κ ↔ EventSignal g k U H₀ ψ φ i κ := by
  constructor
  · intro h
    filter_upwards [h] with a b
    filter_upwards [b] with t e
    obtain ⟨V,c⟩ := e
    obtain ⟨W,j,l⟩ := replace_all (w.beta t) k (U i (φ a) (ψ t))
      (reserve α R (L (φ a)-2*H₀ i-4) (2*0) (ψ t)) (ticksAt α R 1 (ψ t)) 0 V
    exact ⟨W,j,c.trans l⟩
  intro h
  filter_upwards [h] with a b
  filter_upwards [b] with t e
  obtain ⟨V,_,c⟩ := e
  exact ⟨V,c⟩

lemma binary_tail (w : Scales α R g L ψ φ) :
    Envelope g k U H₀ ψ φ m₀ ↔ EventTail g k U H₀ ψ φ m₀ := by
  constructor
  · intro h i r ε p
    filter_upwards [h i r ε p] with a b
    filter_upwards [b] with t e
    exact fun V _ => e V
  intro h i r ε p
  filter_upwards [h i r ε p] with a b
  filter_upwards [b] with t e
  intro V
  obtain ⟨W,j,l⟩ := replace_all (w.beta t) k (U i (φ a) (ψ t))
    (reserve α R (L (φ a)-2*H₀ i-4) (2*r) (ψ t)) (ticksAt α R 1 (ψ t)) r V
  exact l.trans_lt (e W j)

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
