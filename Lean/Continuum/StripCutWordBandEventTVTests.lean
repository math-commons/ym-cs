import StripCutWordBandEventVariation
import StripCutWordBandEventBinary
/-! A fixed-label test for excitation and a uniform-rate test for decay use only the absolute mass of the real slice marginal. -/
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

variable {V : Slices α R L}

def LocalResponse (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i : ℕ) (κ : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, κ ≤ halfTV g k V ψ φ i 0 a t

def LocalDecay (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i r, ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ t in atTop, halfTV g k V ψ φ i r a t < exp (-m)^(2*r)+ε

lemma flexible_tv (w : Scales α R g L ψ φ) :
    Flexible g k V (fun _ => 0) ψ φ i κ ↔ LocalResponse g k V ψ φ i κ := by
  constructor
  · intro h
    filter_upwards [h] with a b
    filter_upwards [b] with t e
    obtain ⟨v,y⟩ := e
    exact y.trans ((halfTV_eq w k V i 0 a t).1 v)
  intro h
  filter_upwards [h] with a b
  filter_upwards [b] with t e
  obtain ⟨_,v,_,y⟩ := halfTV_eq w k V i 0 a t
  exact ⟨v,e.trans (y.ge.trans (le_abs_self _))⟩

lemma envelope_tv (w : Scales α R g L ψ φ) :
    Envelope g k V (fun _ => 0) ψ φ m₀ ↔ LocalDecay g k V ψ φ m₀ := by
  constructor
  · intro h i r ε p
    filter_upwards [h i r ε p] with a b
    filter_upwards [b] with t e
    obtain ⟨_,v,_,y⟩ := halfTV_eq w k V i r a t
    exact y.ge.trans_lt ((le_abs_self _).trans_lt (e v))
  intro h i r ε p
  filter_upwards [h i r ε p] with a b
  filter_upwards [b] with t e
  exact fun v => ((halfTV_eq w k V i r a t).1 v).trans_lt e

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
