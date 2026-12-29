import StripCutWordBandEventScaled
import StripCutWordBandEventGaugeTV
/-! The positive witness can vary with the cutoff. A shrinking variance may still suffice, and a uniform absolute response gives a stronger norm bound. -/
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

def Relative (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i : ℕ) (κ : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ v,
    let b := sliceVar g k α R (L (φ a)) 0 (ψ t) v
    0 < b ∧ b*κ ≤ mixedSpeed g k V (fun _ => 0) ψ φ i 0 a t v ^ 2

lemma relative_lower (w : Scales α R g L ψ φ) (h : Relative g k V ψ φ i κ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, κ ≤ readout g k V (fun _ => 0) ψ φ i 0 energy a t := by
  filter_upwards [scaled w k V i 0,h] with a b y
  filter_upwards [b,y] with t e z
  obtain ⟨v,p,q⟩ := z
  exact le_of_mul_le_mul_left (q.trans (e v)) p

theorem relative_of_tv (w : Scales α R g L ψ φ) (p : 0 < κ)
    (h : LocalResponse g k V ψ φ i κ) : Relative g k V ψ φ i (4*κ^2) := by
  filter_upwards [scaled w k V i 0,h] with a b y
  filter_upwards [b,y] with t e z
  obtain ⟨_,v,_,c⟩ := halfTV_eq w k V i 0 a t
  have l := z.trans c.ge
  have j := e v
  obtain ⟨q,r⟩ := range_sliceVar w k _ 0 t v
  refine ⟨v,lt_of_le_of_ne q ?_,?_⟩
  · intro x
    rw [← x,zero_mul] at j
    exact (sq_pos_of_pos (p.trans_le l)).not_ge j
  have a := mul_le_mul_of_nonneg_right r (sq_nonneg κ)
  nlinarith only [a,pow_le_pow_left₀ p.le l 2]

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
