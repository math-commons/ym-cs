import StripCutWordBandEventRelative
/-! A variance-weighted envelope for every comparison mask captures the same spectral rate. This form makes sense even at variance zero. -/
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

def RelativeDecay (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i r, ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ v,
    mixedSpeed g k V (fun _ => 0) ψ φ i r a t v ^ 2 ≤
      sliceVar g k α R (L (φ a)) r (ψ t) v * (exp (-m)^(2*r)+ε)^2

lemma relative_gap (v : Late g k V (fun _ => 0) ψ φ A Nat.succ)
    (w : Scales α R g L ψ φ) (a : ∀ s, T s (origin A 0) = origin A 0) (b : 0 < m₀) :
    Gap A m₀ ↔ RelativeDecay g k V ψ φ m₀ := by
  constructor
  · intro h i r ε p
    have c := v.cost_envelope w h i (2*r) (pow_pos p 2)
    filter_upwards [c,scaled w k V i r] with x u f
    filter_upwards [u,f] with t l y
    intro W
    refine (y W).trans (mul_le_mul_of_nonneg_left (l.le.trans ?_)
      (range_sliceVar w k _ r t W).1)
    rw [show 2*(2*r)=2*r*2 by omega,pow_mul]
    nlinarith only [mul_nonneg (pow_pos (exp_pos (-m₀)) (2*r)).le p.le]
  intro h
  apply (v.envelope w a b).mpr
  intro i r ε p
  filter_upwards [h i r ε p] with x e
  filter_upwards [e] with t y
  intro W
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_abs]
  exact (y W).trans_lt (mul_lt_of_lt_one_left (by positivity)
    ((range_sliceVar w k _ r t W).2.trans_lt (by norm_num)))

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
