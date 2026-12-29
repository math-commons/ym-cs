import StripCutWordBandEventL2Distance
/-! A finite, unconditional inverse-square estimate for the exact density norm with the integer rounding correction displayed. -/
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

theorem rate_on_box (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L)
    (i r a t : ℕ) (h : (12*r+2)*ticksAt α R 1 (ψ t) ≤ ticksAt α R (L (φ a)-2*0-4) (ψ t)-1) :
    let s := ticksAt α R 1 (ψ t)
    (((4*r+2)*s-1:ℕ):ℝ)^2 * powerAt g k V ψ φ i r a t ≤
      (s:ℝ)^2*sliceVar g k α R (L (φ a)) 0 (ψ t) (V i (φ a) (ψ t)) := by
  intro s
  let x := L (φ a)-2*0-4
  let b := ticksAt α R x (ψ t)-1
  let u := V i (φ a) (ψ t)
  let β := Torus.beta g (α (ψ t))
  have z : 0 < s := positive_ticks _ _ _ _
  change (12*r+2)*s ≤ b at h
  have P : 0 ≤ β := w.beta t
  have e : variance β k (u 0) (b+4*s-1) 0 =
      sliceVar g k α R (L (φ a)) 0 (ψ t) u := by
    change variance β k (u 0) _ _ = variance β k (u 0) (b-2*(2*0)*s) (2*(2*0)*s+(4*s-1))
    have l : b+4*s-1+0=b-2*(2*0)*s+(2*(2*0)*s+(4*s-1)) := by simp; omega
    rw [variance,variance,marked_eq P k _ l,marked_eq P k _ l]
  have c : 2*(2*r)*s ≤ b := (Nat.mul_le_mul_right s (by omega : 2*(2*r) ≤ 12*r+2)).trans h
  have d : ticksAt α R x (ψ t)-1 =
      reserve α R x (2*(2*r)) (ψ t) + 2*(2*r)*ticksAt α R 1 (ψ t) := (Nat.sub_add_cancel c).symm
  rw [← e]
  apply le_trans _ (distance P k u r z h)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  dsimp only [powerAt,atScale]
  rw [reserve_add _ _ _ _ _ d]
  exact (finite P k u _ _ z).2

theorem rate (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
      (4*(r:ℝ)+1)^2 * powerAt g k V ψ φ i r a t ≤
        sliceVar g k α R (L (φ a)) 0 (ψ t) (V i (φ a) (ψ t)) := by
  filter_upwards [w.room 0 (12*r+2)] with a b
  filter_upwards [b] with t e
  have h := rate_on_box w k V i r a t (by rw [e]; exact Nat.le_add_left _ _)
  let s := ticksAt α R 1 (ψ t)
  have z : 0 < s := positive_ticks _ _ _ _
  have y : (s:ℝ)*(4*(r:ℝ)+1) ≤ (((4*r+2)*s-1:ℕ):ℝ) := by
    have q : s*(4*r+1) ≤ (4*r+2)*s-1 := by rw [mul_comm s,add_mul,add_mul]; omega
    exact_mod_cast q
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (s:ℝ)^2)
  rw [← mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) y 2)
    (information_nn _ _)).trans h

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
