import StripCutWordBandEventL2GridLink
import StripCutWordBandEventL2Scale
/-! An unconditional weighted sum inequality over all integer delays that fit. The right side is the actual variance of the original label on this box. -/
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

def payoff (F : ℕ → ℝ) (n : ℕ) := ∑ r ∈ Finset.range n, (4*(r:ℝ)+1)*F r

def roomFor (α : ℕ → ℝ) (R l : ℝ) (t n : ℕ) :=
  8*n*ticksAt α R 1 t ≤ ticksAt α R (l-2*0-4) t-1

theorem series_on_box (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L)
    (i a t n : ℕ) (h : roomFor α R (L (φ a)) (ψ t) n) :
    payoff (fun r => powerAt g k V ψ φ i r a t) n ≤
      sliceVar g k α R (L (φ a)) 0 (ψ t) (V i (φ a) (ψ t)) := by
  let s := ticksAt α R 1 (ψ t)
  let x := L (φ a)-2*0-4
  let b := ticksAt α R x (ψ t)-1
  let u := V i (φ a) (ψ t)
  let β := Torus.beta g (α (ψ t))
  have z : 0 < s := positive_ticks _ _ _ _
  change 8*n*s ≤ b at h
  have P : 0 ≤ β := w.beta t
  have e : variance β k (u 0) (b+4*s-1) 0 =
      sliceVar g k α R (L (φ a)) 0 (ψ t) u := by
    change variance β k (u 0) _ _ = variance β k (u 0) (b-2*(2*0)*s) (2*(2*0)*s+(4*s-1))
    have l : b+4*s-1+0=b-2*(2*0)*s+(2*(2*0)*s+(4*s-1)) := by simp; omega
    rw [variance,variance,marked_eq P k _ l,marked_eq P k _ l]
  rw [← e]
  apply budget P k u z (by omega : 8*n*s+4*s ≤ b+4*s)
  intro r y
  have c : 2*(2*r)*s ≤ b := (Nat.mul_le_mul_right s (by omega : 2*(2*r) ≤ 8*n)).trans h
  have d : ticksAt α R x (ψ t)-1 =
      reserve α R x (2*(2*r)) (ψ t) + 2*(2*r)*ticksAt α R 1 (ψ t) := Nat.sub_add_cancel c |>.symm
  dsimp only [powerAt,atScale]
  rw [reserve_add _ _ _ _ _ d,Nat.add_sub_cancel]
  exact (finite P k u _ _ z).2

theorem series (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i n : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    payoff (fun r => powerAt g k V ψ φ i r a t) n ≤
      sliceVar g k α R (L (φ a)) 0 (ψ t) (V i (φ a) (ψ t)) := by
  filter_upwards [w.room 0 (8*n)] with a b
  filter_upwards [b] with t e
  apply series_on_box w
  unfold roomFor
  rw [e]
  exact Nat.le_add_left _ _

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
