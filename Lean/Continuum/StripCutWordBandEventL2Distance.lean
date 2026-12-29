import StripCutWordBandEventL2Point
import StripCutWordBandEventL2Series
/-! The weighted density norm decays at least quadratically in the delay before the wrapped arc can contribute. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

theorem distance (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (r : ℕ) (z : 0 < s) (l : (12*r+2)*s ≤ m) :
    let t := (4*r+2)*s-1
    let e := energy s (advanced β k u (m-2*(2*r)*s) s (2*r))
    (t:ℝ)^2 * e ≤ (s:ℝ)^2*variance β k (u 0) (m+4*s-1) 0 := by
  intro t e
  let a := m+4*s-1-2*t
  have b : 0 < t := by unfold t; rw [add_mul]; omega
  have y : 2*(2*r)*s = 4*r*s := by ring
  have v : t = 4*r*s+2*s-1 := by unfold t; rw [add_mul]
  have j : 3*t ≤ m+4*s-1 := by
    rw [show (12*r+2)*s=3*(4*r*s)+2*s by ring] at l
    omega
  have x : t ≤ a := by unfold a; omega
  have h : a+2*t=m+4*s-1 := by unfold a; omega
  have f : e = (s:ℝ)^2 * second (corr β k u) (a+(t-1)) (t-1) 1 := by
    dsimp only [e,energy,advanced,second,corr]
    congr 5 <;> omega
  have c := point p k u b x
  rw [h] at c
  rw [f,mul_left_comm]
  exact mul_le_mul_of_nonneg_left c (sq_nonneg _)

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
