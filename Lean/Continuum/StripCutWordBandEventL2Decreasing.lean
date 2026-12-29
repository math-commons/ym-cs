import StripCutWordBandEventL2Reflect
/-! Single-step differences on opposite half-circles have opposite signs. The descending arc covers every full grid interval before the midpoint. -/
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

lemma compare_steps (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (m n j : ℕ) :
    corr β k u (m+1) (n+j) - corr β k u m (n+j+1) ≤
    corr β k u (m+j+1) n - corr β k u (m+j) (n+1) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have a := ih (n+1)
    rw [add_right_comm n 1 j] at a
    have b := convex p k u (m+j) n 1
    rw [show 2*1 = (1:ℕ)+1 by rfl,← add_assoc,← add_assoc] at b
    rw [← add_assoc n j 1,← add_assoc m j 1]
    linarith only [a,b]

lemma step_down (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (e : n ≤ m) :
    corr β k u m (n+1) ≤ corr β k u (m+1) n := by
  have b := compare_steps p k u n n (m-n)
  rw [Nat.add_sub_of_le e,flip p k u (n+1) m,flip p k u n (m+1)] at b
  linarith only [b]

theorem down (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (e : n+s ≤ m) :
    corr β k u m (n+s) ≤ corr β k u (m+s) n := by
  induction s generalizing m with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc n s 1,← add_assoc m s 1,add_right_comm m s 1]
    exact (step_down p k u (by omega : n+s ≤ m)).trans (ih (by omega))

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
