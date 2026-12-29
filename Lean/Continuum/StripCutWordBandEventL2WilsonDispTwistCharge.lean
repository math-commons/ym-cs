import StripCutWordBandEventL2WilsonDispTwistFace
/-! Charge a touched plaquette to its three possible path vertices. The estimate is quadratic in the rotation angle. -/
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
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
variable {p : ℕ → Site N × Axis} {V : SU} {x : Site N} {a : Axis}

def mark (p : ℕ → Site N × Axis) (m : ℕ) (x : Site N) : ℝ :=
  if x ∈ footprint p m then 1 else 0

lemma mark_nn (p : ℕ → Site N × Axis) (m : ℕ) (x : Site N) : 0 ≤ mark p m x := by
  unfold mark
  split <;> norm_num

lemma straight_charge (h : Straight p m a) (V : SU) (U : Field N) (x : Site N)
    {b : Axis} (q : b ≠ a) :
    2 * faceT U x a b - faceT (bend p V m U) x a b - faceT (bend p V⁻¹ m U) x a b ≤
      2 * (1-halfTrace V) * (mark p m x + mark p m (step x b)) := by
  have z : 0 ≤ 2 * (1-halfTrace V) := mul_nonneg (by norm_num)
    (sub_nonneg.mpr ((le_abs_self _).trans (half_bounds _)))
  by_cases e : x ∈ footprint p m ∨ step x b ∈ footprint p m
  · have y := changed h V U q e
    have l : faceT U x a b ≤ 1 := (le_abs_self _).trans (half_bounds _)
    have f : 1 ≤ mark p m x + mark p m (step x b) := by
      rcases e with v|v
      · rw [show mark p m x = 1 from if_pos v]
        exact le_add_of_nonneg_right (mark_nn _ _ _)
      rw [show mark p m (step x b) = 1 from if_pos v]
      exact le_add_of_nonneg_left (mark_nn _ _ _)
    linarith only [y,mul_le_mul_of_nonneg_left (l.trans f) z]
  rw [not_or] at e
  simp only [faceT,face,cross h _ U _ q,outside _ _ e.1,outside _ _ e.2]
  linarith only [mul_nonneg z (add_nonneg (mark_nn p m x) (mark_nn p m (step x b)))]

def penalty (p : ℕ → Site N × Axis) (m : ℕ) (a i j : Axis) (x : Site N) :=
  if i = a then mark p m x + mark p m (step x j)
  else if j = a then mark p m x + mark p m (step x i) else 0

theorem charge (h : Straight p m a) (V : SU) (U : Field N) (x : Site N)
    (i j : Axis) (q : i ≠ j) :
    2 * faceT U x i j - faceT (bend p V m U) x i j - faceT (bend p V⁻¹ m U) x i j ≤
      2 * (1-halfTrace V) * penalty p m a i j x := by
  by_cases l : i = a
  · subst i
    rw [penalty,if_pos rfl]
    exact straight_charge h V U x q.symm
  by_cases b : j = a
  · subst j
    rw [penalty,if_neg l,if_pos rfl,face_swap U,face_swap (bend p V m U),
      face_swap (bend p V⁻¹ m U)]
    exact straight_charge h V U x l
  simp only [penalty,if_neg l,if_neg b,faceT,face,cross h _ U _ l,cross h _ U _ b]
  linarith

end Twist

end Dispersion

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
