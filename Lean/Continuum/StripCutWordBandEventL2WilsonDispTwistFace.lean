import StripCutWordBandEventL2WilsonDispTwistLine
/-! Symmetric insertion in either of the two parallel links multiplies the unperturbed half trace by the rotor cosine after averaging. -/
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

def faceT (U : Field N) (x : Site N) (a b : Axis) := halfTrace (face U x a b)

lemma face_swap (U : Field N) (x : Site N) (a b : Axis) :
    faceT U x a b = faceT U x b a := by
  rw [faceT,faceT,← trace_inv]
  congr 1
  unfold face
  group

lemma right_pair (R A B : SU) :
    halfTrace (A * R⁻¹ * B) + halfTrace (A * R * B) =
      2 * halfTrace R * halfTrace (A * B) := by
  have t (X Y : SU) : halfTrace (X*Y) = halfTrace (Y*X) := by
    rw [halfTrace,halfTrace,su_cyclic]
  rw [mul_assoc,mul_assoc A R B,t A,t A (R*B),mul_assoc,mul_assoc R B A,t A B,trace_pair]

lemma changed (h : Straight p m a) (V : SU) (U : Field N) {b : Axis} (q : b ≠ a)
    (e : x ∈ footprint p m ∨ step x b ∈ footprint p m) :
    faceT (bend p V m U) x a b + faceT (bend p V⁻¹ m U) x a b =
      2 * halfTrace V * faceT U x a b := by
  simp only [faceT,face,cross h _ U _ q]
  rcases e with l|l
  · have z := h.separate x l b q
    obtain ⟨R,t,i,j⟩ := rotor h V U l
    rw [outside _ _ z,outside _ _ z,i,j,← t,trace_pair,add_comm]
    simp only [mul_assoc]
  have z : x ∉ footprint p m := fun v => h.separate x v b q l
  obtain ⟨R,t,i,j⟩ := rotor h V U l
  rw [outside _ _ z,outside _ _ z,i,j,← t,mul_inv_rev,mul_inv_rev,inv_inv,
    ← mul_assoc,← mul_assoc (U (x,a)*U (step x a,b)) (U (step x b,a))⁻¹ R]
  exact right_pair _ _ _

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
