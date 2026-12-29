import StripCutWordBandMovingTest
/-! Put the entire delay on the first probe. Cauchy bounds the mixed slope by the first probe's square at double the delay. -/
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
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

lemma split_placement (p : 0 ≤ β) (k : ℤ) (u v : Word A B d) (m s r : ℕ) :
    compareAt β k (place u (2*r*s) (2*r*s)) (place v (2*r*s) 0) m s 0 =
      compareAt β k u v (m+2*r*s) s r := by
  funext t
  rw [compareAt,compareAt,exact_place p k u v le_rfl (Nat.zero_le _)]
  simp only [Nat.sub_self,Nat.sub_zero,mul_zero,zero_mul,zero_add,add_zero]
  rw [add_right_comm m,add_comm t]

theorem cross_bound (p : 0 ≤ β) (k : ℤ) (u v : Word A B d) (m r : ℕ) (z : 0 < s) :
    speed s (compareAt β k u v (m+2*r*s) s r)^2 ≤
      energy s (advanced β k u m s (2*r)) := by
  rw [advanced_eq p,← split_placement p]
  exact cross_zero p k _ _ _ z

lemma reserve_add (α : ℕ → ℝ) (R h : ℝ) (r t : ℕ)
    (e : ticksAt α R h t-1 = reserve α R h (2*(2*r)) t + 2*(2*r)*ticksAt α R 1 t) :
    reserve α R h (2*r) t =
      reserve α R h (2*(2*r)) t + 2*r*ticksAt α R 1 t := by
  have z : 2*(2*r)*ticksAt α R 1 t = 2*(2*r*ticksAt α R 1 t) := by ring
  rw [z] at e
  change ticksAt α R h t-1-2*r*ticksAt α R 1 t = _
  omega

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
