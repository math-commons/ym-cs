import StripCutWordBandUniversal
/-! Advance the physical separation by any even number of time units without changing the original probe or the circumference. -/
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

def advanced (β : ℝ) (k : ℤ) (u : Word A B d) (m s r t : ℕ) :=
  (entryWord β k u u (m+(4*s-1-t)) (2*r*s+t)).re

lemma advanced_eq (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m s r : ℕ) :
    advanced β k u m s r = short β k (place u (r*s) (r*s)) m s := by
  funext t
  rw [advanced,short,exact_place p k u u le_rfl le_rfl,Nat.sub_self,add_zero,add_zero]
  rw [show 2*r*s+t = t+r*s+r*s by ring]

theorem advanced_compare (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m r : ℕ) (z : 0 < s) :
    let F := advanced β k u m s r
    Comparison s F ∧ |speed s F| ≤ 1 ∧ speed s F ^ 2 ≤ energy s F ∧ energy s F ≤ 2 := by
  rw [advanced_eq p]
  exact ⟨short_compare p k _ m z,universal p k _ m z⟩

lemma advanced_at (β : ℝ) (k : ℤ) (u : Word A B d) (m r : ℕ) (z : 0 < s) :
    let F := advanced β k u m s r
    let V := exactValue β k u m (s-1+2*r*s) s
    F (s-1) = V 3 0 ∧ F (2*s-1) = V 2 1 ∧ F (3*s-1) = V 1 2 := by
  dsimp only [advanced,exactValue]
  refine ⟨?_,?_,?_⟩ <;> congr 2 <;> omega

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
