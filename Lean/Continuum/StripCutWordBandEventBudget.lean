import StripCutWordBandEventVariance
/-! Control the scaled single-step square by the one-point variance on the actual circle, uniformly over its two arcs. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

lemma between (p : 0 ≤ β) (k : ℤ) (w : Word A B 0) (m r : ℕ) {t : ℕ}
    (h : t ≤ 4*s-1) :
    let a := marked β k (w 0) m (2*r*s+(4*s-1))
    let b := marked β k ((w 0).mul (w 0)) m (2*r*s+(4*s-1))
    let F := advanced β k w m s r
    a^2 ≤ F t ∧ F t ≤ b := by
  obtain ⟨x,y,_⟩ := sandwich p k (w 0) (m+(4*s-1-t)) (2*r*s+t)
  have e : m+(4*s-1-t)+(2*r*s+t)=m+(2*r*s+(4*s-1)) := by omega
  rw [single_word,marked_eq p k _ e] at x
  rw [single_word,marked_eq p k _ e] at y
  exact ⟨x,y⟩

theorem energy_variance (p : 0 ≤ β) (k : ℤ) (w : Word A B 0) (m r : ℕ) (z : 0 < s) :
    let V := variance β k (w 0) m (2*r*s+(4*s-1))
    let F := advanced β k w m s r
    energy s F ≤ 2*V ∧ |speed s F| ≤ V ∧ V ≤ 1/4 := by
  obtain ⟨_,b⟩ := between p k w m r (by omega : s-1 ≤ 4*s-1)
  obtain ⟨x,y⟩ := between p k w m r (by omega : 2*s-1 ≤ 4*s-1)
  obtain ⟨_,q⟩ := between p k w m r (by omega : 3*s-1 ≤ 4*s-1)
  obtain ⟨c,_⟩ := advanced_compare p k w m r z
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩,(variance_bounds p _ _ _ _).2⟩ <;> dsimp only [variance]
  · linarith only [b,q,x,c.smooth]
  · linarith only [x,q,c.ahead]
  · linarith only [b,x,c.behind]

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
