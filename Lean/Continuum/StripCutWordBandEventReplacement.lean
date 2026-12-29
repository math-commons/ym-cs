import StripCutWordBandEventMarginal
/-! Each slot can be replaced successively by the indicator of a measurable set without losing absolute response. This is a finite induction even when the depth depends on the mesh. -/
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

def Events (v : Word A B d) := ∀ i, Binary (v i)

theorem replace_slots (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m s r : ℕ)
    (S : Finset (Fin (d+1))) (v : Word A B d) :
    ∃ w, (∀ i ∈ S, Binary (w i)) ∧
      |slopeAt β k u m s r v| ≤ |slopeAt β k u m s r w| := by
  induction S using Finset.induction_on with
  | empty => exact ⟨v,by simp,le_rfl⟩
  | @insert i S h ih =>
    obtain ⟨w,a,b⟩ := ih
    obtain ⟨f,c,y⟩ := (marginal_represents p k u w m s r i).best
    refine ⟨Function.update w i f,?_,b.trans ?_⟩
    · intro j l
      rcases mem_insert.mp l with e|e
      · subst j
        rw [Function.update_self]
        exact c
      rw [Function.update_of_ne (show j ≠ i from fun q => h (q ▸ e))]
      exact a j e
    simpa only [Function.update_eq_self] using y (w i)

theorem replace_all (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m s r : ℕ) (v : Word A B d) :
    ∃ w, Events w ∧ |slopeAt β k u m s r v| ≤ |slopeAt β k u m s r w| := by
  obtain ⟨w,a,b⟩ := replace_slots p k u m s r univ v
  exact ⟨w,fun i => a i (mem_univ i),b⟩

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
