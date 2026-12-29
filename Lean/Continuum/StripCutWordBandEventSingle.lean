import StripCutWordBandEventEmpty
/-! A single test slice gives a balanced real signed measure. Its Jordan positive set is an actual maximizing probe. -/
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

def responseMeasure (β : ℝ) (k : ℤ) (u : Word A B 0) (m s r : ℕ) :=
  marginal β k u (blank A B 0) m s r 0

def single (A B : ℕ) (f : SliceTest A B) : Word A B 0 := fun _ => f

lemma single_word (w : Word A B 0) : single A B (w 0) = w := by
  funext i
  rw [show i = 0 by omega]
  rfl

theorem response_represents (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (m s r : ℕ) :
    Represents (fun f => slopeAt β k u m s r (single A B f))
      (responseMeasure β k u m s r) := by
  apply (marginal_represents p k u (blank A B 0) m s r 0).congr
  intro f
  apply congrArg
  funext i
  rw [show i = 0 by omega,Function.update_self]
  rfl

lemma mass_zero (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (m r : ℕ) (z : 0 < s) :
    responseMeasure β k u m s r Set.univ = 0 := by
  rw [← (response_represents p k u m s r).event Set.univ MeasurableSet.univ,flag_all]
  exact blank_zero p k u m r z

theorem optimal_value (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (m r : ℕ) (z : 0 < s) :
    let ν := responseMeasure β k u m s r
    (∀ v, |slopeAt β k u m s r v| ≤ tv ν / 2) ∧
      ∃ S, ∃ h : MeasurableSet S, slopeAt β k u m s r (single A B (flag S h)) = tv ν / 2 := by
  have e := response_represents p k u m s r
  have y := mass_zero p k u m r z
  constructor
  · intro v
    rw [← half y,← single_word v]
    exact e.upper _
  obtain ⟨S,h,l⟩ := positive_optimum y
  exact ⟨S,h,(e.event S h).trans l⟩

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
