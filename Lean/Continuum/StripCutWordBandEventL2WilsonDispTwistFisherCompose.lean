import StripCutWordBandEventL2WilsonDispTwistFisherSharpen
/-! Parallel transport makes successive bends along the same axis an exact action. -/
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
namespace Fisher
open Conditional Block
variable {k : ℤ}

variable {p : ℕ → Site N × Axis} {a : Axis} {V : SU}
variable {F H : Field N → ℝ} {L : Field N → SU} {μ : Measure SU}
variable {T S : Field N → Field N} {u : ℝ}

lemma bend_comp (s : Simple p d) (V W : SU) (c : Commute V W) :
    bend p (V*W) d = bend p V d ∘ bend p W d := by
  funext U e
  by_cases y : ∃ i < d, p i = e
  · obtain ⟨i,q,rfl⟩ := y
    rw [comp_apply,bend_on s _ _ q,bend_on s _ _ q,bend_on s _ _ q]
    unfold turn
    rw [along_bend s W U q.le]
    have j := (c.pow_right i).eq
    rw [mul_inv_rev]
    simp only [mul_assoc]
    rw [← mul_assoc V (W^i),j]
    group
  push Not at y
  rw [comp_apply,bend_away _ _ y,bend_away _ _ y,bend_away _ _ y]

lemma step_comp (s : Simple p (j+1)) (V W : SU) :
    stepTurn p (V*W) j = stepTurn p V j ∘ stepTurn p W j := by
  funext U e
  by_cases r : e = p j
  · subst e
    simp only [stepTurn,comp_apply,pivot,update_self,turn_free s V U]
    unfold turn
    group
  simp only [stepTurn,comp_apply,pivot,update_of_ne r]

lemma bend_id (s : Simple p d) : bend p 1 d = id := by
  funext U e
  by_cases y : ∃ i < d, p i = e
  · obtain ⟨i,q,rfl⟩ := y
    rw [bend_on s _ _ q]
    simp [turn]
  push Not at y
  exact bend_away _ _ y

end Fisher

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
