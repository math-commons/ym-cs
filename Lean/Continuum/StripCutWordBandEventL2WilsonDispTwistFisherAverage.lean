import StripCutWordBandEventL2WilsonDispTwistFisherVector
/-! Averaged squared differences on the individual links suffice for a rail estimate. -/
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

def AverageControl (H : Field N → ℝ) (p : ℕ → Site N × Axis) (d : ℕ) (D : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ W : SU, 0 < 1-halfTrace W → 1-halfTrace W < ε →
    ∃ b : ℕ → ℝ, (∀ j < d, Dominated H (stepTurn p W j) (b j)) ∧
      (∑ j ∈ range d, b j) ≤ (d:ℝ)*D*(1-halfTrace W)

theorem to_calm {D : ℝ} (h : Model β F L μ) (s : Simple p d)
    (e : AverageControl (liftWeight β F) p d D) : Calm β F p d D := by
  obtain ⟨ε,v,t⟩ := e
  left
  refine ⟨ε,v,?_⟩
  intro W q l
  obtain ⟨b,r,w⟩ := t W q l
  have a : (∑ j ∈ range d, cost (liftWeight β F) (stepTurn p W j)) ≤
      ∑ j ∈ range d, b j := by
    refine sum_le_sum fun j z => ?_
    have f := mem_range.mp z
    exact dominated_cost (r j f) h.ok (preserve_step (s.cut f) W)
  refine (rail_cost h.ok s W).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (a.trans w) (Nat.cast_nonneg (α:=ℝ) d)]

lemma high_mean {D : ℝ} (h : Rough H p d n R) (s : Simple p d) (y : DensityOK H)
    (z : 0 < d) (e : AverageControl H p d D) : R*n ≤ D := by
  obtain ⟨ε,v,t⟩ := e
  obtain ⟨W,l,q,m⟩ := h.1 ε v
  obtain ⟨b,r,w⟩ := t W l q
  have a : (∑ j ∈ range d, cost H (stepTurn p W j)) ≤ ∑ j ∈ range d, b j := by
    refine sum_le_sum fun j f => ?_
    have u := mem_range.mp f
    exact dominated_cost (r j u) y (preserve_step (s.cut u) W)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (d:ℝ)^2*(1-halfTrace W))
  linarith only [m,rail_cost y s W,mul_le_mul_of_nonneg_left (a.trans w) (Nat.cast_nonneg (α:=ℝ) d)]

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
