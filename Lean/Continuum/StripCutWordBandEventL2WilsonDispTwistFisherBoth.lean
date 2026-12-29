import StripCutWordBandEventL2WilsonDispTwistFisherSlope
/-! The same positive representative must have a steep rail and a steep single link. -/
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

def rate (u C : ℝ) := u/(8*C)

def Rough (H : Field N → ℝ) (p : ℕ → Site N × Axis) (d n : ℕ) (R : ℝ) :=
  Steep H (fun V => bend p V d) (R*n*(d:ℝ)^2) ∧
    ∃ j < d, Steep H (fun V => stepTurn p V j) (R*n)

theorem Signal.rough (y : Signal μ d n u C V) (h : Model β F L μ)
    (s : Simple p d) (c : Measurable L) (t : mobile p d L) (z : 0 < u)
    (b : 0 < C) (v : V ∈ nearId) :
    Rough (liftWeight β F) p d n (rate u C) := by
  obtain ⟨j,e,f⟩ := y.link h s c t z
  have q : 0 < d := Nat.zero_lt_of_lt e
  constructor
  · have w := localize h.ok (rail_action s) v b y.small one_pos
      (by positivity : 0 < u/4) (by rw [one_mul]; exact y.large h s c t)
    rw [show u/4*((n:ℝ)*(d:ℝ)^2)/(2*C*1) = rate u C * n * (d:ℝ)^2 by
      unfold rate; ring] at w
    exact w
  refine ⟨j,e,?_⟩
  have w := localize h.ok (link_action (s.cut e)) v b y.small
    (by positivity : 0 < (d:ℝ)^2) (by positivity : 0 < u/4) f
  rw [show u/4*((n:ℝ)*(d:ℝ)^2)/(2*C*(d:ℝ)^2) = rate u C * n by
    unfold rate; field_simp; ring] at w
  exact w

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
