import StripCutWordBandEventL2WilsonDispTwistThermalContrast
import StripCutWordBandEventL2WilsonDispTwistFisherCanonical
/-! Local angular lower bounds on individual auxiliary heat kernels. The radius need not be shared across gates. -/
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
namespace Thermal
open Conditional Block Fisher
variable {k : ℤ}

variable {A B l : ℕ}
open Matrix
open scoped Matrix.Norms.Operator
attribute [local instance] YMCS.Torus.Bridge.Strip.mENorm
variable [Fintype I] {O : Bridge.Open (SliceSpace A B) (Line (dim 1 A B)) J (upright (dim 1 A B))}
  (T : Gate O I)
variable {q : SliceSpace A B → SU} {V : SU} {u : ℝ}
variable {p : ℕ → Site (Conditional.box A B m l) × Axis}

theorem necessary_gate (e : Encodes T β k j) (g : 0 ≤ β) (b : Measurable q)
    (s : Simple p d) (t : mobile p d (Conditional.readout m l q))
    (h : Fisher.Signal (Conditional.marginal β k m l q) d n u C V)
    (z : Drop β k m l b d n V u j) (a : 0 < u) (c : 0 < C) (v : V ∈ nearId) :
    Rough (lift T m l) p d n (u/(16*C)) := by
  have y := contrast_gate T e g b s t z
  have r := good T e g m l
  obtain ⟨i,f,l⟩ := pick_link r s (by positivity : 0 < u/8) y
  have q : 0 < d := Nat.zero_lt_of_lt f
  constructor
  · have w := localize r (rail_action s) v c h.small one_pos
      (by positivity : 0 < u/8) (by rw [one_mul]; exact y)
    rw [show u/8*((n:ℝ)*(d:ℝ)^2)/(2*C*1) = u/(16*C)*n*(d:ℝ)^2 by ring] at w
    exact w
  refine ⟨i,f,?_⟩
  have w := localize r (link_action (s.cut f)) v c h.small
    (by positivity : 0 < (d:ℝ)^2) (by positivity : 0 < u/8) l
  rw [show u/8*((n:ℝ)*(d:ℝ)^2)/(2*C*(d:ℝ)^2) = u/(16*C)*n by field_simp; ring] at w
  exact w

end Thermal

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
