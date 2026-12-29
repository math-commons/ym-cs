import StripCutWordBandEventL2WilsonDispTwistFisherClass
import StripCutWordBandEventL2WilsonDispTwistFisherAngle
/-! Projection to the based loop retains a diverging local midpoint cost. -/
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

variable {A B l : ℕ} {q : SliceSpace A B → SU} {r : SU → ℝ}
variable {p : ℕ → Site (Conditional.box A B m l) × Axis} {V : SU}

def Sharp (μ : Measure SU) (r : SU → ℝ) (D : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ Q : SU, 0 < 1-halfTrace Q ∧ 1-halfTrace Q < ε ∧
    D*(1-halfTrace Q) ≤ penaltyAt μ r Q

theorem sharp {D : ℝ} (g : 0 ≤ β) (b : Measurable q) (z : Measurable r) (w : ∀ G, 0 ≤ r G)
    (t : mobile p (2^j) (Conditional.readout m l q)) (v : 0 < D)
    (h : Bites β (r ∘ Conditional.readout m l q) p (2^j) (D*((2^j:ℕ):ℝ)^2)) :
    Sharp (Conditional.marginal β 0 m l q) r D := by
  intro ε y
  obtain ⟨V,l,e,a⟩ := h (ε/((2^j:ℕ):ℝ)^2) (by positivity)
  rw [identify g b z t,mul_assoc] at a
  have i := angle V j
  refine ⟨V^(2^j:ℕ),?_,i.trans_lt ?_,(mul_le_mul_of_nonneg_left i v.le).trans a⟩
  · by_contra! x
    have k := trace_rigid (V^(2^j:ℕ)) (le_antisymm
      ((le_abs_self _).trans (half_bounds _)) (by linarith only [x]))
    rw [k,identity_zero _ w] at a
    exact (not_lt_of_ge a) (by positivity)
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp e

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
