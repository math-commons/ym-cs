import StripCutWordBandEventL2WilsonDispTwistFisherFine
/-! A finite lower displacement forces a lower bound on the local squared slope. -/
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
variable {A : SU → Field N → Field N}

def Steep (H : Field N → ℝ) (A : SU → Field N → Field N) (D : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ W : SU, 0 < 1-halfTrace W ∧ 1-halfTrace W < ε ∧
    D * (1-halfTrace W) ≤ cost H (A W)

theorem localize {X Y : ℝ} (h : DensityOK H) (z : ActionOK A) (v : V ∈ nearId)
    (b : 0 < C) (a : X*(1-halfTrace V) ≤ C) (q : 0 < Y) (m : 0 < u)
    (l : u ≤ Y * cost H (A V)) :
    Steep H A (u*X/(2*C*Y)) := by
  intro ε r
  obtain ⟨j,W,t,w,g⟩ := finer v b a r
  have e := subdivide h z W j
  rw [t] at e
  have f := l.trans (mul_le_mul_of_nonneg_left e q.le)
  have y := pos_of_mul_pos_right (m.trans_le f) q.le
  refine ⟨W,strict_angle z (pos_of_mul_pos_right y (by positivity)),w,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^j)
  linarith only [mul_le_mul_of_nonneg_left g m.le,
    mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ 2*C by positivity)]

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
