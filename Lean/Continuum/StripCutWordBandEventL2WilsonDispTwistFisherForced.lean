import StripCutWordBandEventL2WilsonDispTwistFisherUpper
/-! A necessary integrated curvature at arbitrarily small angles with the bare Wilson contribution removed. -/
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

def Bites (β : ℝ) (F : Field N → ℝ) (p : ℕ → Site N × Axis) (d : ℕ) (D : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ W : SU, 0 < 1-halfTrace W ∧ 1-halfTrace W < ε ∧
    D * (1-halfTrace W) ≤ deficitAt β F p d W

theorem forced {B : ℝ} (h : Model β F L μ) (s : Straight p d a) (g : 0 ≤ β)
    (w : Steep (liftWeight β F) (fun V => bend p V d) B)
    (t : 12*β*d ≤ B) : Bites β F p d (B/2) := by
  intro ε r
  obtain ⟨V,q,e,j⟩ := w (min (1/2) ε) (by positivity)
  obtain ⟨y,l⟩ := lt_min_iff.mp e
  obtain ⟨W,z,o,m⟩ := halve (Q:=V) (by change 1/2 < halfTrace V; linarith only [y])
  have f : 0 < 1-halfTrace W := by
    by_contra! a
    linarith only [m,q,pow_le_pow_left₀ zero_le_one (show 1 ≤ halfTrace W by linarith) 2]
  have u : 2*(1-halfTrace W) ≤ 1-halfTrace V := by
    linarith only [m,mul_nonneg o.le f.le]
  refine ⟨W,f,by linarith only [u,l,f],?_⟩
  have a := upper h s g W
  rw [z,Block.priceAt] at a
  have v := (by positivity : 0 ≤ 12*β*(d:ℝ)).trans t
  linarith only [mul_le_mul_of_nonneg_right t f.le,mul_le_mul_of_nonneg_left u v,j,a]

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
