import StripCutWordBandEventL2WilsonDispTwistFisherOriginal
/-! Local estimates may use a neighborhood shrinking separately at each cutoff. -/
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

def BoundedAtZero (f : SU → ℝ) (D : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ W : SU, 0 < 1-halfTrace W → 1-halfTrace W < ε →
    f W ≤ D * (1-halfTrace W)

def Calm (β : ℝ) (F : Field N → ℝ) (p : ℕ → Site N × Axis) (d : ℕ) (D : ℝ) :=
  let H := liftWeight β F
  BoundedAtZero (fun W => cost H (bend p W d)) (D*(d:ℝ)^2) ∨
  (∀ j < d, BoundedAtZero (fun W => cost H (stepTurn p W j)) D) ∨
  BoundedAtZero (deficitAt β F p d) (D*(d:ℝ)^2)

lemma compare_local {f : SU → ℝ} {D B : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ W : SU, 0 < 1-halfTrace W ∧ 1-halfTrace W < ε ∧
      B*(1-halfTrace W) ≤ f W) (s : BoundedAtZero f D) : B ≤ D := by
  obtain ⟨ε,r,j⟩ := s
  obtain ⟨W,a,q,y⟩ := h ε r
  exact le_of_mul_le_mul_right (y.trans (j W a q)) a

theorem calm_bound {D R : ℝ} (v : 0 < d) (z : 0 ≤ R*n)
    (h : Rough (liftWeight β F) p d n R) (b : Bites β F p d (R*n*(d:ℝ)^2/2))
    (t : Calm β F p d D) : R*n/2 ≤ D := by
  rcases t with t|t|t
  · have u := compare_local h.1 t
    linarith only [le_of_mul_le_mul_right u (by positivity : 0 < (d:ℝ)^2),z]
  · obtain ⟨i,e,f⟩ := h.2
    linarith only [compare_local f (t i e),z]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (d:ℝ)^2)
  linarith only [compare_local b t]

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
