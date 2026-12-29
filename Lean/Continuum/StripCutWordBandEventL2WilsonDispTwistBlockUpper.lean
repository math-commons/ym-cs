import StripCutWordBandEventL2WilsonDispTwistBlockSum
/-! A finite exceptional set and its Wilson Chernoff bound. -/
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
namespace Block
variable {k : ℤ}

variable {M : ℕ} {u s b : ℝ} {x : Plane.Base N} {o : Fin 2}
variable {μ : Measure (Links N)} [IsProbabilityMeasure μ]

def event (x : Plane.Base N) (o : Fin 2) (d n M : ℕ) (u : ℝ) :=
  {X | (M:ℝ)*u ≤ blockScore x o d n M X}

lemma event_meas (x : Plane.Base N) (o : Fin 2) (d n M : ℕ) (u : ℝ) :
    MeasurableSet (event x o d n M u) :=
  measurableSet_le measurable_const (score_cont _ _ _ _ _).measurable

theorem chernoff (p : 0 ≤ s) (u : ℝ) (h : (∫ X, moment x o d n M s X ∂μ) ≤ b) :
    exp (s*((M:ℝ)*u)) * μ.real (event x o d n M u) ≤ b := by
  rw [← integral_indicator_one (event_meas x o d n M u),← integral_const_mul]
  apply le_trans _ h
  apply integral_mono (((integrable_const (1:ℝ)).indicator
    (event_meas x o d n M u)).const_mul _)
    ((moment_cont _ _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _))
  intro X
  by_cases q : X ∈ event x o d n M u
  · simp only [Set.indicator_of_mem q,mul_one]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left q p)
  simp only [Set.indicator_of_notMem q,mul_zero]
  exact (exp_pos _).le

end Block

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
