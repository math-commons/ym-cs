import StripCutWordBandEventL2WilsonDispTwistFisherCalm
/-! A vector-valued square root can use different norm-preserving alignments for each rotation and field. -/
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

variable {E : Type} [NormedAddCommGroup E]

def difference (A B : Field N → E) (U : Field N) := ‖B U - A U‖^2

structure Aligned (H : Field N → ℝ) (T : Field N → Field N)
    (A B : Field N → E) : Prop where
  root : ∀ᵐ U ∂prior N, ‖A U‖^2 = H U
  target : ∀ᵐ U ∂prior N, ‖B U‖^2 = H (T U)
  finite : Integrable (difference A B) (prior N)

lemma Aligned.major {A B : Field N → E} (m : Aligned H T A B)
    (h : DensityOK H) (t : MeasurePreserving T (prior N) (prior N)) :
    cost H T ≤ ∫ U, difference A B U ∂prior N := by
  apply integral_mono_ae (shift_int h t) m.finite
  filter_upwards [m.root,m.target] with U r s
  rw [shift,← r,← s,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),difference]
  exact sq_le_sq.mpr ((abs_norm_sub_norm_le _ _).trans (le_abs_self _))

def Dominated (H : Field N → ℝ) (T : Field N → Field N) (D : ℝ) :=
  ∃ (E : Type) (inst : NormedAddCommGroup E) (A B : Field N → E),
    letI := inst
    Aligned H T A B ∧ (∫ U, difference A B U ∂prior N) ≤ D

lemma dominated_cost {D : ℝ} (m : Dominated H T D)
    (h : DensityOK H) (t : MeasurePreserving T (prior N) (prior N)) : cost H T ≤ D := by
  obtain ⟨E,inst,A,B,a,b⟩ := m
  letI := inst
  exact (a.major h t).trans b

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
