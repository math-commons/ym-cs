import StripCutWordBandEventL2WilsonDispTwistFisherModel
/-! Squared Hellinger displacement with product Haar as common reference. -/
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

def shift (H : Field N → ℝ) (T : Field N → Field N) (U : Field N) :=
  (√(H (T U)) - √(H U))^2

def cost (H : Field N → ℝ) (T : Field N → Field N) :=
  ∫ U, shift H T U ∂prior N

structure DensityOK (H : Field N → ℝ) : Prop where
  meas : Measurable H
  nn : ∀ U, 0 ≤ H U
  total : (∫ U, H U ∂prior N) = 1

lemma Model.ok (h : Model β F L μ) : DensityOK (liftWeight β F) :=
  ⟨(Conditional.weight_cont _ _).measurable.mul h.meas,
    fun U => mul_nonneg (Conditional.weight_pos _ _).le (h.nn U),h.total⟩

lemma DensityOK.finite (h : DensityOK H) : Integrable H (prior N) := by
  by_contra t
  exact one_ne_zero (h.total.symm.trans (integral_undef t))

lemma change (h : MeasurePreserving T (prior N) (prior N)) {f : Field N → ℝ}
    (g : Measurable f) : (∫ U, f (T U) ∂prior N) = ∫ U, f U ∂prior N := by
  have e := integral_map (μ:=prior N) h.measurable.aemeasurable g.aestronglyMeasurable
  rw [h.map_eq] at e
  exact e.symm

lemma DensityOK.comp (h : DensityOK H) (t : MeasurePreserving T (prior N) (prior N)) :
    DensityOK (H ∘ T) :=
  ⟨h.meas.comp t.measurable,fun _ => h.nn _,(change t h.meas).trans h.total⟩

lemma shift_int (h : DensityOK H) (t : MeasurePreserving T (prior N) (prior N)) :
    Integrable (shift H T) (prior N) := by
  have l (f : Field N → ℝ) (b : DensityOK f) :
      MemLp (fun U => √(f U)) 2 (prior N) := by
    rw [memLp_two_iff_integrable_sq b.meas.sqrt.aestronglyMeasurable]
    simpa only [Real.sq_sqrt (b.nn _)] using b.finite
  exact (memLp_two_iff_integrable_sq
    ((l _ (h.comp t)).sub (l _ h)).aestronglyMeasurable).mp ((l _ (h.comp t)).sub (l _ h))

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
