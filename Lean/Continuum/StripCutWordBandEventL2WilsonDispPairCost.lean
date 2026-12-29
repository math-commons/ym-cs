import StripCutWordBandEventL2WilsonDispFar
/-! The integrated edge cost is an average of ordinary two-staple trace deficits for every finite spatial measure, including a restriction to a low-dispersion event. -/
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
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}

def deficit (r : ℕ) (e : Plane.Edge N) (i j : Options r) (X : Links N) :=
  1 - halfTrace ((bank r X e i)⁻¹ * bank r X e j)

lemma deficit_nn (r : ℕ) (e : Plane.Edge N) (i j : Options r) (X : Links N) :
    0 ≤ deficit r e i j X := sub_nonneg.mpr ((le_abs_self _).trans (half_bounds _))

lemma deficit_cont (r : ℕ) (e : Plane.Edge N) (i j : Options r) :
    Continuous (deficit r e i j) :=
  continuous_const.sub (continuous_half.comp ((bank_cont r e i).inv.mul (bank_cont r e j)))

lemma deficit_gauge (r : ℕ) (e : Plane.Edge N) (i j : Options r) (g : Line N) (X : Links N) :
    deficit r e i j (spin N g X) = deficit r e i j X := by
  simp only [deficit,bank_spin]
  rw [show (g (src e)*bank r X e i*(g (dst e))⁻¹)⁻¹*(g (src e)*bank r X e j*(g (dst e))⁻¹) =
    g (dst e)*((bank r X e i)⁻¹*bank r X e j)*(g (dst e))⁻¹ by group,half_conj]

variable [IsFiniteMeasure μ₀]

lemma deficit_int (r : ℕ) (e : Plane.Edge N) (i j : Options r) :
    Integrable (deficit r e i j) μ₀ := integrable_test ⟨_,deficit_cont r e i j⟩

lemma average_integral (r : ℕ) (e : Plane.Edge N) :
    (∫ X, cost r e X ∂μ₀) = mean (fun i => mean fun j => ∫ X, deficit r e i j X ∂μ₀) := by
  have h : cost r e = fun X => mean (fun i => mean fun j => deficit r e i j X) :=
    funext fun X => loss_eq (bank r X e)
  have p (i : Options r) : Integrable (fun X => mean fun j => deficit r e i j X) μ₀ :=
    integrable_test ⟨_,mean_cont _ (fun j => deficit_cont r e i j)⟩
  rw [h,integral_mean p]
  exact congrArg mean (funext fun i => integral_mean (fun j => deficit_int (μ₀:=μ₀) r e i j))

theorem choose_pair (r : ℕ) (e : Plane.Edge N) :
    ∃ i j : Fin (r+1), r ≤ 2*i.val ∧ r ≤ 2*j.val ∧
      (∫ X, deficit r e (i,true) (j,false) X ∂μ₀) ≤ 16 * ∫ X, cost r e X ∂μ₀ := by
  rw [average_integral]
  exact far_pick (fun i j => ∫ X, deficit r e i j X ∂μ₀)
    (fun i j => integral_nonneg (deficit_nn r e i j))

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
