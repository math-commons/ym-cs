import StripCutWordBandEventL2WilsonDispTwistWilson
/-! At level zero the determinant factor disappears exactly and the Wilson partition integral is strictly positive. -/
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
lemma zero_density (U : Field N) (β : ℝ) : Torus.density β 0 U = Torus.gauge β U := by
  simp [Torus.density,Torus.determinant]

lemma zero_z (N : Shape) (β : ℝ) :
    Torus.Z N β 0 = Complex.ofReal (∫ U, Torus.gauge β U ∂prior N) := by
  simp only [Torus.Z,zero_density,integral_complex_ofReal]

lemma z_pos (N : Shape) (β : ℝ) : 0 < ∫ U, Torus.gauge β U ∂prior N := by
  apply (integral_pos_iff_support_of_nonneg (fun U => (gauge_pos β U).le) (gauge_integrable β)).2
  rw [show Function.support (Torus.gauge (N:=N) β) = Set.univ from
    Set.eq_univ_of_forall fun U => (gauge_pos β U).ne',measure_univ]
  exact zero_lt_one

theorem zero_expected (β : ℝ) (f : Mask (Field N)) :
    (expected β 0 f).re = mass β f.f / (∫ U, Torus.gauge β U ∂prior N) := by
  have h (U : Field N) : f.f U • Torus.density β 0 U =
      ((f.f U * Torus.gauge β U : ℝ) : ℂ) := by
    rw [zero_density,Complex.real_smul,Complex.ofReal_mul]
  simp only [expected,h,zero_z,integral_complex_ofReal,← Complex.ofReal_div,Complex.ofReal_re,mass]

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
