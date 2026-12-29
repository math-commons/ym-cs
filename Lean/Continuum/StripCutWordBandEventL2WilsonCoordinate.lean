import StripCutWordBandEventL2Result
import QuaternionFrame
import CompactPaths
/-! The normalized real trace is a continuous coordinate on the SU(2) conjugacy classes. -/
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

open Matrix

def halfTrace (A : SU) := A.val.trace.re / 2

lemma continuous_half : Continuous halfTrace :=
  (Complex.continuous_re.comp continuous_subtype_val.matrix_trace).div_const _

lemma half_bounds (A : SU) : |halfTrace A| ≤ 1 := by
  have e : halfTrace A = (A.val 0 0).re := by
    rw [halfTrace,trace_fin_two,(quaternion A).1,Complex.add_re,Complex.conj_re]
    ring
  rw [e]
  exact (Complex.abs_re_le_norm _).trans (Torus.entry_le A.property 0 0)

lemma half_conj (g A : SU) : halfTrace (g*A*g⁻¹) = halfTrace A := by
  unfold halfTrace
  rw [su_cyclic (g*A) g⁻¹,inv_mul_cancel_left]

def clamp (t : ℝ) := max (-1) (min 1 t)

lemma clamp_bound (t : ℝ) : |clamp t| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

lemma clamp_id {t : ℝ} (e : |t| ≤ 1) : clamp t = t := by
  rw [clamp,min_eq_right (abs_le.mp e).2,max_eq_right (abs_le.mp e).1]

lemma clamp_cont : Continuous clamp := by unfold clamp; fun_prop

lemma unit_pair (z : ℂ × ℂ) (e : Complex.normSq z.1 + Complex.normSq z.2 = 1) :
    pairQ z ∈ SU := by
  have d : (pairQ z).det = 1 := by
    rw [quaternion_det (pair_form z)]
    change ((Complex.normSq z.1 + Complex.normSq z.2 : ℝ) : ℂ) = 1
    rw [e,Complex.ofReal_one]
  have a := pair_normalize (pair_form z) (by rw [d]; norm_num)
  simpa [Prediction.size,d] using a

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
