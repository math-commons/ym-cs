import StripCutWordBandEventL2WilsonDispFactor
/-! Averaging a transport between arbitrary prefix and suffix paths, including a traversal in reverse. -/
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

open Matrix

variable {U : J → SU} {k : ℝ} {G : SU}

lemma trace_inv (G : SU) : halfTrace G⁻¹ = halfTrace G := by
  rw [halfTrace,su_inverse,Complex.conj_re,halfTrace]

lemma forward (e : average U = k • G.val) (A B : SU) :
    mean (fun j => halfTrace (A * U j * B)) = k * halfTrace (A * G * B) := by
  have d := congrArg (fun M : Torus.Block => (A.val*M*B.val).trace.re) e
  simp only [average,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,
    trace_smul,trace_sum,Complex.re_sum,Complex.smul_re,smul_eq_mul] at d
  change ((∑ j, (A.val * (U j).val * B.val).trace.re / 2) / (Fintype.card J : ℝ)) =
    k * ((A.val * G.val * B.val).trace.re / 2)
  rw [← sum_div,div_eq_mul_inv _ (Fintype.card J:ℝ)]
  linarith only [d]

lemma backward (e : average U = k • G.val) (A B : SU) :
    mean (fun j => halfTrace (A * (U j)⁻¹ * B)) = k * halfTrace (A * G⁻¹ * B) := by
  have t (X : SU) : halfTrace (A * X⁻¹ * B) = halfTrace (B⁻¹ * X * A⁻¹) := by
    rw [← trace_inv (A * X⁻¹ * B),_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,mul_assoc]
  simp_rw [t]
  exact forward e _ _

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
