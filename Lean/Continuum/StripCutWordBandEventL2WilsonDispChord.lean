import StripCutWordBandEventL2WilsonDispSpread
/-! Four real coordinates give the exact squared chordal distance on SU(2). This proof uses the first row of the defining matrices. -/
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

def w0 (A : SU) := (A.val 0 0).re
def w1 (A : SU) := (A.val 0 0).im
def w2 (A : SU) := (A.val 0 1).re
def w3 (A : SU) := (A.val 0 1).im

lemma t0 (A : SU) : halfTrace A = w0 A := by
  rw [w0,halfTrace,trace_fin_two,(quaternion A).1,Complex.add_re,Complex.conj_re]
  ring

lemma dot (A B : SU) :
    halfTrace (A⁻¹*B) = w0 A*w0 B + w1 A*w1 B + w2 A*w2 B + w3 A*w3 B := by
  have u : halfTrace (A⁻¹*B) = halfTrace (B*A⁻¹) := by
    rw [halfTrace,halfTrace,su_cyclic]
  rw [u,t0]
  change ((B.val*(A⁻¹).val) 0 0).re = _
  rw [show (A⁻¹).val = A.valᴴ from rfl]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,Complex.star_def,
    Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,w0,w1,w2,w3]
  ring

lemma unit (A : SU) : w0 A^2 + w1 A^2 + w2 A^2 + w3 A^2 = 1 := by
  have h := dot A A
  rw [inv_mul_cancel,half_one] at h
  simpa only [sq] using h.symm

theorem chord (A B : SU) :
    (w0 A-w0 B)^2 + (w1 A-w1 B)^2 + (w2 A-w2 B)^2 + (w3 A-w3 B)^2 =
      2*(1-halfTrace (A⁻¹*B)) := by
  rw [dot]
  linarith only [unit A,unit B]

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
