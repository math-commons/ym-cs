import StripCutWordBandEventCorner
/-! A positive block moment inequality gives a second-moment majorant for every split of the free arc. There is no inverse heat kernel. -/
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

open Matrix
variable {P Q : WilsonSlice.Mat H.J}

def Schwarz (H : Panel) (P Q : WilsonSlice.Mat H.J) :=
  (H.T * Q * H.T - H.T * P * P - P * P * H.T + P * H.T * P).PosSemidef

lemma Schwarz.endpoint (e : Schwarz H P Q) (h : P.IsHermitian) (r : ℕ) :
    (H.T^(r+1) * P * P).trace.re ≤ (H.T^(r+2) * Q).trace.re := by
  have y := trace_pair (H.positive.pow r) e
  have z := corner h r 1
  rw [reflected,h.eq,pow_one] at z
  have t (X : WilsonSlice.Mat H.J) :
      (H.T^r * (X * H.T)).trace = (H.T^(r+1) * X).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm _ H.T,← Matrix.mul_assoc,← pow_succ']
  rw [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_sub,trace_add,trace_sub,trace_sub,t,t,
    ← Matrix.mul_assoc _ _ P,← Matrix.mul_assoc _ H.T P,← pow_succ,
    ← Matrix.mul_assoc _ (P * H.T) P,← Matrix.mul_assoc _ P H.T,← Matrix.mul_assoc _ H.T Q,
    ← pow_succ,← Matrix.mul_assoc _ P P,Complex.add_re,Complex.sub_re,Complex.sub_re] at y
  linarith only [y,z]

theorem Schwarz.upper (e : Schwarz H P Q) (h : P.IsHermitian) (m n : ℕ) :
    (reflected H P (m+1) (n+1)).re ≤ (H.T^(m+n+3)*Q).trace.re := by
  apply (corner h (m+1) (n+1)).trans
  rw [show m+1+(n+1)=m+n+1+1 by omega]
  exact e.endpoint h (m+n+1)

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
