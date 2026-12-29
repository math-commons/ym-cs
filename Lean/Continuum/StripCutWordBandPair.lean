import StripCutWordBandThree
/-! The damped real Hilbert–Schmidt form needs no inverses or square roots of the transfer matrix. -/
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
open Matrix
variable (H : Panel) (P Q : Mat H.J) (m n s : ℕ)

def pairing (H : Panel) (m n : ℕ) (P Q : Mat H.J) : ℝ := (cross H P Q m n).re

lemma pairing_self : pairing H m n P P = (reflected H P m n).re := rfl

lemma pairing_nn : 0 ≤ pairing H m n P P := reflected_nonneg H P m n

lemma pairing_symm : pairing H m n P Q = pairing H m n Q P := by
  have e := trace_conjTranspose (H.T^m * Pᴴ * H.T^n * Q)
  unfold pairing cross
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_pow,H.positive.1.eq,
    Complex.star_def] at e
  have y := congrArg Complex.re e
  rw [Complex.conj_re] at y
  rw [← y]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm _ (H.T^m)]
  simp only [Matrix.mul_assoc]

lemma pairing_sub (R : Mat H.J) :
    pairing H m n P (Q-R) = pairing H m n P Q - pairing H m n P R := by
  rw [pairing,cross,Matrix.mul_sub,trace_sub,Complex.sub_re]
  rfl

lemma pairing_scale (t : ℝ) :
    pairing H m n P (t • Q) = t * pairing H m n P Q := by
  rw [pairing,cross,Matrix.mul_smul,trace_smul]
  simp [pairing,cross]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
