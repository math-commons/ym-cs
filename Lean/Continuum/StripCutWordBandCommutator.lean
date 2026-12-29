import StripCutWordBandDual
/-! First and second differences on a common box are a commutator pairing and a damped commutator square. -/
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

def comm (H : Panel) (P : Mat H.J) (s : ℕ) := P * H.T^s - H.T^s * P

lemma pairing_right :
    pairing H m n P (Q * H.T^s) = pairing H (m+s) n P Q := by
  unfold pairing cross
  rw [← Matrix.mul_assoc,trace_mul_comm _ (H.T^s),Nat.add_comm m s,pow_add]
  simp only [Matrix.mul_assoc]

lemma pairing_left :
    pairing H m n P (H.T^s * Q) = pairing H m (n+s) P Q := by
  unfold pairing cross
  rw [pow_add]
  simp only [Matrix.mul_assoc]

lemma pairing_comm :
    pairing H m n P (comm H Q s) =
      pairing H (m+s) n P Q - pairing H m (n+s) P Q := by
  rw [comm,pairing_sub,pairing_right,pairing_left]

theorem comm_square :
    pairing H m n (comm H P s) (comm H P s) =
    (reflected H P (m+2*s) n).re + (reflected H P m (n+2*s)).re -
      2*(reflected H P (m+s) (n+s)).re := by
  rw [pairing_comm,pairing_symm H (comm H P s) P,pairing_symm H (comm H P s) P,
    pairing_comm,pairing_comm,show m+s+s=m+2*s by omega,show n+s+s=n+2*s by omega]
  simp only [pairing_self]
  ring

lemma dual_square (x : ℝ) :
    x ≤ (reflected H P (m+2*s) n).re + (reflected H P m (n+2*s)).re -
      2*(reflected H P (m+s) (n+s)).re ↔
    ∃ Q, x ≤ gain H m n (comm H P s) Q := by
  rw [← comm_square,dual_attained]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
