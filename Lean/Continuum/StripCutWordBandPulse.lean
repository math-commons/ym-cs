import StripCutWordBandThreeSums
/-! The exact local insertion is the scaled one-link commutator. Its pairing with a single translated probe gives the microscopic slope. -/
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

def pulse (H : Panel) (P : Mat H.J) (s : ℕ) := (s:ℝ) • comm H P 1

lemma pulse_norm :
    pairing H m n (pulse H P s) (pulse H P s) = (s:ℝ)^2 *
      ((reflected H P (m+2) n).re + (reflected H P m (n+2)).re -
        2*(reflected H P (m+1) (n+1)).re) := by
  rw [pulse,pairing_scale,pairing_symm,pairing_scale,comm_square]
  simp only [mul_one,sq,mul_assoc]

lemma pulse_test :
    pairing H m n (pulse H P s) (H.T^1 * P) = s *
      ((reflected H P (m+1) (n+1)).re - (reflected H P m (n+2)).re) := by
  rw [pairing_left,pairing_symm,pulse,pairing_scale,pairing_comm]
  rfl

lemma test_cost :
    pairing H m n (H.T^1 * P) (H.T^1 * P) = (reflected H P m (n+2)).re := by
  rw [pairing_left,pairing_symm,pairing_left]
  rfl

theorem pulse_bound (a : 0 < C) (h : (reflected H P m (n+2)).re ≤ C) :
    (s*((reflected H P (m+1) (n+1)).re - (reflected H P m (n+2)).re))^2 ≤
      C * ((s:ℝ)^2*((reflected H P (m+2) n).re + (reflected H P m (n+2)).re -
        2*(reflected H P (m+1) (n+1)).re)) := by
  rw [← pulse_test,← pulse_norm]
  apply capped _ _ _ _ _ a
  rwa [test_cost]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
