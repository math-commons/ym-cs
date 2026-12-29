import StripCutWordBandPair
/-! Exact variational principle and Cauchy bound for independent test matrices, also when the damped form is degenerate. -/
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

def gain (H : Panel) (m n : ℕ) (P Q : Mat H.J) :=
  2*pairing H m n P Q - pairing H m n Q Q

theorem loss_identity :
    pairing H m n P P - gain H m n P Q = pairing H m n (P-Q) (P-Q) := by
  rw [gain,pairing_sub,pairing_symm H (P-Q) P,pairing_symm H (P-Q) Q,
    pairing_sub,pairing_sub,pairing_symm H Q P]
  ring

theorem dual_attained (x : ℝ) :
    x ≤ pairing H m n P P ↔ ∃ Q, x ≤ gain H m n P Q := by
  constructor
  · intro h
    refine ⟨P,?_⟩
    unfold gain
    linarith
  rintro ⟨Q,h⟩
  exact h.trans (sub_nonneg.mp ((loss_identity H P Q m n).symm ▸
    (pairing_nn H (P-Q) m n)))

lemma gain_scale (t : ℝ) :
    gain H m n P (t • Q) = 2*t*pairing H m n P Q - t^2*pairing H m n Q Q := by
  rw [gain,pairing_scale,pairing_scale,pairing_symm H (t • Q) Q,pairing_scale]
  ring

theorem capped (a : 0 < C) (h : pairing H m n Q Q ≤ C) :
    (pairing H m n P Q)^2 ≤ C*pairing H m n P P := by
  let v := pairing H m n P Q
  have e := (dual_attained H P m n (gain H m n P ((v/C) • Q))).mpr
    ⟨_,le_rfl⟩
  rw [gain_scale] at e
  have y : v^2/C ≤ pairing H m n P P := by
    refine le_trans ?_ e
    change v^2/C ≤ 2*(v/C)*v - (v/C)^2*pairing H m n Q Q
    apply le_trans _ (sub_le_sub_left (mul_le_mul_of_nonneg_left h (sq_nonneg (v/C))) _)
    apply le_of_eq
    field_simp
    ring
  rw [mul_comm]
  exact (div_le_iff₀ a).mp y

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
