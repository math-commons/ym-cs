import StripCutWordBandEventL2Circle
/-! The homogeneous geometric-sum bound includes zero eigenvalues. It compares a one-link second difference with every larger symmetric step. -/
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

lemma homogeneous_pos (p : 0 < a) (q : 0 ≤ b) (k : ℕ) :
    ((k:ℝ)+1)^2*(a*b)^k*(a-b)^2 ≤ (a^(k+1)-b^(k+1))^2 := by
  let x := b/a
  have y := square_ratio (show 0 ≤ x from div_nonneg q p.le) (k+1)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at y
  have h : b = a*x := (mul_div_cancel₀ b p.ne').symm
  rw [h]
  simp only [mul_pow]
  simp only [pow_succ] at y ⊢
  linarith only [mul_le_mul_of_nonneg_left y (sq_nonneg (a^k*a))]

lemma homogeneous (p : 0 ≤ a) (q : 0 ≤ b) (k : ℕ) :
    ((k:ℝ)+1)^2*(a*b)^k*(a-b)^2 ≤ (a^(k+1)-b^(k+1))^2 := by
  rcases p.eq_or_lt with e|r
  · rcases q.eq_or_lt with h|l
    · simp [← e,← h]
    rw [mul_comm a b,sub_sq_comm a b,sub_sq_comm (a^_) (b^_)]
    exact homogeneous_pos l p _
  exact homogeneous_pos r q _

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
