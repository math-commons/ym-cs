import StripCutWordOSConstruction
/-! Sharp two-time estimate on the reconstructed space by completing a square, with the entire fixed subspace removed. -/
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
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {A : Law}

def loss (f : Space A) := (⟪T 1 f,f⟫_ℂ).re - (⟪T 2 f,f⟫_ℂ).re

lemma loss_center (f : Space A) : loss (center f) = loss f := by
  simp only [loss,T_center,center_inner,P_T,Complex.sub_re]
  ring

lemma loss_square (f : Space A) : 4 * loss f =
    ‖f‖^2 - ‖T 1 f + T 1 f - f‖^2 := by
  have e : (⟪T 2 f,f⟫_ℂ).re = ‖T 1 f‖^2 := by
    rw [show (2:ℝ≥0) = 1+1 by norm_num,T_add,T_symmetric]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have a : ‖T 1 f + T 1 f‖^2 = 4 * ‖T 1 f‖^2 := by
    rw [← two_smul ℂ _,norm_smul,Complex.norm_ofNat]
    ring
  rw [loss,e,norm_sub_sq (𝕜 := ℂ),a,inner_add_left]
  change _ = _ - (_ - 2 * ((⟪T 1 f,f⟫_ℂ + ⟪T 1 f,f⟫_ℂ).re) + _)
  rw [Complex.add_re]
  ring

theorem sharp_step (A : Law) (i : ℕ) :
    4 * step A.data i 0 ≤ ‖center (origin A i)‖^2 := by
  have e : step A.data i 0 = loss (origin A i) := by
    rw [loss,T_symmetric,T_symmetric 2,realize A i i 1 (by norm_num),
      realize A i i 2 (by norm_num)]
    norm_num [Mixed.step]
  rw [e,← loss_center,loss_square]
  exact sub_le_self _ (sq_nonneg _)

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
