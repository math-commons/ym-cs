import FaceRows4
import Projection
import DepthIndependent
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
abbrev Big := YM.Lattice.Site
abbrev Metric4 (n : ℕ+) := Matrix (Body 2 n) (Body 2 n) ℝ
variable {c f n l : ℕ+} {M : Shape}

def cost4 (H : Metric4 n) (a : form 1 n) : ℝ := a ⬝ᵥ K H *ᵥ a

lemma face_value (H : Metric4 n) (a : form 1 n) :
    cost4 H a = (d 1 n *ᵥ a) ⬝ᵥ H *ᵥ (d 1 n *ᵥ a) := by
  rw [cost4, K, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma gauge (H : Metric4 n) (a : form 1 n) (φ : form 0 n) :
    cost4 H (a - d 0 n *ᵥ φ) = cost4 H a := by
  rw [face_value, mulVec_sub, mulVec_mulVec, closed, zero_mulVec, sub_zero, face_value]

variable {S : YM.RG.StepData c f} {A : Matrix (Body 1 f) (Body 1 c) ℝ}
    {H : Metric4 f} {G : Metric4 c}

def energy4 (S : YM.RG.StepData c f) (H : Metric4 f) (a : form 1 c)
    (u : form 1 f) : ℝ :=
  cost4 H u + S.kernel.penalty * ((a - mean S *ᵥ u) ⬝ᵥ (a - mean S *ᵥ u))

lemma split (t : Inputs S A H G) (hs : Hᵀ = H) (a : form 1 c) (u : form 1 f) :
    energy4 S H a u = cost4 G a + cost4 H (u - A *ᵥ a) +
      S.kernel.penalty * ((mean S *ᵥ (u - A *ᵥ a)) ⬝ᵥ (mean S *ᵥ (u - A *ᵥ a))) := by
  have sy : (K H)ᵀ = K H := by simp only [K, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
  have b (x : form 1 f) : x ⬝ᵥ K H *ᵥ (A *ᵥ a) = (mean S *ᵥ x) ⬝ᵥ (K G *ᵥ a) := by
    rw [mulVec_mulVec, t.primal, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have b' : (A *ᵥ a) ⬝ᵥ K H *ᵥ u = (mean S *ᵥ u) ⬝ᵥ (K G *ᵥ a) := by
    rw [dotProduct_comm, ← b, dotProduct_mulVec u, ← mulVec_transpose, sy]
  have z : mean S *ᵥ (A *ᵥ a) = a - S.kernel.penalty⁻¹ • (K G *ᵥ a) := by
    rw [mulVec_mulVec, t.dual, sub_mulVec, one_mulVec, smul_mulVec]
  simp only [energy4, cost4, mulVec_sub, sub_dotProduct, dotProduct_sub, b, b', z,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hk := S.kernel.penalty_pos.ne'
  rw [dotProduct_comm (K G *ᵥ a) (mean S *ᵥ u), dotProduct_comm (K G *ᵥ a) a]
  field_simp
  ring
lemma sqpos {ι : Type} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma attains (t : Inputs S A H G) (hs : Hᵀ = H) (a : form 1 c) :
    energy4 S H a (A *ᵥ a) = cost4 G a := by
  rw [split t hs]
  simp [cost4]

lemma bound (t : Inputs S A H G) (hs : Hᵀ = H)
    (pos : ∀ u, 0 ≤ cost4 H u) (a : form 1 c) (u : form 1 f) :
    cost4 G a ≤ energy4 S H a u := by
  rw [split t hs]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (pos _))
    (mul_nonneg S.kernel.penalty_pos.le (sqpos _))

lemma next_pos (t : Inputs S A H G) (hs : Hᵀ = H)
    (pos : ∀ u, 0 ≤ cost4 H u) (a : form 1 c) : 0 ≤ cost4 G a := by
  rw [← attains t hs]
  exact add_nonneg (pos _) (mul_nonneg S.kernel.penalty_pos.le (sqpos _))

end YMCS.Descent
