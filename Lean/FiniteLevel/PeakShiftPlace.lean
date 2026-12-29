import PeakShiftFace
/-!
# Comparison of the transported commutator pairing with the site pairing
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
variable {J K : E →ₗ[ℝ] E} {n k : ℕ} {a d q : ℝ}
variable {w : I → E} {l : ℝ}
variable {δ z X Y Z : ℝ}
theorem Curved.place (f : Curved h S T c) (hh : 0 < h) (hc : 0 ≤ c)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (p : ‖D h T x‖ ≤ z) (q : ‖D h S y‖ ≤ z) (s : ‖D h T y‖ ≤ z) :
    |⟪T x,comm h S T (T.symm y)⟫ - ⟪x,face h S T y⟫| ≤ 4*h*z*c*r := by
  have eq : comm h S T (T.symm y) = face h S T (T (S (T.symm y))) := by simp [face]
  let U := T (S (T.symm y))
  have a₀ : ‖T x-x‖ ≤ h*z := by rw [increment hh]; exact mul_le_mul_of_nonneg_left p hh.le
  have n₀ : ‖U‖ ≤ r := by simpa [U] using hy
  have a₁ := (f.face_le U).trans (mul_le_mul_of_nonneg_left n₀ hc)
  have a₂ : ‖U-y‖ ≤ h*(3*z) := (around hh S T y).trans
    (mul_le_mul_of_nonneg_left (by linarith) hh.le)
  have a₃ := (f.face_sub U y).trans (mul_le_mul_of_nonneg_left a₂ hc)
  have b₁ := (abs_real_inner_le_norm (T x-x) (face h S T U)).trans
    (mul_le_mul a₀ a₁ (norm_nonneg _) ((norm_nonneg _).trans a₀))
  have b₂ := (abs_real_inner_le_norm x (face h S T U - face h S T y)).trans
    (mul_le_mul hx a₃ (norm_nonneg _) ((norm_nonneg _).trans hx))
  rw [eq]
  rw [inner_sub_left] at b₁
  rw [inner_sub_right] at b₂
  exact (abs_sub_le _ ⟪x,face h S T U⟫ _).trans ((add_le_add b₁ b₂).trans_eq (by ring))

lemma part_le (h : ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) (i j : I) :
    ‖D h (A i) (v j)‖ ≤ √(full h A v) := by
  apply Real.le_sqrt_of_sq_le
  unfold full
  exact le_trans (single_le_sum (f:=fun k => ‖D h (A i) (v k)‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)) (single_le_sum
      (f:=fun a => ∑ k, ‖D h (A a) (v k)‖^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

#print axioms Curved.place
#print axioms part_le

end YMCS.Peak.Shift
