import InverseRoot
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Filter Finset
open scoped NNReal
namespace YMCS.MeanSeries
noncomputable section
variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]

abbrev Two (R : Type*) := Matrix (Fin 2) (Fin 2) R

def Near (B : Two R) (a : ℝ) := ∀ i j, ‖B i j - (1:Two R) i j‖ ≤ a

variable {B C : Two R} {a b : ℝ}

omit [NormedAlgebra ℝ R] [NormOneClass R] in
lemma Near.mono (h : Near B a) (e : a ≤ b) : Near B b :=
  fun i j => (h i j).trans e

omit [NormedAlgebra ℝ R] [NormOneClass R] in
lemma Near.mul (h : Near B a) (k : Near C b) : Near (B*C) (a+b+2*a*b) := by
  have e : B*C - 1 = (B-1)+(C-1)+(B-1)*(C-1) := by
    simp only [sub_mul,mul_sub,one_mul,mul_one]
    abel
  have a0 : 0 ≤ a := (norm_nonneg _).trans (h 0 0)
  intro i j
  change ‖(B*C-1) i j‖ ≤ _
  rw [e,Matrix.add_apply,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h i j) (k i j))) ?_)
  have at_m (m) : ‖(B-1) i m * (C-1) m j‖ ≤ a*b :=
    (norm_mul_le _ _).trans (mul_le_mul (h i m) (k m j) (norm_nonneg _) a0)
  rw [mul_assoc,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (at_m 0) (at_m 1))

omit [NormedAlgebra ℝ R] [NormOneClass R] in
lemma Near.det (h : Near B a) : ‖B.det - 1‖ ≤ 2*a + 2*a^2 := by
  let D := B - 1
  have e : B.det - 1 = (D 0 0 + D 1 1) + (D 0 0 * D 1 1 - D 0 1 * D 1 0) := by
    simp [D,Matrix.det_fin_two]
    ring
  have a0 : 0 ≤ a := (norm_nonneg _).trans (h 0 0)
  have t (i j k l) : ‖D i j * D k l‖ ≤ a^2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h _ _) (norm_nonneg _) a0)
  rw [e,two_mul,two_mul]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (h _ _) (h _ _)))
      ((norm_sub_le _ _).trans (add_le_add (t _ _ _ _) (t _ _ _ _))))

omit [NormedAlgebra ℝ R] in
lemma Near.cap (h : Near B a) (i j) : ‖B i j‖ ≤ 1 + a := by
  have e : ‖(1:Two R) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> simp
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add (h i j) e).trans_eq (add_comm _ _))

structure Branch (B : Two R) (z : R) : Prop where
  small : ‖z‖ ≤ ‖B.det-1‖
  eqn : B.det*(1+z)^2 = 1

theorem normalize [CompleteSpace R] (h : Near B a) (ha : a ≤ 1/32) :
    ∃ z : R, Branch B z ∧ Near ((1+z) • B) (5*a) := by
  have a0 : 0 ≤ a := (norm_nonneg _).trans (h 0 0)
  have hd : ‖B.det-1‖ ≤ 3*a := h.det.trans (by nlinarith)
  obtain ⟨z,hz,he⟩ := root (hd.trans (by linarith))
  rw [add_sub_cancel] at he
  refine ⟨z,⟨hz,he⟩,fun i j => ?_⟩
  rw [Matrix.smul_apply,smul_eq_mul,add_mul,one_mul,add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add (h i j)
    ((norm_mul_le _ _).trans (mul_le_mul (hz.trans hd) (h.cap i j)
      (norm_nonneg _) (by positivity)))).trans ?_)
  nlinarith

end
end YMCS.MeanSeries
