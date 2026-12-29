import TiltBudget
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

open Vertices Gibbs MeasureTheory
variable {ι J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  {V : Input ι α E ℂ} {P : Parameters} {v : α → ℂ}
  {N b : ℝ} {A : Conditioning.Cover ι J N} {z w : ℂ}
def rotate (z w : ℂ) := (w.re : ℂ) + z*w.im

lemma rotate_I (w : ℂ) : rotate I w = w := by rw [rotate,mul_comm I,re_add_im]

lemma rotate_real (r : ℝ) (w : ℂ) : rotate r w = (tilt r w : ℂ) := by simp [rotate,tilt]

lemma rotate_bound (p : ‖z‖ ≤ 5) (w : ℂ) : ‖rotate z w‖ ≤ 6*‖w‖ := by
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [abs_re_le_norm w,mul_le_mul p (abs_im_le_norm w) (abs_nonneg _) (by norm_num)]

def spin (V : Input ι α E ℂ) (v : α → ℂ) (z : ℂ) (a : α) : ℂ :=
  rotate z (v a * V.coeff a) / (6 * V.coeff a)

lemma spin_bound (p : ‖z‖ ≤ 5) (a : α) : ‖spin V v z a‖ ≤ ‖v a‖ := by
  by_cases g : V.coeff a = 0
  · simp [spin,g]
  have h : 0 < ‖6 * V.coeff a‖ := norm_pos_iff.mpr (mul_ne_zero (by norm_num) g)
  rw [spin,norm_div,div_le_iff₀ h]
  apply (rotate_bound p _).trans
  rw [norm_mul,norm_mul]
  norm_num
  exact le_of_eq (by ring)

lemma spin_diff (a : α) : Differentiable ℂ (fun z => spin V v z a) := by
  unfold spin rotate
  fun_prop

lemma spinning [Fintype ι] [LinearOrder ι] (r : Room P)
    (t : Local V P v A b) (p : ‖z‖ ≤ 5) :
    Local (amplified V) r.more (spin V v z) A b := by
  refine ⟨amplified_row r t.row,fun a => (spin_bound p a).trans (t.unit a),?_⟩
  intro a i hi j hj
  exact (mul_le_mul_of_nonneg_left (spin_bound p a) (Real.exp_pos _).le).trans
    (t.pay a i hi j hj)

end TiltDisk
end YMCS.SignedCover
end
