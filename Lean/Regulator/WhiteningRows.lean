import BareReach

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

structure Decay (m K α : ℝ) : Prop where
  p : 0 < m
  k : 0 < K
  e : 0 < α
  t : Real.exp (2 * α * 26) * rate m (K+m) < 1

lemma decay_exists {m K : ℝ} (p : 0 < m) (k : 0 < K) : ∃ α, Decay m K α := by
  obtain ⟨α,e,t⟩ := choose_decay (L := 26) p (add_pos k p)
  exact ⟨α,p,k,e,t⟩

def rowBound (l : ℕ+) (m K α : ℝ) := highShell l α * constant m (K+m) α 26

variable {m K α : ℝ} (d : Decay m K α) {F : Space2 l M → ℝ} {W : Form F}

include d in
lemma row_pos (l : ℕ+) : 0 < rowBound l m K α :=
  mul_pos (shell_pos l d.e) (HighForm.Series.positive (add_pos d.k d.p) d.t)

include d in
lemma widen (w : Controls m K W) : Bounds W.op m (K+m) :=
  fun x => ⟨(w x).1,(w x).2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right d.p.le) (sq_nonneg _))⟩

variable (w : Controls m K W) (a : Reach (anchor l M) W.op 26)

def column (W : Form F) (i j : Free l M) (v : Colour.Triple) :=
  (HighForm.root W.symm (PiLp.single 2 j v)) i

include d w a

lemma column_decay (i j : Free l M) (v : Colour.Triple) :
    ‖column W i j v‖ ≤ Real.exp (-(2*α)*dist (anchor l M i) (anchor l M j)) *
      constant m (K+m) α 26 * ‖v‖ :=
  link_exp a (by norm_num) W.symm (widen d w) d.p (add_pos d.k d.p)
    (le_add_of_nonneg_left d.k.le) d.e d.t i j v

theorem inverse_root_rows (i : Free l M) (v : Modes l M) {δ : ℝ}
    (h : ∀ j, ‖v j‖ ≤ δ) :
    ∑ j, Real.exp (α*dist (anchor l M i) (anchor l M j)) * ‖column W i j (v j)‖ ≤
      rowBound l m K α * δ := by
  have n := (norm_nonneg _).trans (h i)
  have z := (HighForm.Series.positive (add_pos d.k d.p) d.t).le
  unfold rowBound
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (high_shell d.e i) z) n)
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_left (column_decay d w a i j (v j)) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,
    show α*dist (anchor l M i) (anchor l M j) + -(2*α)*dist (anchor l M i) (anchor l M j) =
      -α*dist (anchor l M i) (anchor l M j) by ring]
  exact mul_le_mul_of_nonneg_left (h j) (by positivity)

theorem boxes (i : Free l M) (v : Space2 l M) {δ : ℝ} (h : ∀ j, ‖v j‖ ≤ δ) :
    ‖(HighForm.root W.symm v) i‖ ≤ rowBound l m K α * δ :=
  sup_root a (by norm_num) W.symm (widen d w) d.p (add_pos d.k d.p)
    (le_add_of_nonneg_left d.k.le) d.e d.t v i h (high_shell d.e i)

theorem product_box (X : Modes l M) (t : ℝ) {δ R : ℝ} (sm : rowBound l m K α * δ < R)
    (h : ∀ j, |t| * ‖X j‖ ≤ δ) : Box R (offset W t X) := by
  intro i
  rw [offset,← map_smul]
  refine (boxes d w a i _ (δ := δ) ?_).trans_lt sm
  intro j
  rw [PiLp.smul_apply,norm_smul,Real.norm_eq_abs]
  exact h j


end
end YMCS.Torus.Vacuum.Slice
