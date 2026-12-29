import SchurPosition

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}

/-! Transfer the minimum to the real problem by projecting the witness
in position space. This avoids any assumption on a choice of conjugate
Fourier aliases, in particular on even or very short periods. -/

def re (u : Angle M) : Angle M := fun x i => (u x i).re
def RealField (u : Angle M) := re u = u
def Contracts (β : ℝ) (C : Cov M) := ∀ u, value β C (re u) ≤ value β C u

lemma real_re (u : Angle M) : RealField (re u) := by
  funext x i
  simp [re]

lemma re_sub (u v : Angle M) : re (u-v) = re u - re v := by
  funext x i
  simp [re]

lemma re_small (z : ℂ) : Complex.normSq (z.re : ℂ) ≤ Complex.normSq z := by
  simp only [Complex.normSq_apply,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

lemma links_re (u : Angle M) : links (re u) ≤ links u :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => re_small _

lemma faces_re (u : Angle M) : faces (re u) ≤ faces u := by
  refine div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ => ?_)
    (by norm_num)
  have e : curl (Prediction.d M) (re u) x i j =
      ((curl (Prediction.d M) u x i j).re : ℂ) := by simp [curl,re]
  rw [e]
  exact re_small _

lemma path_re (u : Angle M) (d : Axis → Site M) (x : Site M) (w : Word Axis) :
    path d (re u) x w = ((path d u x w).re : ℂ) := by
  induction w generalizing x with
  | nil => simp [path]
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    cases b <;> simp [path,edge,ih,re]

lemma slice_re {u : Angle (fine l M)} (hu : (grid l M).slice u) :
    (grid l M).slice (re u) := by
  intro x
  rw [path_re,hu x]
  simp

lemma full_re (l : ℕ+) (M : Shape) (u : Angle (fine l M)) :
    (grid l M).full (re u) = re ((grid l M).full u) := by
  funext y i
  unfold Grid.full
  change _ = (((∑ j, (grid l M).w j * path (grid l M).d u ((grid l M).corner y)
    ((grid l M).walks j ++ (segment i (grid l M).l ++ rev ((grid l M).walks j)))).re) : ℂ)
  rw [Complex.re_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [path_re]
  have e : (grid l M).w j = Complex.ofReal ((Fintype.card (Seeds l):ℝ)⁻¹) := by simp [grid]
  rw [e,Complex.re_ofReal_mul,Complex.ofReal_mul]

lemma block_re {β τ : ℝ} (hb : 0 < β) (ht : 0 < τ)
    {C : Cov (fine l M)} (hc : Contracts β C) (v : Angle M) (u : Angle (fine l M)) :
    block β τ C (re v) (re u) ≤ block β τ C v u := by
  rw [block,block,full_re,← re_sub]
  exact add_le_add (hc u) (mul_le_mul_of_nonneg_left (links_re _)
    (div_nonneg (div_nonneg hb.le (Nat.cast_nonneg _)) ht.le))

/-- An actual history starts with Wilson, followed by arbitrary positive
dilations and variances. The intermediate shapes must agree exactly. -/
inductive History : (M : Shape) → ℝ → Cov M → Prop where
  | start (M : Shape) {β : ℝ} (hb : 0 < β) : History M β (wilson M)
  | advance {M : Shape} {l : ℕ+} {β τ : ℝ} {C : Cov (fine l M)}
      (before : History (fine l M) β C) (ht : 0 < τ) :
      History M (β/l.val) (step l M τ C)

theorem history {β : ℝ} {C : Cov M} (r : History M β C) :
    0 < β ∧ Positive C ∧ Contracts β C := by
  induction r with
  | start M hb =>
    refine ⟨hb,wilson_pos M,fun u => ?_⟩
    rw [wilson_value hb.le,wilson_value hb.le]
    exact mul_le_mul_of_nonneg_left (faces_re u) hb.le
  | @advance M l β τ C _ ht ih =>
    obtain ⟨hb,hc,hr⟩ := ih
    refine ⟨div_pos hb (Nat.cast_pos.mpr l.property),pos_step ht hc,fun v => ?_⟩
    obtain ⟨u,hu,e⟩ := (position_minimum hb ht hc v).1
    exact ((position_minimum hb ht hc (re v)).2
      ⟨re u,slice_re hu,rfl⟩).trans ((block_re hb ht hr v u).trans e.le)

theorem real_minimum {β τ : ℝ} {C : Cov (fine l M)} (r : History (fine l M) β C)
    (ht : 0 < τ) {v : Angle M} (hv : RealField v) :
    IsLeast {b | ∃ u : Angle (fine l M), RealField u ∧ (grid l M).slice u ∧
      block β τ C v u = b} (value (β/l.val) (step l M τ C) v) := by
  obtain ⟨hb,hc,hr⟩ := history r
  have least := position_minimum hb ht hc v
  constructor
  · obtain ⟨u,hu,e⟩ := least.1
    refine ⟨re u,real_re _,slice_re hu,le_antisymm ?_ (least.2 ⟨_,slice_re hu,rfl⟩)⟩
    have eq := block_re hb ht hr v u
    rw [show re v = v from hv] at eq
    exact eq.trans e.le
  · rintro b ⟨u,_,hu,e⟩
    exact least.2 ⟨u,hu,e⟩

end
end YMCS.Torus.Schur
