import InnerTest
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open Real
variable {N : Shape} {W : Laws N} {X Y : Laws M} {g : Test M}
    {R : Field M → ℝ} {p : Budget} {B D : ℝ}

lemma Saved.weaken {F : ℝ} (h : Saved W Y F) (d : D ≤ F) : Saved W Y D :=
  ⟨h.1.trans (exp_le_exp.mpr (neg_le_neg d)),h.2.trans (exp_le_exp.mpr (neg_le_neg d))⟩

namespace Core

/-- The positive partition functions are the full partition functions,
and the profile is the same on the three laws. -/
theorem reference (c : Core Y g R) (r : Grid p W X Y B)
    (a : g.rest.rare W X D) (d : D ≤ p.d*B) (m : 2*exp (-D) ≤ 1/10) :
    0 < size g R ∧ W.scale Y ≤ 11/9 * (size g R * ‖Y.a 1‖) := by
  have w := r.positive
  have v := r.live
  have e := (r.saved.weaken d).finish (g.rest.dominate w (r.physical.run.pairs r.good).2 a) w m
  have k := c.real_pair
  have left : W.zE ≤ 11/9 * size g R * Y.e 1 := by linarith only [e.1,k.1]
  have right : W.zP ≤ 11/9 * size g R * Y.p 1 := by linarith only [e.2,k.2]
  have j := pos_of_mul_pos_left (w.1.trans_le left) v.2.1.le
  have u := mul_le_mul left right w.2.le (w.1.trans_le left).le
  refine ⟨pos_of_mul_pos_right j (by norm_num),?_⟩
  rw [Laws.scale,Laws.reference,Laws.norm_eq v]
  calc
    _ ≤ exp (Y.loss 1) * √((11/9 * size g R * Y.e 1) * (11/9 * size g R * Y.p 1)) :=
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt u) (exp_pos _).le
    _ = _ := by
      rw [mul_mul_mul_comm (11/9 * size g R) (Y.e 1),← sq,
        sqrt_mul (sq_nonneg _),sqrt_sq j.le]
      ring

/-- Reference size and sign come solely from the value of the retained
density at the identity and a common classical integral. -/
def mainTerm (Y : Laws M) (g : Test M) (R : Field M → ℝ) := size g R • Y.a 1

lemma norm_main (Y : Laws M) (h : 0 < size g R) :
    ‖mainTerm Y g R‖ = size g R * ‖Y.a 1‖ := by
  rw [mainTerm,norm_smul,Real.norm_of_nonneg h.le]

end Core

end
end YMCS.Torus.Vacuum.Comparison
