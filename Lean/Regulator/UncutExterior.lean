import RetainedExterior
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}

lemma missing_test {G : Field M → ℝ} (f : Test M) (i : Integrable F (prior M))
    (k : Integrable G (prior M)) (h : ∀ U, 0 ≤ F U - G U) :
    (∫ U, F U*f.w U ∂prior M) ≤
      (∫ U, F U ∂prior M) - (∫ U, G U ∂prior M) + (∫ U, G U*f.w U ∂prior M) := by
  rw [← sub_le_iff_le_add,← integral_sub (f.weight i) (f.weight k),← integral_sub i k]
  refine integral_mono ((f.weight i).sub (f.weight k)) (i.sub k) (fun U => ?_)
  simp only [← sub_mul]
  exact mul_le_of_le_one_right (h U) (f.hi U)

/-- Probability under the original uncut process, allowing for all previous rejections. -/
theorem uncut (v : Run W X Y) (g : W.good) (w : W.positive)
    (e : Saved W Y T) (m : f.rare W Y A) (h : exp (-T) + exp (-A) ≤ exp (-R)) :
    f.rare W X R := by
  have y := (v.pairs g).2
  have i := missing_test f X.ie Y.ie (fun U => (y U).left)
  have j := missing_test f X.ip Y.ip (fun U => (y U).right)
  rw [v.totals.2.1] at i
  rw [v.totals.2.2] at j
  constructor
  · refine (div_le_div_of_nonneg_right i w.1.le).trans ?_
    rw [add_div]
    exact (add_le_add e.1 m.1).trans h
  · refine (div_le_div_of_nonneg_right j w.2.le).trans ?_
    rw [add_div]
    exact (add_le_add e.2 m.2).trans h

theorem Tubes.uncut (h : Tubes Y B r C c d t) (a : Prices c D) (v : Physical W X Y)
    (reg : W.Regular) (g : W.good) (w : W.positive) (q : 0 ≤ t) (j : Away f S)
    (e : Saved W Y T)
    (m : exp (-T) + exp (treePrice M B C d D - t*B*S) ≤ exp (-R)) :
    f.rare W X R := by
  exact Forest.uncut v.run g w e (h.tail a v reg g w q j) (by rw [neg_sub]; exact m)

end
end YMCS.Torus.Vacuum.Forest
