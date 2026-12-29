import CloverResponseCell
/-! Reduce the total energy covariance to one translation row, retaining the contact term. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

def row (N : Shape) (k : ℤ) (β : ℝ) :=
  ∑ y : Site N, (pair β k (cell 0) (cell y)).re

lemma cell_pair (β : ℝ) (k : ℤ) (x y : Site N) :
    pair β k (cell x) (cell y) = pair β k (cell 0) (cell (addr (-x) y)) := by
  have e : addr (-x) x = 0 := add_neg_cancel x
  rw [pair_shift β k (cell_cont x) (cell_cont y) (-x)]
  simp only [cell_slide,e]

lemma cell_row (β : ℝ) (k : ℤ) (x : Site N) :
    (pair β k (cell x) heatSource).re = row N k β := by
  rw [cell_total N,pair_comm,pair_sum cell cell_cont (cell_cont _),Complex.re_sum,row]
  refine Fintype.sum_equiv (addr (-x)) _ _ fun y => ?_
  rw [pair_comm,cell_pair]

theorem variance_row (N : Shape) (k : ℤ) (β : ℝ) :
    variance N k β = Fintype.card (Site N) * row N k β := by
  unfold variance
  nth_rw 1 [cell_total N]
  rw [pair_sum cell cell_cont (heat_cont N),Complex.re_sum]
  simp only [cell_row,sum_const,card_univ,nsmul_eq_mul]

end YMCS.Marked.Replicas
end
