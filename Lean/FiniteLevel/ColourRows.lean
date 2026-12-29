import ColourPrice
/-!
# Averaged row loss is first order in the defect envelope
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Vacuum (defect)
open Ward.Path RootCount

lemma Control.square {K B : ℝ} {f : Fin 4 → ℂ} (h : Control K B f) (b : 0 ≤ B) :
    ∑ p, ‖f p‖^2 ≤ 4*K^2*B := by
  refine le_trans (sum_le_sum (s:=univ) fun p _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h.each p) 2) ?_
  rw [sum_const,card_univ,Fintype.card_fin,mul_pow,Real.sq_sqrt b]
  norm_num
  exact le_of_eq (by ring)

lemma Control.cross {K B : ℝ} {f : Fin 4 → ℂ} (h : Control K B f) (z : ℂ) :
    ∑ p, (f p * conj z).re ≤ K * B * ‖z‖ := by
  rw [← Complex.re_sum,← sum_mul]
  exact (Complex.re_le_norm _).trans (by
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right h.all (norm_nonneg z))

lemma Control.row {W K B : ℝ} {f : Fin 4 → ℂ} (h : Control K B f)
    (b : 0 ≤ B) (k : 0 ≤ K) (w : 1 ≤ W) (z : ℂ) (u : ‖z‖ ≤ W) :
    ∑ p, (‖f p + z‖^2 - ‖z‖^2) ≤ tariff K * B * W := by
  have form (y : ℂ) : ‖y+z‖^2 - ‖z‖^2 = ‖y‖^2 + 2 * (y * conj z).re := by
    simp only [Complex.sq_norm,Complex.normSq_add]
    ring
  simp_rw [form]
  rw [sum_add_distrib,← mul_sum,tariff,add_mul,add_mul]
  apply add_le_add ((h.square b).trans (le_mul_of_one_le_right (by positivity) w))
  refine (mul_le_mul_of_nonneg_left ((h.cross z).trans
    (mul_le_mul_of_nonneg_left u (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact le_of_eq (by ring)

lemma split_entry (U : Field N) (i j : State N) (p : Fin 4) :
    (dirac (rotated U p) * basis N) i j = err U i j p + base N i j := by
  rw [err,delta,Matrix.sub_mul,Matrix.sub_apply,base,sub_add_cancel]

end LocalDet

#print axioms LocalDet.Control.square
#print axioms LocalDet.Control.cross
#print axioms LocalDet.Control.row
#print axioms LocalDet.split_entry

end FiveBox
end YMCS.Marked.FiniteLevel
