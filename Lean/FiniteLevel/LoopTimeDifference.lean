import LoopTimeLink
/-!
# Cauchy estimates for moving a single group of time insertions
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

lemma difference_form {F : Fin 3 → Fin 3 → ℂ} (p : LinkRP.formPositive F) :
    LinkRP.formPositive ![![F 0 0,F 0 1 - F 0 2],
      ![F 1 0 - F 2 0,F 1 1 - F 1 2 - F 2 1 + F 2 2]] := by
  intro z
  refine (p ![z 0,z 1,-z 1]).trans_eq ?_
  simp [Fin.sum_univ_two,Fin.sum_univ_three]
  ring

lemma midpoint {F : Fin 2 → Fin 2 → ℂ} (p : LinkRP.formPositive F) :
    2 * (F 1 0).re ≤ (F 0 0).re + (F 1 1).re := by
  have h := (Complex.nonneg_iff.mp (LinkRP.binary_form p 0 1 (-1))).1
  rw [LinkRP.adjoint_entry p 1 0] at h
  simp at h
  linarith

lemma difference_bound {F : Fin 3 → Fin 3 → ℂ} (p : LinkRP.formPositive F)
    (q : ‖F 0 0‖ ≤ 1) :
    ‖F 1 0 - F 2 0‖^2 ≤ (F 1 1).re + (F 2 2).re - 2 * (F 1 2).re := by
  have a : (F 0 0).re ≤ 1 := (Complex.re_le_norm _).trans q
  have b : 0 ≤ (F 1 1 - F 1 2 - F 2 1 + F 2 2).re :=
    (Complex.nonneg_iff.mp (LinkRP.diag_pos (difference_form p) 1)).1
  have h := LinkRP.schwarz (difference_form p) 1 0
  refine h.trans ((mul_le_of_le_one_right b a).trans_eq ?_)
  rw [LinkRP.adjoint_entry p 1 2]
  simp
  ring

variable {β : ℝ} (l : ℕ) (C : ℕ → Spatial N)

def echo (β : ℝ) (l : ℕ) (C : ℕ → Spatial N) (w : Tape ℤ) (d : ℤ) :=
  (pair β l C w (move d w)).re

lemma echo_bound (a : EvenBox N) (w : Tape ℤ) (d : ℤ) :
    |echo β l C w d| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (pair_le _ _ _ a _ _)

theorem shift_variance (a : EvenBox N) (b : 1 ≤ β) {u w : Tape ℤ} (h : ℤ)
    (hu : Front N u) (hw : Front N w) (hv : Front N (move h w)) :
    ‖pair β l C u (move h w) - pair β l C u w‖ ^ 2 ≤
      echo β l C w 0 + echo β l C w (h+h) - 2 * echo β l C w h := by
  let W := ![u,move h w,w]
  have p (i : Fin 3) : Front N (W i) := by
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  have q := difference_bound (site_form l C a b W p) (pair_le _ _ _ a _ _)
  change _ ≤ (pair β l C (move h w) (move h w)).re + (pair β l C w w).re -
    2 * (pair β l C w (move h w)).re at q
  rw [pair_move,add_comm (pair _ _ _ _ _).re] at q
  simp only [echo,move_zero]
  exact q

#print axioms difference_form
#print axioms midpoint
#print axioms difference_bound
#print axioms echo_bound
#print axioms shift_variance

end YMCS.Torus.WilsonLoop.Time
