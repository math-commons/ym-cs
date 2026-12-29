import NearestEdge
/-!
# Pay short transformed links with exponentially weighted face energy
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

open Vacuum.Forest
open LatticePaths

def slow : ℝ := tailRate / 4

lemma slow_pos : 0 < slow := div_pos tail_pos (by norm_num)

def localEnergy (U : Field N) (o : Site N) :=
  ∑ y : Site N, exp (-slow * dist (locate y) (locate o)) *
    ∑ a : Axis, defect (face U y (a+1) (a+2))

lemma local_nonneg (U : Field N) (o : Site N) : 0 ≤ localEnergy U o :=
  sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (sum_nonneg fun _ _ => de_nonneg _)

lemma local_face (U : Field N) (o y : Site N) (a : Axis) :
    exp (-slow * dist (locate y) (locate o)) * defect (face U y (a+1) (a+2)) ≤
      localEnergy U o := by
  unfold localEnergy
  refine le_trans ?_ (single_le_sum (f:=fun z => exp (-slow * dist (locate z) (locate o)) *
    ∑ i : Axis, defect (face U z (i+1) (i+2))) (fun x _ =>
    mul_nonneg (exp_pos _).le (sum_nonneg fun i _ => de_nonneg _)) (mem_univ y))
  exact mul_le_mul_of_nonneg_left (single_le_sum (f:=fun i : Axis => defect (face U y (i+1) (i+2))) (fun _ _ => de_nonneg _)
    (mem_univ a)) (exp_pos _).le

lemma local_word (U : Field N) (o : Site N) (M : ℕ) (w : List Dir) (h : w.length < M+2)
    (a : Axis) : defect (face U ((links U).endAt o w) (a+1) (a+2)) ≤
      exp (slow * (M+2)) * localEnergy U o := by
  have e : (w.length:ℝ) ≤ (M:ℝ)+2 := by exact_mod_cast h.le
  have p := local_face U o ((links U).endAt o w) a
  rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (exp_pos _)] at p
  exact p.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((reach U o w).trans e) slow_pos.le)) (local_nonneg _ _))

lemma local_loop (U : Field N) (o x : Site N) (a : Axis)
    (h : ∀ i, perimeter o x a < (N i).val) :
    defect (rotate (frame U o) U (x,a)) ≤
      ((perimeter o x a : ℝ)^4 * exp (slow * ((perimeter o x a : ℝ)+2))) * localEnergy U o := by
  have s := detour_end U o x a
  have t := Torus.comparison U o _ _ (mul_nonneg (exp_pos _).le (local_nonneg U o))
    s (balanced_compare s h) (local_word U o (perimeter o x a))
  rw [← detour_defect,← Nat.cast_add] at t
  change 2 * _ ≤ (perimeter o x a : ℝ)^4 * _ at t
  linarith

end LocalDet

#print axioms LocalDet.slow_pos
#print axioms LocalDet.local_nonneg
#print axioms LocalDet.local_face
#print axioms LocalDet.local_word
#print axioms LocalDet.local_loop

end FiveBox
end YMCS.Marked.FiniteLevel
