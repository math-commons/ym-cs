import SchurCost
import CurlQuotient
/-!
# Zero frequency of the complete tree prediction including its return legs
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells
open YMCS.TreeQuotient
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency

lemma blind_alias {p : Mode (fine l M)} (z : foldMode l M p = 0) (v : p ≠ 0) (j : Axis) :
    factor l M p j = 0 := by
  obtain ⟨i,b⟩ := Function.ne_iff.mp (Schur.k_ne v)
  have h := multiply_k i p
  rw [z,Schur.zero_k,Pi.zero_apply] at h
  have e := (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right b)).resolve_right
    (show (l.val:ℂ) ≠ 0 by exact_mod_cast l.property.ne')
  have c := blind i j p e
  rw [symbol] at c
  exact (div_eq_zero_iff.mp c).resolve_right (by exact_mod_cast l.property.ne')

lemma factor_static (l : ℕ+) (M : Shape) (i : Axis) : factor l M 0 i = 1 := by
  have h := Schur.symbol_zero l M i
  rw [symbol,← one_div] at h
  exact (div_left_inj' (by exact_mod_cast l.property.ne' : (l.val:ℂ) ≠ 0)).mp h

lemma straight_static (a : Angle (fine l M)) (i : Axis) :
    coeff ((grid l M).straight a) 0 i = (l.val:ℂ) * coeff a 0 i := by
  have hz : (0:Mode (fine l M)) ∈ fiber l 0 := mem_filter.mpr ⟨mem_univ _,Schur.fold_zero l M⟩
  rw [aliases,sum_eq_single_of_mem (0:Mode (fine l M)) hz]
  · rw [factor_static,mul_one]
  intro p hp h
  rw [blind_alias (mem_filter.mp hp).2 h,mul_zero,zero_mul]

lemma average_coeff (u : Angle M) (i : Axis) :
    coeff u 0 i = (∑ x, u x i)/(Fintype.card (Site M):ℂ) := by
  simp [coeff]

lemma full_static (a : Angle (fine l M)) (i : Axis) :
    coeff ((grid l M).full a) 0 i = (l.val:ℂ) * coeff a 0 i := by
  rw [← straight_static a,Grid.detour,average_coeff,average_coeff]
  simp only [Pi.sub_apply,grad,sum_sub_distrib]
  rw [Fintype.sum_equiv (Equiv.addRight ((grid l M).D i))
    (fun x => (grid l M).leg a (x + (grid l M).D i)) ((grid l M).leg a) (fun _ => rfl),sub_self,sub_zero]

def mean (A : Fields M) (c i : Axis) : ℝ :=
  (∑ x, A c x i) / (Fintype.card (Site M):ℝ)

lemma static_real (A : Fields M) (c i : Axis) :
    coeff (angle A c) 0 i = (mean A c i:ℂ) := by
  simp [average_coeff,angle,mean]

theorem mean_predict (A : Fields (fine l M)) (c i : Axis) :
    mean (predict l M A) c i = l.val * mean A c i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,← static_real,← static_real,
    predict_angle,full_static]

#print axioms blind_alias
#print axioms factor_static
#print axioms straight_static
#print axioms average_coeff
#print axioms full_static
#print axioms static_real
#print axioms mean_predict

end YMCS.Curvature.Block
