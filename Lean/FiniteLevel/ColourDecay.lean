import ColourKernel
/-!
# Locality bounds on the perturbed output column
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

def coef (j b i : State N) : ℝ :=
  (2400 * exp (-tailRate * dist (site j) (site b))) *
    (exp 1 * exp (-1 * dist (site b) (site i)))

lemma coef_pos (j b i : State N) : 0 < coef j b i := by unfold coef; positivity

lemma coef_dominates {j b i : State N} (u : dist (site i) (site b) ≤ 1) :
    ‖basis N b j‖ * (24 * cost j b) ≤ coef j b i := by
  refine (mul_le_mul_of_nonneg_right (localized b j)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) (zero_le_one.trans (cost_ge j b)))).trans ?_
  unfold coef cost
  rw [dist_comm (site j),dist_comm (site b) (site i),← Real.exp_add]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
    (by linarith only [u] : 0 ≤ 1 + -1 * dist (site i) (site b))))
  rw [show -tailRate * dist (site b) (site j) =
      -rate * dist (site b) (site j) + tailRate * dist (site b) (site j) by unfold tailRate; ring,
    Real.exp_add]
  exact le_of_eq (by ring)

lemma summand_control {U : Field N} {j : State N} {D : ℝ} (h : Envelope U j D) (b i : State N) :
    Control (coef j b i) D (fun p => basis N b j * delta U p i b) := by
  by_cases u : dist (site i) (site b) ≤ 1
  · exact (((entry_control h i b).rebase (by norm_num) (cost_ge j b)).mul _).mono
      (coef_dominates u) h.pos
  · have v : 1 < dist (site i) (site b) := not_le.mp u
    simp only [delta,Matrix.sub_apply,range_dirac _ i b v,sub_zero,mul_zero]
    exact Control.zero (coef_pos j b i).le h.pos

def rowPrice (j i : State N) := ∑ b, coef j b i

lemma row_nonneg (j i : State N) : 0 ≤ rowPrice j i :=
  sum_nonneg fun b _ => (coef_pos j b i).le

def err (U : Field N) (i j : State N) (p : Fin 4) := (delta U p * basis N) i j

theorem row_control {U : Field N} {j : State N} {D : ℝ} (h : Envelope U j D) (i : State N) :
    Control (rowPrice j i) D (err U i j) := by
  have v := Control.sum (k:=fun b => coef j b i)
    (v:=fun b p => basis N b j * delta U p i b) (fun b => summand_control h b i)
  simp only [mul_comm (basis N _ j)] at v
  exact v

end LocalDet

#print axioms LocalDet.coef_pos
#print axioms LocalDet.coef_dominates
#print axioms LocalDet.summand_control
#print axioms LocalDet.row_nonneg
#print axioms LocalDet.row_control

end FiveBox
end YMCS.Marked.FiniteLevel
