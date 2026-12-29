import TwinLift
/-!
# The centered difference of the one-link action is quadratically small
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

open Prediction


lemma d_entry (g : SU) : defect g = 1-(g.val 0 0).re := by
  rw [defect, Matrix.trace_fin_two,(quaternion g).1,Complex.add_re,Complex.conj_re]
  ring

lemma nonneg (g : SU) : 0 ≤ defect g := by
  unfold defect
  linarith [trace_le g]

lemma second (x y : SU) : defect (x*y) + defect (x*y⁻¹) ≤ 2*defect x + 2*defect y := by
  have s : defect (x*y) + defect (x*y⁻¹) =
      2*defect x+2*defect y - 2*defect x*defect y := by
    simp only [d_entry]
    change 1-((x.val*y.val) 0 0).re+(1-((x.val*(y⁻¹).val) 0 0).re) = _
    rw [inv_adjugate]
    simp [Matrix.adjugate_fin_two,Matrix.mul_apply,Color,Fin.sum_univ_two,
      Complex.mul_re,(quaternion y).1]
    ring
  rw [s]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (nonneg _)) (nonneg _))

lemma second_tax (Z U : Field M) :
    tax (Z*U) + tax (Z*U⁻¹) ≤ 2*tax Z + 2*tax U := by
  simp only [tax,Pi.mul_apply,Pi.inv_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => second _ _

lemma exponential (Z : Field M) (s : ℝ) :
    densityN s Z = exp (-(s * tax Z)) / Probe.weight M s := by
  simp only [densityN,std,Slice.factor,← Real.exp_sum, tax,← Finset.mul_sum,Finset.sum_neg_distrib]

#print axioms second_tax

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
