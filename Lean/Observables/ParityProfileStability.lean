import ParityProfileRead
/-!
# Testing a candidate matrix against the two connected responses
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited Bare
open Filter
open scoped Topology
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


open YMCS.Curvature.Jet.Response

variable {p : PairStep.Split a} (q : p.Terms)
abbrev Kernel (s : PairStep 1) := Free s.l s.M → Free s.l s.M → ℝ

/-- The dual estimate uses one price per row and colour. It allows
exponential growth with the distance inside each row. -/
def dual (q : p.Terms) (B : Free s.l s.M → Axis → ℝ) :=
  ∀ i c j, |susceptibility q (i,c,j)| ≤ B i c * matrixWeight s i j

def near (s : PairStep 1) (K H : Kernel s) (R : Free s.l s.M → ℝ) :=
  ∀ i, ∑ j, |K i j - H i j| * matrixWeight s i j ≤ R i

variable {B : Free s.l s.M → Axis → ℝ} {K H : Kernel s} {R : Free s.l s.M → ℝ}

theorem stability (dom : dual q B) (m : near s K H R) (pos : ∀ i c, 0 ≤ B i c) :
    |applyMatrix q K - applyMatrix q H| ≤ ∑ i, ∑ c : Axis, B i c * R i := by
  rw [applyMatrix,applyMatrix,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [Entry,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => sum_le_sum fun c _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (m i) (pos i c))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sub_mul,abs_mul,mul_left_comm (B i c)]
  exact mul_le_mul_of_nonneg_left (dom i c j) (abs_nonneg _)

#print axioms stability
end YMCS.Torus.ParityClover.Flow
end
