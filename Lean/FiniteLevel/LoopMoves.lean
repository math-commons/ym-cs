import LoopGrowing
import Mathlib.Algebra.Order.Chebyshev
/-!
# A sequence of local edits on contours of arbitrary total perimeter
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap

variable {L m : ℕ} {A B : Spatial N}


structure Moves (A B : Spatial N) (L m : ℕ) where
  path : ℕ → Contour N
  start : path 0 = A.toContour
  finish : path m = B.toContour
  localLoop : ℕ → Spatial N
  balanced : ∀ j < m, (localLoop j).balanced
  short : ∀ j < m, (localLoop j).word.length ≤ L
  step : ∀ j < m, ∀ U, ‖(path (j+1)).value U - (path j).value U‖^2 ≤
    2 * (1 - ((localLoop j).value U).re)

lemma Moves.pointwise (h : Moves A B L m) (U : Field N) :
    ‖B.value U - A.value U‖^2 ≤
      m * ∑ j ∈ range m, 2 * (1 - ((h.localLoop j).value U).re) := by
  let f := fun j => (h.path j).value U
  have u : ∑ j ∈ range m, (f (j+1) - f j) = B.value U - A.value U := by
    rw [sum_range_sub]
    simp only [f,h.start,h.finish]
  rw [← u]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [card_range]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j a => h.step j (mem_range.mp a) U)
    (Nat.cast_nonneg _)

def motion (β : ℝ) (L : ℕ) :=
  (L:ℝ)^4 * (2 * radiusAt 0 β) + 4 * residue (request 0 β) * (2^L + 1)

lemma defect_integral (d : ℕ) (e : (N 2).val = Wall.twice d + 1) (l : ℕ)
    {β : ℝ} (a : Ready N β l 0 0) (C : Spatial N)
    (h : C.balanced) (q : C.word.length ≤ L) :
    (∫ X, 2 * (1 - (C.eval X).re) ∂(marginal e l β a.even a.beta.le :
      Measure (Plane.Links N))) ≤ 2 * motion β L := by
  let μ : Measure (Plane.Links N) := marginal e l β a.even a.beta.le
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have p : Integrable C.eval μ := C.cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have u := marginal_eq e l β a.even a.beta.le C.cont
  simp only [C.actual] at u
  have j : Integrable (fun X => (C.eval X).re) μ := p.re
  have k : (∫ X, (C.eval X).re ∂μ) = (expectation β l C.value).re :=
    (Complex.reCLM.integral_comp_comm p).trans (congrArg Complex.re u.symm)
  change (∫ X, 2 * (1 - (C.eval X).re) ∂μ) ≤ _
  rw [integral_const_mul,integral_sub (integrable_const _) j,integral_const,k]
  have v := (Complex.re_le_norm (1 - expectation β l C.value)).trans
    ((norm_sub_rev _ _).le.trans (C.uniform h a q))
  simp only [Complex.sub_re,Complex.one_re] at v
  simp only [probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left v (by norm_num)

#print axioms Moves.pointwise
#print axioms defect_integral

end YMCS.Torus.WilsonLoop
