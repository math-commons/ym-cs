import LoopTimeChargeChain
/-!
# Lower bound for a time-independent charged insertion at a commuting seam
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open YMCS.StripPrice.Cut (frame Frame)
open WilsonSlice (Mat)
variable {I : Type} [Fintype I] [DecidableEq I] {A P S : Mat I} {c : ℝ}

open Wall (root root_adj root_mul)

lemma diag_pow (h : Commute A P) (F : Frame A) (n : ℕ) (i : I) :
    diagVal F P (A^n) i = F.e i ^ n * diagVal F P 1 i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u : diagVal F P (A^n*A) i = diagVal F P (A^n) i * F.e i := by
      simpa only [diagVal,Matrix.mul_assoc] using right_eigen F h (A^n) i
    rw [pow_succ,u,ih,pow_succ]
    ring

lemma tr (F : Frame A) (p : P.PosSemidef) (X : Mat I) :
    (trace (P * X)).re = ∑ i, diagVal F P X i := by
  conv_lhs => rw [← vectors_sq F p,trace_mul_cycle,trace_mul_cycle]
  simp only [diagVal,Matrix.mul_assoc,trace,Complex.re_sum]
  rfl

lemma positive (a : A.PosSemidef) (p : P.PosSemidef) (n : ℕ) :
    0 ≤ trace (P * A^n) := by
  have y := ((a.pow n).conjTranspose_mul_mul_same (root P)).trace_nonneg
  rw [root_adj,trace_mul_cycle,root_mul p] at y
  exact y

theorem lower (a : A.PosSemidef) (p : P.PosSemidef) (h : Commute A P)
    (v : 0 ≤ c) (q : S.PosSemidef) (s : (S - (c:ℂ) • (1:Mat I)).PosSemidef) (n : ℕ) :
    c^(n+1) * (trace (P * A^n)).re ≤ (trace (P * chain A S n)).re := by
  let F := frame a
  rw [tr F p,tr F p,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [diag_pow h,← mul_assoc]
  exact indiv h a v q s F n i

end Charge

#print axioms Charge.diag_pow
#print axioms Charge.tr
#print axioms Charge.positive
#print axioms Charge.lower

end YMCS.Torus.WilsonLoop.Time
