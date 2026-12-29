import LoopTimeChargeChainTangent
/-!
# The full time-ordered trace is bounded by its one-link response from below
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

lemma diag_right (h : Commute A P) (F : Frame A) (i : I) (n : ℕ) (S : Mat I) :
    diagVal F P (S*A^n) i = F.e i^n * diagVal F P S i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have y : diagVal F P (S*A^n*A) i = diagVal F P (S*A^n) i * F.e i := by
      simpa only [diagVal,Matrix.mul_assoc] using right_eigen F h (S*A^n) i
    rw [pow_succ,← Matrix.mul_assoc,y,ih,pow_succ]
    ring

theorem trace_tangent (h : Commute A P) (a : A.PosSemidef) (p : P.PosSemidef)
    (q : S.PosSemidef) (n : ℕ) :
    (n+1:ℝ) * (trace (P * (S*A^n))).re ≤
      (trace (P * chain A S n)).re + n * (trace (P*A^n)).re := by
  let F := YMCS.StripPrice.Cut.frame a
  rw [tr F p,tr F p,tr F p,mul_sum,mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [diag_right h,diag_pow h,← mul_assoc,← mul_assoc (n:ℝ)]
  exact chain_tangent h a q F i n

end Charge

#print axioms Charge.diag_right
#print axioms Charge.trace_tangent

end YMCS.Torus.WilsonLoop.Time
