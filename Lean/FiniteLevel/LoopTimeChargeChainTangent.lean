import LoopTimeChargeFirst
/-!
# Trace tangency in each joint spectral column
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

open Wall (root root_mul root_adj)
lemma chain_tangent (h : Commute A P) (a : A.PosSemidef) (q : S.PosSemidef)
    (F : Frame A) (i : I) (n : ℕ) :
    (n+1:ℝ) * F.e i^n * diagVal F P S i ≤
      diagVal F P (chain A S n) i + n * F.e i^n * diagVal F P 1 i := by
  cases n with
  | zero => simp [chain]
  | succ n =>
    let V := root S * vectors F P
    have y : (root S * A * root S).PosSemidef := by
      simpa only [root_adj] using a.conjTranspose_mul_mul_same (root S)
    have b : diagVal F P S i = ((Vᴴ * V) i i).re := by
      simpa only [V,chain,pow_zero,one_mul,mul_one] using applied q F P 0 i
    have d : diagVal F P (S*A*S) i = ((Vᴴ * (root S * A * root S) * V) i i).re := by
      simpa only [V,chain,pow_one] using applied q F P 1 i
    have t := column_tangent y (F.nn i) V i n
    rw [← b,← d,← applied q F P (n+1) i] at t
    have r := mul_le_mul_of_nonneg_left (pivot_tangent h a q F i)
      (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (pow_nonneg (F.nn i) n))
    push_cast
    rw [pow_succ] at t ⊢
    linarith

end Charge

#print axioms Charge.chain_tangent

end YMCS.Torus.WilsonLoop.Time
