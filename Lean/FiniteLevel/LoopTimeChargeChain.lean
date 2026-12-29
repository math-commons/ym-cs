import LoopTimeChargePivot
/-!
# Columnwise lower bound on any positive power with a local spin twist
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
def chain (A S : Mat I) (n : ℕ) := (S*A)^n * S

lemma chain_root (s : S.PosSemidef) (A : Mat I) (n : ℕ) :
    chain A S n = root S * (root S * A * root S)^n * root S := by
  induction n with
  | zero => simp [chain,root_mul s]
  | succ n ih =>
    change (S*A)^(n+1)*S = _
    rw [pow_succ',Matrix.mul_assoc,← chain,ih,pow_succ']
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (root S) (root S),root_mul s]

lemma applied (s : S.PosSemidef) (F : Frame A) (P : Mat I) (n : ℕ) (i : I) :
    diagVal F P (chain A S n) i =
      (((root S * vectors F P)ᴴ * (root S * A * root S)^n * (root S * vectors F P)) i i).re := by
  simp only [chain_root s,diagVal,conjTranspose_mul,root_adj,Matrix.mul_assoc]

lemma indiv (h : Commute A P) (a : A.PosSemidef) (p : 0 ≤ c) (q : S.PosSemidef)
    (s : (S - (c:ℂ) • (1:Mat I)).PosSemidef) (F : Frame A) (n : ℕ) (i : I) :
    c^(n+1) * F.e i ^ n * diagVal F P 1 i ≤ diagVal F P (chain A S n) i := by
  let V := root S * vectors F P
  have y : (root S * A * root S).PosSemidef := by
    simpa only [root_adj] using a.conjTranspose_mul_mul_same (root S)

  have b : diagVal F P S i = ((Vᴴ * V) i i).re := by
    simpa only [V,chain,pow_zero,one_mul,mul_one] using applied q F P 0 i
  have m := pivot F h a p s i
  rw [b,show S*A*S = chain A S 1 by rw [chain,pow_one],applied q F,pow_one] at m
  have t := column y (mul_nonneg p (F.nn i)) V i m n
  rw [applied q F]
  exact le_trans (le_of_eq (show _ = (c * F.e i)^n * (c * diagVal F P 1 i) by ring))
    ((mul_le_mul_of_nonneg_left ((startAt (P:=P) F s i).trans_eq b)
      (pow_nonneg (mul_nonneg p (F.nn i)) n)).trans t)

end Charge

#print axioms Charge.chain_root
#print axioms Charge.applied
#print axioms Charge.indiv

end YMCS.Torus.WilsonLoop.Time
