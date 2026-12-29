import CellJensen
import WallRoot
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
/-!
# A homogeneous Rayleigh bound for any column of a positive transfer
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

lemma drift {x : ℕ → ℝ} (p : 0 ≤ c) (h : c*x 0 ≤ x 1)
    (q : ∀ i, 0 ≤ x (i+2) - 2*c*x (i+1) + c^2*x i) (n : ℕ) :
    c^n * x 0 ≤ x n := by
  have g (i : ℕ) : c*x i ≤ x (i+1) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      have u := mul_le_mul_of_nonneg_left ih p
      linarith only [u,q i]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih p).trans (g n)

lemma column (a : A.PosSemidef) (p : 0 ≤ c) (U : Mat I) (i : I)
    (h : c*((Uᴴ * U) i i).re ≤ ((Uᴴ * A * U) i i).re) (n : ℕ) :
    c^n * ((Uᴴ * U) i i).re ≤ ((Uᴴ * A^n * U) i i).re := by
  let x := fun m : ℕ => ((Uᴴ * A^m * U) i i).re
  have t : x 0 = ((Uᴴ * U) i i).re := by simp [x]
  rw [← t]
  refine drift (x:=x) p (by simpa [x] using h) ?_ n
  intro m
  unfold x
  simp only [rayleigh_power (frame a),mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine sum_nonneg fun j _ => ?_
  have v := mul_nonneg (mul_nonneg (sq_nonneg ‖((frame a).Uᴴ * U) j i‖)
    (pow_nonneg ((frame a).nn j) m)) (sq_nonneg ((frame a).e j - c))
  rw [pow_add,pow_succ ((frame a).e j) m]
  linarith only [v]

end Charge

#print axioms Charge.drift
#print axioms Charge.column

end YMCS.Torus.WilsonLoop.Time
