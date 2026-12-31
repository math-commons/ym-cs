import ParityProfileMatrix
/-!
# A volume independent bound for symmetric quadratic measurements
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}


namespace Profile
variable {S r hL} {hg : 0 < g}

variable {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (X : ι → ℝ)

theorem schur (sym : ∀ i j, K i j = K j i) (row : ∀ i, ∑ j, |K i j| ≤ a) :
    |∑ i, ∑ j, X i * X j * K i j| ≤ a * ∑ i, (X i)^2 := by
  let f (i j) := (X i)^2 * |K i j|
  have h : ∑ i, ∑ j, f i j ≤ a * ∑ i, (X i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [f,← mul_sum]
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
  have t : |∑ i, ∑ j, X i * X j * K i j| ≤ ∑ i, ∑ j, (f i j + f j i)/2 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [abs_mul,abs_mul]
    have e : |X i| * |X j| ≤ ((X i)^2+(X j)^2)/2 := by
      nlinarith only [sq_nonneg (|X i|-|X j|),sq_abs (X i),sq_abs (X j)]
    refine (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans_eq ?_
    simp only [f,sym j i]
    ring
  simp only [← sum_div,sum_add_distrib] at t
  rw [sum_comm (f:=fun i j => f j i)] at t
  linarith only [t,h]

#print axioms schur
end Profile
end YMCS.Torus.ParityClover.Grid
end
