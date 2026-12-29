import CrossAbsolute

/-!
# A tangent inequality for a marked transfer step

Work in an eigenbasis of the unmarked step. Jensen for the diagonal
entries of the marked power and scalar Young suffice. This includes
singular matrices, and the number of slices may be odd.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut

open Matrix WilsonSlice
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {T P : WilsonSlice.Mat I}

lemma young_step {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (n : ℕ) :
    ((n:ℝ)+1) * (x^n * y) ≤ n * x^(n+1) + y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have d : 0 ≤ (x - y) * (x^(n+1) - y^(n+1)) := by
      rcases le_total x y with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ a h _))
      exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ b h _))
    push_cast
    rw [pow_succ _ (n+1),pow_succ _ (n+1)]
    simp only [pow_succ] at d ih ⊢
    nlinarith only [d,mul_le_mul_of_nonneg_left ih a]

lemma trace_basis (F : Frame T) (P : WilsonSlice.Mat I) (n : ℕ) :
    (T^n * P).trace.re = ∑ i, F.e i ^ n * ((F.Uᴴ * P * F.U) i i).re := by
  rw [F.pow,Matrix.mul_assoc _ F.Uᴴ P,Matrix.mul_assoc F.U,trace_mul_comm,
    Matrix.mul_assoc,Matrix.trace,Complex.re_sum]
  simp only [Matrix.diag_apply,Cut.diag,Matrix.diagonal_mul,Complex.re_ofReal_mul]

theorem trace_young (a : T.PosSemidef) (b : P.PosSemidef) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((n:ℝ)+1) * r * (T^n * P).trace.re ≤
      (n:ℝ) * (T^(n+1)).trace.re + r^(n+1) * (P^(n+1)).trace.re := by
  let F := Cut.frame a
  have h : trace (F.Uᴴ * P^(n+1) * F.U) = trace (P^(n+1)) := by
    rw [trace_mul_cycle,F.right,Matrix.one_mul]
  rw [trace_basis F,F.trace,Complex.ofReal_re,← h,Matrix.trace,Complex.re_sum,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let y := ((F.Uᴴ * P * F.U) i i).re
  have q : 0 ≤ y := (Complex.nonneg_iff.mp ((b.conjTranspose_mul_mul_same F.U).diag_nonneg)).1
  have z := young_step (F.nn i) (mul_nonneg hr q) n
  rw [mul_pow] at z
  calc
    _ = ((n:ℝ)+1) * (F.e i ^ n * (r * y)) := by unfold y; ring
    _ ≤ _ := z.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (rayleigh_jensen (Cut.frame b) F.U i F.left _) (pow_nonneg hr _)))

end YMCS.Marked.XJ.Match.Cross.Gram.Board
