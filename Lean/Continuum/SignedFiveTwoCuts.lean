import SignedFiveEnvelope
/-! Two projections are charged at the smaller rank, even across arbitrary matrices. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T A B : Mat I} {D : Cut.Frame T} {h : ℝ}

lemma slim_left (D : Cut.Frame T) (s : ℝ) (U : Mat I) : ‖level D s * U‖ ≤ ‖U‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (level_small D s))

lemma slim_mid (D : Cut.Frame T) (s : ℝ) (U V : Mat I) :
    ‖U * level D s * V‖ ≤ ‖U‖ * ‖V‖ := by
  rw [Matrix.mul_assoc]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (slim_left _ _ _) (norm_nonneg _))

lemma Reserved.both (p : Reserved D A h m) (U V : Mat I) (s t : ℝ) :
    ‖(A * level D s * U * level D t * V).trace‖ ≤
      h * ‖U‖ * ‖V‖ * sectionWeight D m (max s t) := by
  rcases le_total s t with e|e
  · rw [max_eq_right e,Matrix.mul_assoc A]
    exact (p.2 _ V t).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (slim_left D s U) p.1) (norm_nonneg _)) (section_nn _ _ _))
  rw [max_eq_left e,Matrix.mul_assoc _ _ V,Matrix.mul_assoc (A * level D s),
    ← Matrix.mul_assoc U]
  have b := p.2 1 (U * level D t * V) s
  rw [Matrix.mul_one] at b
  refine b.trans (mul_le_mul_of_nonneg_right ?_ (section_nn _ _ _))
  rw [mul_assoc h ‖U‖]
  exact mul_le_mul (mul_le_of_le_one_right p.1 matrix_one_small) (slim_mid D t U V)
    (norm_nonneg _) p.1

lemma section_max (D : Cut.Frame T) (m : ℕ) (s t : ℝ) :
    sectionWeight D m (max s t) =
      ∑ i, D.e i^m * upperMask D.e t i * upperMask D.e s i := by
  refine sum_congr rfl fun i _ => ?_
  simp only [upperMask,max_lt_iff]
  by_cases x : s < D.e i <;> by_cases y : t < D.e i <;> simp [x,y]

end YMCS.Marked.Shell.LocalPhase
end
