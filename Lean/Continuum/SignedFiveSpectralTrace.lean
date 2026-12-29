import SignedFiveStepOp
/-! Estimate a trace with one projection from its rank in the energy basis. -/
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

lemma spectral_trace (D : Cut.Frame T) (f : I → ℝ) (A : Mat I) :
    (A * spectral D f).trace = ∑ i, (D.Uᴴ * A * D.U) i i * (f i:ℂ) := by
  rw [spectral,← Matrix.mul_assoc,trace_mul_comm _ D.Uᴴ]
  simp only [← Matrix.mul_assoc,Matrix.trace,diag_apply,mul_diagonal,Cut.diag]

lemma spectral_cost (D : Cut.Frame T) (f : I → ℝ) (p : ∀ i, 0 ≤ f i) (A : Mat I) :
    ‖(A * spectral D f).trace‖ ≤ ‖A‖ * ∑ i, f i := by
  rw [spectral_trace,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have t := entry_op (D.Uᴴ * A * D.U) i i
  rw [CStarRing.norm_mul_mem_unitary _ (frame_unit D),
    CStarRing.norm_mem_unitary_mul _ (frame_star D)] at t
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (p i)]
  exact mul_le_mul_of_nonneg_right t (p i)

def sectionWeight (D : Cut.Frame T) (m : ℕ) (t : ℝ) :=
  ∑ i, D.e i ^ m * upperMask D.e t i

lemma section_nn (D : Cut.Frame T) (m : ℕ) (t : ℝ) : 0 ≤ sectionWeight D m t := by
  refine sum_nonneg fun i _ => mul_nonneg (pow_nonneg (D.nn i) _) ?_
  unfold upperMask
  split <;> simp

lemma section_whole (D : Cut.Frame T) (m : ℕ) : sectionWeight D m (-1) = (T^m).trace.re := by
  rw [D.trace,Complex.ofReal_re]
  refine sum_congr rfl fun i _ => ?_
  have e : -1 < D.e i := lt_of_lt_of_le (by norm_num) (D.nn i)
  simp [upperMask,e]

end YMCS.Marked.Shell.LocalPhase
end
