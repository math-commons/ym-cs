import CloverShellOpNorm
/-! Leave one empty interval in the trace and bound every other factor in operator norm. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T A B : Mat I} {s j m d : ℕ}

lemma entry_op (A : Mat I) (x y : I) : ‖A x y‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ I := PiLp.single 2 y 1
  let w := (EuclideanSpace.equiv I ℂ).symm (A *ᵥ v)
  have h := (PiLp.norm_apply_le w x).trans (l2_opNorm_mulVec A v)
  have e : ‖v‖ = 1 := by simp [v]
  rw [e,mul_one] at h
  change ‖(A *ᵥ (Pi.single y (1:ℂ))) x‖ ≤ _ at h
  simpa using h

theorem op_trace (F : Cut.Frame T) (A : Mat I) (m : ℕ) :
    ‖(A*T^m).trace‖ ≤ ‖A‖ * (T^m).trace.re := by
  rw [read_trace F,F.trace,Complex.ofReal_re,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  have b := entry_op (F.Uᴴ * A * F.U) x x
  rw [CStarRing.norm_mul_mem_unitary _ (frame_unit F),
    CStarRing.norm_mem_unitary_mul _ (frame_star F)] at b
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (F.nn _) _)]
  exact mul_le_mul_of_nonneg_right b (pow_nonneg (F.nn _) _)

end Unpaired

end YMCS.Marked.Shell
end
