import SignedFiveExterior
/-! Cost of a uniformly small weight without any failure hypothesis. -/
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


open Torus.Bridge
variable {ι : Type} {S A B : Finset ι} {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

open MarkFlow Real
variable {D : ℝ}

lemma full_variation (q : Mesh 1) (k : ℤ) :
    (∫ U : Field q.sides, ‖density (beta 1 q.a) k U‖ ∂prior q.sides) /
      ‖Z q.sides (beta 1 q.a) k‖ ≤ exp (logPrice q k) := by
  have b : (initLaw q k).positive := Laws.actual_positive _ _ _
  have z := norm_pos_iff.mpr (grid_nz k q)
  have y : (Comparison.Test.sure q.sides).pure (initLaw q k) ≤ 1^2 * (initLaw q k).zE := by
    simp [Comparison.Test.pure,Comparison.Test.sure,Laws.zE]
  have u := pure_control b (Laws.initial _ _ _) zero_le_one y
  rw [logPrice,exp_log (div_pos (Laws.reference_pos b) z)]
  apply div_le_div_of_nonneg_right _ z.le
  simp only [one_mul,mul_one,eventCost,Comparison.Test.sure] at u
  exact u

lemma small_read (q : Mesh 1) (k : ℤ) (p : 0 ≤ D) (v : ∀ U, f.f U ≤ D) :
    readout (beta 1 q.a) k q.sides f ≤ D * exp (logPrice q k) := by
  refine (reading_cost _ _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (full_variation q k) p))
  rw [← mul_div_assoc,← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact integral_mono ((query _ f).weight (density_integrable _ _).norm)
    ((density_integrable _ _).norm.const_mul D)
    (fun U => mul_le_mul_of_nonneg_left (v (input U)) (norm_nonneg _) |>.trans_eq (mul_comm _ _))

end YMCS.Marked.Shell.LocalPhase
end
