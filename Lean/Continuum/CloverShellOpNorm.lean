import CloverShellCutPatch
import Mathlib.Analysis.Matrix.Order
/-! Operator norm of a transfer insertion controlled by its alternating repetitions, with no dimension factor. -/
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

lemma frame_unit (F : Cut.Frame T) : F.U ∈ unitary (Mat I) := ⟨F.left,F.right⟩

lemma frame_star (F : Cut.Frame T) : F.Uᴴ ∈ unitary (Mat I) := by
  constructor <;> simp only [star_eq_conjTranspose,conjTranspose_conjTranspose,F.left,F.right]

lemma spectral_norm (F : Cut.Frame T) (j : I) (h : ∀ x, F.e x ≤ F.e j) : ‖T‖ ≤ F.e j := by
  conv_lhs => rw [F.split]
  rw [CStarRing.norm_mul_mem_unitary _ (frame_star F),
    CStarRing.norm_mem_unitary_mul _ (frame_unit F),Cut.diag,l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (F.nn j)).mpr fun x => by
    rw [Complex.norm_real,Real.norm_of_nonneg (F.nn x)]
    exact h x

lemma trace_power [Nonempty I] (F : Cut.Frame T) (m : ℕ) :
    ‖T‖^m ≤ (T^m).trace.re := by
  obtain ⟨x,_,b⟩ := exists_max_image (univ : Finset I) F.e univ_nonempty
  rw [F.trace,Complex.ofReal_re]
  exact (pow_le_pow_left₀ (norm_nonneg _) (spectral_norm F x (fun y => b y (mem_univ _))) _).trans
    (single_le_sum (f:=fun j => F.e j ^ m) (fun j _ => pow_nonneg (F.nn _) _) (mem_univ x))

theorem sewn_op [Nonempty I] (A : Mat I) (i : ℕ) : ‖A‖^(2*i) ≤ sewn A i := by
  rw [pow_mul,sq,← l2_opNorm_conjTranspose_mul_self]
  exact trace_power (modes A) i

end Unpaired

end YMCS.Marked.Shell
end
