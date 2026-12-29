import CloverShellCopies
/-! A nonzero chessboard with a marked face forces extensive Wilson energy. Only one orientation in eight is required. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open YMCS.StripPrice YMCS.StripPrice.Cut
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open Torus.Bridge.Chart
variable {i r j : ℕ} {f : Probe}
open Torus.Vacuum Torus.Vacuum.Forest
variable {w : Field N → ℝ} {s T : ℝ} {d : Axis}

lemma mark_apply (y : Axis → Fin i) (d : Axis) :
    mark N y d = ((4*(y d).val:ℕ) : ZMod (N d).val) := by
  fin_cases d <;> simp [mark,jump, -Nat.cast_mul] <;> rfl

lemma board_dim (h : 0 < i) (d : Axis) : (board 1 i d).val = 4*i := by
  have e : (length (span 1 i)).val = 4*i := by
    change max 1 (2*i*(1+1)) = 4*i
    omega
  fin_cases d <;> exact e

lemma mark_inj (h : 0 < i) : Function.Injective (mark (i:=i) (board 1 i)) := by
  intro x y e
  funext d
  have a := congrArg ZMod.val (congrFun e d)
  have q (u : Fin i) : 4*u.val < (board 1 i d).val := by rw [board_dim h]; omega
  simp only [mark_apply,ZMod.val_natCast,Nat.mod_eq_of_lt (q _)] at a
  exact Fin.ext (by omega)

lemma local_face_le (x : Site N) (U : Field N) (d : Axis) :
    Vacuum.defect (face U x (d+1) (d+2)) ≤
      ∑ j : Axis, Vacuum.defect (face U x (j+1) (j+2)) :=
  single_le_sum (f:=fun j => Vacuum.defect (face U x (j+1) (j+2)))
    (fun _ _ => (loss_range _).1) (mem_univ d)

theorem board_energy (h : 0 < i) (U : Field (board 1 i))
    (q : (fill 1 i (flag d s)).f (input U) ≠ 0) :
    (i:ℝ)^3 * s ≤ energy U := by
  let V := board 1 i
  let F (x : Site V) := ∑ j : Axis, Vacuum.defect (face U x (j+1) (j+2))
  have v : (∑ y : Axis → Fin i, s) = (i:ℝ)^3*s := by simp [Axis]
  rw [← v]
  refine (sum_le_sum fun y _ => (filling U q y).le.trans (local_face_le _ _ _)).trans ?_
  change (∑ y, F (mark V y)) ≤ ∑ x, F x
  rw [← sum_image (mark_inj h).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
    sum_nonneg fun _ _ => (loss_range _).1)

end YMCS.Marked.Shell
end
