import CloverShellSmoothCommon
/-! Transport arbitrary clover labels through a cyclic axis change while preserving their canonical ordering. -/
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
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

def backLabel (p : Label) : Label :=
  let i := cyc.symm p.val.1
  let j := cyc.symm p.val.2
  ⟨(min i j,max i j),min_le_max⟩

def rotateNode (x : Site N) : Site (N ∘ cyc) := fun d => x (cyc d)

lemma turn_node (x : Site N) : turn cyc N (rotateNode x) = x := by
  funext j
  obtain ⟨l,rfl⟩ := cyc.surjective j
  rw [look]
  rfl

theorem Y_rotate (β : ℝ) (U : Field N) (x : Site N) (p : Label) :
    Y β (axisMap cyc U) (rotateNode x) (backLabel p) = Y β U x p := by
  simp only [Y,backLabel,clover_cycle,turn_node]
  rcases le_total (cyc.symm p.val.1) (cyc.symm p.val.2) with h|h
  · rw [min_eq_left h,max_eq_right h,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [min_eq_right h,max_eq_left h,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    Matrix.trace_mul_comm]

lemma mean_rotate (β : ℝ) (k : ℤ) (x : Site N) (p : Label) :
    target β k (backLabel p) (rotateNode x) = target β k p x := by
  rw [target,same_expectation (axis_law cyc) (fun U => density_cycle U β k) _
    (Y_continuous _ _ _)]
  simp only [Y_rotate]
  rfl
end Unpaired

end YMCS.Marked.Shell
end
