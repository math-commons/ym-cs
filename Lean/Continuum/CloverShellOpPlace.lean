import CloverShellOpMoving
/-! Blank intervals may be inserted ahead of or after occupied cells, without any alignment condition. -/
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

def Segment (r s : ℕ) (P : Probe → ℕ → ℝ → Prop) (f : Probe) (n : ℕ) (t : ℝ) :=
  ∃ x : Stack r, x.steps+1 = s ∧ f = x.probeAt ∧ RowAt P x n t

lemma blank_follow (m : ℕ) (f : Probe) : follow m f .empty = f := by
  apply same
  intro U
  exact mul_one _

lemma Segment.pad (a : Segment r s P f n t) (h : s ≤ m) : Segment r m P f n t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  cases d with
  | zero => exact a
  | succ d =>
    obtain ⟨x,z,rfl,b⟩ := a
    refine ⟨.glue x (.blank d),?_,?_,?_⟩
    · simp only [Stack.steps]; omega
    · exact (blank_follow _ _).symm
    simpa only [Nat.add_zero,add_zero] using RowAt.glue b (.blank d)

lemma across_single {π : Perm} {e : Axis} (u : π e = 2) (w : block r e f)
    (a : P f n t) (h : 0 < n) (l : r+1+2*i ≤ s) : Across π r i s P f n t := by
  have v := w.rename π
  rw [u] at v
  let Q := fun g => P (relabel π.symm g)
  have b : Segment r (r+1) Q (relabel π f) n t :=
    ⟨.mark _ v,rfl,rfl,.mark _ h (by unfold Q; rw [undo]; exact a)⟩
  obtain ⟨x,j,y,z⟩ := b.pad (show r+1 ≤ s-2*i by omega)
  exact ⟨x,by omega,y,z⟩

lemma layer_id (a : Layer r i s P f n t) : Across (Equiv.refl Axis) r i s P f n t := by
  have z (g : Probe) : relabel (Equiv.refl Axis) g = g := by
    apply same
    intro U
    rfl
  unfold Across
  simp only [Equiv.refl_symm,z]
  exact a

end Unpaired

end YMCS.Marked.Shell
end
