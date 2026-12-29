import CloverShellLayoutCombine
/-! The first interval in a row can be empty or carry any positive number of insertions. -/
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
variable {S A : Finset (Fin n)} {u : Fin n → Probe} {z : Fin n → ℝ} {x : Fin n → ℕ}
variable {e : Axis} {π : Perm}

lemma first_slot (b : UniformSlices r S x u z P) (a : A ⊆ S) (c : ∀ p ∈ A, x p = j) :
    Segment r (r+1) P (together A u) A.card (∑ p ∈ A, z p) := by
  rcases A.eq_empty_or_nonempty with h|h
  · subst A
    refine ⟨.blank r,rfl,?_,?_⟩
    · apply same
      intro U
      simp [together,Stack.probeAt,Torus.Bridge.Strip.Mask.empty]
    simpa using (RowAt.blank (P:=P) (r:=r) r)
  obtain ⟨q,w⟩ := b A a j c h
  exact ⟨.mark _ q,rfl,rfl,.mark _ (card_pos.mpr h) w⟩

lemma Segment.stitch {g : Probe} (a : Segment r (r+1) P f n t)
    (b : Segment r s P g m v) : Segment r (r+1+s) P (follow r f g) (n+m) (t+v) := by
  obtain ⟨x,l,rfl,p⟩ := a
  obtain ⟨y,k,rfl,q⟩ := b
  have h : x.steps = r := by omega
  refine ⟨.glue x y,?_,?_,.glue p q⟩
  · simp only [Stack.steps]; omega
  simp only [Stack.probeAt,h]

end Unpaired

end YMCS.Marked.Shell
end
