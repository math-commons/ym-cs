import CloverShellOpCommute
/-! An occupied row remains a row after any transverse reflection and replication. Both the label count and the total threshold are preserved. -/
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

variable {e : Axis} {Q : Probe → ℕ → ℝ → Prop}

lemma RowAt.lift {x : Stack r} (a : RowAt P x n t) (q : e ≠ 2)
    (h : ∀ f m s, P f m s → Q (expand r e i f) m s) :
    ∃ y : Stack r, y.steps = x.steps ∧ y.probeAt = expand r e i x.probeAt ∧ RowAt Q y n t := by
  induction a with
  | @mark f w m t p v =>
    exact ⟨.mark _ (w.next q i),rfl,rfl,.mark _ p (h _ _ _ v)⟩
  | blank d =>
    exact ⟨.blank d,rfl,(expand_empty _ _ _).symm,.blank d⟩
  | @glue x y n m t u _ _ b c =>
    obtain ⟨w,j,g,A⟩ := b
    obtain ⟨v,k,l,D⟩ := c
    refine ⟨.glue w v,?_,?_,.glue A D⟩
    · rw [Stack.steps,Stack.steps,j,k]
    rw [Stack.probeAt,Stack.probeAt,j,g,l,expand_follow q]

theorem Layer.lift (a : Layer r i s P f n t) (q : e ≠ 2)
    (h : ∀ f m s, P f m s → Q (expand r e i f) m s) :
    Layer r i s Q (expand r e i f) n t := by
  obtain ⟨x,u,rfl,l⟩ := a
  obtain ⟨y,w,v,c⟩ := l.lift q h
  exact ⟨y,by rw [w,u],v.symm,c⟩

end Unpaired

end YMCS.Marked.Shell
end
