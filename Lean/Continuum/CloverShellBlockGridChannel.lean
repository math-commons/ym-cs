import CloverShellBlockGridCenter
/-! A list of the actual cuts acts on an arbitrary signed marked density along the same successive grids. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}

inductive Channel (N : Shape) : Shape → Type where
  | stay : Channel N N
  | step {l : ℕ+} {M : Shape} {s : ℝ} (before : Channel N (Torus.Cells.fine l M))
      (c : Cut l M) (hs : 0 ≤ s) : Channel N M

def Channel.pass (T : Field N → ℂ) (keep : Bool) :
    {M : Shape} → Channel N M → Field M → ℂ
  | _, .stay => T
  | _, @Channel.step _ l M s before c _ =>
    (if keep then c else Cut.whole l M).applyK s (Channel.pass T keep before)

def Channel.send (A : Channel N M) (T : Field N → ℂ) :=
  Channel.pass T true A

def Channel.full (A : Channel N M) (T : Field N → ℂ) :=
  Channel.pass T false A

lemma run_channel (r : Run W I J) :
    ∃ A : Channel N M, A.full W.a = I.a ∧ A.send W.a = J.a := by
  induction r with
  | start => exact ⟨.stay,rfl,rfl⟩
  | @step l M s X Y _ c hs ih =>
    obtain ⟨A,f,g⟩ := ih
    refine ⟨.step A c hs,?_,?_⟩
    · change (Cut.whole l M).applyK s (A.full W.a) = (Cut.whole l M).applyK s X.a
      rw [f]
    change c.applyK s (A.send W.a) = c.applyK s Y.a
    rw [g]
end MarkFlow

end YMCS.Marked.Shell
end
