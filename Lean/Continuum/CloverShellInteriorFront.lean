import CloverShellInteriorWindow
/-! Pure heat steps with no acceptance choices. Both endpoints are tested at the outgoing logarithmic radius. -/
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
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}

def Channel.thin : {M : Shape} → Channel N M → ℝ → Channel N M
  | _, .stay, _ => .stay
  | _, @Channel.step _ l M _ A _ h, F =>
    .step (A.thin (l.val*F)) (maskCut (Cut.whole l M) (radius F)) h

lemma Route.thin_fits (r : Route p n F W I J A) : Fits (A.thin F) W I false := by
  induction r with
  | bare => exact ⟨rfl,rfl,rfl⟩
  | @next n N M B s W X Y A _ c hs _ _ ih =>
    obtain ⟨x,y,z⟩ := ih
    exact ⟨congrArg ((Cut.whole l M).applyK s) x,congrArg ((Cut.whole l M).applyK s) y,
      congrArg ((Cut.whole l M).applyK s) z⟩

lemma reject_zero {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (U : Field (Torus.Cells.fine l M)) :
    (Gate.reject.test t (Cut.whole l M) hs).w U = 0 := by
  change (∫ V, Comparison.Test.joint (Cut.whole l M).reject
    (Comparison.Test.sure M) s U V ∂prior M) = 0
  simp [Comparison.Test.joint,Cut.K,Cut.reject,Cut.whole]

lemma reject_free {s : ℝ} (hs : 0 ≤ s) (t : ℝ)
    (T : Field (Torus.Cells.fine l M) → ℂ) :
    eventCost (Gate.reject.test t (Cut.whole l M) hs) T = 0 := by
  simp [eventCost,reject_zero]

end MarkFlow

end YMCS.Marked.Shell
end
