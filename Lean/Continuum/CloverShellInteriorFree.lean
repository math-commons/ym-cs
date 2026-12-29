import CloverShellInteriorSection
/-! Iterate the exact set integral on free links. Haar law and heat normalization are retained at every step. -/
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
variable {rule : Protection}
open Torus.Vacuum.Slice

def Channel.freeSend (T : Field N → ℂ) : {M : Shape} → Channel N M → ℝ → Field M → ℂ
  | _, .stay, _, V => T V
  | _, @Channel.step _ l M s A _ _, B, V =>
    ∫ z in (Forest.coreWindow l M B).fiber V,
      kernel l M s (restore l M z) V •
        A.freeSend T (l.val*B) (restore l M z) ∂law (Free l M)

lemma core_section (A : Channel N M) (h : Admitted T) (F : ℝ) :
    Admitted ((A.protectedBy core F).send T) ∧
      A.freeSend T F = (A.protectedBy core F).send T := by
  induction A generalizing F with
  | stay => exact ⟨h,rfl⟩
  | @step l M s A c hs ih =>
    obtain ⟨p,v⟩ := ih (l.val*F)
    let G := (A.protectedBy core (l.val*F)).send T
    change Admitted ((coreCut l M F).applyK s G) ∧
      (A.step c hs).freeSend T F = (coreCut l M F).applyK s G
    rw [← Forest.core_window]
    refine ⟨(Forest.coreWindow l M F).closed p hs,?_⟩
    funext V
    rw [(Forest.coreWindow l M F).section_eq p]
    simp only [Channel.freeSend,v]

end MarkFlow

end YMCS.Marked.Shell
end
