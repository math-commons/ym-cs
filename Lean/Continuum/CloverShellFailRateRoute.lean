import CloverShellFailRatePay
/-! Record the forward entry property for each window of the very channel that transports the signed insertion. -/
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

inductive Route (p : Setup l τ k) :
    ℕ → ℝ → {N M : Shape} → Laws N → Laws M → Laws M → Channel N M → Prop where
  | bare (M : Shape) (B : ℝ) :
      Route p 0 B (Laws.start M B k) (Laws.start M B k) (Laws.start M B k) .stay
  | next {n : ℕ} {N M : Shape} {B s : ℝ} {W : Laws N} {I J : Laws (Torus.Cells.fine l M)}
      {A : Channel N (Torus.Cells.fine l M)}
      (prev : Route p n (l.val*B) W I J A)
      (Q : Cut l M) (h : 0 ≤ s) (eq : s = B/τ) (pass : Forest.Forward Q p.r₀ p.r₀) :
      Route p (n+1) B W (I.out (Cut.whole l M) h) (J.out Q h) (.step A Q h)

theorem lift_history (r : Forest.ForwardHistory l τ p.r₀ p.r₀ k n F W I J) :
    ∃ A : Channel N M, Route p n F W I J A := by
  induction r with
  | bare => exact ⟨_,.bare _ _⟩
  | next _ c h e v ih =>
    obtain ⟨A,d⟩ := ih
    exact ⟨_,.next d c h e v⟩

lemma Route.forward (r : Route p n F W I J A) :
    Forest.ForwardHistory l τ p.r₀ p.r₀ k n F W I J := by
  induction r with
  | bare => exact .bare _ _
  | next _ c h e v ih => exact .next ih c h e v

lemma Route.fits (r : Route p n F W I J A) : Fits A W I false ∧ Fits A W J true := by
  induction r with
  | bare => exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩
  | @next n N M B s W X Y A _ c hs _ _ ih =>
    obtain ⟨⟨x,y,z⟩,u,v,w⟩ := ih
    exact ⟨⟨congrArg ((Cut.whole l M).applyK s) x,congrArg ((Cut.whole l M).applyK s) y,
        congrArg ((Cut.whole l M).applyK s) z⟩,
      ⟨congrArg (c.applyK s) u,congrArg (c.applyK s) v,congrArg (c.applyK s) w⟩⟩
end MarkFlow

end YMCS.Marked.Shell
end
