import CloverShellStationSwap
/-! Track actual heat parameters, Wilson energies, stationary continuations and the common windows for all inserted observables. -/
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

open Forest (Tall)
variable {r b : ℝ} {hr : 0 ≤ r} {plan₀ : Sequence l τ hr b t}
variable {win : Window l M} {δ : ℝ}

inductive Placed (plan₀ : Sequence l τ hr b t) (ε : ℝ) (N : Shape) :
    ℕ → (M : Shape) → ℝ → Schur.Cov M → (Field M → ℝ) → Channel N M → Prop where
  | start {F : ℝ} (a : 0 < F) :
    Placed plan₀ ε N 0 N F (Schur.wilson N) (fun U => F * Torus.energy U) .stay
  | next {n : ℕ} {M : Shape} {F s : ℝ} {C : Schur.Cov (Torus.Cells.fine l M)}
      {R : Field (Torus.Cells.fine l M) → ℝ} {B E : Branch l M (l.val*F) τ R}
      {A : Channel N (Torus.Cells.fine l M)} {Y : Window l M}
      (past : Placed plan₀ ε N n (Torus.Cells.fine l M) (l.val*F) C R A)
      (c : Carries hr t (plan₀.step n) C B E)
      (h : 0 ≤ s) (clock : s = F/τ) (f : 0 < F)
      (fit : WindowStep (plan₀.book n) (plan₀.step n).next E Y (√F)⁻¹ (widthAt ε F))
      (inside : Includes Y F) :
    Placed plan₀ ε N (n+1) M F (Schur.step l M τ C) E.output (.step A Y.cut h)

lemma Placed.ready {R : Field M → ℝ} {C : Schur.Cov M}
    (a : Placed plan₀ ε N n M F C R A) :
    Ready τ hr (plan₀.book n) F C R := by
  cases a with
  | start x => exact plan₀.beginAt _ _ x
  | @next i M F s C R B E A Y _ c _ _ _ _ _ =>
    rw [plan₀.after]
    have v := c.2.2
    have u : (l.val:ℝ) ≠ 0 := by positivity
    rwa [mul_div_cancel_left₀ _ u] at v

end MarkFlow

end YMCS.Marked.Shell
end
