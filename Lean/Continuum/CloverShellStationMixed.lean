import CloverShellStationInstall
/-! An arbitrary number of finer layers can use stationary windows while the remaining integrations retain exactly the original core. -/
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

inductive Joined (plan₀ : Sequence l τ hr b t) (ε : ℝ) (j : ℕ) (N : Shape) :
    ℕ → (M : Shape) → ℝ → Channel N M → Prop where
  | stop {M : Shape} {F : ℝ} {A : Channel N M} {C : Schur.Cov M} {R : Field M → ℝ}
      (a : Placed plan₀ ε N j M F C R A) : Joined plan₀ ε j N j M F A
  | next {n : ℕ} {M : Shape} {F s : ℝ} {A : Channel N (Torus.Cells.fine l M)}
      (past : Joined plan₀ ε j N n (Torus.Cells.fine l M) (l.val*F) A)
      (h : 0 ≤ s) (clock : s = F/τ) :
    Joined plan₀ ε j N (n+1) M F (.step A (coreCut l M F) h)

lemma own_includes (l : ℕ+) (M : Shape) (F : ℝ) : Includes (Forest.coreWindow l M F) F := by
  intro U V h
  rw [Forest.core_window]
  exact Forest.core_indicator _ _ _ h

lemma prefix_raise (a : PrefixAt plan₀ ε δ j F) : PrefixAt plan₀ ε δ j (l.val*F) := by
  have h : F ≤ l.val*F := le_mul_of_one_le_left a.1.le
    (by exact_mod_cast l.pos : (1:ℝ) ≤ l.val)
  exact ⟨a.1.trans_le h,fun i e G b => a.2 i e G (h.trans b)⟩

end MarkFlow

end YMCS.Marked.Shell
end
