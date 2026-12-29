import CloverShellStationHigh
/-! Use exact free-link integrals only on the remaining coarser layers. At the switch the full stationary calculation applies. -/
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

open Angular
variable {Y : Window l M} {s₁ : Layer t} {w : Allowance}
variable {R₀ : Field (Torus.Cells.fine l M) → ℝ} {E₀ : Branch l M β τ R₀}
variable {T₀ B₀ : Field (Torus.Cells.fine l M) → ℂ}

def lowIntegral (l : ℕ+) (s F : ℝ) (U : Field (Torus.Cells.fine l M) → ℂ) (V : Field M) :=
  ∫ z in (Forest.coreWindow l M F).fiber V, kernel l M s (restore l M z) V •
    U (restore l M z) ∂law (Free l M)

inductive MixedRead (plan₀ : Sequence l τ hr b t) (ε : ℝ) (j : ℕ) (T : Field N → ℂ) :
    ℕ → (M : Shape) → ℝ → Channel N M → (Field M → ℂ) → Prop where
  | stop {M : Shape} {F : ℝ} {A : Channel N M} {U : Field M → ℂ}
      (a : HighRead plan₀ ε T j M F A U) : MixedRead plan₀ ε j T j M F A U
  | next {n : ℕ} {M : Shape} {F s : ℝ} {A : Channel N (Torus.Cells.fine l M)}
      {U : Field (Torus.Cells.fine l M) → ℂ}
      (past : MixedRead plan₀ ε j T n (Torus.Cells.fine l M) (l.val*F) A U)
      (h : 0 ≤ s) (clock : s = F/τ) :
    MixedRead plan₀ ε j T (n+1) M F (.step A (coreCut l M F) h) (lowIntegral l s F U)

lemma low_value (hl : 32 ≤ l.val) (h : (l.val:ℝ) ≤ F)
    (p : Admitted T₀) (e : ∀ V, Small (Forest.slack l d (l.val*F)) V → T₀ V = B₀ V)
    (a : 0 < Forest.slack l d F) (s : ℝ) (V : Field M) (v : Small (Forest.slack l d F) V) :
    (coreCut l M F).applyK s T₀ V = lowIntegral l s F B₀ V := by
  rw [← Forest.core_window,(Forest.coreWindow l M F).section_eq p,lowIntegral]
  refine setIntegral_congr_fun ((Forest.coreWindow l M F).measurable_fiber V) ?_
  intro z u
  exact congrArg (fun w : ℂ => kernel l M s (restore l M z) V • w) (e _ (Forest.restored_small hl h a v u).2)

end MarkFlow

end YMCS.Marked.Shell
end
