import CloverShellStationIntegrate
/-! Recursion over the whole stationary prefix. The inherited marked function is used only on the proved physical region. -/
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

inductive HighRead (plan₀ : Sequence l τ hr b t) (ε : ℝ) (T : Field N → ℂ) :
    ℕ → (M : Shape) → ℝ → Channel N M → (Field M → ℂ) → Prop where
  | start {F : ℝ} : HighRead plan₀ ε T 0 N F .stay T
  | next {n : ℕ} {M : Shape} {F s : ℝ}
      {R : Field (Torus.Cells.fine l M) → ℝ} {E : Branch l M (l.val*F) τ R}
      {A : Channel N (Torus.Cells.fine l M)} {Y : Window l M}
      {U : Field (Torus.Cells.fine l M) → ℂ}
      (past : HighRead plan₀ ε T n (Torus.Cells.fine l M) (l.val*F) A U)
      (h : 0 ≤ s) (clock : s = F/τ)
      (fit : WindowStep (plan₀.book n) (plan₀.step n).next E Y (√F)⁻¹ (widthAt ε F)) :
    HighRead plan₀ ε T (n+1) M F (.step A Y.cut h) (highIntegral F ε fit U)

lemma Placed.integrate {R : Field M → ℝ} {C : Schur.Cov M}
    (a : Placed plan₀ ε N n M F C R A) (z : Admitted T) :
    Admitted (A.send T) ∧ ∃ U, HighRead plan₀ ε T n M F A U ∧
      ∀ V ∈ region M (plan₀.book n), A.send T V = U V := by
  induction a with
  | start => exact ⟨z,T,.start,fun _ _ => rfl⟩
  | @next i M F s C R B E A Y _ c h clock f fit _ ih =>
    obtain ⟨p,U,u,e⟩ := ih
    refine ⟨Y.closed p h,highIntegral F ε fit U,.next u h clock fit,?_⟩
    rw [plan₀.after]
    intro V v
    change Y.cut.applyK s (A.send T) V = _
    rw [clock]
    exact high_value f fit p e V v

end MarkFlow

end YMCS.Marked.Shell
end
