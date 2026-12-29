import CloverShellFailRateSup
/-! Separate later rejections, convergence of the unshifted conditional insertion and the centered size in the old law. -/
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

theorem Chosen.remaining (c : Chosen p m₀ ρ n m F q s A₁ A₂ J I ε)
    (e : 0 ≤ ε) (h : Continuous T₁) (w : Continuous T₂) (z : ℂ) (j : ℕ)
    (a : 0 ≤ D) (b : 0 ≤ K)
    (change : ∀ U ∈ Laws.flatSet M p.r₀, ‖conditional A₂ (beta 1 s.a) k T₂ U -
      conditional A₁ (beta 1 q.a) k T₁ U‖ ≤ D)
    (size : ∀ U ∈ Laws.flatSet M p.r₀, ‖conditional A₁ (beta 1 q.a) k T₁ U - z‖ ≤ K) :
    residual p j q s A₁ A₂ J I ε (fun U => T₁ U - z) (fun U => T₂ U - z) ≤
      (later p j s A₂ (fun U => T₂ U - z) + 8 * later p j q A₁ (fun U => T₁ U - z)) +
        terminalFactor l ρ F * (D + 8 * ε * K) := by
  dsimp only [residual]
  refine add_le_add le_rfl ?_
  rw [mul_add (terminalFactor l ρ F),mul_left_comm (terminalFactor l ρ F) (8*ε)]
  refine add_le_add (c.right.average a ?_) (mul_le_mul_of_nonneg_left
    (c.left.average b ?_) (by positivity))
  · intro U g
    rw [c.cancel h w z g]
    exact change U g
  intro U g
  rw [c.old.translate h z g]
  exact size U g

end MarkFlow

end YMCS.Marked.Shell
end
