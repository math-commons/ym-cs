import CloverShellInteriorWords
/-! Unconditional choice of a recipe for the exact level-zero reduction to arbitrary small free-link charts. -/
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
theorem chart_recipe (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ (r : Recipe l τ 0) (m₀ : ℕ+) (ρ : ℝ), Regime r.setup m₀ ρ ∧
        ∀ t : ℝ, 0 < t → ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∀ g R : ℝ, 0 < g → 0 < R →
          (FixedTorusLimit g 0 R ↔ BoxFirst l θ (chartRatio t r.setup m₀ ρ θ) ∧
            BoxProducts l θ (chartRatio t r.setup m₀ ρ θ)) := by
  obtain ⟨L,u⟩ := flexible_recipe ht
  refine ⟨L,fun l o b z => ?_⟩
  obtain ⟨r,_,_,m₀,ρ,tr,_,a,f⟩ := u l o b z 0
  exact ⟨r,m₀,ρ,a,fun _ b₁ _ h y _ _ hg hR => chart_target a f tr b₁ h y hg hR⟩
end MarkFlow

end YMCS.Marked.Shell
end
