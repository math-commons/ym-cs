import CloverShellTailLimits
/-! The level-zero target is equivalent to limits of integrals on trajectories flat at every scale. -/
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

def RegularFirst (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) :=
  ∀ L ∈ sizes, ∃ z : ℝ, Tendsto (regularFirst p m₀ ρ θ) (aligned l θ L) (𝓝 (z:ℂ))

theorem regular_first (r : Regime p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) :
    AlignedFirst l θ 0 ↔ RegularFirst p₀ m₀ ρ θ := by
  constructor <;> intro t L w <;> obtain ⟨z,g⟩ := t L w
  · exact ⟨z,(regular_diagonal r tr a c w).mp g⟩
  exact ⟨z,(regular_diagonal r tr a c w).mpr g⟩

theorem zero_regular (r : Regime p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g 0 R ↔ RegularFirst p₀ m₀ ρ θ ∧ RegularProducts p₀ m₀ ρ θ := by
  refine (reduced_abs 0 hg hR).trans ?_
  exact and_congr ((recover_first r.two a c 0).trans (regular_first r tr a c))
    ((stride_all 0 (w:=blockPower l.val θ) (radix_scale r.two a c)).trans
      (regular_products r tr a c))

theorem regular_recipe (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ (r : Recipe l τ 0) (m₀ : ℕ+) (ρ : ℝ), Regime r.setup m₀ ρ ∧
        ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∀ g R : ℝ, 0 < g → 0 < R →
          (FixedTorusLimit g 0 R ↔ RegularFirst r.setup m₀ ρ θ ∧ RegularProducts r.setup m₀ ρ θ) := by
  obtain ⟨L,u⟩ := signed_regime ht
  refine ⟨L,fun l o b z => ?_⟩
  obtain ⟨r,_,_,m₀,ρ,tr,_,a⟩ := u l o b z 0
  exact ⟨r,m₀,ρ,a,fun _ h y _ _ hg hR => zero_regular a tr h y hg hR⟩
end MarkFlow

end YMCS.Marked.Shell
end
