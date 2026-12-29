import CloverShellStationLimits
/-! For both level-zero continuum tasks use a single sequence of stationary prefixes with standardized radius F to the power 1/48. -/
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

def stationRatio (plan₀ : Sequence l τ hr b t) (ε : ℝ) (p : Setup l τ k)
    (m₀ : ℕ+) (ρ θ : ℝ) :=
  adaptRatio (chosenRule plan₀ ε p m₀ ρ θ) p m₀ ρ θ

theorem station_recipe (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ (v : Recipe l τ 0) (m₀ : ℕ+) (ρ P₀ : ℝ) (H₀ : ℕ) (r b t : ℝ)
        (g : 0 < r) (u : Sequence l τ g.le b t),
        Regime v.setup m₀ ρ ∧ Tracing v.setup v.γ v.D P₀ H₀ ∧ FaceRange v.setup m₀ ρ ∧
        Expands u (1/48) ∧ ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ g R : ℝ, 0 < g → 0 < R →
          (FixedTorusLimit g 0 R ↔
            BoxFirst l θ (stationRatio u (1/48) v.setup m₀ ρ θ) ∧
            BoxProducts l θ (stationRatio u (1/48) v.setup m₀ ρ θ)) := by
  obtain ⟨L,u⟩ := flexible_recipe ht
  refine ⟨L,fun l o b z => ?_⟩
  obtain ⟨v,P₀,H₀,m₀,ρ,tr,_,a,f⟩ := u l o b z 0
  obtain ⟨r,m,t,g,w,e⟩ := expanding_sequence a.two ht
  exact ⟨v,m₀,ρ,P₀,H₀,r,m,t,g,w,a,tr,f,e _ (by norm_num) (by norm_num),
    fun _ h y _ _ hg hR => adapt_criterion _ a f tr h.le y hg hR⟩

end MarkFlow

end YMCS.Marked.Shell
end
