import CloverShellAcceptedLimits
/-! A single small-volume choice works for all separated configurations and the real subtraction for each signed level. -/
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

theorem signed_window (ht : 0 < τ) :
    ∃ L₀ : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L₀ < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (m₀ : ℕ+) (ρ V : ℝ),
        Regime r.setup m₀ ρ ∧ 0 < V ∧ ∀ L ∈ sizes, boxRatio L < V →
          ReadyAt r.setup m₀ ρ L ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
          (∀ z : ℝ, Tendsto (fun q => (firstReal k q : ℂ)) (aligned l θ L) (𝓝 (z:ℂ)) ↔
            Tendsto (amendedFirst r.setup m₀ ρ θ) (aligned l θ L) (𝓝 (z:ℂ))) ∧
          ∀ n : ℕ, 2 ≤ n → ∀ X ∈ separated n, X.1 = L → ∀ P : Fin n → Label, ∀ z : ℂ,
            (Tendsto (localRead k P) (strideNode (blockPower l.val θ) univ X) (𝓝 z) ↔
              Tendsto (amendedWord r.setup m₀ ρ θ P)
                (strideNode (blockPower l.val θ) univ X) (𝓝 z)) := by
  obtain ⟨L,u⟩ := signed_regime ht
  refine ⟨L,fun l o b h k => ?_⟩
  obtain ⟨r,_,_,m₀,ρ,tr,_,a⟩ := u l o b h k
  obtain ⟨V,v,t⟩ := a.ready_at tr
  refine ⟨r,m₀,ρ,V,a,v,fun L w e => ⟨t L w e,fun θ f g =>
    ⟨fun _ => amended_first a (t L w e) f g w,?_⟩⟩⟩
  intro n _ X x y P z
  subst L
  exact amended_word a (t _ w e) f g x P

end MarkFlow

end YMCS.Marked.Shell
end
