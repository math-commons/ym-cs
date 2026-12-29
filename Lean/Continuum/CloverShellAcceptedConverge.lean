import CloverShellAcceptedAligned
/-! Uniform vanishing of the dropped part along arbitrary moving meshes with the prescribed divisors. -/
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

lemma amended_error (t : ∃ A, Usable p m₀ ρ θ q A) (h : Continuous T₁) :
    ‖expectation (beta 1 q.a) k T₁ - amended p m₀ ρ θ q T₁‖ ≤
      stopLoss l ρ (beta 1 (parentAt l θ q).a) := by
  obtain ⟨J,b,g⟩ := t.choose_spec
  obtain ⟨I,x⟩ := b.linked
  rw [amended,dif_pos t]
  exact g.accuracy x.fits.2.1 h

theorem amended_limit (r : Regime p m₀ ρ) (t : ReadyAt p m₀ ρ L)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (T : ∀ i, Field (Q i).sides → ℂ)
    (h : ∀ i, Continuous (T i)) :
    Tendsto (fun i => expectation (beta 1 (Q i).a) k (T i) -
      amended p m₀ ρ θ (Q i) (T i)) G (𝓝 0) := by
  have v : Tendsto Q G (aligned l θ L) :=
    tendsto_inf.mpr ⟨x,tendsto_principal.mpr d⟩
  have y := parent_limit r.two a c w x d
  have b := (stopLoss_limit l r.saving).comp ((large_beta (spacing L)).comp y)
  exact squeeze_zero_norm' ((v.eventually (t θ a c)).mono fun i u => amended_error u (h i)) b

end MarkFlow

end YMCS.Marked.Shell
end
