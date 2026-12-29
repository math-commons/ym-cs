import CloverShellAcceptedComplete
/-! Realize one controlled signed channel on each sufficiently fine divisible grid in the volume window. -/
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

def Usable (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1)
    (A : Channel q.sides (parentAt l θ q).sides) :=
  ∃ J, Eligible p m₀ ρ (gridDepth l.val θ q) (beta 1 (parentAt l θ q).a) q J A ∧
    Guarded p ρ (beta 1 (parentAt l θ q).a) (initLaw q k) J A

def amended (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) (T : Field q.sides → ℂ) :=
  if h : ∃ A, Usable p m₀ ρ θ q A then
    correctedRead p ρ (beta 1 (parentAt l θ q).a) q h.choose T else 0

def ReadyAt (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) (L : Period) :=
  ∀ (θ : ℝ), 0 ≤ θ → θ < 1 → ∀ᶠ q in aligned l θ L, ∃ A, Usable p m₀ ρ θ q A

theorem Regime.ready_at (r : Regime p m₀ ρ) (tr : Tracing p γ D P₀ H₀) :
    ∃ V, 0 < V ∧ ∀ L ∈ sizes, boxRatio L < V → ReadyAt p m₀ ρ L := by
  obtain ⟨V,u,z⟩ := r.signed_install tr
  refine ⟨V,u,fun L w v θ a c => ?_⟩
  have x : Tendsto id (aligned l θ L) (approach thermalNode L) := tendsto_id.mono_left inf_le_left
  have d : ∀ᶠ q in aligned l θ L, Divisible l θ q :=
    (tendsto_principal.mp (tendsto_id.mono_left (show aligned l θ L ≤
      Filter.principal {q | Divisible l θ q} from inf_le_right)))
  have g : 1 < l.val := r.two
  filter_upwards [(parent_limit g a c w x d).eventually (z L w v),parent_good g a c w x d]
    with q h b
  obtain ⟨J,A,e,f,_⟩ := h _ _ b
  exact ⟨A,J,e,f⟩

end MarkFlow

end YMCS.Marked.Shell
end
