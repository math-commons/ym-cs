import CloverShellTailNormalize
/-! Choose one restricted trajectory for all insertions. Its existence is proved on a positive window independently of the refinement depth. -/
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

def priceRate (l : ℕ+) (ρ : ℝ) := slower l ρ / 2

lemma positive_rate (l : ℕ+) (a : 0 < ρ) : 0 < priceRate l ρ :=
  half_pos (slow_pos l a)

def MaskedAt (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1)
    (A : Channel q.sides (parentAt l θ q).sides) :=
  let F := beta 1 (parentAt l θ q).a
  (∃ J, Eligible p m₀ ρ (gridDepth l.val θ q) F q J A) ∧
    ∃ I : Laws (parentAt l θ q).sides, (A.trim p.r₀).send (density (beta 1 q.a) k) = I.a ∧
      Guarded p (priceRate l ρ) F (initLaw q k) I (A.trim p.r₀)

def MaskedWindow (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) (L : Period) :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∀ᶠ q in aligned l θ L, ∃ A, MaskedAt p m₀ ρ θ q A

theorem Regime.inside (r : Regime p m₀ ρ) (tr : Tracing p γ D P₀ H₀) :
    ∃ V, 0 < V ∧ ∀ L ∈ sizes, boxRatio L < V → MaskedWindow p m₀ ρ L := by
  obtain ⟨V,u,z⟩ := r.enclose tr
  refine ⟨V,u,fun L w v θ a c => ?_⟩
  have x : Tendsto id (aligned l θ L) (approach thermalNode L) := tendsto_id.mono_left inf_le_left
  have d : ∀ᶠ q in aligned l θ L, Divisible l θ q :=
    (tendsto_principal.mp (tendsto_id.mono_left (show aligned l θ L ≤
      Filter.principal {q | Divisible l θ q} from inf_le_right)))
  have g := parent_limit r.two a c w x d
  have s := slow_pos l r.saving
  filter_upwards [g.eventually (z L w v),parent_good r.two a c w x d,
    ((large_beta (spacing L)).comp g).eventually (charge_six l s)] with q h b m
  obtain ⟨J,A,e,f⟩ := h _ _ b
  exact ⟨A,⟨J,e⟩,f.masked s (beta_pos _).le m⟩

end MarkFlow

end YMCS.Marked.Shell
end
