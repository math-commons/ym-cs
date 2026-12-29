import SignedFiveRungObs
/-! All reference counts reduce to one sequence and comparison within a factor of two. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

variable {G₂ : Filter ι} {H : ι → ι} {T U : ι → ℂ}

variable {R R₁ : Selection}

variable {A : ℕ → Mesh 1} {D₀ : ℕ → ℝ}

variable {E : Type} [MetricSpace E] [CompleteSpace E] {F₀ : ι → E} {A₀ : ℕ → ι}

def dyadicError (Q : ι → Mesh 1) (A₀ : ℕ → ι) (F₀ : ι → E) (i : ι) :=
  dist (F₀ i) (F₀ (A₀ (ladderIndex (Q i))))

def DyadicCheck (G₁ : Filter ι) (Q : ι → Mesh 1) (A₀ : ℕ → ι) (F₀ : ι → E) :=
  CauchySeq (fun n => F₀ (A₀ n)) ∧ Tendsto (dyadicError Q A₀ F₀) G₁ (𝓝 0)

theorem dyadic_check (F₀ : ι → E) (a : Tendsto A₀ atTop G₁)
    (b₀ : Tendsto Q G₁ (approach thermalNode L)) :
    (∃ z, Tendsto F₀ G₁ (𝓝 z)) ↔ DyadicCheck G₁ Q A₀ F₀ := by
  have y := (ladder_index_tends L).comp b₀
  constructor
  · rintro ⟨z,t₀⟩
    have h₀ := t₀.comp a
    have z₀ := t₀.dist (h₀.comp y)
    rw [dist_self] at z₀
    exact ⟨h₀.cauchySeq,z₀⟩
  rintro ⟨d₀,e⟩
  obtain ⟨z,w₀⟩ := cauchySeq_tendsto_of_complete d₀
  refine ⟨z,Metric.tendsto_nhds.mpr fun ε p => ?_⟩
  have v₁ := half_pos p
  filter_upwards [e.eventually (gt_mem_nhds v₁),Metric.tendsto_nhds.mp (w₀.comp y) _ v₁]
    with i f₀ g₀
  exact (dist_triangle _ (F₀ (A₀ (ladderIndex (Q i)))) _).trans_lt
    ((add_lt_add f₀ g₀).trans_eq (add_halves ε))

end YMCS.Marked.Shell.LocalPhase
end
