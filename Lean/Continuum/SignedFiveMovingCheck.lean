import SignedFiveMovingSeries
/-! Compare the sampled mesh to the next dyadic mesh at its own measured periods and lifted positions. -/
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

variable {E Y : Type} [MetricSpace E] [MetricSpace Y] {H₀ : Y → ℕ → E} {x : Y}
variable {c₀ : ℕ → ℝ} {γ C : ℝ} {F₀ : ι → E} {f₀ : ι → Y}

def MovingCheck (G₁ : Filter ι) (Q : ι → Mesh 1) (f₀ : ι → Y) (x : Y)
    (H₀ : Y → ℕ → E) (F₀ : ι → E) :=
  (∃ c, StepBudget x H₀ c) ∧
    Tendsto (fun i => dist (F₀ i) (H₀ (f₀ i) (ladderIndex (Q i)))) G₁ (𝓝 0)

theorem MovingCheck.limit [CompleteSpace E] (a : MovingCheck G₁ Q f₀ x H₀ F₀)
    (r₀ : Tendsto Q G₁ (approach thermalNode L)) (t₀ : Tendsto f₀ G₁ (𝓝 x)) :
    ∃ z, Tendsto F₀ G₁ (𝓝 z) := by
  obtain ⟨⟨_,h₀⟩,e⟩ := a
  obtain ⟨z,y⟩ := h₀.moving
  have l := y t₀ ((ladder_index_tends L).comp r₀)
  refine ⟨z,Metric.tendsto_nhds.mpr fun ε p => ?_⟩
  have d₀ := half_pos p
  filter_upwards [e.eventually (gt_mem_nhds d₀),Metric.tendsto_nhds.mp l _ d₀] with i u₀ v₁
  exact (dist_triangle _ (H₀ (f₀ i) (ladderIndex (Q i))) _).trans_lt
    ((add_lt_add u₀ v₁).trans_eq (add_halves ε))

def MovingPower (G₁ : Filter ι) (Q : ι → Mesh 1) (f₀ : ι → Y) (x : Y)
    (H₀ : Y → ℕ → E) (F₀ : ι → E) :=
  ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
    (∃ U ∈ 𝓝 x, ∃ m, ∀ d ≥ m, ∀ y ∈ U, ∀ᶠ z in 𝓝 y,
      dist (H₀ y d) (H₀ z (d+1)) ≤ C * (ladderUnit d).a ^ γ) ∧
    ∀ᶠ i in G₁, dist (F₀ i) (H₀ (f₀ i) (ladderIndex (Q i))) ≤ C * (Q i).a ^ γ

end YMCS.Marked.Shell.LocalPhase
end
