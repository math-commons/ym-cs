import CoreRecipe
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

/-- Simultaneous extraction on precisely the coordinates controlled at
a fixed grid. Each coordinate has its own bound and its own threshold. -/
theorem scalar_selection {X : Type*} [Countable X] (z : X → ℕ → ℂ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x : X, (∃ R : ℝ, ∀ᶠ i in atTop, ‖z x i‖ ≤ R) →
      ∃ y, Tendsto (z x ∘ φ) atTop (𝓝 y) := by
  let e := fun x => ∃ R : ℝ, ∀ᶠ i in atTop, ‖z x i‖ ≤ R
  let r := fun x => if h : e x then max 0 h.choose else 0
  have b (x) : 0 ≤ r x := by unfold r; split; exact le_max_left _ _; exact le_rfl
  have a (x) (v : e x) : ∀ᶠ i in atTop, ‖z x i‖ ≤ r x := by
    rw [show r x = max 0 v.choose by simp [r,v]]
    exact v.choose_spec.mono fun i h => h.trans (le_max_right _ _)
  let y := fun n x => if ‖z x n‖ ≤ r x then z x n else 0
  have h : IsCompact {u : X → ℂ | ∀ x, u x ∈ Metric.closedBall 0 (r x)} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have t (n) : y n ∈ {u : X → ℂ | ∀ x, u x ∈ Metric.closedBall 0 (r x)} := by
    intro x
    simp only [Metric.mem_closedBall,dist_zero_right,y]
    split
    · assumption
    simpa using b x
  obtain ⟨u,_,φ,g,w⟩ := h.tendsto_subseq t
  refine ⟨φ,g,fun x v => ⟨u x,((tendsto_pi_nhds.mp w) x).congr' ?_⟩⟩
  filter_upwards [g.tendsto_atTop.eventually (a x v)] with i j
  exact if_pos j

end
end YMCS.Torus.ObservationGrid
