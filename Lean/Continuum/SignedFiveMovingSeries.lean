import SignedFiveMovingBudget
/-! A boundary comparison is used once. All subsequent halvings keep the new target fixed. -/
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

lemma StepBudget.follow (a : StepBudget x H₀ c₀) :
    ∀ᶠ d in atTop, ∀ᶠ y in 𝓝 x, ∀ j ≥ d+1, dist (H₀ x d) (H₀ y j) ≤ balanceLeft c₀ d := by
  obtain ⟨U,u₀,m,p₀⟩ := a.rule
  filter_upwards [eventually_ge_atTop m] with d e
  filter_upwards [u₀,p₀ d e x (mem_of_mem_nhds u₀)] with y g h₀ j w
  have z : dist (H₀ x d) (H₀ y j) + balanceLeft c₀ j ≤ balanceLeft c₀ d := by
    induction w with
    | refl => exact (add_le_add h₀ le_rfl).trans_eq (balance_pay c₀ d)
    | @step j b₀ ih =>
      have l := (p₀ j ((e.trans (Nat.le_succ d)).trans b₀) y g).self_of_nhds
      have v := dist_triangle (H₀ x d) (H₀ y j) (H₀ y (j+1))
      linarith only [l,ih,v,balance_pay c₀ j]
  exact (le_add_of_nonneg_right (balance_pos a.summable a.nonneg j)).trans z

lemma StepBudget.moving [CompleteSpace E] (a : StepBudget x H₀ c₀) :
    ∃ z, ∀ {ι : Type} {G : Filter ι} {y : ι → Y} {i : ι → ℕ},
      Tendsto y G (𝓝 x) → Tendsto i G atTop → Tendsto (fun t => H₀ (y t) (i t)) G (𝓝 z) := by
  obtain ⟨z,u₀⟩ := cauchySeq_tendsto_of_complete a.cauchy
  refine ⟨z,?_⟩
  intro ι G y i t h₀
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have p₀ := half_pos e
  obtain ⟨d,⟨g,l⟩,w⟩ := ((a.follow.and ((balance_end a.summable).eventually (gt_mem_nhds p₀))).and
    (Metric.tendsto_nhds.mp u₀ _ p₀)).exists
  filter_upwards [t.eventually g,h₀.eventually (eventually_ge_atTop (d+1))] with s v j₀
  exact (dist_triangle _ (H₀ x d) _).trans_lt
    ((add_lt_add ((dist_comm _ _).trans_lt ((v _ j₀).trans_lt l)) w).trans_eq (add_halves ε))

end YMCS.Marked.Shell.LocalPhase
end
