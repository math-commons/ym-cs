import SignedFiveHalving
/-! A summable cost may be spent along a fixed moving datum. The modulus in the datum need not be quantitative. -/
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

def balanceLeft (c₀ : ℕ → ℝ) (d : ℕ) := (∑' k, c₀ k) - ∑ k ∈ range d, c₀ k

lemma balance_end (a : Summable c₀) : Tendsto (balanceLeft c₀) atTop (𝓝 0) := by
  have y := (tendsto_const_nhds (x:=∑' k, c₀ k)).sub a.hasSum.tendsto_sum_nat
  rw [sub_self] at y
  exact y

lemma balance_pos (a : Summable c₀) (u₀ : ∀ n, 0 ≤ c₀ n) (d : ℕ) : 0 ≤ balanceLeft c₀ d :=
  sub_nonneg.mpr (a.sum_le_tsum _ fun i _ => u₀ i)

lemma balance_pay (c₀ : ℕ → ℝ) (d : ℕ) :
    c₀ d + balanceLeft c₀ (d+1) = balanceLeft c₀ d := by
  rw [balanceLeft,balanceLeft,sum_range_succ]
  ring

structure StepBudget (x : Y) (H₀ : Y → ℕ → E) (c₀ : ℕ → ℝ) : Prop where
  summable : Summable c₀
  nonneg : ∀ d, 0 ≤ c₀ d
  rule : ∃ U ∈ 𝓝 x, ∃ m, ∀ d ≥ m, ∀ y ∈ U, ∀ᶠ z in 𝓝 y,
    dist (H₀ y d) (H₀ z (d+1)) ≤ c₀ d

lemma StepBudget.cauchy (a : StepBudget x H₀ c₀) : CauchySeq (H₀ x) := by
  obtain ⟨U,u₀,m,p₀⟩ := a.rule
  apply cauchySeq_of_summable_dist
  refine a.summable.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop m] with d e
  rw [Real.norm_of_nonneg dist_nonneg]
  exact (p₀ d e x (mem_of_mem_nhds u₀)).self_of_nhds

end YMCS.Marked.Shell.LocalPhase
end
