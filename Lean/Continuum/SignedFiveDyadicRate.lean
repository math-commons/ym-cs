import SignedFiveDyadicCheck
/-! A single summable bound on comparisons with the next dyadic count would suffice. -/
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

variable {E : Type} [MetricSpace E] {F₀ : ι → E} {A₀ : ℕ → ι}

def DyadicRate (G₁ : Filter ι) (Q : ι → Mesh 1) (A₀ : ℕ → ι) (F₀ : ι → E) :=
  ∃ c : ℕ → ℝ, Summable c ∧ ∀ᶠ i in G₁, dyadicError Q A₀ F₀ i ≤ c (ladderIndex (Q i))

theorem DyadicRate.check (h₀ : DyadicRate G₁ Q A₀ F₀) (a : Tendsto A₀ atTop G₁)
    (b₀ : Tendsto Q G₁ (approach thermalNode L))
    (e : ∀ d, ladderIndex (Q (A₀ d)) = d+1) : DyadicCheck G₁ Q A₀ F₀ := by
  obtain ⟨c,u₀,y⟩ := h₀
  constructor
  · apply cauchySeq_of_summable_dist
    have g₀ : Summable (fun d => c (d+1)) := (summable_nat_add_iff 1).mpr u₀
    refine g₀.of_norm_bounded_eventually_nat ?_
    filter_upwards [a.eventually y] with d l
    rw [dyadicError,e] at l
    rw [Real.norm_of_nonneg dist_nonneg]
    exact l
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg) y
    (u₀.tendsto_atTop_zero.comp ((ladder_index_tends L).comp b₀))

end YMCS.Marked.Shell.LocalPhase
end
