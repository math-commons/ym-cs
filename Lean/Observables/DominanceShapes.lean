import DominanceMoving

/-!
# Relative growth sufficient for the comparison of periodic laws
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

variable {Y : α → B.Sites} {D : Period} {a : Plan m} {b : Plan n}
open ThermalBound (Scalar)
open Five.Exterior.Counts (Start)

open InfiniteBox.Space InfiniteBox.Multiples
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {u v : Period} {T : ℝ}
variable {z : ℂ}
variable {V₀ : Ultrafilter α} {φ₀ : Filter α}
open scoped ComplexOrder

open InfiniteBox.Choice (sumAt Converges reflection)
open InfiniteBox.Quantized (rows)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ} {χ : StateWord → ℂ}
variable {Z : α → Fin m → Axis → ℤ}

open InfiniteBox.Choice (RepresentsLaw tests density density_own read_row row_tends Probability mixture)
variable {D₀ : E →ₗ[ℂ] ℂ} {S : Sectors F ψ R₀ n}

open Dominance (oct Squared Enough)
open Freeze (Supported With law)
open Five.Exterior.Counts (Thermodynamic Ready)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Periodic (frozenValue firstVolume)
open Selected (Model)
variable {k t k₀ : ℕ} {σ μ M : ℝ} {q : Fin n → ℝ}
variable {h : Model l r n F ψ R₀}

open InfiniteBox.Frozen (FixedRank)
variable {d₀ : ℕ}

variable {p₀ : Fin n} {X₀ : E}

open Periodic (expandAt tiled regulator tile_grows)

open Dominance (stretchCost Frame)
open Five.Exterior.Counts (stretch toll)
variable {L₀ U₀ : α → ℕ} {ρ : ℝ} {q₁ : Fin n → ℝ}

variable {H₀ : ℝ}

variable {D₁ : ℝ}

variable {z₀ z₁ : ℂ}

open Frozen (Partition)
variable {m₀ : Fin n → ℕ} {O : α → Observation 1 m} {ξ : Locations m}

theorem stretched {K η : ℝ} (a : η < ρ)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (b : Tendsto (fun i => (G i).a * L₀ i) φ atTop)
    (t : ∀ᶠ i in φ, ∀ j, number (G i) j ∈ Set.Icc (L₀ i) (U₀ i))
    (s : ∀ᶠ i in φ, (U₀ i:ℝ) / L₀ i ≤ K * Real.exp (η*((G i).a*L₀ i))) :
    Window φ G L₀ U₀ ρ := by
  have u := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (b.const_mul_atTop (sub_pos.mpr a))).const_mul K
  rw [mul_zero] at u
  refine ⟨v,b,t,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (.of_forall fun i => ?_) ?_⟩
  · unfold aspect
    positivity
  filter_upwards [s] with i y
  unfold aspect
  refine (mul_le_mul_of_nonneg_right y (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  simp only [Function.comp_apply]
  congr 2
  ring

theorem comparable {K : ℝ} (p : Domain l d₀ σ)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (b : Tendsto (fun i => (G i).a * L₀ i) φ atTop)
    (t : ∀ᶠ i in φ, ∀ j, number (G i) j ∈ Set.Icc (L₀ i) (U₀ i))
    (s : ∀ᶠ i in φ, (U₀ i:ℝ) / L₀ i ≤ K) :
    Window φ G L₀ U₀ (stretch d₀ σ) := by
  apply stretched (K:=K) (Five.Exterior.Counts.stretch_pos p.rank p.rate) v b t
  simpa only [zero_mul,Real.exp_zero,mul_one] using s

#print axioms stretched
#print axioms comparable

end YMCS.Marked.Corner.Clover
