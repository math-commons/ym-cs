import LoopTimeDamped
/-!
# Squared-generator bounds on positive-time translates imply the form bound
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

open CommonTime
variable {μ : ℝ}

lemma rayleigh_to_square {x y : E} (p : 0 ≤ μ) (h : μ * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re) :
    μ^2 * ‖x‖^2 ≤ ‖y‖^2 := by
  rcases (norm_nonneg x).eq_or_lt with e|e
  · simp [← e]
  have d := h.trans (re_inner_le_norm (𝕜:=ℂ) x y)
  rw [sq,← mul_assoc,mul_comm ‖x‖ ‖y‖] at d
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_iff_left₀ e).mp d) _

def Squared (μ : ℝ) (x y : E) : Prop :=
  ∀ t : ℝ≥0, 0 < t → μ^2 * ‖A.T t x‖^2 ≤ ‖A.T t y‖^2

variable [CompleteSpace E] {x y : support A}

lemma damped_mono (h : energyGraph (reduced A) x y) (u : Squared (reduced A) μ x y) :
    MonotoneOn (damped (reduced A) μ x y) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (damped_continuous A μ x y).continuousOn
  · intro t p
    rw [interior_Ici] at p
    exact (damped_derivative A μ h p).differentiableAt.differentiableWithinAt
  intro t p
  rw [interior_Ici,Set.mem_Ioi] at p
  rw [(damped_derivative A μ h p).deriv]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (u _ (Real.toNNReal_pos.mpr p)))

theorem square_to_rayleigh (p : 0 < μ) (h : energyGraph (reduced A) x y)
    (u : Squared (reduced A) μ x y) : μ * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re := by
  rw [← sub_nonpos,← damped_zero (reduced A)]
  have t : Tendsto (fun s : ℝ => Real.exp ((-2*μ) * s) * (μ * ‖x‖^2)) atTop (𝓝 0) := by
    have d : Tendsto (fun s : ℝ => (-2*μ) * s) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa only [Function.comp_def,zero_mul] using
      (Real.tendsto_exp_atBot.comp d).mul_const (μ * ‖x‖^2)
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s e
  exact (damped_mono A h u Set.self_mem_Ici e e).trans (damped_bdd A p.le h s)

theorem gap_iff_squared (p : 0 < μ) : Gap (reduced A) μ ↔
    ∀ x y, energyGraph (reduced A) x y → excited (reduced A) x →
      μ^2 * ‖x‖^2 ≤ ‖y‖^2 := by
  rw [gap_iff_coercive]
  refine ⟨fun g _ _ h b => rayleigh_to_square p.le (g _ _ h b),fun u x y h b => ?_⟩
  refine square_to_rayleigh A p h fun t _ => u _ _ (graph_shift _ h t) ?_
  intro w s
  rw [← (reduced A).symm,s t]
  exact b _ s

end Transfer

#print axioms Transfer.rayleigh_to_square
#print axioms Transfer.damped_mono
#print axioms Transfer.square_to_rayleigh
#print axioms Transfer.gap_iff_squared

end YMCS.Torus.WilsonLoop.Time
