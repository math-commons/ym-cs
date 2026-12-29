import LoopTimeRankInterpolation
/-!
# Any family larger than the square of the thermal rank is dependent modulo excited states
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

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rank
open BoxControl (cut full arm)
open InfiniteBox (periods large sheet)
open Chains (Chain Delay)
variable {m n r d : ℕ}

variable (e : (u : Filter Index) ≤ tower)
    (b : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)
variable (law : Law l μ u C Q₀ S)
variable [CompleteSpace E] {R : Chains.Kernel l u C} {ω : Chain u → E}
variable (A : Chains.System R ω) (W : Fin m → Chain u)

open CommonTime Five.Exterior.LimitRank
variable (s : Scalar l r)
variable {F₀ : Period → ℝ} {z₀ : ℝ}
variable (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z₀ d (pref d) μ)
    (p : 0 < d) (v : 0 < μ)

omit [CompleteSpace E] in
lemma kills (D : Flow E) (v : 0 < μ) {x : E} {B : ℝ}
    (h : ∀ j : ℕ, ‖D.T (j+1/3) x‖^2 ≤ B * Real.exp (-(μ/2))^(2*j)) :
    excited D x := by
  intro y q
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith : -(μ/2) < 0))).comp
      (tendsto_atTop_mono (fun j => show id j ≤ 2*j by unfold id;omega) tendsto_id)
  have g := (t.const_mul B).const_mul (‖y‖^2)
  rw [mul_zero,mul_zero] at g
  have d : ‖⟪y,x⟫_ℂ‖^2 ≤ 0 := by
    apply ge_of_tendsto g
    filter_upwards with j
    have z := D.symm (j+1/3) y x
    rw [q] at z
    rw [z]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (h j) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm d (sq_nonneg _)))

include e b law A s f a p v in
theorem dependent (q : d^2 < m) :
    ∃ z : Fin m → ℂ, ‖z‖ = 1 ∧ excited (A.flow e law) (∑ i, z i • ω (W i)) := by
  obtain ⟨Z,z,k,h,t⟩ := suppress s e b C W f a p v q
  obtain ⟨B,y⟩ := interpolate e b law A W h t
  exact ⟨z,k,kills _ v y⟩

end Rank
end Mixed

#print axioms Mixed.Rank.kills
#print axioms Mixed.Rank.dependent

end YMCS.Torus.WilsonLoop.Time
