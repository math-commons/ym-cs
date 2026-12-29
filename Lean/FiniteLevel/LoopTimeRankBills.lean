import LoopTimeRankScale
/-!
# Ratios and the exponentially small error on the matched cubes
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

open Five.Exterior
open Five.Exterior.LimitRank (Fast pref)
open InfiniteBox (rankFactor vanishes timeWeight)
open BoxControl (length)
open Real
variable {F₀ : Period → ℝ} {z δ : ℝ}

lemma bills (a : Fast (Stress.rect F₀) z d (pref d) μ) (v : 0 < μ) (p : 0 < d) :
    Tendsto (oneFee F₀) atTop (𝓝 (d:ℝ)) ∧ Tendsto (twoFee F₀) atTop (𝓝 (d:ℝ)) := by
  have A := convergent a v span (fun _ => le_rfl) (fun n => by unfold span large;omega)
  have B := convergent a v (fun n => span n + span n)
    (fun _ => by omega) (fun _ => by unfold span large;omega)
  have D := convergent a v large (fun _ => by unfold span large;omega) (fun _ => le_rfl)
  have u₁ : (d:ℝ) ≠ 0 := by positivity
  have h := (A.mul A).div B u₁
  have j := (A.mul B).div D u₁
  rw [mul_div_cancel_right₀ _ u₁] at h j
  constructor
  · refine h.congr fun n => ?_
    rw [oneFee,Padding.bill_ratio _ _ _ (by omega) z,
      show span n+span n-span n=span n by omega]
    rfl
  refine j.congr fun n => ?_
  rw [twoFee,Padding.bill_ratio _ _ _ (by unfold span large;omega) z,
    show large n-span n=span n+span n by unfold span large;omega]
  rfl

lemma small (a : Fast (Stress.rect F₀) z d (pref d) μ) (v : 0 < μ) (p : 0 < d) :
    ∀ᶠ n : ℕ in atTop, |error F₀ n| ≤ 16*(pref d * exp (-μ*(2*(n:ℝ)))) := by
  filter_upwards [thermal_window a,(vanishes d v).eventually
    (gt_mem_nhds (by positivity : 0 < (d:ℝ)/2)), eventually_ge_atTop 1] with n h q y
  have w : (1:ℝ) ≤ n := by exact_mod_cast y
  rw [error,rankFactor,BoxControl.ratio_identity _ _ _ _ _ z]
  apply BoxControl.ratio (by exact_mod_cast p : (1:ℝ) ≤ d) q.le
  all_goals apply h; unfold BoxControl.length span;push_cast;constructor <;> linarith

end Rank
end Mixed

#print axioms Mixed.Rank.bills
#print axioms Mixed.Rank.small

end YMCS.Torus.WilsonLoop.Time
