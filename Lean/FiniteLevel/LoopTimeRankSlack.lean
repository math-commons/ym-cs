import LoopTimeRankBills
/-!
# Dimension slack at rank d squared on the common Wilson schedule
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

open Padding (chargeRank reserve)

lemma weighted_small (a : Fast (Stress.rect F₀) z d (pref d) μ) (v : 0 < μ) (p : 0 < d) :
    Tendsto (error F₀) atTop (𝓝 0) ∧
    Tendsto (fun n => timeWeight (μ/2) n * error F₀ n) atTop (𝓝 0) := by
  have h (t : ℝ) (u : 0 < t) := (vanishes d u).const_mul 16
  simp only [mul_zero] at h
  constructor
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h μ v) (.of_forall fun _ => abs_nonneg _) (small a v p)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h (μ/2) (by positivity)) (.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [small a v p] with n y
  rw [Function.comp_apply,abs_mul,timeWeight,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left y (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,mul_left_comm (exp _) (pref d),← exp_add]
  congr 3
  ring

def roomRank (m : ℕ) (δ : ℝ) (F₀ : Period → ℝ) (n : ℕ) :=
  reserve m δ (oneFee F₀ n) (error F₀ n)

def leakRank (m : ℕ) (δ : ℝ) (F₀ : Period → ℝ) (n : ℕ) :=
  chargeRank m δ (oneFee F₀ n) (twoFee F₀ n) (error F₀ n)

lemma rank_slack (a : Fast (Stress.rect F₀) z d (pref d) μ) (v : 0 < μ) (p : 0 < d)
    (q : d^2 < m) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ᶠ n in atTop, δ/4 < roomRank m δ F₀ n) ∧
      Tendsto (fun n => timeWeight (μ/2) n * leakRank m δ F₀ n) atTop (𝓝 0) := by
  let u := (d:ℝ)^2
  have y : 0 < u := by unfold u;positivity
  let δ := 1/(2*u)
  have g : 0 < δ := by unfold δ;positivity
  have b : u+1 ≤ (m:ℝ) := by unfold u;exact_mod_cast q
  have j : δ*(m-(1+δ)*((d:ℝ)*(1+0))^2) > δ/4 := by
    have e : δ*u=1/2 := by unfold δ;field_simp
    simp only [add_zero,mul_one]
    change δ*(m-(1+δ)*u)>δ/4
    nlinarith [mul_le_mul_of_nonneg_left b g.le,congrArg (δ * ·) e]
  obtain ⟨h,k⟩ := bills a v p
  obtain ⟨i,r⟩ := weighted_small a v p
  have o := (((tendsto_const_nhds (x:=(m:ℝ))).sub
    (((h.mul (i.const_add 1)).pow 2).const_mul (1+δ))).const_mul δ)
  refine ⟨δ,g,o.eventually (lt_mem_nhds j),?_⟩
  have t := (((h.mul k).const_mul ((m:ℝ)*(1+δ)*2)).mul ((i.const_add 2).mul r))
  rw [mul_zero,mul_zero] at t
  refine t.congr fun n => ?_
  unfold leakRank chargeRank
  ring


end Rank
end Mixed

#print axioms Mixed.Rank.weighted_small
#print axioms Mixed.Rank.rank_slack

end YMCS.Torus.WilsonLoop.Time
