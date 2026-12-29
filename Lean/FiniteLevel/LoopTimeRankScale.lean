import LoopTimeRankCut
/-!
# Thermal normalization on physical periods six n plus two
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

def oneFee (F₀ : Period → ℝ) (n : ℕ) :=
  Padding.bill F₀ (large n) (large n) (span n) (span n + span n)
def twoFee (F₀ : Period → ℝ) (n : ℕ) :=
  Padding.bill F₀ (large n) (large n) (span n) (large n)
def error (F₀ : Period → ℝ) (n : ℕ) := rankFactor F₀ (large n) (span n)

def normalized (F₀ : Period → ℝ) (z : ℝ) (n : ℕ) (t : ℝ) :=
  LimitRank.Z (Stress.rect F₀) z t (BoxControl.length (large n)) (BoxControl.length (large n))

lemma thermal_window (a : Fast (Stress.rect F₀) z d (pref d) μ) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (2*(n:ℝ)) (8*(n:ℝ)),
      |normalized F₀ z n t - d| ≤ pref d * exp (-μ*(2*(n:ℝ))) := by
  have y : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  filter_upwards [y.eventually (a 4), eventually_ge_atTop 1] with n b p
  have w : (1:ℝ) ≤ n := by exact_mod_cast p
  have h : BoxControl.length (large n) ∈ Set.Icc (2*(n:ℝ)) (4*(2*(n:ℝ))) := by
    unfold BoxControl.length large;push_cast;constructor <;> linarith
  exact fun t u => b t ⟨u.1,by linarith [u.2]⟩ _ h _ h

lemma convergent (a : Fast (Stress.rect F₀) z d (pref d) μ) (v : 0 < μ)
    (k : ℕ → ℕ) (q : ∀ n, span n ≤ k n) (g : ∀ n, k n ≤ large n) :
    Tendsto (fun n => normalized F₀ z n (BoxControl.length (k n))) atTop (𝓝 (d:ℝ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (vanishes d v)
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [thermal_window a,eventually_ge_atTop 1] with n h p
  rw [Real.dist_eq]
  apply h
  have u : (↑(span n) : ℝ) ≤ ↑(k n) := by exact_mod_cast q n
  have y : (↑(k n) : ℝ) ≤ ↑(large n) := by exact_mod_cast g n
  have w : (1:ℝ) ≤ n := by exact_mod_cast p
  unfold BoxControl.length
  unfold span at u
  unfold large at y
  push_cast at u y ⊢
  constructor <;> linarith

end Rank
end Mixed

#print axioms Mixed.Rank.thermal_window
#print axioms Mixed.Rank.convergent

end YMCS.Torus.WilsonLoop.Time
