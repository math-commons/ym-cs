import LoopTimeRankSlack
/-!
# Common finite-rate control of both thermal factors along the tower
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

open Padding (chargeRank reserve toll)
def toll₁ (l : ℕ) (i : Index) :=
  toll l (large i.1) (large i.1) (span i.1) (span i.1 + span i.1) i.2
def toll₂ (l : ℕ) (i : Index) :=
  toll l (large i.1) (large i.1) (span i.1) (large i.1) i.2
def price (l : ℕ) (i : Index) :=
  LengthChange.price (beta 1 i.2.a) l (BoxControl.full i.2 (large i.1))
    (BoxControl.full i.2 (large i.1)) (cut i.2 (span i.1)) (cut i.2 (span i.1+span i.1))

def room (l m : ℕ) (δ : ℝ) (i : Index) := reserve m δ (toll₁ l i) (price l i)
def leak (l m : ℕ) (δ : ℝ) (i : Index) := chargeRank m δ (toll₁ l i) (toll₂ l i) (price l i)

variable (g : Replicas.Profile l F₀)
include g

lemma limit₁ (n : ℕ) :
    Tendsto (fun w => toll₁ l (n,w)) BoxControl.fine (𝓝 (oneFee F₀ n)) :=
  Padding.toll_limit (a:=large n) (b:=large n) (c:=span n) (d:=span n+span n) g (by unfold large;omega) (by unfold large;omega)
    (by unfold span;omega) (by unfold span;omega)

lemma limit₂ (n : ℕ) :
    Tendsto (fun w => toll₂ l (n,w)) BoxControl.fine (𝓝 (twoFee F₀ n)) :=
  Padding.toll_limit (a:=large n) (b:=large n) (c:=span n) (d:=large n) g (by unfold large;omega) (by unfold large;omega)
    (by unfold span;omega) (by unfold span large;omega)

lemma price_limit (n : ℕ) :
    Tendsto (fun w => price l (n,w)) BoxControl.fine (𝓝 (error F₀ n)) :=
  InfiniteBox.rank_factor_limit (a:=large n) (c:=span n) g (by unfold large;omega) (by unfold span;omega)

lemma room_limit (m n : ℕ) (δ : ℝ) :
    Tendsto (fun w => room l m δ (n,w)) BoxControl.fine (𝓝 (roomRank m δ F₀ n)) :=
  ((tendsto_const_nhds (x:=(m:ℝ))).sub
    ((((limit₁ g n).mul ((price_limit g n).const_add 1)).pow 2).const_mul (1+δ))).const_mul δ

lemma leak_limit (m n : ℕ) (δ : ℝ) :
    Tendsto (fun w => leak l m δ (n,w)) BoxControl.fine (𝓝 (leakRank m δ F₀ n)) :=
  (((limit₁ g n).mul (limit₂ g n)).const_mul ((m:ℝ)*(1+δ)*2)).mul
    (((price_limit g n).const_add 2).mul (price_limit g n))

theorem on_tower (a : Fast (Stress.rect F₀) z d (pref d) μ) (v : 0 < μ) (p : 0 < d)
    (q : d^2 < m) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ᶠ i in tower, δ/4 < room l m δ i) ∧
      Tendsto (fun i => timeWeight (μ/2) i.1 * leak l m δ i) tower (𝓝 0) := by
  obtain ⟨δ,s,b,t⟩ := rank_slack a v p q
  refine ⟨δ,s,eventually_curry_iff.mpr ?_,iter_limit ?_ t⟩
  · filter_upwards [b] with n h
    exact (room_limit g m n δ).eventually_const_lt h
  exact Eventually.of_forall fun n => (leak_limit g m n δ).const_mul _

end Rank
end Mixed

#print axioms Mixed.Rank.limit₁
#print axioms Mixed.Rank.limit₂
#print axioms Mixed.Rank.price_limit
#print axioms Mixed.Rank.room_limit
#print axioms Mixed.Rank.leak_limit
#print axioms Mixed.Rank.on_tower

end YMCS.Torus.WilsonLoop.Time
