import ElementaryBare

/-!
# A fixed marked test on the first cube for any prescribed split thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.Elementary
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}
variable {μ z : ℝ}

open YMCS.Five.Exterior.Slab.Band

open FiniteRead (charge deficit deficit_limit threshold threshold_limit threshold_pos strict_small
  square_of_start splitCharge LimitsAt countOn Prescribed)
variable {E₀ : Mesh 1 → ℝ}

structure SplitTest (l d n : ℕ) (J ε : ℝ) : Prop where
  rank : 2 ≤ d
  size : 0 < n
  growth : 1 ≤ J
  overhead : 129*(d:ℝ)/128 ≤ J^8
  pos : 0 < ε
  small : 32*J^3*ε ≤ 1
  start : Measured l n (splitCharge J*ε) (countOn l d n (2*n) (2*n)) (ε^2)
  floors : ∀ k : ℕ, LimitsAt l d (2^k*n) (toleranceAt J ε k ^ 2/64)

lemma model_cost (f : Replicas.Profile l Z₀) (d : ℕ) (p : 0 < n) :
    Tendsto (countOn l d n (2*n) (2*n)) BoxControl.fine
      (𝓝 (mainCost (Stress.rect Z₀) d (unitSize n))) := by
  have a := FiniteRead.count_limit f d p (by positivity : 0 < 2*n) (by positivity : 0 < 2*n)
  rw [size_double] at a
  exact a

lemma SplitTest.stair (f : Replicas.Profile l Z₀) (v : SplitTest l d n J ε) :
    Stair (Stress.rect Z₀) d (unitSize n) J ε := by
  obtain ⟨p,_⟩ := v.start.pass (model_cost f d v.size)
  have i := v.size
  refine ⟨v.rank,by unfold unitSize;positivity,v.growth,v.overhead,v.pos,v.small,p,?_⟩
  intro k
  rw [← FiniteRead.unit_side]
  exact (v.floors k).sides f (by positivity)

theorem SplitTest.gives (v : SplitTest l d n J ε) :
    (∃ α, Ranked l d α) ∧ Survives l := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨q,f⟩ := Stress.relative_data a
  have t := v.stair f
  obtain ⟨α,h⟩ := t.raw.chain.clovers a
  have s := ranked_scalar h
  refine ⟨⟨α,h⟩,(v.start.pass (model_cost f d v.size)).2.survives s ?_⟩
  intro P H b y
  exact (y.split_bound f b s q.trace t).trans_eq (by ring)

#print axioms model_cost
#print axioms SplitTest.stair
#print axioms SplitTest.gives

end YMCS.Marked.InfiniteBox.Elementary
