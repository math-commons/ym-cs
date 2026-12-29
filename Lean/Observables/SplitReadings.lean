import SplitRank

/-!
# One set of marked products with two unmarked comparisons at every scale
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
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

structure SplitBudget (l d n : ℕ) (J ε : ℝ) : Prop where
  rank : 2 ≤ d
  size : 0 < n
  growth : 1 ≤ J
  overhead : 129*(d:ℝ)/128 ≤ J^8
  pos : 0 < ε
  small : 32*J^3*ε ≤ 1
  start : SplitPass l d n J ε
  floors : ∀ k : ℕ, LimitsAt l d (2^k*n) (toleranceAt J ε k ^ 2/64)

lemma SplitBudget.stair (f : Replicas.Profile l Z₀) (v : SplitBudget l d n J ε) :
    Stair (Stress.rect Z₀) d (unitSize n) J ε := by
  obtain ⟨p,_⟩ := v.start.limit f
  have i := v.size
  refine ⟨v.rank,by unfold unitSize;positivity,v.growth,v.overhead,v.pos,v.small,p,?_⟩
  intro k
  rw [← unit_side]
  exact (v.floors k).sides f (by positivity)

theorem SplitBudget.nontrivial (v : SplitBudget l d n J ε) :
    (∃ α, Ranked l d α) ∧ Survives l := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨q,f⟩ := Stress.relative_data a
  have s := v.stair f
  obtain ⟨α,h⟩ := s.raw.chain.clovers a
  exact ⟨⟨α,h⟩,(v.start.limit f).2.survives f (ranked_scalar h) q.trace s⟩

#print axioms SplitBudget.stair
#print axioms SplitBudget.nontrivial

end YMCS.Marked.InfiniteBox.FiniteRead
