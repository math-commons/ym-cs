import LoopTimeRankFrame
/-!
# The three-strip placement for histories with arbitrary tracked clearances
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

open Swap (anchor coords track mixed resize)
open Padding (Together)
open BoxControl (unit)

lemma edges (i : Index) : cut i.2 (span i.1 + span i.1) =
    cut i.2 (span i.1)+1+cut i.2 (span i.1) := by
  have a : 0 < span i.1 := by unfold span;omega
  simpa only [Nat.add_sub_cancel_left] using Padding.cut_sum i.2 a
    (show span i.1 < span i.1 + span i.1 by omega)

lemma triple (i : Index) : cut i.2 (large i.1) =
    cut i.2 (span i.1)+1+(cut i.2 (span i.1)+1+cut i.2 (span i.1)) := by
  have a : 0 < span i.1 := by unfold span;omega
  have y := Padding.cut_sum i.2 a (show span i.1 < large i.1 by unfold span large;omega)
  rw [show large i.1-span i.1=span i.1+span i.1 by unfold span large;omega,edges] at y
  exact y

variable (x : Chain u) (e : (u : Filter Index) ≤ tower)
variable (prep : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)

include prep in
lemma fit_all : ∀ᶠ i in (u : Filter Index), fit (cut i.2 (span i.1)) (track x i) := by
  filter_upwards [Swap.fits x prep,prep.larger.eventually (eventually_gt_atTop 0)] with i y p v a
  have q := y v a
  have z := scale i p
  have d := width i.2 (n:=i.1) p
  exact ⟨q.1,by omega⟩

include e prep in
theorem together :
    ∀ᶠ i in (u : Filter Index), ∀ j,
      LinkRP.margin (cut i.2 (span i.1)) 2 (anchor x (thin i.2 i.1) i j) ∧
      Together (anchor x (thin i.2 i.1) i j) (anchor x (Bath.volume i) i j) := by
  filter_upwards [eventually_all.mpr (Swap.anchor_bound x e prep),
    prep.larger.eventually (eventually_gt_atTop 0)] with i p q j
  obtain ⟨v,y⟩ := p j
  have d := scale i q
  have a := triple i
  have c : ((thin i.2 i.1) 2).val =
      cut i.2 (span i.1)+1+cut i.2 (span i.1)+1 := (thirdBox i q).split
  have h : ((Bath.volume i) 2).val =
      cut i.2 (large i.1)+1+cut i.2 (large i.1)+1 := split i
  have u₁ : (↑(anchor x (thin i.2 i.1) i j 2).val:ℤ) = coords x i j 2 := by
    rw [anchor,ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have u₂ : (↑(anchor x (Bath.volume i) i j 2).val:ℤ) = coords x i j 2 := by
    rw [anchor,ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  refine ⟨?_,rfl,rfl,?_⟩
  · unfold LinkRP.margin
    omega
  exact_mod_cast u₁.trans u₂.symm


end Rank
end Mixed

#print axioms Mixed.Rank.edges
#print axioms Mixed.Rank.triple
#print axioms Mixed.Rank.fit_all
#print axioms Mixed.Rank.together

end YMCS.Torus.WilsonLoop.Time
