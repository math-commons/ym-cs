import LoopTimeSwapAnchor
/-!
# One anchor lies in the interiors of both temporal strips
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

namespace Swap
open LengthChange (Port rect)
open BoxControl (cut)
open InfiniteBox (large)
open Padding (Together)
open Chains (Chain Delay)
variable {a b r s t n m : ℕ}

variable (x : Chain u) (e : (u : Filter Index) ≤ tower)
variable (prep : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)

include e prep in
theorem together :
    ∀ᶠ i in (u : Filter Index), ∀ j,
      LinkRP.margin (cut i.2 (3*i.1)) 2 (anchor x (short i.2 i.1) i j) ∧
      Together (anchor x (short i.2 i.1) i j) (anchor x (Bath.volume i) i j) := by
  filter_upwards [eventually_all.mpr (anchor_bound x e prep),
    prep.larger.eventually (eventually_gt_atTop 0)] with i p q j
  obtain ⟨v,y⟩ := p j
  have d := width i.2 (n:=i.1) q
  have a := cut_size i.2 (n:=i.1) q
  have c : ((short i.2 i.1) 2).val =
      cut i.2 (3*i.1)+1+cut i.2 (3*i.1)+1 := (Rectangle.brief i q).split
  have h : ((Bath.volume i) 2).val =
      cut i.2 (large i.1)+1+cut i.2 (large i.1)+1 := split i
  have u₁ : (↑(anchor x (short i.2 i.1) i j 2).val:ℤ) = coords x i j 2 := by
    rw [anchor,ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have u₂ : (↑(anchor x (Bath.volume i) i j 2).val:ℤ) = coords x i j 2 := by
    rw [anchor,ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  refine ⟨?_,rfl,rfl,?_⟩
  · unfold LinkRP.margin
    omega
  exact_mod_cast u₁.trans u₂.symm

end Swap
end Mixed

#print axioms Mixed.Swap.together

end YMCS.Torus.WilsonLoop.Time
