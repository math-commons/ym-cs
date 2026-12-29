import LoopTimeCorridorRoom
/-!
# A compact reflected pair of clover words is itself a shifted clover test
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

namespace Corridor
variable {i : Index} {f g : Obs i} {d k m q : ℤ}

variable {s : ℝ≥0} {v : Local}

def Cutoff (v : Local) (s : ℝ≥0) : Prop := ∀ j, v.source.data.pos j 2 < (s:ℝ)

lemma exists_cutoff (v : Local) : ∃ s : ℝ≥0, 0 < s ∧ Cutoff v s := by
  have h : ∀ᶠ t in atTop, ∀ j, v.source.data.pos j 2 < t :=
    eventually_all.mpr fun j => eventually_gt_atTop _
  obtain ⟨t,p,g⟩ := (h.and (eventually_gt_atTop 0)).exists
  exact ⟨⟨t,g.le⟩,g,p⟩

lemma twice_sites (v : Local) : (fun w => twice (v.sites w)) =
    doubled v.sites (v.offset (-1)).sites := by
  funext w j i
  induction j using Fin.addCases with
  | left j => simp only [twice,doubled,Local.offset,Fin.append_left]
  | right j =>
    simp only [twice,doubled,Fin.append_right,Function.comp_apply,InfiniteBox.flippedIndex,
      Local.offset,reflected]
    split <;> omega

lemma twice_upper (r : 0 < s) (c : Cutoff v s) :
    InfiniteBox.Upper (InfiniteBox.move (InfiniteBox.pair v.source.data v.source.data) s) := by
  refine ⟨fun _ _ h => InfiniteBox.pair_inj v.source.upper v.source.upper
    (funext fun i => add_right_cancel (congrFun h i)),?_⟩
  intro j
  induction j using Fin.addCases with
  | left j =>
    simp only [InfiniteBox.move,InfiniteBox.shift,InfiniteBox.clock,InfiniteBox.pair,
      Fin.append_left,if_true]
    exact add_pos (v.source.upper.2 j) (NNReal.coe_pos.mpr r)
  | right j =>
    simp only [InfiniteBox.move,InfiniteBox.shift,InfiniteBox.clock,InfiniteBox.pair,
      Fin.append_right,Function.comp_apply,InfiniteBox.negateTime,if_true]
    linarith only [c j]

def doubled_test (r : 0 < s) (c : Cutoff v s) : Local where
  source := ⟨_,_,twice_upper r c⟩
  sites w := offset (ticks s w) (twice (v.sites w))
  tracks := by
    have a : InfiniteBox.Tracks (InfiniteBox.pair v.source.data v.source.data)
        (fun w => twice (v.sites w)) := by
      rw [twice_sites]
      exact InfiniteBox.tracks_pair v.tracks (v.offset (-1)).tracks
    intro j i
    by_cases h : i = 2
    · have b := (a j i).add (InfiniteBox.round_limit (s:ℝ))
      simpa only [h,InfiniteBox.move,InfiniteBox.shift,InfiniteBox.clock,if_true,
        offset,ticks,Int.cast_add,mul_add] using b
    simpa only [h,InfiniteBox.move,InfiniteBox.shift,InfiniteBox.clock,if_false,
      offset,add_zero] using a j i

lemma double_entry (r : 0 < s) (c : Cutoff v s) (l : ℕ) (i : Index) :
    tr (ticks s i.2) (twin (v.fn l i)) =
      InfiniteBox.sign v.source.data • (doubled_test r c).fn l i := by
  change tr _ (twin (look l i v.source.data (v.sites i.2))) = _
  rw [look_twin,tr_smul,look_tr]
  rfl

end Corridor
end Mixed

#print axioms Mixed.Corridor.exists_cutoff
#print axioms Mixed.Corridor.twice_sites
#print axioms Mixed.Corridor.twice_upper
#print axioms Mixed.Corridor.doubled_test
#print axioms Mixed.Corridor.double_entry

end YMCS.Torus.WilsonLoop.Time
