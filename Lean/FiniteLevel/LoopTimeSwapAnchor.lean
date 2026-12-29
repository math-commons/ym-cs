import LoopTimeSwapCost
/-!
# A common placement of arbitrary Wilson tapes and tracked clovers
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

variable (x : Chain u)

def track (i : Index) := move (x.delay.tick i) (x.tape i)
def coords (i : Index) := Corridor.offset (x.delay.tick i) (x.final.sites i.2)
def anchor (N : Shape) (i : Index) : Fin x.final.source.count → Site N := fun j k => coords x i j k

def onBrief (i : Index) (p : 0 < i.1) (l : ℕ) (D : ℕ → Spatial (Rectangle.brief i p).shape) :=
  Rectangle.tr (i:=Rectangle.brief i p) (x.delay.tick i)
    (read D (x.tape i) * Rectangle.evaluate x.final l (Rectangle.brief i p))

lemma chain_on_cube (C : Family) (l : ℕ) (i : Index) :
    x.fn C l i = mixed (C i) (track x i) i.2 l x.final.source.data (anchor x (Bath.volume i) i) := by
  have y : x.final.fn l i = Corridor.look l i x.final.source.data (x.final.sites i.2) := rfl
  rw [Chain.fn,y,Corridor.tr_mul,Corridor.as_read,Corridor.look_tr]
  rfl

lemma chain_on_brief (i : Index) (p : 0 < i.1) (l : ℕ) (D : ℕ → Spatial (Rectangle.brief i p).shape) :
    onBrief x i p l D =
      mixed D (track x i) i.2 l x.final.source.data (anchor x (short i.2 i.1) i) := by
  rw [onBrief,Rectangle.evaluate,Rectangle.tr_mul,Rectangle.as_read,Rectangle.look_tr]
  rfl

variable (e : (u : Filter Index) ≤ tower) (prep : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)

include prep in
lemma fits : ∀ᶠ i in (u : Filter Index), fit (cut i.2 (3*i.1)) (track x i) := by
  filter_upwards [x.valid,Rectangle.reaches prep x.delay.limit,
    prep.larger.eventually (eventually_gt_atTop 0)] with i d q p y w
  obtain ⟨v,z,rfl⟩ := List.mem_map.mp w
  have j := d v z
  have g := width i.2 (n:=i.1) p
  change 0 ≤ v.1 + x.delay.tick i ∧ v.1 + x.delay.tick i ≤ _
  omega

include prep e in
lemma anchor_bound (j : Fin x.final.source.count) :
    ∀ᶠ i in (u : Filter Index), 1 < coords x i j 2 ∧ coords x i j 2 + 4 < i.1 * Bath.step i.2 := by
  let c := x.final.source.data.pos j 2 + (x.delay.date:ℝ)
  have p : 0 < c := add_pos (x.final.source.upper.2 j) (NNReal.coe_pos.mpr x.pos)
  have y : Tendsto (fun i => i.2.a * (coords x i j 2:ℝ)) (u : Filter Index) (𝓝 c) := by
    simpa only [coords,Corridor.offset,if_true,Int.cast_add,mul_add,Function.comp_def,c]
      using ((x.final.tracks j 2).comp (Bath.second.mono_left e)).add x.delay.limit
  have v := prep.finer.mul_const 1
  rw [zero_mul] at v
  have t : Tendsto (fun i => i.2.a * ((coords x i j 2 + 4:ℤ):ℝ))
      (u : Filter Index) (𝓝 (c + 0*4)) := by
    simpa only [Int.cast_add,Int.cast_ofNat,mul_add] using y.add (prep.finer.mul_const 4)
  filter_upwards [v.eventually_lt y p,Rectangle.reaches prep t] with i a g
  exact ⟨by exact_mod_cast (mul_lt_mul_iff_right₀ i.2.pos).mp a,g⟩

end Swap
end Mixed

#print axioms Mixed.Swap.chain_on_cube
#print axioms Mixed.Swap.chain_on_brief
#print axioms Mixed.Swap.fits
#print axioms Mixed.Swap.anchor_bound

end YMCS.Torus.WilsonLoop.Time
