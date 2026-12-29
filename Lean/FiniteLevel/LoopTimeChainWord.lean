import LoopTimeCorridorLimit
/-!
# Lattice histories ending with a separated clover word and freely varying earlier Wilson tape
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

namespace Chains
open Corridor

structure Delay (u : Ultrafilter Index) where
  tick : Index → ℤ
  date : ℝ≥0
  nonneg : ∀ᶠ i in (u : Filter Index), 0 ≤ tick i
  limit : Tendsto (fun i => i.2.a * (tick i:ℝ)) (u : Filter Index) (𝓝 (date:ℝ))

namespace Delay

def basic (e : (u : Filter Index) ≤ tower) (s : ℝ≥0) : Delay u :=
  ⟨fun i => ticks s i.2,s,Eventually.of_forall fun i =>
    Int.floor_nonneg.mpr (div_nonneg s.2 i.2.pos.le),
    (InfiniteBox.round_limit (s:ℝ)).comp (Bath.second.mono_left e)⟩

def add (w z : Delay u) : Delay u :=
  ⟨fun i => w.tick i + z.tick i,w.date + z.date,
    by filter_upwards [w.nonneg,z.nonneg] with i x y; exact add_nonneg x y,
    by simpa only [NNReal.coe_add,Int.cast_add,mul_add] using w.limit.add z.limit⟩

lemma at_time (w : Delay u) (C : Family) : (experiment C).At u w.tick w.date := w.limit

lemma positive (w : Delay u) (p : 0 < w.date) :
    ∀ᶠ i in (u : Filter Index), 0 < w.tick i := by
  filter_upwards [w.limit.eventually_const_lt (NNReal.coe_pos.mpr p)] with i a
  exact_mod_cast pos_of_mul_pos_right a i.2.pos.le

end Delay

structure Chain (u : Ultrafilter Index) where
  final : Local
  delay : Delay u
  pos : 0 < delay.date
  tape : Index → Tape ℤ
  valid : ∀ᶠ i in (u : Filter Index), Fits (tape i) (delay.tick i)

namespace Chain
variable (x : Chain u)

def shift (z : Delay u) : Chain u :=
  ⟨x.final,z.add x.delay,add_pos_of_nonneg_of_pos zero_le x.pos,x.tape,by
    filter_upwards [x.valid,z.nonneg] with i b q t h
    have p := b t h
    exact ⟨by dsimp only [Delay.add]; omega,p.2⟩⟩

def insert (j : ℕ) : Chain u :=
  ⟨x.final,x.delay,x.pos,fun i => (-x.delay.tick i,j)::x.tape i,by
    filter_upwards [x.valid,x.delay.positive x.pos] with i b q t h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨by dsimp;omega,by dsimp;omega⟩
    exact b _ h⟩

def fn (C : Family) (l : ℕ) (i : Index) : Obs i :=
  tr (x.delay.tick i) (read (C i) (x.tape i) * x.final.fn l i)

lemma continuous (C : Family) (l : ℕ) (i : Index) : Continuous (x.fn C l i) :=
  tr_cont _ ((read_cont _ _).mul (x.final.cont _ _))

lemma shift_fn (C : Family) (l : ℕ) (i : Index) (z : Delay u) :
    (x.shift z).fn C l i = tr (z.tick i) (x.fn C l i) := by
  rw [fn,fn,tr_tr]
  rfl

lemma insert_fn (C : Family) (l : ℕ) (i : Index) (j : ℕ) :
    (x.insert j).fn C l i = attach i (C i j) (x.fn C l i) := by
  funext U
  simp only [fn,insert,tr_mul,as_read,move,retime_cons,read_cons,attach,Pi.mul_apply,
    neg_add_cancel,Int.cast_zero,mul_assoc]

end Chain

end Chains
end Mixed

#print axioms Mixed.Chains.Delay.basic
#print axioms Mixed.Chains.Delay.add
#print axioms Mixed.Chains.Delay.at_time
#print axioms Mixed.Chains.Delay.positive
#print axioms Mixed.Chains.Chain.shift
#print axioms Mixed.Chains.Chain.insert
#print axioms Mixed.Chains.Chain.continuous
#print axioms Mixed.Chains.Chain.shift_fn
#print axioms Mixed.Chains.Chain.insert_fn

end YMCS.Torus.WilsonLoop.Time
