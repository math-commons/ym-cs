import LoopTimeMixedLocal
/-!
# Positive-delay Wilson histories in the open front of the link-reflection form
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

structure Wire where
  x : History
  delay : ℝ≥0
  pos : 0 < delay
  atMesh : Mesh 1 → ℤ
  tracks : Tendsto (fun w => w.a * (atMesh w:ℝ)) BoxControl.fine (𝓝 (delay:ℝ))

namespace Wire
variable (w y : Wire)

def basic (x : History) (t : ℝ≥0) (p : 0 < t) : Wire :=
  ⟨x,t,p,ticks t,InfiniteBox.round_limit _⟩

def later (s : ℝ≥0) : Wire where
  x := w.x
  delay := s+w.delay
  pos := add_pos_of_nonneg_of_pos zero_le w.pos
  atMesh q := w.atMesh q + ticks s q
  tracks := by
    have a := w.tracks.add (InfiniteBox.round_limit (s:ℝ))
    rw [NNReal.coe_add,add_comm (s:ℝ)]
    simpa only [Int.cast_add,mul_add,ticks] using a

def story := History.later w.delay w.x

def film (C : Family) (i : Index) : Tape ℤ :=
  move (w.atMesh i.2) (retime ((experiment C).symClock i) w.x.word)

def fn (C : Family) (i : Index) : SiteField i → ℂ := read (C i) (w.film C i)

lemma clock (C : Family) : (experiment C).At tower (fun i => w.atMesh i.2) w.delay :=
  w.tracks.comp second

lemma later_fn (s : ℝ≥0) (C : Family) (i : Index) :
    (w.later s).fn C i = translate s i (w.fn C i) := by
  funext U
  simp only [fn,film,later,translate,← read_move,move_move]

lemma early {f : Filter Index} (e : f ≤ tower) (h : (experiment C).Grows f) :
    ∀ᶠ i in f, XJ.Early (split i) (w.fn C i) := by
  let p (i : Index) (t : ℝ) := (experiment C).symClock i t + w.atMesh i.2
  have a : (experiment C).At f (fun i => w.atMesh i.2) w.delay :=
    Tendsto.mono_left (w.clock C) e
  have b : (experiment C).Forward f p w.x.word := by
    intro z u
    exact ⟨_,add_pos_of_nonneg_of_pos (w.x.forward z u) (NNReal.coe_pos.mpr w.pos),
      (h.odd_at _).add a⟩
  filter_upwards [b.room h (Grid.at_zero _ _)] with i g
  have d : Front (Bath.volume i) (w.film C i) := by
    have y := g 0 (by simp)
    rw [move_zero] at y
    rw [film,move,retime_retime]
    exact y
  exact ⟨read_cont ..,read_fill _ (split i) d⟩

lemma finite_pair (C : Family) (l : ℕ) (i : Index) :
    finite l i (w.fn C i) (y.fn C i) =
      Time.pair (beta 1 i.2.a) l (C i) (retime ((experiment C).symClock i) w.x.word)
        (move (w.atMesh i.2 + (y.atMesh i.2+1))
          (retime ((experiment C).symClock i) y.x.word)) := by
  rw [finite,fn,fn,linked_entry,film,film,move_move,pair_move]

lemma converge (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S) :
    Tendsto (fun i => finite l i (w.fn C i) (y.fn C i)) u
      (𝓝 (overlap S w.story y.story)) := by
  have d : (experiment C).At u (fun _ => 1) 0 := by
    simpa only [Grid.At,Int.cast_one,mul_one] using a.timed.grows.fine
  have b : (experiment C).At u (fun i => w.atMesh i.2) w.delay :=
    Tendsto.mono_left (w.clock C) e
  have c : (experiment C).At u (fun i => y.atMesh i.2) y.delay :=
    Tendsto.mono_left (y.clock C) e
  have t := b.add (c.add d)
  rw [add_zero,← NNReal.coe_add] at t
  simp only [finite_pair,story,a.timed.euclidean.balanced]
  exact a.timed.splice w.x y.x (add_pos w.pos y.pos) t

end Wire

end Mixed

#print axioms Mixed.Wire.later
#print axioms Mixed.Wire.clock
#print axioms Mixed.Wire.later_fn
#print axioms Mixed.Wire.early
#print axioms Mixed.Wire.finite_pair
#print axioms Mixed.Wire.converge

end YMCS.Torus.WilsonLoop.Time
