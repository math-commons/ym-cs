import LoopTimeMixedClover
/-!
# All reflected clover entries and a tracked shift by an exact lattice translation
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

def finite (l : ℕ) (i : Index) (F G : SiteField i → ℂ) :=
  XJ.innerRP (beta 1 i.2.a) l G F

def ticks (s : ℝ≥0) (w : Mesh 1) := ⌊(s:ℝ)/w.a⌋

def translate (s : ℝ≥0) (i : Index) (F : SiteField i → ℂ) (U : SiteField i) :=
  F (shiftBy (ticks s i.2) U)

namespace Local

lemma finite_pair (l : ℕ) (x y : Local) (i : Index) :
    finite l i (x.fn l i) (y.fn l i) = InfiniteBox.sign x.source.data *
      Bath.clover l (InfiniteBox.pair y.source.data x.source.data) (doubled y.sites x.sites) i := by
  rw [clover_read]
  unfold finite XJ.innerRP fn Torus.moment
  rw [← Shell.LocalPhase.expect_factor]
  refine congrArg (expectation (beta 1 i.2.a) (l:ℤ)) (funext fun U => ?_)
  rw [InfiniteBox.entry_star,mul_left_comm (entry ..) (InfiniteBox.sign _),Fin.prod_univ_add]
  refine congrArg (InfiniteBox.sign _ * ·) (congrArg₂ (· * ·) ?_ ?_)
  · refine prod_congr rfl fun j _ => ?_
    have e : lattice (Bath.volume i) (doubled y.sites x.sites) i.2 (Fin.castAdd x.source.count j)
        = lattice (Bath.volume i) y.sites i.2 j := by
      funext a
      simp only [lattice,doubled,Fin.append_left]
    simp only [InfiniteBox.pair,Fin.append_left]
    exact congrArg (fun z => Q i.2.a (beta 1 i.2.a) l i.2.ref (y.source.data.labels j) z U) e.symm
  refine prod_congr rfl fun j _ => ?_
  have e := InfiniteBox.mirror_lattice (Bath.volume i) y.sites x.sites i.2 j
  simp only [InfiniteBox.pair,Fin.append_right,Function.comp_apply]
  exact congrArg (fun z => Q i.2.a (beta 1 i.2.a) l i.2.ref (x.source.data.labels j) z U) e.symm

lemma converge {f : Filter Index} (a : Clovers l f) (x y : Local) :
    Tendsto (fun i => finite l i (x.fn l i) (y.fn l i)) f
      (𝓝 (InfiniteBox.kernel l y.source x.source)) := by
  simp only [finite_pair]
  exact (a (InfiniteBox.pair_inj y.source.upper x.source.upper)
    (InfiniteBox.tracks_pair y.tracks x.tracks)).const_mul _

def later (s : ℝ≥0) (x : Local) : Local where
  source := InfiniteBox.advance x.source s
  sites w j i := x.sites w j i + if i = 2 then ticks s w else 0
  tracks := by
    intro j i
    by_cases h : i = 2
    · have d := (x.tracks j i).add (InfiniteBox.round_limit (s:ℝ))
      simpa only [h,InfiniteBox.advance,InfiniteBox.move,InfiniteBox.shift,InfiniteBox.clock,
        if_true,ticks,Int.cast_add,mul_add] using d
    simpa only [h,InfiniteBox.advance,InfiniteBox.move,InfiniteBox.shift,InfiniteBox.clock,
      if_false,add_zero] using x.tracks j i

lemma later_fn (l : ℕ) (s : ℝ≥0) (x : Local) (i : Index) :
    (x.later s).fn l i = translate s i (x.fn l i) := by
  funext U
  unfold fn translate entry shiftBy
  apply prod_congr rfl
  intro j _
  have h : lattice (Bath.volume i) (x.later s).sites i.2 j =
      Rigid.addr (Plane.join 0 (ticks s i.2)) (lattice (Bath.volume i) x.sites i.2 j) := by
    change _ = lattice (Bath.volume i) x.sites i.2 j + Plane.join 0 (ticks s i.2)
    funext k
    fin_cases k <;> simp [lattice,later,Plane.join]
    · rfl
    · rfl
    · exact Int.cast_add _ _
  rw [Q,Q,Y_slide,h]
  rfl

end Local

end Mixed

#print axioms Mixed.Local.finite_pair
#print axioms Mixed.Local.converge
#print axioms Mixed.Local.later
#print axioms Mixed.Local.later_fn

end YMCS.Torus.WilsonLoop.Time
