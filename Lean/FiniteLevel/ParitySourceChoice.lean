import JetSplitTerms
import ParityCommonSource
/-!
# A common signed law for all five readings of an edge

The marked rows come from the individual expansions. Only the unmarked
source, its parameters and its density identity are replaced.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep
open Inherited
variable {k : ℤ} {s : PairStep k} {a : Inherited s}

def HasCommon (s : PairStep k) :=
  ExactSourceWith (Combined.Axial.Common s.B s.p.t (scaleHigh s.p.s₂) k 0) s.p.s₂ s.E s.p.t s.p.c s.ε s.p.ε s.laws.a

def Inherited.Resolution.Shared (v : Resolution a) :=
  Combined.Axial.Common s.B s.p.t (scaleHigh s.p.s₂) k 0 v.G

theorem HasCommon.resolve (h : s.HasCommon) (u : Inherited s) :
    ∃ v : Resolution u, v.Shared := by
  obtain ⟨v⟩ := u.has_rows
  obtain ⟨P,C,G,ht,hw,ok,an,c,f⟩ := h
  refine ⟨⟨v.D,v.H,P,C,G,ok,v.pair,v.carry,ht,hw,an,?_⟩,c⟩
  intro y hy W
  obtain ⟨b,den⟩ := f y hy
  have e := den W
  have r : ScoreRows.Propagation.Conversion.coord (MeanSeries.unitPoint y b) =
      fun j => (y j:ℂ) := by
    funext j
    simp [ScoreRows.Propagation.Conversion.coord,MeanSeries.unitPoint,Occurrence.point]
  rw [ht,hw,r] at e
  exact e

namespace Split
variable {p : Split a}

/-- The selected representatives all use the same parameters and the
same bulk series. The two real resolutions carry the axial identities. -/
structure Terms.Shared (q : Terms p) : Prop where
  mean : q.realMean.Shared
  pair : q.realPair.Shared
  commonSource : q.realMean.G = q.realPair.G ∧ q.realMean.G = q.differenceMean.G ∧
    q.realMean.G = q.left.G ∧ q.realMean.G = q.right.G
  commonParameters : q.realMean.P = q.realPair.P ∧ q.realMean.P = q.differenceMean.P ∧
    q.realMean.P = q.left.P ∧ q.realMean.P = q.right.P

theorem choose_shared (p : Split a) (h : s.HasCommon) :
    ∃ q : Terms p, q.Shared := by
  obtain ⟨u,c⟩ := h.resolve (s.carryOne p.carry)
  obtain ⟨q⟩ := p.available
  let v := q.differenceMean
  let w := q.realPair
  let x := q.right
  let y := q.left
  exact ⟨⟨u,
    ⟨v.D,v.H,u.P,u.C,u.G,u.ok,v.pair,v.carry,u.temp,u.width,u.anchor,u.density⟩,
    ⟨w.D,w.H,u.P,u.C,u.G,u.ok,w.pair,w.carry,u.temp,u.width,u.anchor,u.density⟩,
    ⟨x.D,x.H,u.P,u.C,u.G,u.ok,x.pair,x.carry,u.temp,u.width,u.anchor,u.density⟩,
    ⟨y.D,y.H,u.P,u.C,u.G,u.ok,y.pair,y.carry,u.temp,u.width,u.anchor,u.density⟩⟩,
    c,c,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

#print axioms HasCommon.resolve
#print axioms choose_shared
end Split
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
