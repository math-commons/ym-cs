import ParityDriftSplit
import ParityRootJet
import ParitySignJet
import ParityCrossPass
/-!
# The full phase remains quadratic, and its mixed cutoff moment is radial
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {ι : Type} [Fintype ι] {r : ℝ}
local notation "Noise" => PiLp 2 (fun _ : ι => T)

theorem linear_zero (hr : 0 < r) (f : Noise →L[ℝ] ℝ) :
    (∫ x, f (WithLp.toLp 2 x) ∂product ι r) = 0 := by
  let a := (InnerProductSpace.toDual ℝ Noise).symm f
  have p := mean_zero hr (weights a)
  rw [← packed] at p
  simpa only [a,InnerProductSpace.toDual_symm_apply] using p

#print axioms linear_zero
end YMCS.Torus.WilsonLoop.Marked.Ball
end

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

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation Retained
namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ)
    (u : AngleSlot v.w.M → ℝ)
    {f g : v.first.Tangent → ℝ}
open Phase YMCS.Curvature.Jet.Response
variable (a : Reference v.first) (m : v.first.Response)
    (b : Paired a m α) (y : RealBond v.first)
    (q : (v.w.splitTests v.d a y).Terms) (shared : q.Shared)
    (F : Account v.first) (h : Phase.Tracks F v.w.J m) (e : m.Quadratic) (i : Fin 2)

theorem correction_quad : QuadPoly F.jetSum := by
  apply QuadPoly.sum _ (fun j A => (Retained.jet (F.field j) A).im)
  intro j
  have a₀ := F.localCost j
  obtain ⟨c,D,_,t⟩ := a₀.rated (r.threshold_floor.trans v.w.start)
  simp_rw [jet_eq (has_gate (v.w.step v.d).move).pos p.room.live
    (chart_small p).le a₀.fixed t]
  exact RootJet.quad D (directionMap p.t)

include e in
theorem actual_quad : QuadPoly (F.actual m) :=
  ⟨m.h.add (v.correction_quad F).1,e.h.add (v.correction_quad F).2⟩

theorem mixed_cutoff (c : QuadPoly f) (d : QuadPoly g) :
    let K := (v.edgeOf ht (v.form T)).K
    let s := v.w.step v.d
    mixedIntegral (s:=s) T u f g =
      Ball.factor v.radius * (K.pair f g (coarse s u) - K.pair f g 0) := by
  let L := YMCS.Curvature.Block.Route.lowMap v.w.D
  let H := YMCS.Curvature.Block.Route.highMap (v.form T)
  let s := v.w.step v.d
  let A := L (coarse s u)
  let j := (crossLinear c.1 c.2 A).comp H
  have z : (∫ Y, crossed (s:=s) T u f Y ∂Flow.cutLaw s) = 0 := by
    unfold crossed
    simp only [s,v.high_match]
    exact Ball.linear_zero (div_pos p.room.scale v.w.he) j
  refine Eq.trans ?_ (v.cutoff_formula T ht u c.1 c.2 d.1 d.2)
  rw [cutoffPair,cov,z,zero_mul,sub_zero]
  rfl

#print axioms correction_quad
#print axioms actual_quad
#print axioms mixed_cutoff
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
