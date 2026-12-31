import ParityMomentFormula
/-!
# Removing the conditioning leaves the exact Schur difference of third cumulants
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
    (F : Account v.first) (tracks : Phase.Tracks F v.w.J m) (e : m.Quadratic) (i : Fin 2)
open YMCS.Degrees YMCS.SeriesGradient
open PairStep.Inherited.Resolution


open YMCS.Curvature
variable (hu : Propagation.Box u)

local instance cutMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance cutBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩
open YMCS.Conditioned

variable {h : v.first.Tangent → ℝ}

def freeInsertion (f g h : v.first.Tangent → ℝ) :=
  let s := v.w.step v.d
  cov (YMCS.Conditioned.full (Free l v.w.M) Colour.Triple) (v.highDifference T f) (fun Y =>
    crossed (s:=s) T u g Y * crossed (s:=s) T u h Y)

theorem free_insertion (b : QuadPoly h) (d : QuadPoly f) (r : QuadPoly g) :
    let H := YMCS.Curvature.Block.Route.highMap (v.form T)
    let A := localLow (v.w.step v.d) u
    v.freeInsertion T u h f g = (Average.pushed H 0).insertion h f g A := by
  let H := YMCS.Curvature.Block.Route.highMap (v.form T)
  let A := localLow (v.w.step v.d) u
  let μ : Average v.first.Tangent := Average.pushed H 0
  let k := Average.mixed f g A
  have j := Average.mixed_poly A d.1 r.1
  have e : μ.cov (fun y => h y - h 0) k = μ.insertion h f g A := by
    change μ.cov (fun y => h y - h 0) k = μ.cov h k
    erw [Average.cov,Average.cov,show (fun y => (h y - h 0) * k y) =
      fun y => h y * k y - h 0 * k y by funext y; ring,
      μ.sub (b.1.mul j) ((YMCS.Curvature.Block.Matching.Poly.const _).mul j),
      μ.sub b.1 (YMCS.Curvature.Block.Matching.Poly.const _),μ.const,μ.scale]
    unfold k
    ring!
  refine Eq.trans ?_ e
  have d₀ (m : v.first.Tangent → ℝ) :
      μ.eval m = ∫ Y, m (v.high T Y) ∂YMCS.Conditioned.full (Free l v.w.M) Colour.Triple := by
    have j := full_eval_borel (fun y => m (H y))
    simp only [μ,Average.pushed,zero_add]
    refine j.trans ?_
    apply integral_congr_ae
    filter_upwards with Y
    exact congrArg m (v.high_match T Y).symm
  simp only [freeInsertion,cov,Average.cov,d₀,highDifference,k,Average.mixed,A,crossed]
  rfl

theorem free_third (b : QuadPoly h) (d : QuadPoly f) (r : QuadPoly g) :
    let A := coarse (v.w.step v.d) u
    let K := (v.edgeOf ht (v.form T)).K
    v.freeInsertion T u h f g + v.freeInsertion T u f h g + v.freeInsertion T u g h f =
      K.triple h f g A - K.triple h f g 0 := by
  rw [v.free_insertion T u b d r,v.free_insertion T u d b r,v.free_insertion T u r b d]
  exact (triple_difference (YMCS.Curvature.Block.Route.lowMap v.w.D)
    (YMCS.Curvature.Block.Route.highMap (v.form T)) b.1 b.2 d.1 d.2 r.1 r.2
      (coarse (v.w.step v.d) u)).symm

#print axioms free_insertion
#print axioms free_third
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
