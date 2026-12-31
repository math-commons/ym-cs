import ParitySignCost
import ParitySignMoment
import ParityReentryDifference
/-!
# Four remaining terms after subtracting the real connected-pair error
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow
open YMCS.Curvature.Block YMCS.Degrees YMCS.SeriesGradient Retained
open Torus.WilsonLoop.Marked YMCS.AbsoluteComposition
variable (i j : Fin (A.h.n+1))
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature YMCS.Curvature.Scales
variable (wide : 2 * radialCost S.setup ≤ stop L g v)
variable {K : ℝ} (k : 0 ≤ K) (m : BoundedLift l τ K)
    {d : ℕ} (kd : 2*K^2 ≤ (2:ℝ)^d)
    {D : ℝ} (a : 0 < D) (high : BoundedHigh l τ D)
open PairStep.Inherited YMCS.Curvature.Jet.Response
open Integrates

def remainingTerms (Y : t.High i) :=
  let s := t.signed q i
  let f := A.centeredFree t ht q i
  let μ := t.standard i
  (Integrates.centered μ s.H Y - Integrates.centered μ f.H Y) *
      (Integrates.centered μ s.X Y * Integrates.centered μ s.Y Y + f.XY Y) +
    Integrates.centered μ s.X Y * (s.HY Y - f.HY Y) +
    Integrates.centered μ s.Y Y * (s.HX Y - f.HX Y) + (s.HXY Y - f.HXY Y)

theorem isolate_real (Y : t.High i) :
    A.remainingTerms t ht q i Y =
    A.centeredLoss t ht q i Y -
      Integrates.centered (t.standard i) (t.signed q i).H Y * A.pairDefect t ht q i Y := by
  unfold remainingTerms centeredLoss ResponseFields.difference
    ResponseFields.susceptibility pairDefect
  ring

set_option maxHeartbeats 1200000 in
theorem integrate_real :
    Integrates (t.standard i)
      (fun Y => Integrates.centered (t.standard i) (t.signed q i).H Y * A.pairDefect t ht q i Y)
      (A.pairCov t ht q i) := by
  have e := (A.defect_quad t ht q i).1
  exact Integrates.pair (f:=(t.signed q i).H) (g:=A.pairDefect t ht q i)
    (YMCS.Conditioned.full_integrable e)
    (Signs.product_moment (Flow.scalar (t.system i) (t.pairCores q i)) e)

def reduced (i : Fin (A.h.n+1)) :=
  (∫ Y, A.remainingTerms t ht q i Y ∂t.standard i) /
    distance L (fraction (separationIndex v l u))

theorem reduced_eq :
    Integrable (A.remainingTerms t ht q i) (t.standard i) ∧
    A.releasedDifference t ht q i - A.reduced t ht q i =
      A.pairCov t ht q i / distance L (fraction (separationIndex v l u)) := by
  obtain ⟨a,h⟩ := A.centered_difference t ht q i
  have p := A.integrate_real t ht q i
  rw [show A.remainingTerms t ht q i = _ from funext (A.isolate_real t ht q i)]
  refine ⟨a.sub p.1,?_⟩
  simp only [reduced,A.isolate_real,h,integral_sub a p.1,p.2,← sub_div,sub_sub_cancel]

#print axioms isolate_real
#print axioms integrate_real
#print axioms reduced_eq
end Aligned
end YMCS.Torus.ParityClover.Grid
end
