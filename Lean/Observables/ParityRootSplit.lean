import ParityRootContract
import ParitySignReduced
/-!
# The only remaining signed terms at a retained cut are the mixed ones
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
open Carry.Phase
variable {γ : ℝ} (s : Spatial S.setup γ D)
open Integrates

def mixedTerms (Y : t.High i) :=
  let u := t.signed q i
  let f := A.centeredFree t ht q i
  let μ := t.standard i
  Integrates.centered μ u.X Y * (u.HY Y - f.HY Y) +
    Integrates.centered μ u.Y Y * (u.HX Y - f.HX Y) + (u.HXY Y - f.HXY Y)

def mixedValue :=
  (∫ Y, A.mixedTerms t ht q i Y ∂t.standard i) / distance L (fraction (separationIndex v l u))

def phaseTerms (Y : t.High i) :=
  let u := t.signed q i
  let f := A.centeredFree t ht q i
  let μ := t.standard i
  Integrates.centered μ (A.phaseDifference t ht q i) Y *
    (Integrates.centered μ u.X Y * Integrates.centered μ u.Y Y + f.XY Y)

theorem isolate_phase :
    A.mixedTerms t ht q i = fun Y =>
      A.remainingTerms t ht q i Y - A.phaseTerms t ht q i Y := by
  have a := (A.signed_moments t q i).h
  have b : (A.centeredFree t ht q i).Moments (t.standard i) :=
    A.state_moments t q i ((A.gaussState t ht q i).physical (A.markScale t))
  funext Y
  simp only [mixedTerms,remainingTerms,phaseTerms,Integrates.centered,phaseDifference,
    integral_sub a b.h]
  ring

include wide k m kd s in
theorem phase_reduction :
    Integrable (A.mixedTerms t ht q i) (t.standard i) ∧
    A.reduced t ht q i - A.mixedValue t ht q i =
      A.phaseResponse t ht q i / distance L (fraction (separationIndex v l u)) := by
  obtain ⟨a,b,_⟩ := A.mark_tests t q i s
  have p : Integrates (t.standard i) (A.phaseTerms t ht q i) (A.phaseResponse t ht q i) :=
    (A.phase_small t ht q i s).read a b (A.pair_test t ht q i wide k m kd s)
  have y := (A.reduced_eq t ht q i).1
  refine ⟨?_,?_⟩
  · rw [A.isolate_phase t ht q i]
    exact y.sub p.1
  rw [mixedValue,A.isolate_phase t ht q i,reduced,integral_sub y p.1,p.2,← sub_div,
    sub_sub_cancel]

#print axioms isolate_phase
#print axioms phase_reduction
end Aligned
end YMCS.Torus.ParityClover.Grid
end
