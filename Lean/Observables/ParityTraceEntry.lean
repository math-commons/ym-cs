import ParityEarlyHistory
import ParityTraceMean
/-!
# Only the recent part of the connected discrepancy needs a signed estimate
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
variable (k : Option (Fin 2))
open YMCS.Curvature.Jet
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature YMCS.Curvature.Scales
variable (wide : 2 * radialCost S.setup ≤ stop L g v)
variable {K : ℝ} (k₀ : 0 ≤ K) (m : BoundedLift l τ K)
    {γ D : ℝ} (s : Phase.Spatial S.setup γ D)
    (shared : t.SharedReadings q) (a : Fin 2)

variable (d : i ≤ j)
open YMCS.Curvature.Jet.Response

variable (n : ℕ) (lag : j.val ≤ i.val+n)
open Integrates
variable {p : ℕ} (kp : 2 * K^2 ≤ (2:ℝ)^p)


def oldTriple (Y : t.High j) :=
  t.oldSigned i j none d ((t.edge j).high (t.pairCores q j) Y)

def gaussianOld (Y : t.High j) :=
  let f := A.comparable t ht q j
  let μ := t.standard j
  let h := (A.gaussState t ht q i).HXY
  (A.markScale t)^2 * (h (t.back i j d ((t.edge j).high (t.pairCores q j) Y)) - h 0) +
    (Integrates.centered μ f.X Y * A.inheritedFree t ht q i j 1 d Y +
      Integrates.centered μ f.Y Y * A.inheritedFree t ht q i j 0 d Y)

def traceTerms (Y : t.High j) :=
  A.recentMark t ht q i j none d Y - A.gaussianOld t ht q i j d Y

theorem trace_identity : A.traceTerms t ht q i j d = fun Y =>
    A.residualTerms t ht q i j d Y - A.oldTriple t q i j d Y := by
  funext Y
  have c : (t.signed q j).HXY Y - (A.centeredFree t ht q j).HXY Y =
      A.pastMark t ht q i j none d Y + A.recentMark t ht q i j none d Y :=
    A.mark_cut t ht q i j none d Y
  unfold traceTerms residualTerms gaussianOld
  simp only [c]
  have u : A.pastMark t ht q i j none d Y = A.oldTriple t q i j d Y -
      (A.markScale t)^2 * ((A.gaussState t ht q i).HXY
        (t.back i j d ((t.edge j).high (t.pairCores q j) Y)) - (A.gaussState t ht q i).HXY 0) := rfl
  rw [u]
  ring

include ht s
theorem old_triple_test :
    Signs.Test (A.oldTriple t q i j d)
      (Passage.oldPrice r D (A.h.x j) * running (L:=L) (separationIndex v l u) g /
        (l.val:ℝ)^(j.val-i.val)) := by
  rw [t.ratio_eq]
  exact (t.edge j).faded_high _ (t.pairCores q j) s.pos s.plain (t.old_transport ht i j none d)

theorem old_triple_mean :
    |∫ Y, A.oldTriple t q i j d Y ∂t.standard j| ≤ 6 *
      (Passage.oldPrice r D (A.h.x j) * running (L:=L) (separationIndex v l u) g /
        (l.val:ℝ)^(j.val-i.val)) := by
  apply (A.old_triple_test t ht q i j s d).mean
  have := r.oddD_pos
  have := r.oddH_pos
  have h₀ := t.xpos j
  have g₀ : 0 < running (L:=L) (separationIndex v l u) g := (t.edge j).w.hz
  unfold Passage.oldPrice
  positivity

#print axioms trace_identity
#print axioms old_triple_test
#print axioms old_triple_mean
end Aligned
end YMCS.Torus.ParityClover.Grid
end
