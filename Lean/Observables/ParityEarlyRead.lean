import ParityEarlyTest
import ParityEarlyCov
import ParityRootSplit
/-!
# Removing the recent steps from both mixed covariances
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

def recentIntegrand (Y : t.High j) :=
  let u := t.signed q j
  let μ := t.standard j
  Integrates.centered μ u.X Y * A.recentMark t ht q i j (some 1) d Y +
    Integrates.centered μ u.Y Y * A.recentMark t ht q i j (some 0) d Y

def pastIntegrand (Y : t.High j) :=
  let u := t.signed q j
  let μ := t.standard j
  Integrates.centered μ u.X Y * A.pastMark t ht q i j (some 1) d Y +
    Integrates.centered μ u.Y Y * A.pastMark t ht q i j (some 0) d Y +
    (u.HXY Y - (A.centeredFree t ht q j).HXY Y)

theorem past_identity : A.pastIntegrand t ht q i j d = fun Y =>
    A.mixedTerms t ht q j Y - A.recentIntegrand t ht q i j d Y := by
  funext Y
  have e := A.mark_cut t ht q i j (some 1) d Y
  have c := A.mark_cut t ht q i j (some 0) d Y
  simp only [mixedEntry,if_true,if_false,one_ne_zero] at e c
  simp only [pastIntegrand,recentIntegrand,mixedTerms,e,c]
  ring

def recentResponse :=
  let u := t.signed q j
  cov (t.standard j) u.X (A.recentMark t ht q i j (some 1) d) +
    cov (t.standard j) u.Y (A.recentMark t ht q i j (some 0) d)

def recentRate (r : Rule S.setup) (γ D K : ℝ) (n : ℕ) (x : ℝ) :=
  48 * Phase.testCost S.setup D r.K x * recentPrice r γ D K n x

include wide k₀ m s shared lag

theorem recent_read :
    Integrates (t.standard j) (A.recentIntegrand t ht q i j d) (A.recentResponse t ht q i j d) := by
  obtain ⟨x,y,_⟩ := A.mark_tests t q j s
  exact (x.integrates (A.recent_test t ht q i j wide k₀ m s shared 1 d n lag)).add
    (y.integrates (A.recent_test t ht q i j wide k₀ m s shared 0 d n lag))

theorem recent_cov :
    |A.recentResponse t ht q i j d| ≤ recentRate r γ D K n (A.h.x j) *
      running (L:=L) (separationIndex v l u) g ^ 2 := by
  obtain ⟨x,y,_⟩ := A.mark_tests t q j s
  have p : 0 < S.setup.t := (has_gate (t.system j).move).pos
  have h : 0 < highConstant S.setup D := by
    have := s.pos
    unfold highConstant
    positivity
  have a := t.xpos j
  have b : 0 < Phase.testCost S.setup D r.K (A.h.x j) :=
    mul_pos (mul_pos (pow_pos h _) r.K_pos) (pow_pos a _)
  have c : 0 ≤ recentPrice r γ D K n (A.h.x j) :=
    mul_nonneg (mul_nonneg (recent_nn r γ D K n) (sq_nonneg _)) a.le
  have e (i₀ : Fin 2) := A.recent_test t ht q i j wide k₀ m s shared i₀ d n lag
  refine (abs_add_le _ _).trans ((add_le_add (x.covariance (e 1) b (by positivity))
    (y.covariance (e 0) b (by positivity))).trans_eq ?_)
  unfold recentRate
  ring

#print axioms past_identity
#print axioms recent_read
#print axioms recent_cov
end Aligned
end YMCS.Torus.ParityClover.Grid
end
