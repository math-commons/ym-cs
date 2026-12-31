import ParityEarlyNoise
import ParityEarlyTransport
import ParityEarlyBand
/-!
# The signed part of the old mixed contributions is exponentially small in lag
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


def inheritedSigned (Y : t.High j) :=
  t.oldSigned i j (some a) d ((t.edge j).high (t.pairCores q j) Y)

def inheritedFree (Y : t.High j) :=
  let f := (A.gaussState t ht q i).mixedField (some a)
  A.markScale t * (f (t.back i j d ((t.edge j).high (t.pairCores q j) Y)) - f 0)

lemma old_identity (Y : t.High j) :
    A.pastMark t ht q i j (some a) d Y =
      A.inheritedSigned t q i j a d Y - A.inheritedFree t ht q i j a d Y := rfl

include s ht in
theorem inherited_test :
    Signs.Test (A.inheritedSigned t q i j a d)
      (Passage.oldPrice r D (A.h.x j) * running (L:=L) (separationIndex v l u) g /
        (l.val:ℝ)^(j.val-i.val)) := by
  rw [t.ratio_eq]
  exact (t.edge j).faded_high _ (t.pairCores q j) s.pos s.plain (t.old_transport ht i j (some a) d)

def oldIntegrand (Y : t.High j) :=
  let u := t.signed q j
  let μ := t.standard j
  Integrates.centered μ u.X Y * A.inheritedSigned t q i j 1 d Y +
    Integrates.centered μ u.Y Y * A.inheritedSigned t q i j 0 d Y

def oldResponse :=
  let u := t.signed q j
  cov (t.standard j) u.X (A.inheritedSigned t q i j 1 d) +
    cov (t.standard j) u.Y (A.inheritedSigned t q i j 0 d)

def oldRate (r : Rule S.setup) (D x : ℝ) :=
  48 * Phase.testCost S.setup D r.K x * Passage.oldPrice r D x

include ht s

theorem old_read :
    Integrates (t.standard j) (A.oldIntegrand t q i j d) (A.oldResponse t q i j d) := by
  obtain ⟨x,y,_⟩ := A.mark_tests t q j s
  exact (x.integrates (A.inherited_test t ht q i j s 1 d)).add
    (y.integrates (A.inherited_test t ht q i j s 0 d))

theorem old_cov :
    |A.oldResponse t q i j d| ≤ oldRate r D (A.h.x j) *
      running (L:=L) (separationIndex v l u) g / (l.val:ℝ)^(j.val-i.val) := by
  obtain ⟨x,y,_⟩ := A.mark_tests t q j s
  have p : 0 < S.setup.t := (has_gate (t.system j).move).pos
  have h : 0 < highConstant S.setup D := by
    have := s.pos
    unfold highConstant
    positivity
  have j₀ := t.xpos j
  have b : 0 < Phase.testCost S.setup D r.K (A.h.x j) :=
    mul_pos (mul_pos (pow_pos h _) r.K_pos) (pow_pos j₀ _)
  have c : 0 < Passage.oldPrice r D (A.h.x j) :=
    mul_pos (mul_pos (pow_pos h _) (mul_pos (add_pos r.oddD_pos r.oddH_pos) (by positivity))) (pow_pos j₀ _)
  have g₀ : 0 < running (L:=L) (separationIndex v l u) g := (t.edge j).w.hz
  have e (a : Fin 2) := A.inherited_test t ht q i j s a d
  refine (abs_add_le _ _).trans ((add_le_add (x.covariance (e 1) b (by positivity))
    (y.covariance (e 0) b (by positivity))).trans_eq ?_)
  unfold oldRate
  ring

#print axioms old_identity
#print axioms inherited_test
#print axioms old_read
#print axioms old_cov
end Aligned
end YMCS.Torus.ParityClover.Grid
end
