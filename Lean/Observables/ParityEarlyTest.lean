import ParityEarlyBound
import ParityEarlyQuad
import ParityRootTests
/-!
# On the high Gaussian the recent part of each mixed single mark costs two powers of z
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


def pastMark (Y : t.High j) :=
  A.mixedAt t ht q i k (t.back i j d ((t.edge j).high (t.pairCores q j) Y))

def recentMark (Y : t.High j) :=
  A.recent t ht q i j k d ((t.edge j).high (t.pairCores q j) Y)

lemma mark_cut (Y : t.High j) :
    mixedEntry (t.signed q j) k Y - mixedEntry (A.centeredFree t ht q j) k Y =
      A.pastMark t ht q i j k d Y + A.recentMark t ht q i j k d Y := by
  rw [A.mixed_high t ht q j k Y,pastMark,recentMark,recent,add_sub_cancel]

lemma recent_quad : QuadPoly (Signs.pull (A.recentMark t ht q i j k d)) := by
  have h (i : Fin (A.h.n+1)) : QuadPoly (A.mixedAt t ht q i k) :=
    (t.edge i).mixed_poly (A.gaussState t ht q i) (A.quadratic_states t ht q i) _ k
  have y := ((h j).sub ((h i).pull (t.back i j d))).pull
    (YMCS.Curvature.Block.Route.highMap ((t.edge j).form (t.pairCores q j)))
  have c (z : Space2 l (t.edge j).w.M) : (t.edge j).high (t.pairCores q j) z.ofLp =
      YMCS.Curvature.Block.Route.highMap ((t.edge j).form (t.pairCores q j)) z :=
    (t.edge j).high_match (t.pairCores q j) z.ofLp
  unfold Signs.pull recentMark
  simp_rw [c]
  exact y

def recentPrice (r : Rule S.setup) (γ D K : ℝ) (n : ℕ) (x : ℝ) :=
  recentCost r γ D K n * highConstant S.setup D ^ 2 * x

include wide k₀ m s shared in
theorem recent_test (n : ℕ) (u₀ : j.val ≤ i.val+n) :
    Signs.Test (A.recentMark t ht q i j (some a) d)
      (recentPrice r γ D K n (A.h.x j) * running (L:=L) (separationIndex v l u) g ^ 2) := by
  refine ⟨A.recent_quad t ht q i j _ d,fun Y => ?_⟩
  have x := A.recent_bound t ht q i j wide k₀ m s shared a d n u₀
    ((t.edge j).high (t.pairCores q j) Y)
  have h := high_norm s.pos s.plain (t.edge j) (t.pairCores q j) Y
  have p := recent_nn r γ D K n
  have u₁ : 0 < running (L:=L) (separationIndex v l u) g := (t.edge i).w.hz
  refine x.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)).trans_eq ?_)
  have e : A.h.x j * (t.edge j).w.ε^2 = running (L:=L) (separationIndex v l u) g := by
    rw [t.ratio_eq,Layer.x,mul_assoc,show (t.edge j).w.F * (t.edge j).w.ε^2 = 1 from
      (t.system j).scale,mul_one]
  unfold recentPrice
  linear_combination recentCost r γ D K n * running (L:=L) (separationIndex v l u) g *
    A.h.x j * highConstant S.setup D ^ 2 * ‖Y‖^2 * e

#print axioms mark_cut
#print axioms recent_quad
#print axioms recent_test
end Aligned
end YMCS.Torus.ParityClover.Grid
end
