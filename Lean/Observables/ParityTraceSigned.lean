import ParityTraceRecent
/-!
# No loss in the volume when reading the recent connected term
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

variable (δ : ℝ) (a₀ : 0 ≤ δ)

variable {D₀ : ℝ} (Dpos : 0 < D₀) (high : BoundedHigh l τ D₀) (n : ℕ)


def readyThrough :=
  ∀ o, A.earlier j n ≤ o → o < j → A.checksAt t ht q o δ

include k₀ m a₀ Dpos high

theorem local_test (c : A.readyThrough t ht q j δ n) :
    Signs.Test (A.recentMark t ht q (A.earlier j n) j none (A.earlier_le j n))
      (amplification K n * (orderCost r * running (L:=L) (separationIndex v l u) g + δ) *
        (highConstant S.setup D₀ * (t.edge j).w.ε)^2) := by
  refine ⟨A.recent_quad t ht q _ _ _ _,fun Y => ?_⟩
  have e : j.val ≤ (A.earlier j n).val+n := by dsimp [earlier]; omega
  have y := A.connected_recent t ht q _ j k₀ m (A.earlier_le j n) δ a₀ n e c
    ((t.edge j).high (t.pairCores q j) Y)
  have p := high_norm Dpos high (t.edge j) (t.pairCores q j) Y
  have a := amplification_nn K n
  have h := order_pos r
  have s₀ : 0 < running (L:=L) (separationIndex v l u) g := (t.edge j).w.hz
  refine y.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) p 2) (by positivity)).trans_eq ?_)
  ring

def localCost (S : LadderScheme l τ 1) (D K g x : ℝ) (n : ℕ) :=
  6 * amplification K n * highConstant S.setup D ^ 2 * (g/4) / x

theorem local_scaled (c : A.readyThrough t ht q j δ n) :
    |A.localValue t ht q j n| ≤ localCost S D₀ K g (A.h.x j) n *
      (orderCost r * running (L:=L) (separationIndex v l u) g + δ) := by
  have p := amplification_nn K n
  have h := order_pos r
  have z : 0 < running (L:=L) (separationIndex v l u) g := (t.edge j).w.hz
  have b := (A.local_test t ht q j k₀ m δ a₀ Dpos high n c).mean (by positivity)
  have y := (geom (separationIndex v l u) hL).distance_pos
  rw [localValue,abs_div,abs_of_pos y,div_le_iff₀ y]
  refine b.trans_eq ?_
  have f := t.xpos j
  have e : A.h.x j * (t.edge j).w.ε^2 = running (L:=L) (separationIndex v l u) g := by
    rw [t.ratio_eq,Layer.x,mul_assoc,show (t.edge j).w.F * (t.edge j).w.ε^2 = 1 from
      (t.system j).scale,mul_one]
  have e₀ := (eq_div_iff f.ne').mpr ((mul_comm _ _).trans e)
  rw [localCost,mul_pow,e₀]
  unfold running
  ring

#print axioms local_test
#print axioms local_scaled
end Aligned
end YMCS.Torus.ParityClover.Grid
end
