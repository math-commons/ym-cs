import ParityLiftHigh
import ParityLiftBound
/-!
# Real-pair matching at order z on the common full Gaussian noise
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

def pairPrice (r : Rule S.setup) (d : ℕ) (D : ℝ) :=
  pairBudget r d * highConstant S.setup D ^ 2

def pairDefect (Y : t.High i) :=
  (t.signed q i).XY Y - (A.centeredFree t ht q i).XY Y

include wide k m kd a high in
theorem pair_noise (Y : t.High i) :
    A.h.x i ^ (d+1) * |A.pairDefect t ht q i Y| ≤
      pairPrice r d D * running (L:=L) (separationIndex v l u) g * ‖Y‖^2 := by
  have e := A.pair_angular_bound t ht q i wide k m kd Y
  have p := high_norm a high (t.edge i) (t.pairCores q i) Y
  have f := e.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) p 2) (pairBudget_pos r d).le)
  have s : A.h.x i * (t.edge i).w.ε ^ 2 =
      running (L:=L) (separationIndex v l u) g := by
    rw [t.ratio_eq,Layer.x,mul_assoc]
    have b : (t.edge i).w.F * (t.edge i).w.ε ^ 2 = 1 := (t.system i).scale
    rw [b,mul_one]
  rw [pow_succ',mul_assoc]
  refine (mul_le_mul_of_nonneg_left f (t.xpos i).le).trans_eq ?_
  refine Eq.trans ?_ (congrArg (fun x => pairPrice r d D * x * ‖Y‖^2) s)
  unfold pairPrice
  ring

#print axioms pair_noise
end Aligned
end YMCS.Torus.ParityClover.Grid
end
