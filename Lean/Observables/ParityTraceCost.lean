import ParityTraceMatch
/-!
# Uniform budget for the two discarded series tails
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

def orderCost (r : Rule S.setup) :=
  r.payMean 1 * Scales.price r.c 2 + r.payPair 1 * Scales.price r.c 5

lemma order_pos (r : Rule S.setup) : 0 < orderCost r := by
  have := r.mean_pos 1
  have := r.pair_pay_pos 1
  have := r.decay
  unfold orderCost Scales.price
  positivity

lemma order_bound (r : Rule S.setup) {z x : ℝ} (hz : 0 < z) (hx : 0 < x) :
    r.error 1 z x ≤ orderCost r * z := by
  rw [Rule.error,pow_one]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (Scales.monomial r.decay hx.le 2) (mul_pos (r.mean_pos 1) hz).le)
    (mul_le_mul_of_nonneg_left (Scales.monomial r.decay hx.le 5)
      (mul_pos (r.pair_pay_pos 1) hz).le)).trans_eq ?_
  unfold orderCost
  ring

def checksAt :=
  let v₀ := t.edge i
  ∃ rows : (v₀.w.old v₀.d).Resolution, v₀.connectedTest (t.pairCores q i) ht
    (A.gaussState t ht q i) rows (A.markScale t) δ

theorem order_step (c : A.checksAt t ht q i δ) (B : (t.edge i).last.Tangent) :
    |A.mixedTerm t ht q i none B| ≤
      (orderCost r * running (L:=L) (separationIndex v l u) g + δ) *
        ‖direction S.setup.t B‖^2 := by
  obtain ⟨R,h⟩ := c
  have j := (t.edge i).connected_step (t.pairCores q i) ht (A.gaussState t ht q i)
    (A.quadratic_states t ht q i) R h B
  exact j.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (order_bound r (t.edge i).w.hz (t.edge i).w.xp) _) (sq_nonneg _))

def amplification (K : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => amplification K n * K^2 + 1

lemma amplification_nn (K : ℝ) (n : ℕ) : 0 ≤ amplification K n := by
  induction n with
  | zero => exact le_rfl
  | succ n h =>
    rw [amplification]
    positivity

#print axioms order_pos
#print axioms order_bound
#print axioms order_step
#print axioms amplification_nn
end Aligned
end YMCS.Torus.ParityClover.Grid
end
