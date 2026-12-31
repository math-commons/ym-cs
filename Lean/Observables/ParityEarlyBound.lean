import ParityEarlyStep
/-!
# Cost of any fixed number of recent one-clover steps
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


def recentCost (r : Rule S.setup) (γ D K : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (recentCost r γ D K n * K^2 + driftCost r γ D K) * (l.val:ℝ)^2

lemma recent_nn (r : Rule S.setup) (γ D K : ℝ) (n : ℕ) : 0 ≤ recentCost r γ D K n := by
  induction n with
  | zero => exact le_rfl
  | succ n h =>
    rw [recentCost]
    have := driftCost_pos r γ D K
    positivity

set_option maxHeartbeats 1000000 in
include wide k₀ m s shared in
theorem recent_bound (n : ℕ) (u₀ : j.val ≤ i.val+n) (B : (t.edge j).first.Tangent) :
    |A.recent t ht q i j (some a) d B| ≤
      recentCost r γ D K n * (running (L:=L) (separationIndex v l u) g * A.h.x j^2) *
        ‖Retained.direction S.setup.t B‖^2 := by
  have p : 0 < running (L:=L) (separationIndex v l u) g := (t.edge i).w.hz
  induction n generalizing j with
  | zero =>
    have h : i = j := Fin.ext (by omega)
    subst j
    rw [recent_self,abs_zero,recentCost,zero_mul,zero_mul]
  | succ n ih =>
    rcases d.eq_or_lt with c|c
    · subst j
      rw [recent_self,abs_zero]
      have := recent_nn r γ D K (n+1)
      positivity
    let o : Fin (A.h.n+1) := ⟨j.val-1,by omega⟩
    have e : i ≤ o := Fin.le_def.mpr (by dsimp [o]; omega)
    have y : o.val+1 = j.val := by dsimp [o]; omega
    let C := Frame.pullTangent (t.join o j y) B
    have h := (norm_lift k₀ m (t.edge o) C).trans_eq
      (congrArg (K * ·) (direction_pull (t.join o j y) B))
    have u' := ih o e (by omega) (t.retreat o j y B)
    have t₀ := recent_nn r γ D K n
    rw [t.retreat_eq o j y] at u'
    have h₁ := u'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity))
    have h₂ := A.drift_step t ht q o wide k₀ m s shared a C
    unfold C at h₂
    rw [direction_pull] at h₂
    rw [A.recent_succ t ht q i j (some a) d e y B,t.retreat_eq o j y B]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [A.step_scale t o j y,recentCost]
    ring!

#print axioms recent_nn
#print axioms recent_bound
end Aligned
end YMCS.Torus.ParityClover.Grid
end
