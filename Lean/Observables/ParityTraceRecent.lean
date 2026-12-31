import ParityTraceCost
/-!
# Local consistency propagates over the finite lag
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


include k₀ m a₀ in
theorem connected_recent (n : ℕ) (u₀ : j.val ≤ i.val+n)
    (check : ∀ o, i ≤ o → o < j → A.checksAt t ht q o δ)
    (B : (t.edge j).first.Tangent) :
    |A.recent t ht q i j none d B| ≤
      amplification K n * (orderCost r * running (L:=L) (separationIndex v l u) g + δ) *
        ‖Retained.direction S.setup.t B‖^2 := by
  have p : 0 < running (L:=L) (separationIndex v l u) g := (t.edge i).w.hz
  have s₀ := order_pos r
  induction n generalizing j with
  | zero =>
    have h : i = j := Fin.ext (by omega)
    subst j
    rw [recent_self,abs_zero,amplification,zero_mul,zero_mul]
  | succ n ih =>
    rcases d.eq_or_lt with c|c
    · subst j
      rw [recent_self,abs_zero]
      have := amplification_nn K (n+1)
      positivity
    let o : Fin (A.h.n+1) := ⟨j.val-1,by omega⟩
    have e : i ≤ o := Fin.le_def.mpr (by dsimp [o]; omega)
    have y : o.val+1 = j.val := by dsimp [o]; omega
    have w₀ : o < j := Fin.lt_def.mpr (by omega)
    let C := Frame.pullTangent (t.join o j y) B
    have h := (norm_lift k₀ m (t.edge o) C).trans_eq
      (congrArg (K * ·) (direction_pull (t.join o j y) B))
    have u' := ih o e (by omega) (fun x a b => check x a (b.trans w₀)) (t.retreat o j y B)
    have t₀ := amplification_nn K n
    rw [t.retreat_eq o j y] at u'
    have h₁ := u'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity))
    have h₂ := A.order_step t ht q o δ (check o e w₀) C
    unfold C at h₂
    rw [direction_pull] at h₂
    rw [A.recent_succ t ht q i j none d e y B,t.retreat_eq o j y B]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [amplification]
    ring!

#print axioms connected_recent
end Aligned
end YMCS.Torus.ParityClover.Grid
end
