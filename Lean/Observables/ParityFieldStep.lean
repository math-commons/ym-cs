import ParityFieldHalf
/-!
# The corrected update on arbitrary retained fields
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
variable {p : ℕ} (kp : 2 * K^2 ≤ (2:ℝ)^p)

variable (r₀ n : ℕ) (δ : ℝ) (d₀ : 0 ≤ δ)
open Passage


def extraPair :=
  (t.edge j).oldPair (t.pairCores q j) ht (A.gaussState t ht q j)
    (A.priorGaussian t ht q (A.earlier j r₀) j (A.earlier_le j r₀)) (A.markScale t)

lemma extra_quad : QuadPoly (A.extraPair t ht q j r₀) :=
  (t.edge j).old_quad (t.pairCores q j) ht (A.gaussState t ht q j)
    (A.quadratic_states t ht q j) _ (fun a =>
      A.prior_quad t ht q _ j a (A.earlier_le j r₀)) _

def stepReady (γ D K : ℝ) (p r₀ : ℕ) (δ : ℝ) :=
  Bare.escape ((t.edge j).w.step (t.edge j).d) ≤ 1 ∧
  scalarCharge r * running (L:=L) (separationIndex v l u) g +
    A.balanceCost t (A.earlier j r₀) j D K γ p r₀ ≤ δ

set_option maxHeartbeats 1000000 in
include wide k₀ m s shared kp in
theorem extra_step (c : A.stepReady t j γ D K p r₀ δ) (B : (t.edge j).last.Tangent) :
    |A.mixedTerm t ht q j none B + A.extraPair t ht q j r₀ B| ≤
      δ * ‖Retained.direction S.setup.t B‖^2 := by
  let V := t.edge j
  let S₀ := V.w.step V.d
  obtain ⟨U,d,k⟩ := normalize_box (Retained.direction S.setup.t B)
  let w := ‖Retained.direction S.setup.t B‖
  have g : w • coarse S₀ U = B := by
    erw [← coarse_smul,show w • U = Retained.direction S₀.p.t B from k,coarse_direction]
  have h := A.fresh_balance t ht q _ j wide k₀ m s shared (A.earlier_le j r₀)
    kp U d r₀ (by dsimp [earlier]; omega) c.1
  have e : A.extraPair t ht q j r₀ (coarse S₀ U) =
      A.oldContraction t ht q _ j (A.earlier_le j r₀) U :=
    V.old_pair_eq (t.pairCores q j) ht U (A.gaussState t ht q j)
      (A.quadratic_states t ht q j) _ (fun a => A.prior_quad t ht q _ j a (A.earlier_le j r₀)) _
  have y : A.extraPair t ht q j r₀ 0 = 0 := by simp [extraPair,oldPair,atPair]
  have f := A.extra_quad t ht q j r₀
  have x := f.2.scale f.1 (coarse S₀ U) w
  erw [g,y,sub_zero,sub_zero,e] at x
  have z : A.mixedTerm t ht q j none B = w^2 * A.mixedTerm t ht q j none (coarse S₀ U) := by
    have a := V.fresh_scale (t.pairCores q j) ht (A.gaussState t ht q j)
      (A.quadratic_states t ht q j) (A.markScale t) (coarse S₀ U) w
    erw [g] at a
    exact a
  rw [x,z,← mul_add,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (h.trans c.2) (sq_nonneg _)

#print axioms extra_quad
#print axioms extra_step
end Aligned
end YMCS.Torus.ParityClover.Grid
end
