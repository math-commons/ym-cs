import ParityEarlyLift
import ParityDriftGrid
/-!
# Splitting the mixed entry at any earlier cut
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


def recent (B : (t.edge j).first.Tangent) :=
  A.mixedAt t ht q j k B - A.mixedAt t ht q i k (t.back i j d B)

theorem recent_self (B : (t.edge i).first.Tangent) :
    A.recent t ht q i i k le_rfl B = 0 := by
  obtain ⟨x,g⟩ := t.lifts i B
  rw [recent,t.back_eq i i le_rfl B x g,g.1,sub_self]

theorem recent_succ {u₀ : Fin (A.h.n+1)} (e : i ≤ u₀)
    (n : u₀.val+1 = j.val) (B : (t.edge j).first.Tangent) :
    A.recent t ht q i j k d B =
      A.recent t ht q i u₀ k e (t.retreat u₀ j n B) +
        A.mixedTerm t ht q u₀ k (Frame.pullTangent (t.join u₀ j n) B) := by
  obtain ⟨x,g⟩ := t.lifts j B
  have c : u₀ < j := Fin.lt_def.mpr (by omega)
  have f : t.Lifts u₀ (t.retreat u₀ j n B) x := by
    refine ⟨?_,fun o a => g.2 o (a.trans c)⟩
    rw [g.2 _ c,t.exit_eq u₀ j n,g.1,t.retreat_eq]
  rw [recent,recent,t.back_eq i j d B x g,t.back_eq i u₀ e _ x f,t.retreat_eq,
    A.mixed_next t ht q u₀ j k n]
  ring

include t in
theorem step_scale (n : i.val+1 = j.val) : A.h.x i = l.val * A.h.x j := by
  rw [t.spacing,t.spacing j,show A.h.n-i.val = A.h.n-j.val+1 by omega,pow_succ']
  ring

#print axioms recent_self
#print axioms recent_succ
#print axioms step_scale
end Aligned
end YMCS.Torus.ParityClover.Grid
end
