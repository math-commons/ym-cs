import ParityEarlySigned
/-!
# One signed field remains after the mixed single marks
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
variable {p : ℕ} (kp : 2 * K^2 ≤ (2:ℝ)^p)


def residualTerms (Y : t.High j) :=
  let f := A.comparable t ht q j
  let μ := t.standard j
  ((t.signed q j).HXY Y - (A.centeredFree t ht q j).HXY Y) -
    (Integrates.centered μ f.X Y * A.inheritedFree t ht q i j 1 d Y +
      Integrates.centered μ f.Y Y * A.inheritedFree t ht q i j 0 d Y)

theorem residual_identity : A.residualTerms t ht q i j d = fun Y =>
    A.pastIntegrand t ht q i j d Y - A.oldIntegrand t q i j d Y := by
  funext Y
  obtain ⟨x,y⟩ := A.same_marks t ht q j
  simp only [residualTerms,pastIntegrand,oldIntegrand,A.old_identity,x,y]
  ring

def residualValue := (∫ Y, A.residualTerms t ht q (A.earlier j n) j (A.earlier_le j n) Y
    ∂t.standard j) / distance L (fraction (separationIndex v l u))

include wide k₀ m s shared kp

theorem past_integrable :
    Integrable (A.pastIntegrand t ht q (A.earlier j n) j (A.earlier_le j n)) (t.standard j) := by
  have e : j.val ≤ (A.earlier j n).val+n := by dsimp [earlier]; omega
  rw [A.past_identity]
  exact (A.phase_reduction t ht q j wide k₀ m kp s).1.sub
    (A.recent_read t ht q (A.earlier j n) j wide k₀ m s shared (A.earlier_le j n) n e).1

theorem old_scaled (e : n ≤ j.val) :
    |A.pastValue t ht q j n - A.residualValue t ht q j n| ≤
      oldRate r D (A.h.x j) * (g/4) / (l.val:ℝ)^n := by
  have c := A.past_integrable t ht q j wide k₀ m s shared n kp
  have k := A.old_read t ht q (A.earlier j n) j s (A.earlier_le j n)
  have y := (geom (separationIndex v l u) hL).distance_pos
  rw [pastValue,residualValue,A.residual_identity,integral_sub c k.1,k.2,← sub_div,
    sub_sub_cancel,abs_div,abs_of_pos y,div_le_iff₀ y]
  refine (A.old_cov t ht q (A.earlier j n) j s (A.earlier_le j n)).trans_eq ?_
  rw [show j.val - (A.earlier j n).val = n by dsimp [earlier]; omega]
  unfold running
  ring

#print axioms residual_identity
#print axioms past_integrable
#print axioms old_scaled
end Aligned
end YMCS.Torus.ParityClover.Grid
end
