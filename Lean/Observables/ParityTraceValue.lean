import ParityTraceEntry
/-!
# A local signed mean minus an explicit Gaussian memory term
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


def localValue :=
  (∫ Y, A.recentMark t ht q (A.earlier j n) j none (A.earlier_le j n) Y ∂t.standard j) /
    distance L (fraction (separationIndex v l u))

def memoryValue :=
  (∫ Y, A.gaussianOld t ht q (A.earlier j n) j (A.earlier_le j n) Y ∂t.standard j) /
    distance L (fraction (separationIndex v l u))

lemma recent_integrable :
    Integrable (A.recentMark t ht q i j k d) (t.standard j) :=
  YMCS.Conditioned.full_integrable (A.recent_quad t ht q i j k d).1

include wide k₀ m s shared kp

theorem residual_integrable :
    Integrable (A.residualTerms t ht q (A.earlier j n) j (A.earlier_le j n)) (t.standard j) := by
  rw [A.residual_identity]
  exact (A.past_integrable t ht q j wide k₀ m s shared n kp).sub
    (A.old_read t ht q (A.earlier j n) j s (A.earlier_le j n)).1

theorem trace_split :
    A.localValue t ht q j n - A.memoryValue t ht q j n =
      A.residualValue t ht q j n -
        (∫ Y, A.oldTriple t q (A.earlier j n) j (A.earlier_le j n) Y ∂t.standard j) /
          distance L (fraction (separationIndex v l u)) := by
  let i := A.earlier j n
  let e := A.earlier_le j n
  have a := A.recent_integrable t ht q i j none e
  have b := A.residual_integrable t ht q j wide k₀ m s shared n kp
  have c := (A.old_triple_test t ht q i j s e).integrable
  have d : Integrable (A.traceTerms t ht q i j e) (t.standard j) := by
    rw [A.trace_identity]
    exact b.sub c
  have y : Integrable (A.gaussianOld t ht q i j e) (t.standard j) := by
    have u := a.sub d
    simpa only [Pi.sub_def,traceTerms,sub_sub_cancel] using u
  have h := congrArg (fun f => ∫ Y, f Y ∂t.standard j) (A.trace_identity t ht q i j e)
  simp only [traceTerms,integral_sub a y] at h
  unfold localValue memoryValue residualValue
  rw [← sub_div,← sub_div]
  exact congrArg (· / distance L (fraction (separationIndex v l u))) (h.trans (integral_sub b c))

theorem trace_scaled (e : n ≤ j.val) :
    |A.residualValue t ht q j n - (A.localValue t ht q j n - A.memoryValue t ht q j n)| ≤
      6 * Passage.oldPrice r D (A.h.x j) * (g/4) / (l.val:ℝ)^n := by
  have y := (geom (separationIndex v l u) hL).distance_pos
  rw [A.trace_split t ht q j wide k₀ m s shared n kp,sub_sub_cancel,abs_div,
    abs_of_pos y,div_le_iff₀ y]
  refine (A.old_triple_mean t ht q (A.earlier j n) j s (A.earlier_le j n)).trans_eq ?_
  rw [show j.val - (A.earlier j n).val = n by dsimp [earlier]; omega]
  unfold running
  ring

#print axioms recent_integrable
#print axioms residual_integrable
#print axioms trace_split
#print axioms trace_scaled
end Aligned
end YMCS.Torus.ParityClover.Grid
end
