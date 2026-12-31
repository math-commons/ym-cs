import ParityFieldThrough
/-!
# Tracing the corrected response on the current high space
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


def extraMark (Y : t.High j) := A.through t ht q r₀ n j
    ((t.edge j).high (t.pairCores q j) Y)

def extraValue :=
  (∫ Y, A.extraMark t ht q j r₀ n Y ∂t.standard j) /
    distance L (fraction (separationIndex v l u))

lemma extra_mark_quad (h : n ≤ j.val) :
    QuadPoly (Signs.pull (A.extraMark t ht q j r₀ n)) := by
  have c (z : Space2 l (t.edge j).w.M) : (t.edge j).high (t.pairCores q j) z.ofLp =
      YMCS.Curvature.Block.Route.highMap ((t.edge j).form (t.pairCores q j)) z :=
    (t.edge j).high_match (t.pairCores q j) z.ofLp
  unfold Signs.pull extraMark
  simp_rw [c]
  exact (A.through_quad t ht q j r₀ n h).pull _

include wide k₀ m s shared kp d₀

theorem combined_trace (c : A.onlyPrices t j γ D K p r₀ n δ) :
    Signs.Test (fun Y => A.recentMark t ht q (A.earlier j n) j none (A.earlier_le j n) Y +
      A.extraMark t ht q j r₀ n Y)
      (amplification K n * δ * (highConstant S.setup D * (t.edge j).w.ε)^2) := by
  have f := A.recent_quad t ht q (A.earlier j n) j none (A.earlier_le j n)
  have g := A.extra_mark_quad t ht q j r₀ n c.1
  refine ⟨⟨f.1.add g.1,f.2.add g.2⟩,fun Y => ?_⟩
  have y := A.through_bound t ht q _ j wide k₀ m s shared (A.earlier_le j n) kp r₀ n δ d₀
    (Nat.sub_add_cancel c.1) c.2 ((t.edge j).high (t.pairCores q j) Y)
  have h := high_norm s.pos s.plain (t.edge j) (t.pairCores q j) Y
  have a := amplification_nn K n
  refine y.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)).trans_eq ?_)
  ring

theorem combined_value (c : A.onlyPrices t j γ D K p r₀ n δ) :
    |A.localValue t ht q j n + A.extraValue t ht q j r₀ n| ≤
      localCost S D K g (A.h.x j) n * δ := by
  have p₀ := amplification_nn K n
  have b := (A.combined_trace t ht q j wide k₀ m s shared kp r₀ n δ d₀ c).mean (by positivity)
  have y := (geom (separationIndex v l u) hL).distance_pos
  have d : Integrable (A.extraMark t ht q j r₀ n) (t.standard j) :=
    YMCS.Conditioned.full_integrable (A.extra_mark_quad t ht q j r₀ n c.1).1
  rw [localValue,extraValue,← add_div,← integral_add
    (A.recent_integrable t ht q _ j none (A.earlier_le j n)) d,
    abs_div,abs_of_pos y,div_le_iff₀ y]
  refine b.trans_eq ?_
  have f := t.xpos j
  have e : A.h.x j * (t.edge j).w.ε^2 = running (L:=L) (separationIndex v l u) g := by
    rw [t.ratio_eq,Layer.x,mul_assoc,show (t.edge j).w.F * (t.edge j).w.ε^2 = 1 from
      (t.system j).scale,mul_one]
  have e₀ := (eq_div_iff f.ne').mpr ((mul_comm _ _).trans e)
  rw [localCost,mul_pow,e₀]
  unfold running
  ring

#print axioms extra_mark_quad
#print axioms combined_trace
#print axioms combined_value
end Aligned
end YMCS.Torus.ParityClover.Grid
end
