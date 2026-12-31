import ParityEarlyRead
import ParityRootBand
/-!
# Any fixed lag suffices for the mixed single marks in the short-distance limit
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


def earlier (n : ℕ) : Fin (A.h.n+1) := ⟨j.val-n,lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

lemma earlier_le : A.earlier j n ≤ j := Nat.sub_le _ _

def pastValue := (∫ Y, A.pastIntegrand t ht q (A.earlier j n) j (A.earlier_le j n) Y
    ∂t.standard j) / distance L (fraction (separationIndex v l u))

def pastBand (b n : ℕ) :=
  (∑ j ∈ middle A.h.n w b, A.pastValue t ht q j n) - A.complement t ht q b

def recentBandPrice (r : Rule S.setup) (γ D K g : ℝ) (b n : ℕ) :=
  ∑ j : Fin (2*b), recentRate r γ D K n (position l j) * (g/4)^2

include wide k₀ m s shared kp

theorem recent_scaled :
    |A.mixedValue t ht q j - A.pastValue t ht q j n| ≤
      recentRate r γ D K n (A.h.x j) * (g/4)^2 * distance L (fraction (separationIndex v l u)) := by
  have c := (A.phase_reduction t ht q j wide k₀ m kp s).1
  have e : j.val ≤ (A.earlier j n).val+n := by dsimp [earlier]; omega
  have k := A.recent_read t ht q (A.earlier j n) j wide k₀ m s shared (A.earlier_le j n) n e
  have y := (geom (separationIndex v l u) hL).distance_pos
  rw [mixedValue,pastValue,A.past_identity,integral_sub c k.1,k.2,← sub_div,
    sub_sub_cancel,abs_div,abs_of_pos y,div_le_iff₀ y]
  refine (A.recent_cov t ht q (A.earlier j n) j wide k₀ m s shared
    (A.earlier_le j n) n e).trans_eq ?_
  unfold running
  ring

theorem recent_band (hg : 0 < g) (hu : b ≤ u) (hw : b ≤ w) :
    |A.mixedBand t ht q b - A.pastBand t ht q b n| ≤
      recentBandPrice r γ D K g b n * distance L (fraction (separationIndex v l u)) := by
  rw [mixedBand,pastBand,sub_sub_sub_cancel_right,← sum_sub_distrib,
    middle_sum A.length hu hw,recentBandPrice,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have e := A.recent_scaled t ht q (A.index hu hw j) wide k₀ m s shared n kp
  rw [A.relative hu hw hg] at e
  exact e

#print axioms recent_scaled
#print axioms recent_band
end Aligned
end YMCS.Torus.ParityClover.Grid
end
