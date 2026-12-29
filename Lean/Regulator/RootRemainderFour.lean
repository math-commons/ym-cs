import RootExpansion
import QuarticReplacement
/-! Sum the second gauge comparison over the root, keeping the
decay of the root column. Add the first comparison on the raw slots. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {b r : ℝ} {e : Site M × Axis} {T : Series (Letter l M)}
open RootGauge Infinitesimal Assembly.Smoothing
variable {I J : Type} {R : ℝ}
namespace SmoothedStep
variable (Y : I → SmoothedStep l τ r R) (hr : 0 < r) (hR : 0 ≤ R)
    (a b c d : ∀ i, AngleSlot (Y i).s.M) (o : ∀ i, AngleSlot (fine l (Y i).s.M))
    (ht : 0 < τ)

def difference4 (y : SmoothedStep l τ r R) (b c d : AngleSlot y.s.M)
    (o : AngleSlot (fine l y.s.M)) :=
  D₄ y.s.incoming 0 (unit o) (y.smooth b) (y.smooth c) (y.smooth d) -
  D₄ y.s.incoming 0 (unit o) (y.rooted o b) (y.rooted o c) (y.rooted o d)

def remainder4 (y : SmoothedStep l τ r R) (a b c d : AngleSlot y.s.M) :=
  D₄ y.s.incoming 0 (y.raw a) (y.raw b) (y.raw c) (y.raw d) -
    ∑ o, y.smooth a o * D₄ y.s.incoming 0 (unit o)
      (y.rooted o b) (y.rooted o c) (y.rooted o d)

lemma decompose4 (y : SmoothedStep l τ r R) (a b c d : AngleSlot y.s.M) :
    y.remainder4 a b c d =
      (D₄ y.s.incoming 0 (y.raw a) (y.raw b) (y.raw c) (y.raw d) -
       D₄ y.s.incoming 0 (y.smooth a) (y.smooth b) (y.smooth c) (y.smooth d)) +
      ∑ o, y.smooth a o * y.difference4 b c d o := by
  have g := congrArg (fun x => D₄ y.s.incoming 0 x (y.smooth b) (y.smooth c) (y.smooth d))
    (split_inputs (y.smooth a))
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] at g
  unfold remainder4 difference4
  simp only [mul_sub,sum_sub_distrib,g]
  abel

include hr hR ht in
set_option maxHeartbeats 560000 in
theorem remainder_est4 (k : AllStages l τ 3) :
    Tight (fun i => {(Y i).mark (a i)} ∪ ({(Y i).mark (b i)} ∪ ({(Y i).mark (c i)} ∪ ({(Y i).mark (d i)}))))
      (fun i => (Y i).remainder4 (a i) (b i) (c i) (d i)) := by
  have old := replace_four (fun i => (Y i).s) ht k
    (smoothing_pair Y hr hR a)
      (smoothing_pair Y hr hR b)
      (smoothing_pair Y hr hR c)
      (smoothing_pair Y hr hR d)
  have q : Local (fun i => {(Y i).mark (b i)} ∪ ({(Y i).mark (c i)} ∪ ({(Y i).mark (d i)})))
      (fun i => siteOf l (Y i).s.M)
      (fun i => (Y i).difference4 (b i) (c i) (d i)) := by
    intro J u o
    have e := replace_four (fun j => (Y (u j)).s) ht k
      (GaugePair.refl (pulse_column (Y ∘ u) o))
      (rooted_pair (Y ∘ u) hr hR (fun j => b (u j)) o)
      (rooted_pair (Y ∘ u) hr hR (fun j => c (u j)) o)
      (rooted_pair (Y ∘ u) hr hR (fun j => d (u j)) o)
    apply e.shrink
    rintro j x (v|v)
    · exact Or.inl v
    · exact Or.inr v
  have t := smooth_column Y hr hR a
  have j := t.est.contract q (pack_fine l (fun i => (Y i).s.M)) t.hit
  exact (old.add j).by_eq (fun i => decompose4 (Y i) (a i) (b i) (c i) (d i))

end SmoothedStep
end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
