import LogReserve
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)


open MeasureTheory
open ScoreRows.Propagation.Assembly.Moving
open YMCS.Vertices Comparison
open Forest (LawIndex component)
variable {w : Ledger} {S : Scale l m H} (R : Room P w S d δ)
  (T : Parameters)
  {G : Dens (fine l M)}
  (hp : pays w.rate.le w.K G)
  (root : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (tr : ReadsRoots E (halfWidth s*d) (m/2) (H+m/2) (j.matrix d) V)
  (hb : 0 < β) (hm : 0 < m) (hh : 0 < H) (hl : 2 ≤ l.val)
  (step : β*T.t^2 = (l.val:ℝ))
  (tu : TwoFields.Coarse.Ready S (totalFee w.K s.bound) T)
  {D₀ : Window l M} {I : Laws (fine l M)} {c : ℂ}
  (i : LawIndex) (reg : I.Regular) (e : income A (component I i) w.ρ c G)
  {w₀ : Allowance} (domain : WindowStep w₀ s.next E D₀ T.t T.δ)
  (heat₀ : 0 ≤ heat τ T.t)

namespace Realization

def fixedPart (j : Realization g P B E) (V : SeriesMat l M) (d z ρ : ℝ)
    (G : Dens (fine l M)) : Dens M :=
  rawLog (H+m/2) (j.matrix d) + centerTransfer (j.carried V d z ρ G)

include hp R p a root hb hm hh hl
theorem fixed_price :
    pays S.disk.data.pos.le
      (logAllowance l P.α P.L P.ratio + transferFee l (min P.α w.r) w.K)
      (j.fixedPart V d (scaleHigh S) w.ρ G) := by
  have y := j.spectrum hb p a hm hh R.fits.1 R.fits.2.1
  have b₁ := raw_log_price y P.lp.le P.ratio_pos.le
  have k := le_min P.ha.le w.rate.le
  have b₂ := transfer_price _ w.nn (j.carried_bound (hn := k) p a R.fits root
    w.pos R.transfer hl hp (min_le_left _ _) (min_le_right _ _))
  intro i
  rw [fixedPart,Pi.add_apply]
  exact (addCost _ _ _).trans (add_le_add
    ((lower_price _ _ _ (R.low.trans (min_le_left _ _)) _ _).trans (b₁ i))
    ((lower_price _ _ _ R.low _ _).trans (b₂ i)))

omit hp root hl hb hm hh a p R in
include hu in
lemma fixed_read :
    YMCS.SeriesGradient.total (j.fixedPart V d (scaleHigh S) w.ρ G) u =
      (1/2:ℝ) • evaluate (unitPoint u hu) (logMat (H+m/2) (j.matrix d)).trace +
      YMCS.SeriesGradient.total (j.carried V d (scaleHigh S) w.ρ G) (glue u 0) := by
  rw [← transfer_read u hu,← raw_log_read u hu]
  simp only [fixedPart,YMCS.SeriesGradient.total,Pi.add_apply,eval_eq _ _ hu,map_add,
    sum_add_distrib]
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
