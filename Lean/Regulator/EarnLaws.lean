import IntegratedLog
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

include j p a R hb hm hh hl step reg domain tu
theorem three_income (v : HasLog w A I) :
    HasLog (R.next p) E.output (I.out D₀.cut heat₀) := by
  obtain ⟨V,_,y,z⟩ := j.roots hb p a hm hh R.fits.1 R.fits.2.1
  intro i
  obtain ⟨c,G,hp,e⟩ := v i
  exact j.earns p a R T hp y z hb hm hh hl step tu i reg e domain heat₀

end
end YMCS.Torus.Vacuum.Slice.Continuation
