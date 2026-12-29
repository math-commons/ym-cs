import GaugeMasks
import PhysicalMaskReading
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

lemma prices.slower {γ : ℝ} (hγ : 0 ≤ γ) (le : γ ≤ r) {L : Pieces l M}
    (cost₀ : prices hr K L) : prices hγ K L := by
  intro i
  refine (sum_le_sum fun D _ => ?_).trans (cost₀ i)
  exact WilsonFree.cost_le _ _ (fun _ => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right le Metric.diam_nonneg)) _

include j p a R root tr hb hm hh hl step reg tu
theorem three_masks (v : HasLog w A I) :
    MaskedLogs (R.next p).rate.le T.u (R.next p).ρ T.t T.δ E I := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  intro i
  obtain ⟨c,G,hp,e⟩ := v i
  let F₀ := j.family V d (scaleHigh S) w.ρ G
  let L₀ := pieces S T F₀
  have b₀ := j.family_bound p a R.fits root w.pos R.transfer S (P.root_positive hm hh)
    R.jac (hn := le_min P.ha.le w.rate.le) hl hp (min_le_left _ _) (min_le_right _ _) R.rate
  have k := (pieces_price S T F₀ b₀ tu).slower S.disk.data.pos.le (TwoFields.Coarse.no_loss S hl)
  have z₀ (u : AngleSlot M → ℝ) (hu : Propagation.Box u) :
      maskData E (component I i) (halfWidth s*d) T.t T.δ L₀ u := by
    obtain ⟨W,_,_,readV⟩ := tr u hu
    refine ⟨W,?_⟩
    have q₁ := fun Y => j.physical_source u hu p a w.pos R.transfer S T Y W readV root R.fits
      (P.root_positive hm hh) R.jac hb step e
    have v₁ := fun D => masked_read u hu S T F₀ b₀ tu D _ q₁
    have z := mask_actual u hu S T F₀ b₀ tu
    rw [funext v₁] at z
    exact z
  exact ⟨L₀,k,z₀,gauge_masks (Forest.component_admitted reg i) T.tp (T.tp.trans_le T.td)
    (fun _ hu => interior_region (P.contained p R.fits.1 R.fits.2.1 hu)) j.center.matched z₀⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
