import MixedRelative
import FullFactor
/-!
# Unchanged factorization on the low disk
-/
set_option autoImplicit false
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
/-- Only the outputs on the series disk enter the identification. -/
def ExactDisk (E : Branch l M β τ A) (D₀ : Window l M) (b ε δ : ℝ) : Prop :=
  ∀ (v : AngleSlot M → ℝ), Propagation.Box v →
    ∀ W : Form (leftAction E (atField b v)), Identifies D₀ W ε (δ/ε)

variable {w : Ledger} {S : Scale l m H} (R : Room P w S d δ)
  (T : Parameters)
  {G : Dens (fine l M)}
  (hp : pays w.rate.le w.K G)
  (root : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (tr : ReadsRoots E (halfWidth s*d) (m/2) (H+m/2) (j.matrix d) V)
  (hb : 0 < β) (hm : 0 < m) (hh : 0 < H) (hl : 2 ≤ l.val)
  (step : β*T.t^2 = (l.val:ℝ))
  (tu : TwoFields.Coarse.Ready S (totalFee 1 s.bound) T)
  (light : Mixed.light T * w.K ≤ 1)
  {D₀ : Window l M} {I : Laws (fine l M)} {c : ℂ}
  (i : LawIndex) (reg : I.Regular) (e : income A (component I i) w.ρ c G)
  (domain : ExactDisk E D₀ (halfWidth s*d) T.t T.δ)
  (heat₀ : 0 ≤ heat τ T.t)

namespace Realization
include hu p a R root tr hb hm hh step reg e domain heat₀ tu
variable [LinearOrder (Free l M)]
theorem mixed_factor
    (b₀ : TwoFields.Anchors S (TwoFields.corners l M) (totalFee w.K s.bound)
      (j.family V d (scaleHigh S) w.ρ G)) :
    component (I.out D₀.cut heat₀) i (outputLink s d u) =
      (commonUnit l M τ (H+m/2) T:ℂ) * c * Complex.exp (-(E.output (outputLink s d u):ℂ)) *
        (Complex.exp (YMCS.SeriesGradient.total (j.fixedPart V d (scaleHigh S) w.ρ G) u) *
          mixIntegral S T (j.family V d (scaleHigh S) w.ρ G) u hu) := by
  obtain ⟨W,_,readM,readV⟩ := tr u hu
  have n := domain u hu W
  have inc := j.center_income u hu p a w.pos R.transfer S W readV root R.fits e
  have non : component I i (E.center (outputLink s d u)) ≠ 0 := by
    rw [inc]; exact mul_ne_zero e.1 (Complex.exp_ne_zero _)
  have v₁ := j.spectrum hb p a hm hh R.fits.1 R.fits.2.1
  have v₂ := positive_determinant P.ha.le E P.lp.le P.ratio_pos.le v₁ _ readM
  have v₃ := common_weight T W hb step (add_pos hh (half_pos hm)) v₂ inc
  have v₄ := j.mixed_relative u hu p a w.pos R.transfer S T W readV root R.fits
    (P.root_positive hm hh) R.jac hb step e b₀ tu
  change component _ _ (lift (atField _ _)) = _
  rw [Forest.component_out,n.absolute W volume T.tp
    (div_pos (T.tp.trans_le T.td) T.tp) (Forest.component_admitted reg i) non]
  refine (congrArg₂ (· * ·) v₃ v₄).trans ?_
  rw [← mul_assoc,j.fixed_read u hu]
  rfl
end Realization


#print axioms Realization.mixed_factor
end
end YMCS.Torus.Vacuum.Slice.Continuation
