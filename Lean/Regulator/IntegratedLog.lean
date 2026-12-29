import FullFactor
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
include j p a R root tr hb hm hh hl step reg e domain tu hp
theorem earns :
    ∃ c₁ G₁, pays (R.next p).rate.le (R.next p).K G₁ ∧
      income E.output (component (I.out D₀.cut heat₀) i) (R.next p).ρ c₁ G₁ := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have b₀ := j.family_bound p a R.fits root w.pos R.transfer S (P.root_positive hm hh)
    R.jac (hn := le_min P.ha.le w.rate.le) hl hp (min_le_left _ _) (min_le_right _ _) R.rate
  have y := j.fixed_price p a R hp root hb hm hh hl
  obtain ⟨q₁,G₁,g₁,e₁⟩ := integral_series S T _ _ hl b₀ tu y
  have h₀ := common_positive T l M τ (add_pos hh (half_pos hm))
  refine ⟨(commonUnit l M τ (H+m/2) T:ℂ) * c * Complex.exp q₁,G₁,g₁,
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h₀.ne') e.1)
      (Complex.exp_ne_zero _),fun v hv => ?_⟩
  change component _ _ (outputLink s d v) = _ * Complex.exp (-(E.output (outputLink s d v):ℂ) + _)
  rw [j.full_factor v hv p a R T root tr hb hm hh step tu i reg e domain heat₀ b₀,← e₁ v hv,
    Complex.exp_add,Complex.exp_add]
  ring
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
