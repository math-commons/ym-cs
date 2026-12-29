import GramOrigin
/-!
# The carried value at each site and its stationary center
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open ScoreRows ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open Comparison YMCS.SeriesGradient
noncomputable section
variable {l : ℕ+} {M : Shape} {r ρ t J m H d δ τ β K : ℝ}
  {G : Dens M} {w : Ledger} {A Q : Field M → ℝ} {I : Laws M} {k : ℕ}
variable {A₀ : Field (fine l M) → ℝ}
  {B E : Branch l M β τ A₀} {s : Layer t} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  {V : SeriesMat l M} {z : ℝ}
  (u : AngleSlot M → ℝ) (hu : Propagation.Box u)
  (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)
  (pr : 0 < ρ) (room : s.b*δ ≤ ρ)
include hu in

theorem collapse_read (X : Series (Letter l M)) :
    evaluateReal (subst X (collapse l M)) u = evaluateReal X (glue u 0) := by
  have hz : Propagation.Box (0:Slot l M → ℝ) := fun _ => by simp
  have hh := glue_box u 0 hu hz
  have e (i) : evaluate (unitPoint u hu) (collapse l M i) = (glue u 0 i:ℂ) := by
    cases i with
    | inl i => simp [collapse,glue]
    | inr i =>
      change evaluate _ (letter i 1) = _
      rw [letter_eval,mul_one]
      rfl
  exact apply_rows (ImplicitRows.row_norm _ _ _ _ (collapse_price (le_refl 0))) hu hh e _

namespace Realization
include hu p a f h ev pr room
theorem center_parts (F : Dens (fine l M)) :
    ∃ v : AngleSlot (fine l M) → ℝ, Propagation.Box v ∧
      lift (atField ρ v) = E.center (outputLink s d u) ∧
      ∀ i : Site M, evaluateReal (centerTransfer (j.carried V d z ρ F) i) u =
        ∑ y : Site (fine l M) with parent l M y = i, evaluateReal (F y) v := by
  have hx : Propagation.Box (0:Slot l M → ℝ) := fun _ => by simp
  let v := carriedPoint E s P.y d z ρ O u 0
  obtain ⟨hv,eq,_⟩ := j.carried_read u 0 hu hx p a f h O ev pr room F
  rw [jump_zero,show (0:Space2 l M).ofLp = 0 from rfl,Slice.still] at eq
  refine ⟨v,hv,eq,fun i => ?_⟩
  rw [centerTransfer,eval_eq _ _ hu,map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← eval_eq,collapse_read u hu,carried,sourceSite]
  have b₀ := j.previous_box u 0 hu hx p a f h O ev pr room
  exact (apply_rows (ImplicitRows.row_norm _ _ _ _ (j.previous_price p a f h pr room))
    (glue_box u 0 hu hx) b₀ (j.previous_read u 0 hu hx p a f h O ev) _).trans
      (apply_rows (ImplicitRows.row_norm _ _ _ _ (free_price (le_refl 0) l M one_pos le_rfl))
        b₀ (free_point one_pos le_rfl _ b₀) (on_angles _ b₀) _)

end Realization

#print axioms collapse_read
#print axioms Realization.center_parts

end
end YMCS.Torus.Vacuum.Slice.Continuation
