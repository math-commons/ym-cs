import CombinedInput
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

def outputLink (s : Layer t) (d : ℝ) (u : AngleSlot M → ℝ) :=
  lift (atField (halfWidth s*d) u)
def argumentAt (E : Branch l M β τ A) (s : Layer t) (y d z : ℝ) (O : Op l M)
    (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  encode l M y (basePoint E (outputLink s d u),jump O z x)

namespace Realization
include hu hx p f ev

theorem together_read (i : MixedIndex l M) :
    evaluate (unitPoint _ (glue_box u x hu hx)) (j.together V d z i) =
      (argumentAt E s P.y d z O u x i:ℂ) := by
  cases i with
  | inl i =>
    change evaluate _ (P.y⁻¹ • highKick V z i) = _
    rw [map_smul,kick_read u x hu hx i O ev,Complex.real_smul,← Complex.ofReal_mul]
    rfl
  | inr i =>
    rw [together,Sum.elim_inr,j.static_read u x hu hx p f.1 f.2.1]
    cases i <;> rfl

include j h a
theorem argument_bound (i : MixedIndex l M) : |argumentAt E s P.y d z O u x i| ≤ δ := by
  have g₀ := ImplicitRows.row_norm _ _ _ _ (j.together_price p a f h) i
  have q₀ := (contract (unitPoint _ (glue_box u x hu hx)) _).trans g₀
  change ‖evaluate _ _‖ ≤ δ at q₀
  rw [j.together_read u x hu hx p f O ev,Complex.norm_real,Real.norm_eq_abs] at q₀
  exact q₀

lemma argument_box : Propagation.Box (argumentAt E s P.y d z O u x) :=
  fun i => (j.argument_bound u x hu hx p a f h O ev i).trans f.2.2.2.2.1
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
