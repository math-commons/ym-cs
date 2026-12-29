import GramFrames
/-!
# Frame changes and the exact residual price of a real correction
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


variable {b c : ℝ} {F : Dens M} {hr : 0 ≤ r}

theorem LocalVariation.paid (h : pays hr K G) (ρ : ℝ) : LocalVariation ρ (2*K) G := by
  intro v u hv hu _ _ i
  have le (x : AngleSlot M → ℝ) (hx : Propagation.Box x) :
      |(evaluateReal (G i) x).re| ≤ K := by
    rw [eval_eq _ _ hx]
    exact (Complex.abs_re_le_norm _).trans
      ((contract _ _).trans ((boundNorm _ _).trans (h i)))
  linarith only [(abs_le.mp (le u hu)).2,(abs_le.mp (le v hv)).1]

lemma LocalVariation.sum (a : LocalVariation ρ b G) (e : LocalVariation ρ c F) :
    LocalVariation ρ (b+c) (G+F) := by
  intro v u hv hu g z i
  simp only [Pi.add_apply,eval_eq _ _ hv,eval_eq _ _ hu,map_add,Complex.add_re]
  rw [← eval_eq,← eval_eq,← eval_eq,← eval_eq]
  linarith only [a v u hv hu g z i,e v u hv hu g z i]

lemma local_total (G F : Dens M) (u : AngleSlot M → ℝ) (h : Propagation.Box u) :
    YMCS.SeriesGradient.total (G+F) u =
    YMCS.SeriesGradient.total G u + YMCS.SeriesGradient.total F u := by
  simp only [YMCS.SeriesGradient.total,Pi.add_apply,eval_eq _ _ h,map_add,sum_add_distrib]

variable {s : Layer t} (P : MatrixAllowance l r m H s)

def smallPrice (P : MatrixAllowance l r m H s) :=
  logAllowance l P.α P.L P.ratio + 1

lemma smallPrice_pos : 0 < smallPrice P := by
  have b := P.lp
  have c := P.ratio_pos
  have u := sub_pos.mpr P.ratio_lt
  unfold smallPrice logAllowance diskCost
  positivity

def framePrice (P : MatrixAllowance l r m H s) (b : ℝ) :=
  2*smallPrice P + bundleCost l b

lemma framePrice_nn (h : 0 ≤ b) : 0 ≤ framePrice P b := by
  have := smallPrice_pos P
  unfold framePrice bundleCost
  positivity

#print axioms LocalVariation.paid
#print axioms LocalVariation.sum
#print axioms framePrice_nn

end
end YMCS.Torus.Vacuum.Slice.Continuation
