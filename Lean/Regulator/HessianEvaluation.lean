import AnalyticHessian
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
open ScoreRows.Propagation.Assembly.Moving (Op mat unitMat spectralArg)
variable (R : MixedRecipe b y) (hb : 0 < β) (f : Models F b β τ A)
  (p : 0 < t) (a : t ≤ 1/2)
  (ps : 0 < σ) (pq : 0 < q)
  (c : LocalChoice B E q d hr σ (b/4) t X)
  (z : factor b y * σ < 1/2) (v : AngleSlot M → ℝ) (hv : Propagation.Box v)
  {V : Field M} (u : lift (atField (σ*(b/4)*t) v) = V) (small : Small q V)

include c u small in
lemma graph_real : graph X σ t b v = basePoint E V := by
  have e : Vacuum.coord V = atField (σ*(b/4)*t) v := by rw [← u,inverse_coords]
  rw [graph,basePoint,c.center V small,choose,raw_coords,e]

include R hb f p a ps pq c z hv u small
theorem hessian_evaluation (W : Form (Slice.bare l M τ (normalizedAction β A) V (E.center V))) :
    YMCS.Jacobian.read (unitPoint v hv) (HessianAt R F X σ t) = mat W.op := by
  have g := R.input
  have j := (code_bound R.step ps g p a c small).trans_lt z
  have h : ‖encode l M y (basePoint E V,0)‖ < 1/16 := by rw [code_scale] at j; linarith
  have h₁ := h.trans (by norm_num : (1:ℝ)/16 < 1)
  have l₀ := located R hb f pq c small h₁
  have e := physical_block c small l₀ (regular_triple R hb f h₁)
  have sw := lift_point (j.trans (by norm_num : (1:ℝ)/2 < 1))
  have y₀ := ImplicitRows.row_norm _ _ _ _ (fits_input R c.series ps p a z hr le_rfl)
  have q₀ := input_read (y := y) c.series v hv (by positivity)
  rw [graph_real c v u small] at q₀
  ext i j : 2
  change evaluate _ (physicalSize y • projectReal (subst _ _)) = (W.op _ _ _:ℂ)
  rw [map_smul,Complex.real_smul,project_read _ v hv,
    apply_rows y₀ hv sw q₀,Comparison.unique_form E l₀ W,← test_axis _ i,Stationary.pairing,e,
    hessian_read R hb f h,Complex.ofReal_mul]

end
end YMCS.Torus.Vacuum.Slice.Continuation
