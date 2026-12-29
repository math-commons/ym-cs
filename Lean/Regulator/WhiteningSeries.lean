import MixedAlphabet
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

lemma term_price (hr : 0 ≤ r) (V : SeriesMat l M) (i k : Slot l M) :
    cost (w (marks l M) hr {loc i}) (matrixTerm V i k) ≤
    cost ((geo l M hr).edge i k) (V i k) := by
  rw [geo,YMCS.Jacobian.double_cost]
  refine (Assembly.Moving.forget hr _ _ (loc k) _).trans ?_
  refine (attach _ hr (show loc k ∈ ({loc i,loc k} : Set _) by simp) _ _).trans ?_
  exact (mul_le_of_le_one_right (SpatialCost.nonneg _ _) (int_price hr k)).trans
    (extend_cost hr _ _)

theorem kick_price (h : YMCS.KernelRows.Rows (geo l M hr) V K) (p : 0 < z) :
    Rows loc (marks l M) hr (z*K) (highKick V z) := by
  intro i
  rw [highKick,scaleCost,abs_of_pos p]
  exact mul_le_mul_of_nonneg_left ((sumCost _ _ _).trans
    ((sum_le_sum fun k _ => term_price hr V i k).trans (h i))) p.le

def jump (O : Op l M) (z : ℝ) (x : Slot l M → ℝ) := z • O (ScoreRows.vector x)

include hu hx in
theorem kick_read (i : Slot l M) (O : Op l M)
    (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O) :
    evaluate (unitPoint _ (glue_box u x hu hx)) (highKick V z i) =
      (jump O z x i.1 i.2 : ℂ) := by
  have e (k : Slot l M) :
      evaluate (unitPoint _ (glue_box u x hu hx)) (Conversion.int k) = (x k:ℂ) := by
    rw [Conversion.int,letter_eval,mul_one]; rfl
  have m₀ (k : Slot l M) :
      evaluate (unitPoint u hu) (V i k) = (O (pulse k.1 k.2) i.1 i.2:ℂ) :=
    congrArg (fun A => A i k) ev
  rw [highKick,map_smul,map_sum]
  change z • _ = ((z * O (ScoreRows.vector x) i.1 i.2 : ℝ):ℂ)
  rw [apply_op i O,Complex.ofReal_mul,Complex.ofReal_sum,Complex.real_smul]
  simp only [matrixTerm,map_mul,e,extend_read u x hu hx,m₀,Complex.ofReal_mul]
  rfl

end
end YMCS.Torus.Vacuum.Slice.Continuation
