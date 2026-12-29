import SpectralAssembly
import MovingRead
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

def glue (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) : Letter l M → ℝ := Sum.elim x u

include hu hx in
lemma glue_box : Propagation.Box (glue u x) := by
  rintro (i|i)
  · exact hx i
  exact hu i

lemma out_price (hr : 0 ≤ r) :
    Rows (rawMark l M) (marks l M) hr 1 Conversion.ext := by
  intro i
  rw [Conversion.ext,letter,atomCost]
  simp [YMCS.RowSubstitution.w,Finsupp.support_single,marks]

lemma int_price (hr : 0 ≤ r) :
    Rows (loc (l := l) (M := M)) (marks l M) hr 1 Conversion.int := by
  intro i
  rw [Conversion.int,letter,atomCost]
  simp [YMCS.RowSubstitution.w,Finsupp.support_single,marks]

def extendLow (G : OutputSeries M) (l : ℕ+) := subst G (Conversion.ext (l := l))

lemma extend_cost (hr : 0 ≤ r) (G : OutputSeries M) (U : Set (Scaled l M)) :
    cost (w (marks l M) hr U) (extendLow G l) ≤ cost (w (rawMark l M) hr U) G := by
  have c := AbsoluteComposition.move (marks l M) hr (rawMark l M) hr U id
    G _ (fun _ _ => le_rfl) (out_price hr)
  rw [Set.image_id] at c
  exact c

include hu hx in
lemma extend_read (G : OutputSeries M) :
    evaluate (unitPoint _ (glue_box u x hu hx)) (extendLow G l) = evaluate (unitPoint u hu) G := by
  rw [← eval_eq _ _ (glue_box u x hu hx),← eval_eq _ _ hu]
  exact apply_rows (ImplicitRows.row_norm _ _ _ _ (out_price (le_refl 0)))
    (glue_box u x hu hx) hu (fun i => by rw [Conversion.ext,letter_eval,mul_one]; rfl) _

def matrixTerm (V : SeriesMat l M) (i k : Slot l M) :=
  extendLow (V i k) l * Conversion.int k

def highKick (V : SeriesMat l M) (z : ℝ) (i : Slot l M) :=
  z • ∑ k, matrixTerm V i k

end
end YMCS.Torus.Vacuum.Slice.Continuation
