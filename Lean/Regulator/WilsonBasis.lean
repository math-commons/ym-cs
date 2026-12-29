import ClassicalOrbit

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)


def letters (e : Site M × Axis) (k : Axis) : OutputSeries M := letter (e,k) 1

lemma fit_letter (e : Site M × Axis) (k : Axis) :
    cost (w (fineMark M) hr {locate e.1}) (letters e k) ≤ 1 := by
  rw [letters,letter,atomCost]
  simp [fineMark,w,Finsupp.support_single]

def singlePlace (M : Shape) : Placement (AngleSlot M) M := fun e k => (e,k)
def rows (T : Axis → Series Axis) (i : AngleSlot M) := subst (T i.2) (letters i.1)
def args (ρ b : ℝ) (v : AngleSlot M → ℝ) (i : AngleSlot M) :=
  parameter ρ (b • assemble M v i.1) i.2

variable {T : Axis → Series Axis} (g : Recipe ρ b T)
include g
lemma input_rows (i : AngleSlot M) :
    cost (w (fineMark M) hr {fineMark M i}) (rows T i) ≤ 1 :=
  attach_one hr g _ _ _ (fit_letter hr i.1) i.2

lemma input_read (v : AngleSlot M → ℝ) (hv : Box v) :
    Box (args ρ b v) ∧
    (∀ j, evaluate (unitPoint v hv) (rows T j) = (args ρ b v j:ℂ)) ∧
    linksOf (angles (singlePlace M) ρ (args ρ b v)) = lift (atField b v) := by
  have t (e : Site M × Axis) (k : Axis) :
      evaluate (unitPoint v hv) (letters e k) = (assemble M v e k:ℂ) := by
    rw [letters,letter_eval,mul_one]
    rfl
  have z := fun e => read_one (le_refl (0:ℝ)) g _ _ _ (fit_letter _ e) _ _ (t e)
  exact ⟨fun j => (z j.1).1 j.2,fun j => (z j.1).2.1 j.2,funext fun e => (z e).2.2⟩

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
