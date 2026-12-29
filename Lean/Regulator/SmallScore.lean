import PreconditionPrice
import LinearCenter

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

abbrev Letter (l : ℕ+) (M : Shape) := Slot l M ⊕ AngleSlot M
abbrev Expansion (l : ℕ+) (M : Shape) := Slot l M → Series (Letter l M)

def marks (l : ℕ+) (M : Shape) : Letter l M → Scaled l M :=
  Sum.elim loc (rawMark l M)

def lin (t : ℝ) (i : Slot l M) := responseLine B i.1 i.2 t
def extRows (M : Shape) (t : ℝ) (i : AngleSlot M) := letter i t
def nl (σ : ℝ) (G : Expansion l M) :=
  combine W (fun i => residual σ (G i))

lemma inputs (p : 0 ≤ t) (h : t ≤ 1/2) :
    Rows (rawMark l M) (rawMark l M) hr (1/2) (extRows M t) := by
  intro i
  rw [extRows,letter,atomCost]
  simpa [w,Finsupp.support_single,abs_of_nonneg p] using h

theorem fit (b : ∀ j, derivativeRow (response B) r j ≤ R)
    (e : r ≤ α) (a : Moment (anchor l M) (inverse W) α D)
    (p : 0 ≤ t) (h : t ≤ 1/2) (v : t*R ≤ 1/4)
    (s : 0 < σ) (d : σ ≤ 1) (k : 0 ≤ K) (z : 3*D*(σ*K) ≤ 1/8)
    {G : Expansion l M} (g : Rows loc (marks l M) hr K G) :
    ImplicitRows.Small loc (rawMark l M) hr (lin B t) (nl W σ G) (extRows M t) := by
  refine ⟨fun i => (line_price B i.1 i.2 hr p).trans ((mul_le_mul_of_nonneg_left
    (b i.1) p).trans v),?_,inputs hr p h⟩
  have c : Rows loc (marks l M) hr (σ*K) (fun i => residual σ (G i)) :=
    fun i => residual_bound s d _ _ (g i)
  exact fun i => (price W hr _ e a (mul_nonneg s.le k) c i).trans z


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
