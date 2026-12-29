import SingleLink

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

open Angular
variable {ρ b : ℝ}

variable {T : Axis → Series Axis} (d : Recipe ρ b T)
    (v : Letter l M → ℝ) (hv : ∀ j, |v j| ≤ 1)


def freeIn (e : Edge l M) (k : Axis) : Series (Letter l M) :=
  if h : marked l M e then 0 else letter (.inl (⟨e,h⟩,k)) 1

def coarseIn (l : ℕ+) (e : Site M × Axis) (k : Axis) : Series (Letter l M) :=
  letter (.inr (e,k)) 1

lemma free_fit (e : Edge l M) (k : Axis) :
    cost (w (marks l M) hr {scaledSite l e.1}) (freeIn e k) ≤ 1 := by
  rw [freeIn]
  split
  · rw [zeroCost]; norm_num
  rw [letter,atomCost]
  simp [w,Finsupp.support_single,marks,loc,anchor]

lemma coarse_fit (e : Site M × Axis) (k : Axis) :
    cost (w (marks l M) hr {corner l M e.1}) (coarseIn l e k) ≤ 1 := by
  rw [coarseIn,letter,atomCost]
  simp [w,Finsupp.support_single,marks,rawMark]

lemma free_eval (e : Edge l M) (k : Axis) :
    evaluate (unitPoint v hv) (freeIn e k) = (fill (jointCL l M v).2 e k : ℂ) := by
  rw [freeIn,fill]
  split
  · simp
  rw [letter_eval,mul_one]
  rfl

lemma coarse_eval (e : Site M × Axis) (k : Axis) :
    evaluate (unitPoint v hv) (coarseIn l e k) = ((jointCL l M v).1 e k : ℂ) := by
  rw [coarseIn,letter_eval,mul_one]
  rfl

def center (l : ℕ+) (M : Shape) : Both l M → Scaled l M :=
  Sum.elim (fun j => scaledSite l j.1.1) (fun j => corner l M j.1.1)

def dataRows (l : ℕ+) (M : Shape) (T : Axis → Series Axis) :
    Both l M → Series (Letter l M) :=
  Sum.elim (fun j => subst (T j.2) (freeIn j.1)) (fun j => subst (T j.2) (coarseIn l j.1))

def params (ρ b : ℝ) (v : Letter l M → ℝ) : Both l M → ℝ :=
  Sum.elim (fun j => parameter ρ (b • fill (jointCL l M v).2 j.1) j.2)
    (fun j => parameter ρ (b • (jointCL l M v).1 j.1) j.2)

include d in
lemma data_fit (j : Both l M) :
    cost (w (marks l M) hr {center l M j}) (dataRows l M T j) ≤ 1 := by
  rcases j with j|j
  · exact attach_one hr d _ _ _ (free_fit hr j.1) j.2
  exact attach_one hr d _ _ _ (coarse_fit hr j.1) j.2


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
