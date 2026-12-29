import OutputSubstitution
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

abbrev Entries (l : ℕ+) (M : Shape) := Edge l M ⊕ (Site M × Axis)
def chargeSite (l : ℕ+) (M : Shape) : Entries l M → Site M :=
  Sum.elim (fun i => parent l M i.1) (fun i => i.1)

lemma near_site (i : Entries l M) :
    dist (Slice.corner l M (chargeSite l M i)) (placeAt l M i) ≤ 3 := by
  cases i with
  | inl x => exact pin_bound x.1
  | inr x => simp [chargeSite,placeAt]

theorem count_site (l : ℕ+) (x : Site M) :
    (#(univ.filter (fun i => chargeSite l M i = x)):ℝ) ≤
      3*((l.val:ℝ)^3+1) := by
  rw [← sum_boole, Fintype.sum_sum_type]
  change (∑ i : Edge l M, if parent l M i.1 = x then (1:ℝ) else 0) +
    (∑ i : Site M × Axis, if i.1 = x then (1:ℝ) else 0) ≤ _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  change (∑ y : Site (fine l M), ∑ _i : Axis, if parent l M y = x then (1:ℝ) else 0) +
    (∑ y : Site M, ∑ _i : Axis, if y = x then (1:ℝ) else 0) ≤ _
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  simp only [sum_boole]
  have h : (#(univ.filter (fun y => parent l M y = x)):ℝ) ≤ (l.val:ℝ)^3 := by
    exact_mod_cast cube l x
  simp only [filter_eq',mem_univ,if_true,card_singleton,Nat.cast_one]
  norm_num
  linarith

def block (F : Entries l M → Series (Letter l M)) (X : Slot l M → OutputSeries M)
    (σ t : ℝ) (x : Site M) :=
  ∑ j ∈ univ.filter (fun i => chargeSite l M i = x), subst (F j) (transmit X σ t)

lemma block_eval (F : Entries l M → Series (Letter l M)) (v : AngleSlot M → ℝ)
    (hv : Propagation.Box v) :
    YMCS.SeriesGradient.total (block F X σ t) v =
      ∑ i, evaluate (unitPoint v hv) (subst (F i) (transmit X σ t)) := by
  simp only [YMCS.SeriesGradient.total,block,eval_eq _ _ hv,map_sum,sum_fiberwise]

end
end YMCS.Torus.Vacuum.Slice.Continuation
