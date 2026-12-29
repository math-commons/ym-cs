import UniformCutPrefix
import MatrixGerm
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
open WilsonFree (reflected reflect_eval reflect_cost unit_real)
variable {J : Type}

def projectReal (F : Series J) := (1/2:ℝ) • (F + reflected F)

lemma project_price (w : Weight (J →₀ ℕ)) (F : Series J) :
    cost w (projectReal F) ≤ cost w F := by
  have e := addCost w F (reflected F)
  rw [reflect_cost] at e
  rw [projectReal,scaleCost,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith

lemma project_read (F : Series J) (u : J → ℝ) (h : Propagation.Box u) :
    evaluate (unitPoint u h) (projectReal F) = ((evaluateReal F u).re:ℂ) := by
  rw [projectReal,map_smul,map_add,reflect_eval _ (unit_real _ _),eval_eq F u h]
  apply Complex.ext <;> simp [Complex.real_smul]
  ring

open Metric
lemma pair_weight {I Y : Type} [PseudoMetricSpace Y] [Finite Y] (p : I → Y) (q : J → Y)
    (h : 0 ≤ r) (i j : I) (F : Series J) :
    cost ((actual p q h).edge i j) F ≤
      Real.exp (r * dist (p i) (p j)) * cost (w q h {p j}) F := by
  rw [cost,cost,← tsum_mul_left]
  refine (SpatialCost.converges _ _).tsum_le_tsum ?_
    ((SpatialCost.converges _ _).mul_left _)
  intro m
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [SpatialCost.actual,w,← Real.exp_add,← mul_add,Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ h
  rw [← diam_pair]
  let U := {p j} ∪ q '' (m.support : Set J)
  have sub : positions p q i j m ⊆ ({p i,p j} : Set Y) ∪ U := by
    rintro z (rfl|rfl|v)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    exact Or.inr (Or.inr v)
  exact (diam_mono sub (Set.toFinite _).isBounded).trans
    (diam_union' ⟨p j,Or.inr rfl,Or.inl rfl⟩)

end
end YMCS.Torus.Vacuum.Slice.Continuation
