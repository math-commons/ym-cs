import SymmetricShell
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


abbrev Bilin (l : ℕ+) (M : Shape) := Space2 l M →L[ℝ] Space2 l M →L[ℝ] ℝ
def ByEntries (T : Bilin l M) (r K : ℝ) :=
  ∀ i j : Slot l M, |T (pulse j.1 j.2) (pulse i.1 i.2)| ≤ weightAt r K i j

lemma expand_form (T : Bilin l M) (x : Space2 l M) :
    T x x = ∑ i : Slot l M, ∑ j : Slot l M, flatten x i * flatten x j *
      T (pulse j.1 j.2) (pulse i.1 i.2) := by
  conv_lhs => rw [← flat_expand x]
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem quadratic_shell {T : Bilin l M} (h : ByEntries T r K)
    (g : 0 < r) (k : 0 ≤ K) (x : Space2 l M) :
    |T x x| ≤ shellFee l r K * ‖x‖^2 := by
  have p (i j : Slot l M) : 0 ≤ weightAt r K i j := mul_nonneg (Real.exp_pos _).le k
  have s (i j : Slot l M) : weightAt r K i j = weightAt r K j i := by
    rw [weightAt,weightAt,dist_comm]
  rw [expand_form,← flat_sq]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (half_schur p s (slot_shell g k) (flatten x)))
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (by positivity)

lemma triple_sup {x : Colour.Triple} {a : ℝ} (p : 0 ≤ a) (h : ∀ i, |x i| ≤ a) :
    ‖x‖ ≤ 3*a := by
  have z : ‖x‖^2 ≤ ∑ _ : Axis, a^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
  simp [Axis] at z
  nlinarith [norm_nonneg x]

end
end YMCS.Torus.Vacuum.Slice.Continuation
