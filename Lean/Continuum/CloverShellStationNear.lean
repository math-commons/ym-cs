import CloverShellStationSame
/-! Near-spread control at a fixed link radius for the supplied stationary branch on every rectangle above the side floor. -/
set_option autoImplicit false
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


open scoped Matrix.Norms.L2Operator
open Forest (separation)
open Real
variable {V : Field M} {C₀ K S F P : ℝ}


open ScoreRows.Propagation.Assembly.Moving.Retained
variable {E : Branch l M β τ A} {s : Layer t} {n : ℕ}
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)

open Forest (Tall flat NearSpread restored_near coreWindow)
open Comparison
variable {m H α ε D L δ : ℝ} {w : Allowance}

theorem localized_center (p : 0 < r) (tp : 0 < t) (h : 0 < q) (a : 0 < δ) :
    ∀ᶠ F : ℝ in atTop, ∀ {l : ℕ+} {M : Shape} {n : ℕ} {β τ : ℝ}
      {A : Field (fine l M) → ℝ} {B E : Branch l M β τ A} {σ b d : ℝ}
      {X : Slot l M → OutputSeries M} {V : Field M},
      0 < n → Tall n M → δ*F ≤ n → LocalChoice B E q d p.le σ b t X → 0 < σ*b →
      Small q V → flat (radius F) V → NearSpread (E.center V) V (centerPrice r t) F := by
  filter_upwards [Forest.patch_frames p a (lt_min h zero_lt_one)]
    with F f l M n β τ A B E σ b d X V n₀ z j c pos v w
  have k : 0 ≤ Forest.viewPrice r * √(2*radius F) := by unfold Forest.viewPrice; positivity
  refine ⟨?_,fun e => ?_⟩
  · rw [c.center _ v,choose]
    exact raw_tree_point _
  obtain ⟨g,u,y⟩ := f M n n₀ z j V w (parent l M e.1)
  apply (local_change c pos tp v k e g u y).trans
  rw [Forest.free_exact,centerPrice,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have one : 1 ≤ Forest.spreadCost l := by
    unfold Forest.spreadCost
    nlinarith only [sq_nonneg (8*(l.val:ℝ)),sq_nonneg (14*(l.val:ℝ))]
  exact le_mul_of_one_le_right (by unfold Forest.viewPrice; positivity) one

end
end YMCS.Torus.Vacuum.Slice.Continuation

