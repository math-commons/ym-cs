import BudgetHessian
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

variable {F : Entries l M → Series (Letter l M)} {p : Space M × Space2 l M}
  (R : MixedRecipe b y) (hb : 0 < β) (a : Models F b β τ A)
  (h : ‖encode l M y (p,0)‖ < 1)
variable (k : AnchoredCost F hr K (placeAt l M))
variable {m H : ℝ}

include R hb a
theorem agrees_zero (E : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ) :
    SliceH β τ A 0 = Stationary.block (Slice.physical E) 0 := by
  obtain ⟨o,s,g,_⟩ := data old
  have u := regular_physical E s o ht g
  have f := regular_triple R hb a (z := (0,0)) (by rw [Prod.mk_zero_zero,map_zero,norm_zero]; norm_num)
  rw [SliceH,← Stationary.vertical f,← Stationary.vertical u]
  simp only [triple,mixedEnergy,Prod.fst_zero,Prod.snd_zero,Slice.physical,lift_zero,raw_zero,
    center_one]

include k
theorem moving_moment {T : Space2 l M →ₗ[ℝ] Space2 l M}
    (z : ‖codeAt y p‖ < 1/2) (g : 0 < r) (kk : 0 ≤ K)
    (u : RepresentsBlock (SliceH β τ A p) T) :
    Moment (anchor l M) T (r/4) (rowFee l r y K) := by
  refine shell_moment u ?_ (by positivity) (mul_nonneg (ps_pos R.step).le kk)
  rw [show r/4 + r/4 = r/2 by ring]
  exact moving_entries R hb a k z

theorem moving_control (E : Branch l M β τ A)
    (old : Solved τ (fine l M) β C A) (ht : 0 < τ) (k₀ : Coercive l τ m H)
    (z : ‖codeAt y p‖ < 1/2) (g : 0 < r) (kk : 0 ≤ K)
    (lim : drift l r y K * ‖codeAt y p‖ ≤ m/2) (x : Space2 l M) :
    m/2 * ‖x‖^2 ≤ SliceH β τ A p x x ∧
    SliceH β τ A p x x ≤ (H+m/2) * ‖x‖^2 := by
  have u := k₀ old E x
  rw [← agrees_zero R hb a E old ht] at u
  have nn := mul_nonneg (ps_pos R.step).le kk
  have e := quadratic_shell (difference_entries R hb a k z) (half_pos g)
    (mul_nonneg nn (norm_nonneg _)) x
  have c : shellFee l (r/2) (physicalSize y*K*‖codeAt y p‖) ≤ m/2 := by
    rw [shellFee,← mul_assoc]
    exact lim
  have f : |SliceH β τ A p x x - SliceH β τ A 0 x x| ≤ m/2 * ‖x‖^2 :=
    e.trans (mul_le_mul_of_nonneg_right c (sq_nonneg _))
  obtain ⟨lo,hi⟩ := abs_le.mp f
  constructor <;> linarith

end
end YMCS.Torus.Vacuum.Slice.Continuation
