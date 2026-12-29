import CloverShellStationSupport
/-! For each admitted layer remove both row assumptions using its physical Hessian and the constructive root estimate. -/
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

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail

theorem supported_layer (g : 0 < r) (p : 0 < t) (a : t ≤ 1/2)
    (ht : 0 < τ) (hm : 0 < m) (hH : 0 < H) (co : Coercive l τ m H)
    (u : Admitted l r m s) (d₀ : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ F : ℝ in atTop, ∀ {M : Shape} {n : ℕ} {β : ℝ} {A : Field (fine l M) → ℝ}
      {B E : Branch l M β τ A} {C : Schur.Cov (fine l M)},
      0 < n → Tall n M → δ*F ≤ n → Solved τ (fine l M) β C A → Carries g.le t s C B E →
      FitsCore E s.next.q F ε := by
  obtain ⟨y,⟨R⟩,h⟩ := u
  have e : 0 < r/4 := by positivity
  have nn : 0 ≤ rowFee l r y s.cost :=
    mul_nonneg (by norm_num) (shell_nn l e (mul_nonneg (ps_pos R.step).le s.charge))
  obtain ⟨α,K,o,k,root⟩ := choose_root l (half_pos hm) (add_pos hH (half_pos hm)) e nn
  filter_upwards [layer_fit l g p d₀ s ep o k.le (rowFee l r y s.cost) (m/2) (H+m/2)]
    with F f M n β A B E C j z b old c
  have kin := working_hessian old ht g p a hm co R h c
  exact f j z b c kin (root kin)

end
end YMCS.Torus.Vacuum.Slice.Continuation

