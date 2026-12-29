import CloverShellStationWidth
/-! One threshold supplies a stationary product window at every shape and ensures each allowed such window contains the core. -/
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

def WindowControl (w : Allowance) (s : Layer t) (E : Branch l M β τ A) (F ε : ℝ) :=
  (∃ Y, WindowStep w s.next E Y (√F)⁻¹ (widthAt ε F)) ∧
  ∀ Y, WindowStep w s.next E Y (√F)⁻¹ (widthAt ε F) → Includes Y F

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail

theorem controlled_layer (g : 0 < r) (p : 0 < t) (a : t ≤ 1/2)
    (ht : 0 < τ) (hm : 0 < m) (hH : 0 < H) (co : Coercive l τ m H)
    (u : Admitted l r m s) (gap : Reserve w s) (d₀ : 0 < δ) (ep : 0 < ε) (es : ε < 1/2) :
    ∀ᶠ F : ℝ in atTop, ∀ {M : Shape} {n : ℕ} {β : ℝ} {A : Field (fine l M) → ℝ}
      {B E : Branch l M β τ A} {C : Schur.Cov (fine l M)},
      0 < n → Tall n M → δ*F ≤ n → Ready τ g.le w β C A → Carries g.le t s C B E →
      WindowControl w s E F ε := by
  obtain ⟨d,dpos,z⟩ := threshold g p a ht hm hH co u gap
  filter_upwards [supported_layer g p a ht hm hH co u d₀ ep, eventually_gt_atTop 0,
    (width_zero es).eventually (gt_mem_nhds dpos),Forest.patch_frames g d₀ (half_pos s.next.real)]
    with F f h b j M n β A B E C pos y k old c
  refine ⟨z old c (inv_pos.mpr (sqrt_pos.mpr h)) (widthAt_pos ε h) b.le,fun Y hy => ?_⟩
  apply Includes.of_fit (f pos y k old.old c)
  · intro V v
    obtain ⟨W⟩ := hy.forms V v
    exact ⟨W,by simpa only [width_ratio ε h] using (hy.exact V v W).identifies⟩
  intro V v
  obtain ⟨a₀,x,_⟩ := j M n pos y k V v 0
  exact ⟨a₀,x⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
