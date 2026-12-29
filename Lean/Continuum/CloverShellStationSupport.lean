import CloverShellStationNear
/-! Support of the actual cutoff after whitening by the Hessian of the same stationary branch. -/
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

def FitsCore (E : Branch l M β τ A) (q F ε : ℝ) :=
  ∀ V : Field M, Small q V → ∀ W : Form
      (Slice.bare l M τ (normalizedAction β A) V (E.center V)),
    ∀ U : Field (fine l M), (coreCut l M F).accept U V ≠ 0 →
      ∃ X ∈ Window.balls l M (F^ε), Comparison.displaced W (√F)⁻¹ X = project l M U

theorem layer_fit (l : ℕ+) (p : 0 < r) (tp : 0 < t) (a : 0 < δ)
    (s : Layer t) (ep : 0 < ε) (u : 0 < α) (y : 0 ≤ L) (D m H : ℝ) :
    ∀ᶠ F : ℝ in atTop, ∀ {M : Shape} {n : ℕ} {β τ : ℝ}
      {A : Field (fine l M) → ℝ} {B E : Branch l M β τ A} {C : Schur.Cov (fine l M)},
      0 < n → Tall n M → δ*F ≤ n → Carries p.le t s C B E →
      Kinetic E m H s.next.q (r/4) D → Rooted E s.next.q α L → FitsCore E s.next.q F ε := by
  filter_upwards [localized_center p tp s.next.real a,
    Forest.fit_core l (centerPrice_nn (r := r) tp) D ep y]
    with F f g M n β τ A B E C j z b c kin rooted V v W U h
  obtain ⟨X,d₀⟩ := c.2.1
  have y₀ := f j z b d₀ (mul_pos s.factor (by have := s.input; positivity)) v
    (Forest.inside_core h).2.1
  exact g h y₀ (kin.weighted V v W) (rooted V v W) (by positivity) u.le

end
end YMCS.Torus.Vacuum.Slice.Continuation

