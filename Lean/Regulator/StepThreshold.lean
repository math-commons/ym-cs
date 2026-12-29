import NestedWindow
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

open Comparison Comparison.Window
open scoped Matrix.Norms.L2Operator
variable {E : Branch l M β τ A} {m H α : ℝ} {w : Allowance} {s : Layer t}

def Supports (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (w : Allowance) (s : Layer t)
    (δ : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
      {B E : Branch l M β τ A}, Ready τ hr w β C A → Carries hr t s C B E →
    ∀ {ε d : ℝ}, 0 < ε → 0 < d → d ≤ δ →
      ∃ D₀ : Window l M, WindowStep w s.next E D₀ ε d

theorem threshold (g : 0 < r) (p : 0 < t) (a : t ≤ 1/2)
    (ht : 0 < τ) (hm : 0 < m) (hH : 0 < H) (n : Coercive l τ m H)
    (u : Admitted l r m s) (f : Reserve w s) :
    ∃ δ : ℝ, 0 < δ ∧ Supports l τ g.le w s δ := by
  obtain ⟨y,⟨R⟩,h⟩ := u
  have e : 0 < r/4 := by positivity
  have nn : 0 ≤ rowFee l r y s.cost :=
    mul_nonneg (by norm_num) (shell_nn l e (mul_nonneg (ps_pos R.step).le s.charge))
  obtain ⟨α,K,o,k,root⟩ := choose_root l (half_pos hm) (add_pos hH (half_pos hm)) e nn
  obtain ⟨δ,z,b₀⟩ := choose_margin w k
  refine ⟨δ,z,?_⟩
  intro N β C A B E j c ε d ep dp de
  have kin := working_hessian j.old ht g p a hm n R h c
  obtain ⟨_,⟨X,c₀⟩,_⟩ := c
  exact make_window kin (half_pos hm) (add_pos hH (half_pos hm)) (root kin) o (b₀ _ de) ep dp c₀.pair f

abbrev Sequence (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (m t : ℝ) :=
  Plan l τ hr t (fun _ s => Admitted l r m s)

theorem sequence_exists (l : ℕ+) (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ (r m H t : ℝ) (g : 0 < r), 0 < m ∧ 0 < H ∧ 0 < t ∧ t ≤ 1/2 ∧ Coercive l τ m H ∧
      Nonempty (Sequence l τ g.le m t) := by
  obtain ⟨r,t,g,p,a,u⟩ := setup l ht
  obtain ⟨m,H,h,e,z⟩ := vacuum_range l ht
  exact ⟨r,m,H,t,g,h,e,p,a,z,plan (second_supply hl ht g p a u h)⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
