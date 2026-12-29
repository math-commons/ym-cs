import CloverShellStationWindow
/-! For one constructive sequence each prescribed finite prefix works uniformly over couplings above threshold and arbitrary aspect ratios. -/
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

variable {u : Sequence l τ hr m t} {j : ℕ}

def WorksAt (u : Sequence l τ hr m t) (ε δ : ℝ) (j : ℕ) (F : ℝ) :=
  ∀ {M : Shape} {n : ℕ} {β : ℝ} {A : Field (fine l M) → ℝ}
    {B E : Branch l M β τ A} {C : Schur.Cov (fine l M)},
    0 < n → Tall n M → δ*F ≤ n → Ready τ hr (u.book j) β C A →
    Carries hr t (u.step j) C B E → WindowControl (u.book j) (u.step j) E F ε

def PrefixAt (u : Sequence l τ hr m t) (ε δ : ℝ) (j : ℕ) (F : ℝ) :=
  0 < F ∧ ∀ i < j, ∀ G ≥ F, WorksAt u ε δ i G

lemma prefix_step (h : PrefixAt u ε δ (j+1) F) :
    PrefixAt u ε δ j (l.val*F) := by
  have a : F ≤ l.val*F := le_mul_of_one_le_left h.1.le
    (by exact_mod_cast l.pos : (1:ℝ) ≤ l.val)
  exact ⟨h.1.trans_le a,fun i e G b => h.2 i (by omega) G (a.trans b)⟩

theorem prefix_control (g : 0 < r) (p : 0 < t) (a : t ≤ 1/2)
    (ht : 0 < τ) (hm : 0 < m) (hH : 0 < H) (co : Coercive l τ m H)
    (u : Sequence l τ g.le m t) (d₀ : 0 < δ) (ep : 0 < ε) (es : ε < 1/2) (j : ℕ) :
    ∀ᶠ F : ℝ in atTop, PrefixAt u ε δ j F := by
  induction j with
  | zero =>
    filter_upwards [eventually_gt_atTop 0] with F f
    exact ⟨f,by simp⟩
  | succ j ih =>
    obtain ⟨F₀,h⟩ := eventually_atTop.mp
      (controlled_layer g p a ht hm hH co (u.request j) (u.gap j) d₀ ep es)
    filter_upwards [ih,eventually_ge_atTop F₀] with F h₁ h₂
    refine ⟨h₁.1,fun i k G b => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ k) with e|rfl
    · exact h₁.2 i e G b
    exact h G (h₂.trans b)

end
end YMCS.Torus.Vacuum.Slice.Continuation

