import InteriorSize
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

variable {m H : ℝ}

def Admitted (l : ℕ+) (r m : ℝ) (s : Layer t) :=
  ∃ y, Nonempty (MixedRecipe s.b y) ∧ FitsHessian l r m s y

lemma factor_pos (h : 0 < b) (e : 0 < y) : 0 < factor b y := by
  unfold factor; positivity

theorem choose_motion (l : ℕ+) (g : 0 < r) (hm : 0 < m) (f : 0 < b)
    (k : 0 ≤ K) (e : 0 < y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ ≤ δ,
      factor b y * σ < 1/2 ∧ drift l r y K * (factor b y * σ) ≤ m/2 := by
  have p := factor_pos f e
  have n : 0 ≤ drift l r y K :=
    shell_nn l (half_pos g) (mul_nonneg (ps_pos e).le k)
  let z := min (1/4) ((m/2)/(drift l r y K+1))
  have u : 0 < z := lt_min (by norm_num) (by positivity)
  refine ⟨z / factor b y,by positivity,fun σ h => ?_⟩
  have a : factor b y * σ ≤ z := by rw [mul_comm]; exact (le_div_iff₀ p).mp h
  refine ⟨(a.trans (min_le_left _ _)).trans_lt (by norm_num),?_⟩
  have w : z * (drift l r y K+1) ≤ m/2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact (mul_le_mul_of_nonneg_left a n).trans (by nlinarith)

theorem second_supply (hl : 2 ≤ l.val) (ht : 0 < τ) (g : 0 < r)
    (p : 0 < t) (a : t ≤ 1/2) (sol : Solvers l τ g.le t) (hm : 0 < m) :
    Serves τ l g.le t (fun _ s => Admitted l r m s) := by
  intro w
  obtain ⟨b,K,f,x,k,c⟩ := layer_step l hl ht g p a sol w
  obtain ⟨y,⟨R⟩⟩ := mix_exists f
  obtain ⟨δ,u,d₀⟩ := choose_motion l g hm f k R.step
  have ew := w.real
  obtain ⟨s,h,z,e,i,j⟩ := c _ (w.q/4) u (by positivity)
  refine ⟨s,j,⟨i,h.le.trans x⟩,y,?_,?_⟩
  · rw [h]; exact ⟨R⟩
  · rw [FitsHessian,h,z]
    exact d₀ s.σ e

def Coercive (l : ℕ+) (τ m H : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Solved τ (fine l M) β C A → ∀ (E : Branch l M β τ A) (x : Space2 l M),
    m * ‖x‖^2 ≤ Stationary.block (Slice.physical E) 0 x x ∧
      Stationary.block (Slice.physical E) 0 x x ≤ H * ‖x‖^2

theorem vacuum_range (l : ℕ+) (ht : 0 < τ) :
    ∃ m H, 0 < m ∧ 0 < H ∧ Coercive l τ m H := by
  obtain ⟨m,H,p,e,u⟩ := normal_bounds l ht
  refine ⟨m,H,p,e,?_⟩
  intro N β C A old E x
  obtain ⟨o,s,h,_⟩ := data old
  exact u s o h E x

end
end YMCS.Torus.Vacuum.Slice.Continuation
