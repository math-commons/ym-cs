import FrameIdentity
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
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Smoothing.MatrixData
open scoped Matrix.Norms.L2Operator
variable {R₀ c : ℝ} {u₁ v₁ a : ℝ} {D₀ R J : ℝ} {h : 0 < r} {ha : 0 < a}
  {G : Dens (fine l M)} {F : Dens M}
variable {N : Shape} {C₀ : Schur.Cov N} {A₀ : Field N → ℝ} {F₀ : Dens N}
  {n : ℕ} {s L W : ℝ}

/-- Backwards from the observed grid. The bound a is halved at
each finer grid. The normalized action uses the exact mismatch. -/
inductive SmoothPath (l : ℕ+) (τ : ℝ) :
    {M : Shape} → Space M → ℝ → ℝ → Prop where
  | bare {M : Shape} (v : Space M) {a : ℝ} (p : 0 < a) (u : ‖v‖ ≤ a) :
      SmoothPath l τ v (Torus.energy (lift v)) a
  | step {M : Shape} {v : Space M} {w : Space (fine l M)} {a A Q : ℝ}
      (p : 0 < a) (u : ‖v‖ ≤ a) (y : ‖w‖ ≤ a/2)
      (old : SmoothPath l τ w Q (a/2))
      (identity : A = l.val*Q + Squares.links (Squares.mismatch (lift v) (lift w))/τ) :
      SmoothPath l τ v A a

def RoutePath (l : ℕ+) (τ : ℝ) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J ρ t d : ℝ) :=
  ∀ {N : Shape} {β : ℝ} {C₀ : Schur.Cov N} {A₀ : Field N → ℝ} {F₀ : Dens N} {n},
    Route l τ h ha D K R D₀ δ J ρ t n N β C₀ A₀ F₀ →
    ∀ {b : ℝ}, 0 < b → b ≤ d → ∀ {v : Space N}, ‖v‖ ≤ b →
      SmoothPath l τ v (candidate n t β A₀ F₀ (lift v)/β) b

theorem build_path (hl : 2 ≤ l.val) (ht : 0 < τ)
    (core : CommonCore l τ h ha D K R D₀ δ J ρ t s L y m H W q)
    (o : 0 ≤ R₀) (p : 0 ≤ c) (k : c ≤ 1/8) (sm : Smooth l τ R₀ c) :
    ∃ d, 0 < d ∧ RoutePath l τ h ha D K R D₀ δ J ρ t d := by
  obtain ⟨a₀,w,g⟩ := proxy_frame hl ht core.rate core.cost core.width core.pos o p k
  obtain ⟨a₁,j,in₁⟩ := to_link core.pos
  refine ⟨min a₀ a₁,lt_min w j,?_⟩
  intro N β C₀ A₀ F₀ n z
  induction z with
  | first M b₀ V =>
    intro b i _ v f
    rw [candidate,if_pos rfl,mul_div_cancel_left₀ _ b₀.ne']
    exact .bare v i f
  | @next M β C A n G F prev B z old price ih =>
    intro b i r v f
    have cur := Route.next prev B z old price
    obtain ⟨E,cx⟩ := fixed_center (B := B) core prev cur
    obtain ⟨x,y,u,pulse,s₁,j₁,e₁⟩ :=
      g prev.ends.1 (core.disk prev) cx (sm (Inputs.reached h ha prev) B) i
        (r.trans (min_le_left _ _)) f
    have m₁ : b ≤ a₁ := r.trans (min_le_right _ _)
    have base := ih (half_pos i) ((half_le_self i.le).trans r) s₁
    have hb := (Schur.history (tower_properties (data prev.ends.1).2.1).1).1
    exact .step i f s₁ base (smooth_identity cx hb ht (fixed_pairs core prev) x y
      (in₁ (s₁.trans_lt (by linarith))) j₁ e₁)

end
end YMCS.Torus.Vacuum.Slice.Continuation
