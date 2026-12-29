import WilsonCalmBall
/-!
# A uniform linear inverse log estimate for the operator metric on one compact link
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open YMCS.Descent YMCS.Torus.Vacuum
open Slice Slice.Continuation Combined Combined.Axial RegularCover
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}


variable {z₀ : ℕ → Level} {book : Ledger z₀} {i : ℕ}
  {v : Level} {I J : Laws v.grid} {T' : Profile v.grid}


open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
open Stable
open Forest.Fold (roomier)
variable {ξ Z μ₁ H₁ r₀ t₀ : ℝ} {Y : Axis → Series Smoothing.Index}
    (ht : 0 < τ) (w₀ : WallDisk a Y) (z₁ : 0 ≤ Z)
    (space : StageRange l τ Z μ₁ a r₀ t₀) (x₀ : ξ ≤ 1/4)
    (h₁ : Offered l τ Z μ₁ H₁) {S : LadderScheme l τ k} {X : Companion}
    (f : X.ready S.setup.s₁ S.setup.s₂ S.setup.t a ξ r₀ t₀)
    (range : MarkedRange S X)


variable {B₀ H₂ β H₃ : ℝ}
    (room : Slot.Funds S.setup Z μ₁ H₂)
    (rt : rateOut S.setup.s₂ ≤ r₀)
    (env : Slot.Envelope S.setup.s₂ (rateOut S.setup.s₂) B₀
      (Slot.budget S.setup H₁ H₂))



variable {h : ℕ} {r η H₄ d₀ S₀ d₁ F₀ : ℝ} {bgt : Comparison.Budget}


open scoped Matrix.Norms.L2Operator

lemma local_get (V : SU) (h : dist V 1 < 1/2) : ‖Angular.get V‖ ≤ 2*dist V 1 := by
  rw [← deq] at h ⊢
  change ‖V.val - 1‖ < 1/2 at h
  have m : |(V.val 0 0).re - 1| ≤ ‖V.val-1‖ := by
    simpa using (Complex.abs_re_le_norm _).trans (Slot.Ink.at_most (V.val-1) 0 0)
  have a : 1/2 < (V.val 0 0).re := by linarith only [h,(abs_le.mp m).1]
  have g : |(V.val 0 0).re⁻¹| ≤ 2 := by
    have p : 0 < (V.val 0 0).re := by linarith only [a]
    rw [abs_of_pos (inv_pos.mpr p),inv_le_iff_one_le_mul₀ p]
    linarith only [a]
  have y (j : Axis) : |(Vacuum.color V.val j).re| ≤ ‖V.val-1‖ := by
    unfold Vacuum.color
    split_ifs
    · simpa using (Complex.abs_im_le_norm _).trans (Slot.Ink.at_most (V.val-1) 0 0)
    · simpa using (Complex.abs_re_le_norm _).trans (Slot.Ink.at_most (V.val-1) 0 1)
    simpa using (Complex.abs_im_le_norm _).trans (Slot.Ink.at_most (V.val-1) 0 1)
  refine (pi_norm_le_iff_of_nonneg (by change 0 ≤ 2*‖V.val-1‖; positivity)).mpr ?_
  intro j
  rw [Angular.get,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul g (y j) (abs_nonneg _) zero_le_two

theorem small_angle_bound :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ V : SU, dist V 1 < r →
      Angular.put (Angular.angle V) = V ∧ ‖Angular.angle V‖ ≤ K * dist V 1 := by
  have d : ContDiffAt ℝ 1 Angular.undo 0 := Angular.undo_reg.of_le (by simp)
  obtain ⟨C,s,h,g⟩ := d.exists_lipschitzOnWith
  obtain ⟨r,q,u⟩ := Metric.mem_nhds_iff.mp (Angular.angle_put.and
    (Angular.get_near.eventually (show ∀ᶠ z in 𝓝 0, z ∈ s from h)))
  refine ⟨(C:ℝ)*2+1,min r (1/2),by positivity,by positivity,?_⟩
  intro V x
  obtain ⟨a,b⟩ := lt_min_iff.mp x
  obtain ⟨y,z⟩ := u (Metric.mem_ball.mpr a)
  refine ⟨y,?_⟩
  have k := g.dist_le_mul _ z 0 (mem_of_mem_nhds h)
  rw [Angular.undo_zero,dist_zero_right,dist_zero_right] at k
  exact k.trans ((mul_le_mul_of_nonneg_left (local_get V b) (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg))

#print axioms local_get
#print axioms small_angle_bound
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
