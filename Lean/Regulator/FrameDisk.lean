import FrameNonlinear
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
variable {P₀ : Potential l M} {S₀ : EdgeRows l M} {c a R₀ L₀ : ℝ}

/-- Fix the chart parameters before the shape, covariance and action.
The radius also covers both representations in the matching patch. -/
theorem frame_disk (l : ℕ+) {R₀ c : ℝ} (h : 0 ≤ R₀)
    (s : 0 ≤ c) (d : c ≤ 1/8) (qt : 0 < q)
    (p : 0 < σ*b) (w : 0 < t) (hr : 0 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {M : Shape} {β τ : ℝ}
      {A P : Field (fine l M) → ℝ} {Q : Field M → ℝ} {B : Branch l M β τ A}
      {E : Branch l M β τ P} {m H r₀ D : ℝ}, AtCore B P Q E q m H r₀ D →
      (∃ P₀ S₀, Representative B P₀ S₀ R₀ c) →
      ContDiffAt ℝ ω (selected B) 0 → ∀ e : P =ᶠ[𝓝 1] A,
      ∀ {X : Slot l M → OutputSeries M}, ScoreRows.Chart (rebase B e) hr σ b t X →
      ∀ {a : ℝ}, 0 < a → a ≤ δ → ∀ {v : Space M}, ‖v‖ ≤ a →
      Contract l M a (E.center (lift v)) := by
  obtain ⟨z,j,step⟩ := nonlinear_frame l h s d
  obtain ⟨u,g,inside⟩ := to_link qt
  have t₀ := mul_pos p w
  have t₁ := mul_pos p (pow_pos w 2)
  refine ⟨min z (min (u/2) (min (σ*b*t/2) (σ*b*t^2/4))),by positivity,?_⟩
  intro M β τ A P Q B E m H r₀ D core rep sm e X c a i k v f
  obtain ⟨P₀,S₀,o⟩ := rep
  simp only [le_min_iff] at k
  have y₀ : ‖v‖ < min u (σ*b*t) := lt_min (by linarith) (by linarith)
  let F := fun x => rawPoint (continued X (σ*b) t x)
  have n (x : Space M) (b₀ : ‖x‖ < min u (σ*b*t)) : FieldAt F x :=
    fun e i j => (raw_regular _ e i j).comp x
      (continued_regular (X := X) x t₀ (b₀.trans_le (min_le_right _ _)))
  rw [core.agrees (lt_min g t₀) (fun t => inside (t.trans_le (min_le_left _ _)))
    n (raw_agrees e c t₀) y₀]
  exact step o i.le k.1 f
    (center_first c sm p w i (by linarith) (by linarith) f)

end
end YMCS.Torus.Vacuum.Slice.Continuation
