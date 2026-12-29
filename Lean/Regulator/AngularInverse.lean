import AtEveryLevel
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


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}


lemma undo_entry : ∀ᶠ x in 𝓝 (0:Angular.R), Angular.angle (Angular.put x) = x :=
  (Angular.analytic.hasStrictFDerivAt' Angular.linear (by simp)).eventually_left_inverse

theorem angular_inverse (p : 0 < t) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), Link.angular (t/2) (expPoint t u) = u := by
  have a : ∀ᶠ u in 𝓝 (0:AngleSlot M → ℝ), ∀ i : Site M × Axis,
      Angular.angle (expPoint t u i) = atField (t/2) u i := by
    refine eventually_all.mpr fun i => ?_
    have g := tendsto_pi_nhds.mp (small_field (M := M) (t/2)) i
    exact g.eventually undo_entry
  filter_upwards [a,(exp_tends M t).eventually (angle_near_field (half_pos p))] with u h z
  funext i
  have q := congrFun ((z i.1).trans (h i.1)) i.2
  exact mul_left_cancel₀ (half_pos p).ne' q

lemma enter_small (gate : Gate t) (p : 0 < y) (a : ‖u‖ < 1) (v : ‖u‖ < y/t) :
    ‖angleInput t u‖ < y := by
  apply (field_box p).mpr
  intro i j
  change |t * enter t u (i,j)| < _
  rw [abs_mul,abs_of_pos gate.pos,← Real.norm_eq_abs,mul_comm]
  exact (lt_div_iff₀ gate.pos).mp ((norm_le_pi_norm _ _).trans_lt
    ((gate.inside a.le).trans_lt v))

end
end YMCS.Torus.Vacuum.Slice.Continuation
