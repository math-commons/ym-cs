import SameHighBall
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
variable {B : Branch l M β τ A} {r₁ : ℝ} {hr : 0 ≤ r₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}
variable (gate : Gate t) (cover : Covers t q d) (core : AtCore B P Q E q m H r D)
  (hu : ‖u‖ < d) (rep : ReadsCenter B t Y)

variable {μ ν θ : ℝ} (pr : P =ᶠ[𝓝 1] A) (spec : Spectral B t μ Λ ν θ hr Z)


open Comparison.Window

def patch (M : Shape) (t b : ℝ) :=
  expPoint (M := M) t '' Metric.closedBall 0 b

def Reenters (t b : ℝ) (U : Field M) := ∃ V ∈ patch M t b, Equivalent U V

theorem reenters (p : Preserves Y V L t z) (hb : b < 1)
    (a : ‖u‖ ≤ b) (j : ‖x‖ ≤ b) : Reenters t b (pushedField Y V t z u x) := by
  obtain ⟨v,h,e⟩ := same_radius p hb a j
  exact ⟨_,⟨v,by simpa using h,rfl⟩,e⟩

include gate cover core

theorem stays_low (hb : b < d) (j : ‖u‖ ≤ b)
    (rep : ReadsCenter B t Y) (p : Preserves Y V L t z) :
    Reenters t b (E.center (expPoint t u)) := by
  rw [center_readback gate cover core (j.trans_lt hb) rep,← at_rest Y V t z]
  exact reenters p (hb.trans cover.2.1) j (by rw [norm_zero]; exact (norm_nonneg _).trans j)

include pr spec in
theorem stays_high (hb : b < d) (j : ‖u‖ ≤ b)
    (rep : ReadsCenter B t Y) (p : Preserves Y V L t z) (c : PositiveChart Λ θ Z V)
    (W : CoreForm E t u) (a : 0 < z) (e : 0 < ε) (y : 0 < b) (h : δ ≤ b*z)
    {X : Modes l M} (f : X ∈ balls l M (δ/ε)) :
    Reenters t b (Comparison.displaced W ε X) := by
  rw [physical_motion gate cover core (j.trans_lt hb) rep pr spec c W a]
  exact reenters p (hb.trans cover.2.1) j (high_ball a e y h f)

end
end YMCS.Torus.Vacuum.Slice.Continuation
