import TotalFeed
import ClosedRelative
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

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
variable {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
  {J : Field (fine l M) → ℂ}
variable {G : JointSource l M}

variable {k : ℤ} {c : ℂ} {U : Field (fine l M)} {W : Field M}
    {O : Op l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}


variable {s₁ s₂ : Scale l m H} {R : ℝ} {G₁ : JointSource l M}
    {D' : Domain (fine l M)}

open Comparison MeasureTheory YMCS.Vertices
variable {W₀ : Comparison.Window l M} {T : Parameters}
  {μ ν θ d₀ q₀ ξ : ℝ}
  (gate : Gate t) (cover : Covers t q d)
  (core : AtCore B P Q E q m H r D)
  (rep : ReadsCenter B t Y) (pr : P =ᶠ[𝓝 1] A)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)


def ratioWeight {A : Field (fine l M) → ℝ} {U : Field (fine l M)} {R : Field M}
    (W : Form (Slice.bare l M τ A R U)) (J : Field (fine l M) → ℂ)
    (ε : ℝ) (X : Modes l M) :=
  let F := Comparison.displaced W ε X
  J F * (Real.exp ((distance l M U R - distance l M F R) / (τ*ε^2)) : ℂ)
    * haarSin (offset W ε X) * restoreGaussian X

include gate cover core rep pr spec pos in
theorem ratio_read (hu : ‖u‖ < d) (W : CoreForm E t u)
    (y : 0 < z) (p : 0 < ε) (X : Modes l M) :
    ratioWeight W J ε X = moved J Y V t z τ ε u (highArgument z ε X) := by
  have hw := unit_box ((gate.inside (hu.trans cover.2.1).le).trans (hu.trans cover.2.1).le)
  have e := root_readback gate cover core hu pr spec pos hw W
  dsimp only [ratioWeight,moved]
  rw [physical_motion gate cover core hu rep pr spec pos W y,
    high_agrees hw _ e,high_offset W y,restore_exact y p,
    ← center_readback gate cover core hu rep]

theorem absolute_raw {A : Field (fine l M) → ℝ} {U : Field (fine l M)} {R : Field M}
    (W : Form (Slice.bare l M τ A R U))
    (j : Identifies W₀ W ε r) (p : 0 < ε) (d : 0 < r)
    (h : Slice.Admitted J) :
    W₀.cut.applyK (heat τ ε) J R =
      (common volume W ε r : ℂ) *
        ∫ X, ratioWeight W J ε X ∂YMCS.Conditioned.product volume r := by
  rw [j.integral volume p d h,← integral_const_mul,← integral_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  dsimp only [ratioWeight]
  rw [Comparison.center_ratio U (Comparison.displaced W ε X) R τ ε]
  simp only [common,Complex.real_smul,Complex.ofReal_mul]
  ring

end
end YMCS.Torus.Vacuum.Slice.Continuation
