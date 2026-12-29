import SameAnalyticBall
import RegulatorUpdate
import HessianDensity
import GridComparison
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

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
variable {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
  {J : Field (fine l M) → ℂ}
variable {G : JointSource l M}

variable {k : ℤ} {c : ℂ} {U : Field (fine l M)} {W : Field M}
    {O : Op l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}


variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ} {G₁ : JointSource l M}
    {D' : Domain (fine l M)}

open Comparison MeasureTheory YMCS.Vertices
variable {W₀ : Comparison.Window l M} {T : Parameters}
  {μ ν θ d₀ q₀ ξ : ℝ}
  (gate : Gate t) (cover : Covers t q d)
  (core : AtCore B P Q E q m H r D)
  (rep : ReadsCenter B t Y) (pr : P =ᶠ[𝓝 1] A)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)

open YMCS.Occurrence YMCS.OutputRow TwoFields.Coarse Comparison.Window
variable [LinearOrder (Free l M)]
  (j : GoodKernel l q₀) (c₀ : Covers t q₀ d₀)
  (a : Preserves Y V L t (scaleHigh s₂))
  (adm : Slice.Admitted J) (ana : PatchAnalytic J t d₀)
  (inc : Unnormalized J Y V G t (scaleHigh s₂) τ T.t)
  (cap : T.δ < d₀ * scaleHigh s₂)
  (bound : TwoFields.Anchors s₂ (TwoFields.corners l M) ξ G)
  (ready : TwoFields.Coarse.Ready s₂ ξ T)

variable (win : Returns E W₀ t b T.t T.δ)
    (width : d₀ ≤ b) (margin : b < d)

open YMCS.Ward
variable {H₀ H₁' H₂ N' : YMCS.AnalyticHistory.Family M}
    {L₀ : ℝ} {G₀ : JointSource l M}


lemma unit_total (F : YMCS.AnalyticHistory.Family M) (hu : Propagation.Box u) :
    YMCS.AnalyticHistory.total F (unitPoint u hu) = sumAt F u := by
  exact sum_congr rfl fun i _ => Scalar.read u (F i) hu

include ready bound in
theorem history_factor (D : YMCS.AnalyticHistory.Family M) (hu : Propagation.Box u) :
    (additionAt volume D G ready).factor (unitPoint u hu) =
      Complex.exp (sumAt D u) * wholeMix s₂ G T u := by
  rw [mix_eq bound ready hu,← unit_total D hu]
  unfold additionAt TwoFields.factor YMCS.AnalyticHistory.total mixIntegral
  simp only [TwoFields.read_coordinate]
  rw [TwoFields.Coarse.read s₂ _ G bound ready (Conversion.coord (unitPoint u hu))
    (fun _ => (unitPoint u hu).le _)]
  rfl

include ready bound in
theorem history_accounts (hu : Propagation.Box u)
    (h : Accounts s₂.disk.data.pos (t/2) L₀ S N (additionAt volume H₀ G ready) N') :
    let c := dropped S N + (additionAt volume H₀ G ready).removed
    Complex.exp (c + sumAt N' u) =
      Complex.exp (oldAt S N (unitPoint u hu)) * (Complex.exp (sumAt H₀ u) * wholeMix s₂ G T u) := by
  rw [← history_factor bound ready H₀ hu,← unit_total N' hu]
  exact h.2 _

end
end YMCS.Torus.Vacuum.Slice.Continuation
