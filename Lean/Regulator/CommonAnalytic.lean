import WholeCut
import OneNormalization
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


variable {s₁ s₂ : Scale l m H} {R : ℝ} {G₁ : JointSource l M}
    {D' : Domain (fine l M)}

open Comparison MeasureTheory YMCS.Vertices
variable {W₀ : Comparison.Window l M} {T : Parameters}
  {μ ν θ d₀ q₀ ξ : ℝ}
  (gate : Gate t) (cover : Covers t q d)
  (core : AtCore B P Q E q m H r D)
  (rep : ReadsCenter B t Y) (pr : P =ᶠ[𝓝 1] A)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)


def modelFactor (E : Branch l M β τ P) (t : ℝ) (T : Parameters)
    (u : AngleSlot M → ℝ) :=
  Angular.factor volume ^ Fintype.card (Free l M) *
    (T.t^(3*Fintype.card (Free l M)) *
      (Real.sqrt (LinearMap.det (hessAt E (angleInput t u))))⁻¹) *
    YMCS.Conditioned.Z (volume : Measure Colour.Triple) (T.δ/T.t) ^ Fintype.card (Free l M) *
    kernel l M (heat τ T.t) (E.center (expPoint t u)) (expPoint t u)

include gate cover core
lemma op_model (hu : ‖u‖ < d) (W : CoreForm E t u) :
    W.op = hessAt E (angleInput t u) := by
  rw [Comparison.unique_form E (core.kinetic.localAt _ (cover.2.2 hu)) W,
    angle_coord gate cover hu,hessAt]

theorem model_eq (hu : ‖u‖ < d) (W : CoreForm E t u) :
    modelFactor E t T u = common volume W T.t (T.δ/T.t) := by
  unfold modelFactor
  rw [← op_model gate cover core hu W]
  rfl

theorem analytic_hessian (hu : ‖u‖ < d) :
    ContDiffAt ℝ ω (fun v => LinearMap.det (hessAt E (angleInput t v))) u := by
  let F := fun v => hessAt E (angleInput t v)
  let O := fun v => Matrix.of fun i j => (mat (F v) i j).re
  have h : ∀ v, (O v).det = LinearMap.det (F v) := by
    intro v
    apply Complex.ofReal_injective
    change Complex.ofRealHom _ = Complex.ofRealHom _
    rw [← actual_det, RingHom.map_det]
    rfl
  simp_rw [show (fun v => LinearMap.det (hessAt E (angleInput t v))) =
      (fun v => (O v).det) from funext fun v => (h v).symm]
  exact analytic_det fun i j => Germ.real (hess_at gate cover core hu i j)

end
end YMCS.Torus.Vacuum.Slice.Continuation
