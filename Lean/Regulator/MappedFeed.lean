import IncomingIdentity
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



theorem on_germ (hb : 0 < β) (he : 0 < ε) (step : β*ε^2 = (l.val:ℝ))
    (gate : Gate t) (rep : ReadsCenter B t Y) (inc : DensityGerm A J k c t N)
    (feed : RepresentsFeed B t z k V S G N) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Propagation.Box u,
      ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ), moved J Y V t z τ ε u x =
        (c * Complex.exp (-(A (readCenter Y t u):ℂ)) * determinant k (readCenter Y t u) *
          Complex.exp (oldAt S N (unitPoint u hu))) * response G ε u x := by
  have h := center_tends rep
  unfold DensityGerm at inc
  filter_upwards [feed,center_agrees rep,h.eventually (regular_at_one _ k),
    h.eventually inc.eventually_nhds]
    with v e a den j hv
  obtain ⟨hw,W,d,f⟩ := e hv
  let O := HighForm.root W.symm
  rw [a hw] at j den
  have b := ((at_displaced _).comp (injection_small O z)).eventually j
  filter_upwards [b,f,Propagation.boxes] with x lnk w hx
  rw [moved,pushedField,high_agrees hw O d,a hw,← gate.reads hv,response_eq hv hx,
    mul_assoc _ (Complex.exp _),← Complex.exp_add,w hx ε]
  exact restore_factor hb he step den _ lnk

end
end YMCS.Torus.Vacuum.Slice.Continuation
