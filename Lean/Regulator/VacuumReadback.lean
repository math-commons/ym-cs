import PhysicalSlots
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


include core gate cover hu in
lemma hess_compare (W : Form (leftAction B (angleInput t u)))
    (e : E.center (expPoint t u) = B.center (expPoint t u))
    (f : ∀ᶠ X : Space2 l M in 𝓝 0,
      P (displace l M (B.center (expPoint t u)) X.ofLp) =
      A (displace l M (B.center (expPoint t u)) X.ofLp)) :
    W.op = hessAt E (angleInput t u) := by
  have v := core.kinetic.localAt _ (cover.2.2 hu)
  conv_rhs => rw [← angle_coord gate cover hu,hessAt]
  apply LinearMap.ext
  refine YMCS.HighForm.conjugate (R := LinearIsometryEquiv.refl ℝ (Space2 l M))
    (Stationary.symmetric v.2.2.2.1) W.symm (Stationary.second v.2.2.2.1 v.2.2.2.2)
    W.second ?_
  filter_upwards [f] with X hx
  change leftAction B (angleInput t u) X =
    Slice.physical E (Vacuum.coord (expPoint t u),X)
  simp only [leftAction,Slice.physical,angle_field gate cover hu,v.2.2.1,
    e,Slice.bare,normalizedAction,hx]

include gate cover core pr spec in
theorem hess_germ :
    ∀ᶠ u in 𝓝 (0:AngleSlot M → ℝ), ∀ hw : Propagation.Box (enter t u),
      YMCS.Jacobian.read (unitPoint _ hw) Z = mat (hessAt E (angleInput t u)) := by
  obtain ⟨_,_,_,reads⟩ := spec.root
  have y₀ : ∀ᶠ v in 𝓝 (1:Field (fine l M)), P v = A v := pr
  filter_upwards [(exp_tends M t).eventually core.germ,
    (enter_limit M t).eventually reads, continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using cover.1 : ‖(0:AngleSlot M → ℝ)‖ < d)),
    ((Slice.center_tends B).comp (exp_tends M t)).eventually y₀.eventually_nhds]
    with u e s v k hw
  obtain ⟨W,_,a,_⟩ := s hw
  exact a.trans (congrArg mat (hess_compare gate cover core v W e
    ((at_displaced _).eventually k)))

end
end YMCS.Torus.Vacuum.Slice.Continuation
