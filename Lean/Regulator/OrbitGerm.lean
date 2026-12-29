import TinyImages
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
variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
    {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
    {Λ : ℝ}


theorem exp_recovers (gate : Gate t) :
    ∀ᶠ W in 𝓝 (1:Field M), expPoint t (YMCS.Ward.Link.angular (t/2) W) = W := by
  filter_upwards [enter_recovers (M := M) gate.pos,YMCS.Ward.Link.inside (M := M) (t/2)]
    with W h k
  exact (gate.reads k).symm.trans h

theorem orbit_germ (gate : Gate t) (rep : ReadsCenter B t Y)
    (c : PositiveChart Λ q Z V) (h : LiftGerm B t z V L) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ),
      Equivalent (pushedField Y V t z u x) (representative L t u x) := by
  let D : Domain (fine l M) :=
    ⟨{W | expPoint t (YMCS.Ward.Link.angular (t/2) W) = W},exp_recovers gate⟩
  have near : ∀ᶠ U in 𝓝 (1:Field (fine l M)), U ∈ D.carrier := D.near
  filter_upwards [tiny_images rep c h D,(center_tends rep).eventually near.eventually_nhds,
    (enter_limit M t).eventually Propagation.boxes] with u a w hw
  obtain ⟨O,k⟩ := read_operator c hw
  have b : ∀ᶠ x in 𝓝 (0:Slot l M → ℝ), pushedField Y V t z u x ∈ D.carrier := by
    filter_upwards [((at_displaced (readCenter Y t u)).comp (injection_small O z)).eventually w] with x e
    rw [pushedField,high_agrees hw O k]
    exact e
  filter_upwards [a,b] with x d e
  obtain ⟨v,⟨_,_,g,W,j,i,rfl,r⟩,y⟩ := d
  have eq : pushedField Y V t z u x = W :=
    Eq.trans (Eq.symm e) ((congrArg (expPoint t) r).trans j)
  refine ⟨g,?_⟩
  rw [representative,vector_read y,eq]
  exact i

theorem orbit_full (gate : Gate t) (rep : ReadsCenter B t Y)
    (c : PositiveChart Λ q Z V) (h : LiftGerm B t z V L)
    (a : ‖u‖ < 1) (b : ‖x‖ < 1) :
    Equivalent (pushedField Y V t z u x) (representative L t u x) := by
  refine gauge_continue zero_lt_one zero_lt_one ?_ (orbit_germ gate rep c h) a b
  intro y v p q
  exact ⟨transport_at gate contDiffAt_const contDiffAt_id p,
    representative_at contDiffAt_const contDiffAt_id p q,
    transport_at gate contDiffAt_id contDiffAt_const p,
    representative_at contDiffAt_id contDiffAt_const p q⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
