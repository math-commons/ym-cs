import OrbitGerm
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


def Preserves (Y : Displacement l M) (V : SeriesMat l M) (L : JointLift l M)
    (t z : ℝ) : Prop :=
  ∀ u x, ‖u‖ < 1 → ‖x‖ < 1 →
    ‖realRead L (Sum.elim x u)‖ ≤ max ‖u‖ ‖x‖ ∧
    Equivalent (pushedField Y V t z u x) (representative L t u x)

theorem preserved (gate : Gate t) (rep : ReadsCenter B t Y)
    (c : PositiveChart Λ q Z V) (h : LiftGerm B t z V L)
    (n : ∀ i, ‖L i‖ ≤ 1) : Preserves Y V L t z := by
  intro u x hu hx
  have a := joint_norm u x
  have b := stays n (vanishing_lift gate rep c h) (a.trans (max_lt hu hx).le)
  exact ⟨b.trans a,orbit_full gate rep c h hu hx⟩

theorem same_radius (a : Preserves Y V L t z) (hs : d < 1)
    (hu : ‖u‖ ≤ d) (hx : ‖x‖ ≤ d) :
    ∃ (v : AngleSlot (fine l M) → ℝ), ‖v‖ ≤ d ∧
      Equivalent (pushedField Y V t z u x) (expPoint t v) := by
  obtain ⟨n,k⟩ := a u x (hu.trans_lt hs) (hx.trans_lt hs)
  exact ⟨_,n.trans (max_le hu hx),k⟩

variable {m H R : ℝ} {s₁ s₂ : Scale l m H} {S : YMCS.AnalyticHistory.Map (fine l M) M}

theorem feed_preserves (gate : Gate t) (rep : ReadsCenter B t Y)
    (c : PositiveChart Λ q Z V) (feed : Feeds s₁ s₂ B S t R K V L) :
    Preserves Y V L t (scaleHigh s₂) := by
  obtain ⟨G,a,_⟩ := feed.2 0
  exact preserved gate rep c feed.1 (fun i => (boundNorm _ _).trans (a.lift i))

theorem at_rest (Y : Displacement l M) (V : SeriesMat l M) (t z : ℝ)
    (u : AngleSlot M → ℝ) : pushedField Y V t z u 0 = readCenter Y t u := by
  have e : readHigh V t z u 0 = 0 := by
    ext i j
    change z * (∑ k, (evaluateReal (V (i,j) k) (enter t u)).re * (0:ℝ)) = 0
    simp
  rw [pushedField,e]
  exact still _

end
end YMCS.Torus.Vacuum.Slice.Continuation
