import TotalSymmetry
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


variable (ok : TestedRows s₁ B S V t z k R K G₁ L) (inv : TotalSymmetry D' t N)

include ok inv in
theorem restore_total (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
    (hu : Propagation.Box u) (hx : Propagation.Box x) (y : AngleSlot (fine l M) → ℝ)
    (rel : ∃ v, Related D' (t/2) v y ∧
      ∀ i, evaluate (unitPoint _ (both u x hu hx)) (L i) = (v i:ℂ)) (b : ℝ) :
    Complex.exp (oldAt S N (unitPoint u hu) +
      evaluateSource (G₁ + TwoFields.inserted N L) b u x hu hx) =
      Complex.exp (evaluateSource G₁ b u x hu hx) * Complex.exp (sumAt N y) := by
  obtain ⟨v,a,e⟩ := rel
  have d := ok.lift
  have f := TwoFields.restore_integrand s₁ (TwoFields.corners l M) G₁ N L d x
    (Conversion.coord (unitPoint u hu)) hx (fun _ => (unitPoint u hu).le _)
    S (unitPoint u hu) b (ok.old _)
  refine (congrArg Complex.exp f).trans ?_
  rw [Complex.exp_add,← inv v _ a]
  congr 2
  rw [joint_equality]
  exact TwoFields.pull_real s₁ _ N L d _ v a.1 e

include ok inv in
theorem total_feed (lifted : LiftGerm B t z V L) :
    RepresentsFeed B t z k V S (G₁ + TwoFields.inserted N L) N := by
  filter_upwards [ok.reads,lifted D'] with u a e hu
  obtain ⟨hw,W,b,p⟩ := a hu
  refine ⟨hw,W,b,?_⟩
  filter_upwards [p,e hu hw _ b] with x f g hx c
  rw [restore_total ok inv u x hu hx _ (g hx) c,f hx]

end
end YMCS.Torus.Vacuum.Slice.Continuation
