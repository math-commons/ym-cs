import MappedFeed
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



lemma moved_zero : moved J Y V t z τ ε u 0 = J (readCenter Y t u) := by
  have h : readHigh V t z u 0 = 0 := by
    ext i j
    change z * (∑ k, (evaluateReal (V (i,j) k) (enter t u)).re * (0:ℝ)) = 0
    simp
  have h₀ : vector (0 : Slot l M → ℝ) = 0 := by ext; rfl
  simp [moved,at_rest,h,haarSin,restoreHigh,h₀]

variable {s : Scale l m H}
  (hb : 0 < β) (he : 0 < ε) (step : β*ε^2 = (l.val:ℝ))
  (gate : Gate t) (rep : ReadsCenter B t Y) (inc : DensityGerm A J k c t N)
  (feed : RepresentsFeed B t z k V S G N) (bound : TwoFields.Anchors s (TwoFields.corners l M) K G)
include hb he step gate rep inc feed bound in
theorem feed_germ : Unnormalized J Y V G t z τ ε := by
  filter_upwards [on_germ hb he step gate rep inc feed,Propagation.boxes] with v e hv
  have h := (e hv).self_of_nhds
  rw [moved_zero,response_rest bound hv,mul_one] at h
  filter_upwards [e hv] with x hx
  rw [hx,h]

end
end YMCS.Torus.Vacuum.Slice.Continuation
