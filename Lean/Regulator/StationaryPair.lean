import PairedCancellation
set_option autoImplicit false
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

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence Retained
namespace Combined
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {k j : ℤ} {c : ℂ} {C₁ T₀ L₀ : ℝ} {T₁ : Parameters}
  {N : YMCS.AnalyticHistory.Family (fine l M)}
  {G₁ G₂ G₀ : JointSource l M}
variable {J : Field (fine l M) → ℂ}
    {F₁ F₂ F₀ : JointSource l M} {D' : Domain (fine l M)}
variable (hb : 0 < β) (he : 0 < ε) (step : β*ε^2 = (l.val:ℝ))
    (gate : Gate t) (rep : ReadsCenter B t Y) (inc : GermPair A J k j c t N)
    (f : RepresentsFeed B t z k V S F₁ N)
    (g : RepresentsFeed B t z j V S F₂ N)
    (h : RepresentsFeed B t z 0 V S F₀ N)

include hb he step gate rep inc f g h in
theorem rest_pair
    (bound : TwoFields.Anchors s₂ (TwoFields.corners l M) K (joined F₁ F₂ F₀)) :
    Unnormalized J Y V (joined F₁ F₂ F₀) t z τ ε := by
  filter_upwards [paired_germ hb he step gate rep inc f g h,Propagation.boxes] with v e hv
  have w := (e hv).self_of_nhds
  rw [moved_zero,response_rest bound hv,mul_one] at w
  filter_upwards [e hv] with x hx
  rw [hx,w]

def Payment (B : Branch l M β τ A) (t : ℝ) (k j : ℤ)
    (Y : YMCS.AnalyticHistory.Family M) :=
  ∀ᶠ U in 𝓝 (1 : Field M), ∀ _ : Propagation.Box (Link.angular (t/2) U),
    detPair k j U * Complex.exp (sumAt Y (Link.angular (t/2) U)) = detPair k j (B.center U)

lemma both_pay {Y₁ Y₂ : YMCS.AnalyticHistory.Family M}
    (a : Desired B t k Y₁) (b : Desired B t j Y₂) :
    Payment B t k j (Y₁+Y₂) := by
  filter_upwards [a,b] with U x y hu
  have e : sumAt (Y₁+Y₂) (Link.angular (t/2) U) =
      sumAt Y₁ (Link.angular (t/2) U) + sumAt Y₂ (Link.angular (t/2) U) := by
    simp only [sumAt,Pi.add_apply,← Scalar.read _ _ hu,map_add,sum_add_distrib]
  rw [e, Complex.exp_add]
  unfold detPair
  rw [← x.2.2, ← y.2.2]
  ring

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
