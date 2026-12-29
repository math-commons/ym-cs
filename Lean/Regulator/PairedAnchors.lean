import SignedIteration
/-! Combining two fixed signed sources removes one copy of the
level-zero classical and Haar terms. -/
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

def fixed (s : Scale l m H) (k j : ℤ) (R K : ℝ) :=
  fixedCost s k R K + fixedCost s j R K + fixedCost s 0 R K

def joined (G₁ G₂ G₀ : JointSource l M) := G₁ + G₂ - G₀

lemma coeff_neg {X : Type} [AddCommMonoid X] (a : X) (v : YMCS.AbsoluteSeries.A X) :
    entry a (-v) = -entry a v := by
  have u := AbsoluteSeries.add a v (-v)
  rw [add_neg_cancel] at u
  have t := AbsoluteSeries.add a (0:YMCS.AbsoluteSeries.A X) 0
  rw [add_zero] at t
  have e := (left_eq_add.mp t)
  rw [e] at u
  exact eq_neg_of_add_eq_zero_right u.symm

lemma negative {G : JointSource l M}
    (a : TwoFields.Anchors s₂ (TwoFields.corners l M) C₁ G) :
    TwoFields.Anchors s₂ (TwoFields.corners l M) C₁ (-G) := by
  constructor
  · intro i
    simpa only [Pi.neg_apply,SpatialCost.cost,coeff_neg,norm_neg] using a.price i
  intro i n e
  rw [Pi.neg_apply,coeff_neg,a.starts i n e,neg_zero]

lemma joint_cost (e : s₂.r = s₁.r)
    (x : TestedRows s₁ B S V t z k R K G₁ L)
    (y : TestedRows s₁ B S V t z j R K G₂ L)
    (w : TestedRows s₁ B S V t z 0 R K G₀ L)
    (p : 0 ≤ T₀) (a : YMCS.AnalyticHistory.fits s₂.disk.data.pos N T₀) :
    TwoFields.Anchors s₂ (TwoFields.corners l M) (fixed s₁ k j R K + T₀)
      (joined G₁ G₂ G₀ + TwoFields.inserted N L) := by
  rw [joined,sub_eq_add_neg]
  apply TwoFields.add_sources
  · exact TwoFields.add_sources _ _
      (TwoFields.add_sources _ _ (x.budget e) (y.budget e)) (negative (w.budget e))
  exact TwoFields.inserted_bounds _ _ N L a p (x.shifted e)

lemma source_exp (b : ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x) :
    Complex.exp (evaluateSource (joined G₁ G₂ G₀) b u x hu hx) =
      Complex.exp (evaluateSource G₁ b u x hu hx) *
      Complex.exp (evaluateSource G₂ b u x hu hx) /
      Complex.exp (evaluateSource G₀ b u x hu hx) := by
  simp only [joined,evaluateSource,TwoFields.exponentAt,Pi.add_apply,Pi.sub_apply,
    map_add,map_sub,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    Complex.exp_sub,Complex.exp_add]

lemma join_once (G₁ G₂ G₀ A : JointSource l M) :
    joined G₁ G₂ G₀ + A = joined (G₁+A) (G₂+A) (G₀+A) := by
  unfold joined
  abel

lemma response_exp (b : ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x) :
    response (joined G₁ G₂ G₀) b u x =
      response G₁ b u x * response G₂ b u x / response G₀ b u x := by
  simp only [response_eq hu hx,source_exp]

lemma joint_estimate {G : JointSource l M}
    (a : TwoFields.Anchors s₂ (TwoFields.corners l M) C₁ G)
    (p : TwoFields.Coarse.Ready s₂ C₁ T₁) : JointEstimate s₂ G C₁ T₁ p := by
  unfold JointEstimate
  intro q _ μ _
  exact ⟨TwoFields.Coarse.joint_cost s₂ _ _ μ a p,
    fun u hu T => TwoFields.Coarse.read s₂ _ _ a p u hu T μ⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
