import DepthAverage
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}
open YMCS.Vertices
open YMCS.MarkedIntegral (Bounded)
open TwoFields
variable {T : Parameters} {s : Scale l 1 1}
    {G G₁ G₂ : JointSource l M} {L₂ : JointLift l M}
    {I J₀ : Type}
open YMCS.Variation.Depth YMCS.PatchLaw
variable {α : ℝ} {U : AngleSlot M → ℝ} {X₀ : Slot l M → ℝ}
variable {z w : Sample p M p.T} {u v : ℕ → Sample p M p.T}
variable {r : ∀ i, Complete (u i)} {r' : ∀ i, Complete (v i)}

lemma exp_settled {I : Type} [Fintype I] {F G : ℕ → Series I} {c : ℝ}
    (hc : 0 ≤ c) (e : c < 1) (a : ∀ i, ‖F i‖ ≤ K) (b : ∀ i, ‖G i‖ ≤ K)
    (s : ∀ n, Below n (fun i => evaluateReal (F i)) (fun i => evaluateReal (G i)))
    (ε : ℝ) (d : 0 < ε) : ∀ᶠ i in atTop, ∀ v, ‖v‖ ≤ c →
      ‖Complex.exp (evaluateReal (F i) v) - Complex.exp (evaluateReal (G i) v)‖ ≤ ε := by
  obtain ⟨δ,p,q⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_closedBall (0:ℂ) K).uniformContinuousOn_of_continuous
      Complex.continuous_exp.continuousOn) ε d
  filter_upwards [settled hc e a b s δ p] with i r v hv
  have h {A : Series I} (t : ‖A‖ ≤ K) : evaluateReal A v ∈ closedBall (0:ℂ) K := by
    rw [mem_closedBall,dist_zero_right,eval_eq _ _ (unit_box (hv.trans e.le))]
    exact (YMCS.Evaluation.contract _ _).trans t
  rw [← dist_eq_norm]
  exact q _ (h (a i)) _ (h (b i)) (by rw [dist_eq_norm]; exact r _ hv)

def atSourceJets (r : ∀ i, Complete (u i)) (r' : ∀ i, Complete (v i)) :=
  ∀ n, Below n (fun i => evaluateReal (r i).exponent) (fun i => evaluateReal (r' i).exponent)

def atDetJets (r : ∀ i, Complete (u i)) (r' : ∀ i, Complete (v i)) :=
  ∀ n, Below n (fun i => evaluateReal (r i).detSeries) (fun i => evaluateReal (r' i).detSeries)

lemma full_cut (h : ∀ i, (u i).F = (v i).F) (b : ∀ i, (u i).F ≤ B)
    (s : atSourceJets r r') (e : 0 < ε) :
    ∀ᶠ i in atTop, ∀ q : AngleBox M p.c,
      ‖Complex.exp (capValue p (r i).Y q) - Complex.exp (capValue p (r' i).Y q)‖ ≤ ε := by
  let c := max p.c (1/2)
  have d : 0 ≤ c := p.room.live.le.trans (le_max_left _ _)
  have t : c < 1 := max_lt (smaller p) (by norm_num)
  have a := exp_settled d t (fun i => (r i).price_P (b i))
    (fun i => (r' i).price_P ((h i).symm.le.trans (b i))) s ε e
  filter_upwards [a] with i l q
  apply (r i).compare (r' i) (h i) q
  exact fun x hx => l _ ((joint_norm q.val x).trans (max_le_max q.property hx))

def Sample.added (z : Sample p M p.T) := (z.g z.x).rows

theorem additions_close (h : ∀ i, (u i).F = (v i).F) (b : ∀ i, (u i).F ≤ B)
    (s : atSourceJets r r') (t : atDetJets r r') (e : 0 < ε) :
    ∀ᶠ i in atTop, MatchAt p ε (u i).added (v i).added := by
  letI := box_connected p M
  obtain ⟨δ,d,w⟩ := centered_log (X := AngleBox M p.c) (Forest.count M*p.C₂) (half_pos e)
  have a := settled p.room.live.le (smaller p)
    (fun i => (r i).price_det) (fun i => (r' i).price_det) t _ (half_pos e)
  filter_upwards [a,full_cut h b s d] with i q l x
  have m := w (origin p M) _ _ (r' i).price_Y l x
  have n := unit_box (x.property.trans (smaller p).le)
  unfold Sample.added
  rw [(r i).combine x,(r' i).combine x,add_sub_add_comm,← read_eq _ n,← read_eq _ n]
  exact (norm_add_le ..).trans ((add_le_add (q _ x.property) m).trans (add_halves _).le)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
