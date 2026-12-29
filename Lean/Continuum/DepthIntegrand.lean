import DepthAffine

/-! The exponent on the entire physical cut is a measurable, bounded
function for every fixed source. The bound may depend on the grid. -/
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
variable {X : Type} [MeasurableSpace X]
open YMCS.PatchLaw

lemma eval_meas {I : Type} [Countable I] {u : X → I → ℂ}
    (r : ∀ x i, ‖u x i‖ ≤ 1) (m : ∀ i, Measurable (fun x => u x i)) (F : Series I) :
    Measurable (fun x => evaluate (YMCS.Occurrence.character (u x) (r x)) F) := by
  change Measurable (fun x => ∑' i, YMCS.Occurrence.power (u x) i * entry i F)
  refine Measurable.tsum (f := fun i x => YMCS.Occurrence.power (u x) i * entry i F) ?_
  intro i
  exact (i.support.measurable_prod fun j _ => (m j).pow_const (i j)).mul measurable_const

lemma source_bounded (G : JointSource l M) (t : ℝ) {u : X → Slot l M ⊕ AngleSlot M → ℂ}
    (r : ∀ x i, ‖u x i‖ ≤ 1) (m : ∀ i, Measurable (fun x => u x i)) :
    Bounded (fun x => exponentAt G t (u x) (r x)) := by
  refine ⟨univ.measurable_sum (fun i _ => measurable_const.mul (eval_meas r m (G i))),
    ∑ i, ‖(↑(t^surplus i):ℂ)⁻¹‖*‖G i‖,sum_nonneg (fun _ _ => by positivity),fun x => ?_⟩
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (YMCS.Evaluation.contract _ _) (norm_nonneg _)

variable [LinearOrder (Free l M)]
variable (s T) (a₀ : Tuning s D T) (u : AngleSlot M → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1)

def onCut (G : JointSource l M) (x : Modes l M) :=
  exponentAt G T.t (combined (atSource s T (keep T univ x)) u)
    (joint_unit (atSource_small s T _ (kept T univ x) a₀) hu)

lemma cut_bound (G : JointSource l M) : Bounded (onCut T s a₀ u hu G) := by
  apply source_bounded
  intro i
  cases i with
  | inr => exact measurable_const
  | inl j =>
    have q : Measurable (fun x : Modes l M => keep T univ x j.1) := by
      simp only [keep,mem_univ,if_true]
      exact (Input.clip_meas T).comp (measurable_pi_apply j.1)
    exact Complex.continuous_ofReal.measurable.comp (measurable_const.mul
      (((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) j.2).measurable).comp q))

theorem integral_affine (G G₁ : JointSource l M) :
    Differentiable ℂ (fun z : ℂ => integralAt s (G + z • G₁) a₀ u hu univ volume) := by
  let ν : Measure (Modes l M) := YMCS.Conditioned.product volume (T.δ/T.t)
  letI := YMCS.Conditioned.prob (volume : Measure Colour.Triple)
    (div_pos (T.tp.trans_le T.td) T.tp)
  letI : IsProbabilityMeasure ν := by unfold ν YMCS.Conditioned.product; infer_instance
  let A := onCut T s a₀ u hu G
  let B := onCut T s a₀ u hu G₁
  have h : Integrable (fun x => Complex.exp (A x)) ν := by
    have r := YMCS.MarkedIntegral.times (integrable_const (μ := ν) (1:ℂ))
      (YMCS.MarkedIntegral.weight (cut_bound T s a₀ u hu G) 1)
    simpa only [one_mul] using r
  have e : (fun z : ℂ => integralAt s (G + z • G₁) a₀ u hu univ volume) =
      YMCS.MarkedIntegral.response ν (fun x => Complex.exp (A x)) B := by
    funext z
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [A,B,onCut,exponent_affine,Complex.exp_add]
  rw [e]
  exact fun z => (YMCS.MarkedIntegral.derivative h (cut_bound T s a₀ u hu G₁) z).differentiableAt

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
