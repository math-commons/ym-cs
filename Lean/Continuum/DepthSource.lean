import DepthAddition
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

abbrev MixIndex (l : ℕ+) (M : Shape) := Slot l M ⊕ AngleSlot M

def sourceSeries (G : JointSource l M) (b : ℝ) : Series (MixIndex l M) :=
  ∑ i, (↑(b^surplus i):ℂ)⁻¹ • G i

lemma source_read (G : JointSource l M) (b : ℝ)
    (hu : Propagation.Box U) (hx : Propagation.Box X₀) :
    evaluateReal (sourceSeries G b) (Sum.elim X₀ U) = evaluateSource G b U X₀ hu hx := by
  have k := joint_equality U X₀ hu hx
  unfold TwoFields.point at k
  simp only [sourceSeries,eval_eq _ _ (both U X₀ hu hx),map_sum,complex_eval,
    evaluateSource,TwoFields.exponentAt,k]

lemma source_vanish (a : Anchors s (TwoFields.corners l M) K G) (b : ℝ) :
    evaluateReal (sourceSeries G b) 0 = 0 := by
  have h : Propagation.Box (0 : MixIndex l M → ℝ) := fun _ => by simp
  rw [eval_eq _ _ h,sourceSeries,map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [complex_eval,read_zero _ h,a.starts i _ (by simp [TwoFields.high,deg,slots]),mul_zero]

lemma source_bound (a : Anchors s (TwoFields.corners l M) K G)
    (v : 0 < F) (h : F ≤ B) :
    ‖sourceSeries G (Real.sqrt F)⁻¹‖ ≤
      (Fintype.card (RootIndex l M):ℝ) * (max 1 B * K) := by
  have u (i : RootIndex l M) : ‖(↑((Real.sqrt F)⁻¹^surplus i):ℂ)⁻¹‖ ≤ max 1 B := by
    rcases i with i|i
    · simp only [surplus,Sum.elim_inl,inv_pow,Real.sq_sqrt v.le,Complex.ofReal_inv,inv_inv,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos v]
      exact h.trans (le_max_right _ _)
    · simp [surplus]
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => max 1 B * K) fun i _ => ?_).trans_eq ?_)
  · rw [norm_smul]
    exact mul_le_mul (u i) ((boundNorm _ _).trans (a.price i)) (norm_nonneg _)
      (zero_le_one.trans (le_max_left _ _))
  · rw [sum_const,card_univ,nsmul_eq_mul]

lemma strict_source (a : Tuning s K T) (X : Modes l M) (q : ∀ i, ‖X i‖ ≤ T.δ/T.t) :
    ‖atSource s T X‖ ≤ (1/2:ℝ) := by
  have p := positive_high s
  have t := T.tp
  have j := (div_le_iff₀ T.rp).mp T.ball
  have e := le_mul_of_one_le_left (T.tp.trans_le T.td).le T.hc
  have k : T.r ≤ scaleHigh s := by
    rw [a.radius,highRadius]
    exact div_le_self p.le (Real.one_le_exp (by norm_num))
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
  intro i
  rw [Real.norm_eq_abs,atSource,Pi.smul_apply,smul_eq_mul,abs_mul,
    abs_of_pos (by positivity : 0 < T.t / scaleHigh s)]
  have d : |X i.1 i.2| ≤ T.δ/T.t := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (q i.1)
  apply (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ T.t / scaleHigh s)).trans
  rw [div_mul_div_comm,div_le_iff₀ (by positivity),mul_comm T.t,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [T.rp]) t.le

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
