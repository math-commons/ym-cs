import TurnSmall
import GaugeEstimate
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
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Smoothing.MatrixData
variable {P₀ : Potential l M} {S₀ : EdgeRows l M} {c a R₀ L₀ : ℝ}

lemma paired_bound (x : Site (fine l M)) (w : Row M) (h : 0 ≤ R₀)
    (k : mass l R₀ x w ≤ c) (p : 0 ≤ a) {v : Space M} (f : ‖v‖ ≤ a) :
    |Smoothing.MatrixData.pairing w (unpack v)| ≤ c*a := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right k p))
  rw [mass,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have u : |unpack v i| ≤ a :=
    (norm_le_pi_norm (v i.1) i.2).trans ((norm_le_pi_norm v i.1).trans f)
  rw [abs_mul]
  exact mul_le_mul (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity)))
    u (abs_nonneg _) (by positivity)

def framePulse (P₀ : Potential l M) (v : Space M) (x : Site (fine l M)) (i : Axis) :=
  Smoothing.MatrixData.pairing (P₀ x i) (unpack v)

lemma pulse_bound (o : Representative B P₀ S₀ R₀ c)
    (h : 0 ≤ R₀) (s : 0 ≤ c) (p : 0 ≤ a) {v : Space M} (f : ‖v‖ ≤ a)
    (x : Site (fine l M)) : ‖framePulse P₀ v x‖ ≤ (1 + treePrice l R₀ c)*a := by
  apply (pi_norm_le_iff_of_nonneg (by unfold treePrice; positivity)).mpr
  intro i
  exact (paired_bound x _ h (gauge_bound h B P₀ S₀ o s x i) p f).trans
    (mul_le_mul_of_nonneg_right (by linarith) p)

theorem pulse_sum (o : Representative B P₀ S₀ R₀ c)
    (h : 0 ≤ R₀) (d : c ≤ 1/8) (p : 0 ≤ a) {v : Space M} (f : ‖v‖ ≤ a)
    {w : Space (fine l M)}
    (g : ∀ e i, |w e i - fill (Slice.response B v) e i| ≤ a/8)
    (e : Edge l M) : ‖framePulse P₀ v e.1 + w e - framePulse P₀ v (step e.1 e.2)‖ ≤ a/4 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have j := (paired_bound e.1 _ h (o.row e i) p f).trans (mul_le_mul_of_nonneg_right d p)
  rw [o.identity,assemble_unpack,abs_le] at j
  have k := abs_le.mp (g e i)
  simp only [Pi.sub_apply,Pi.add_apply,framePulse,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

end
end YMCS.Torus.Vacuum.Slice.Continuation
