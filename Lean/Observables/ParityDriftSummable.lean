import ParityDriftRadial
/-!
# Absolute majorant for the jointly scaled source
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SeriesGradient ScoreRows ScoreRows.Propagation
open Propagation.Assembly Propagation.Assembly.Moving
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {t z : ℝ} {k : ℤ}
    {V : SeriesMat l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}
    {G G₁ G₂ G₃ : JointSource l M}
open Conversion YMCS.AnalyticHistory Angular
open YMCS.Degrees YMCS.RootCount YMCS.Vertices YMCS.Occurrence
open YMCS.Torus.ParityClover.Bare
namespace Drift
open TwoFields
variable {m H ξ : ℝ} {s : Scale l m H}
    (a : TwoFields.Anchors s (TwoFields.corners l M) ξ G)
    {u : AngleSlot M → ℝ} {x : Slot l M → ℝ} {ε : ℝ}
local notation "phaseOf" => YMCS.Torus.ParityClover.Bare.turn
variable (hu : Propagation.Box u) (hx : Propagation.Box x)

def majorant (G : JointSource l M) (ε : ℝ) (i : Index l M) :=
  ‖((ε^surplus i.val.1:ℝ):ℂ)⁻¹‖ * ‖entry i.val.2 (G i.val.1)‖

lemma majorant_sum : Summable (majorant G ε) := by
  have h := (exp_sum G (f:=fun _ => 1) (fun i => by simp) ε).summable.norm
  simp only [addend,Occurrence.power,Finsupp.prod,one_pow,prod_const_one,one_mul,norm_mul] at h
  exact h.subtype _

include hu hx in
lemma majorant_le (i : Index l M) : ‖term G ε x u i‖ ≤ majorant G ε i := by
  rw [term,addend,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (Evaluation.bounded (point x (atAngle u) hx (fun j => by simpa [atAngle] using hu j))
      i.val.2 (G i.val.1)) (norm_nonneg _)

def graded (G : JointSource l M) (ε : ℝ) (x : Slot l M → ℝ) (u : AngleSlot M → ℝ)
    (r : Index l M → ℕ) (f : Index l M → Prop) (t : ℝ) (i : Index l M) :=
  if f i then (t:ℂ)^r i * term G ε x u i else 0

variable (r : Index l M → ℕ) (f : Index l M → Prop)
include hu hx

lemma graded_le (ht : |t| ≤ 1) (i : Index l M) :
    ‖graded G ε x u r f t i‖ ≤ majorant G ε i := by
  unfold graded
  split
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (majorant_le hu hx i)
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) ht
  simp only [norm_zero,majorant]
  positivity

lemma graded_sum (ht : |t| ≤ 1) : Summable (graded G ε x u r f t) :=
  Summable.of_norm_bounded majorant_sum (graded_le hu hx r f ht)

theorem graded_limit :
    Tendsto (fun t : ℝ => ∑' i, graded G ε x u r f t i) (𝓝 0)
      (𝓝 (∑' i, graded G ε x u r f 0 i)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f:=graded G ε x u r f) (majorant_sum (G:=G) (ε:=ε)) ?_ ?_
  · intro i
    have c : Continuous (fun z => graded G ε x u r f z i) := by
      unfold graded
      split <;> fun_prop
    exact c.tendsto _
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one] with z hz
  exact graded_le hu hx r f (by simpa using hz)

#print axioms majorant_sum
#print axioms graded_limit
end Drift
end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
end
