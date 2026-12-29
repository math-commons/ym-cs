import DepthPaid
import DepthAnalytic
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

def TrialAnalytic (p : Setup l τ k) :=
  ∀ {M n F S g}, Physical p n M F S g → 0 < F →
    ∀ (a x : YMCS.AnalyticHistory.Family (fine l M)) (R : ℝ),
      (∀ z ∈ ball (0:ℂ) R, Live p p.T (a + z • x)) →
      ∀ u : AngleBox M p.c, DifferentiableOn ℂ
        (fun z : ℂ => Complex.exp (capValue p (g (a + z • x)).rows u)) (ball 0 R)

lemma reserve_disk (h : Live p (3*p.T/4) a) (b : Live p D u₁) (k : 0 < D)
    {z : ℂ} (hz : ‖z‖ ≤ 2 * (p.T/(8*D))) : Live p p.T (a + z • u₁) := by
  apply (h.add (b.smul z)).weaken
  have v := mul_le_mul_of_nonneg_right hz k.le
  have e : 2 * (p.T / (8*D))*D = p.T/4 := by field_simp; ring
  linarith only [v,e]

lemma Physical.disk_cost (v : TrialAnalytic p) (h : Physical p n M F S g) (u : 0 < F)
    (i : Live p p.T a) (s : 1 < R)
    (w : ∀ z ∈ ball (0:ℂ) (2*R), Live p p.T (a+z • u₁))
    (e : 0 < ε) :
    ∃ y, Live p ((2*p.C₂/F)/(R-1)) y ∧
      ∀ q : AngleBox M p.c,
        ‖sumAt (g (a+u₁)).rows q.val - sumAt (g a).rows q.val - sumAt y q.val‖ ≤ ε := by
  let X := AngleBox M p.c
  letI := angle_space p M
  letI := box_connected p M
  let f := fun z : ℂ => capValue p (g (a+z • u₁)).rows
  let c := capValue p (g a).rows
  let g₁ := fun z : ℂ => f z - c
  have b (z : ℂ) (hz : z ∈ ball (0:ℂ) (2*R)) (q : X) :
      ‖f z q‖ ≤ Forest.count M * (p.L+1) := sumAt_bound (h.correction u (w _ hz)) q
  have d := v h u a u₁ (2*R) w
  have z₀ (z) (hz : z ∈ ball (0:ℂ) (2*R)) : f z (origin p M) = 0 := by
    change sumAt (g (a+z • u₁)).rows 0 = 0
    simp only [sumAt,(h.correction u (w _ hz)).1.2.1,sum_const_zero]
  have j : closedBall (0:ℂ) R ⊆ ball (0:ℂ) (2*R) := closedBall_subset_ball (by linarith)
  have ct : ContinuousOn f (ball 0 (2*R)) := fun y hy =>
    (anchor_cont _ z₀ isOpen_ball b d hy).continuousWithinAt
  have co : ContinuousOn g₁ (sphere 0 R) :=
    (ct.sub continuousOn_const).mono (sphere_subset_closedBall.trans j)
  have hd (x : X) : DiffContOnCl ℂ (fun z => g₁ z x) (ball 0 R) :=
    ((anchor_diff _ z₀ isOpen_ball b d x).sub_const (c x)).mono
      (closure_ball_subset_closedBall.trans j) |>.diffContOnCl
  have hc : 0 ≤ 2*p.C₂/F := div_nonneg (mul_nonneg (by norm_num) p.p₂) u.le
  obtain ⟨y,b,v⟩ := cap_circle p M g₁ s hc co hd (fun z hz =>
    h.difference u (w _ (j (sphere_subset_closedBall hz))) i) e
  refine ⟨y,b,fun q => ?_⟩
  have t := v q
  simp only [g₁,f,c,one_smul,zero_smul,add_zero,sub_self,ContinuousMap.zero_apply,sub_zero] at t
  exact t

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
