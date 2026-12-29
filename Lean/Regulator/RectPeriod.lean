import RectCentral
import RectIteration
import CoverUniform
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
variable {N : Shape} {δ t b c μ η γ ξ B K r σ β : ℝ} {s : Rect M N} {m : ℕ}
variable {C Z L : ℝ}

lemma per_site {x y : ℝ}
    (w : |s.degree*x-y| ≤ 2*(count N*K)) :
    |x/count M-y/count N| ≤ 2*K := by
  have u := Forest.count_pos M
  have v := Forest.count_pos N
  rw [← mul_le_mul_iff_right₀ v,← abs_of_pos v,← abs_mul,abs_of_pos v,
    mul_sub,mul_div_cancel₀ _ v.ne',show count N*(x/count M) = s.degree*x by
      rw [s.size]; field_simp]
  exact w.trans_eq (by ring)

lemma total {x y : ℝ} (w : |x/count M - y/count N| ≤ K) :
    |x-count M/count N*y| ≤ count M*K := by
  have u := Forest.count_pos M
  have h := mul_le_mul_of_nonneg_left w u.le
  rwa [← abs_of_pos u,← abs_mul,abs_of_pos u,mul_sub,mul_div_cancel₀ _ u.ne',
    mul_div_assoc',mul_div_right_comm] at h

/-- The shortest period bounds the error per upper site. There is no
ceiling on the aspect ratio or on the number of sheets. -/
theorem uniform_track (hl : 16 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (w : 0 < L) (start : Launch k p.t p.c Z L)
    (q : 0 < a) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ T : ℝ in atTop, 0 < T ∧ T ≤ exp (σ*T/2) ∧
      ∀ F : ℝ, F ≤ exp (σ*T/2) →
      ∀ {M N} (_ : Rect M N), SideFloor a T M →
      ∀ n x y, Observed p (p.dataAt γ D) M F n x → Observed p (p.dataAt γ D) N F n y →
      |x/count M-y/count N| ≤ 2*exp (-(σ*T)) := by
  have g := budget.frequency.trans_le budget.rows
  have e : 0 < rateOut p.s₂ := by linarith [budget.joint,budget.frequency]
  obtain ⟨σ,u,h⟩ := Threshold hl q g e w p.ε D Z
  obtain ⟨B,d⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (0:ℝ)))
  refine ⟨σ,u,?_⟩
  filter_upwards [eventually_ge_atTop B] with T l₀
  refine ⟨(d T l₀).2,(d T l₀).1.2.1,?_⟩
  intro F r M N s X n x y l₁ l₂
  obtain ⟨I,A,i,rfl⟩ := l₁.path
  obtain ⟨J,A',j,rfl⟩ := l₂.path
  have Y := all_steps ht p.room.live p.room.strict budget start (d _ le_rfl).2
    (fun _ e => (d _ e).1) i j s rfl l₀ r X
  exact per_site (s := s) (Y.law.loss p.room.live (alive budget p.room.live p.room.strict j))

theorem period (hl : 16 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (w : 0 < L) (start : Launch k p.t p.c Z L) :
    ScalarCover p (p.dataAt γ D) := by
  intro a V q _
  obtain ⟨σ,u,h⟩ := uniform_track hl ht budget w start q
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [h,polynomial u V 3] with F g h₀
  intro M N s X _ n x y p₁ p₂
  have e := total (g.2.2 F g.2.1 s X.1 n x y p₁ p₂)
  refine e.trans ((mul_le_mul_of_nonneg_right (X.2.trans h₀) (by positivity)).trans_eq ?_)
  rw [mul_left_comm,← exp_add,add_neg_cancel,Real.exp_zero,mul_one]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
