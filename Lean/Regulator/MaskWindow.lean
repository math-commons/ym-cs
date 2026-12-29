import MaskUnion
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

/-- The restricted path keeps the effective action and the actual signed
Haar density together. -/
def ReadAt (p : Setup l τ k) (γ D : ℝ) (M : Shape) (F : ℝ) (n : ℕ) (J : Laws M) :=
  ∃ A, CutPath l τ p.t p.c p.b p.ε (rateOut p.s₂) γ D k n F A J

lemma center_site {s : Rect M N}
    (w : |s.degree*x-y| ≤ count N*K) :
    |x/count M-y/count N| ≤ K := by
  have u := Forest.count_pos M
  have v := Forest.count_pos N
  rw [← mul_le_mul_iff_right₀ v,← abs_of_pos v,← abs_mul,abs_of_pos v,
    mul_sub,mul_div_cancel₀ _ v.ne',show count N*(x/count M) = s.degree*x by
      rw [s.size]; field_simp]
  exact w

def CenterWindow (p : Setup l τ k) (γ D a σ F : ℝ) :=
  ∀ {M N : Shape}, Rect M N → SideFloor a F M → ∀ n {I : Laws M} {J : Laws N},
    ReadAt p γ D M F n I → ReadAt p γ D N F n J →
    |log ‖I.a 1‖/count M-log ‖J.a 1‖/count N| ≤ exp (-(σ*F))

theorem center_window (hl : 16 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (q : 0 < a) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ F : ℝ in atTop, CenterWindow p γ D a σ F := by
  have g := budget.frequency.trans_le budget.rows
  have e : 0 < rateOut p.s₂ := by linarith [budget.joint,budget.frequency]
  obtain ⟨σ,u,h⟩ := Threshold hl q g e decayRate_pos p.ε D (4*bill k)
  obtain ⟨B,d⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (0:ℝ)))
  refine ⟨σ,u,?_⟩
  filter_upwards [eventually_ge_atTop B] with F l₀ M N s X n I J l₁ l₂
  obtain ⟨A,i⟩ := l₁
  obtain ⟨A',j⟩ := l₂
  have Y := all_steps ht p.room.live p.room.strict budget (launch budget p.room.live)
    (d _ le_rfl).2 (fun _ e => (d _ e).1) i j s rfl l₀ (d F l₀).1.2.1 X
  exact center_site (s := s)
    (Y.law.price p.room.live (alive budget p.room.live p.room.strict j) .signed)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
