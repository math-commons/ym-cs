import MaskCommon
import MaskSample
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

def ValidAt (p : Setup l τ k) (γ D D' A V d a σ F : ℝ) :=
  p.B ≤ F ∧ CenterWindow p γ D a σ F ∧
    ∀ M, WindowSize a V F M →
      (∀ U : Field M, Forest.flat p.r₀ U → Reenters p.t p.c U) ∧
      ∀ n, ∃ J, DataAt p γ D D' A d M F n J

def CapControl (p : Setup l τ k) (γ D D' V d : ℝ) :=
  0 < V ∧ 0 < d ∧ Along p (p.dataAt γ D) ∧
    ∀ a : ℝ, 0 < a → ∃ A σ : ℝ, 0 < σ ∧
      ∀ᶠ F : ℝ in atTop, ValidAt p γ D D' A V d a σ F

lemma control (hl : 32 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    {K' : ℝ} (q : ReadyAlong p (p.dataAt γ D) m D' C E K')
    (inside : Inner p m₀) :
    ∃ V d, CapControl p γ D D' V d := by
  have ready : Equipped p γ D := q.2.1
  let m' : ℕ+ := ⟨p.m+58,by omega⟩
  obtain ⟨r,g,rg,_⟩ := ready.calibrate (m := m') hl ht budget
    (by unfold m'; simp) (by unfold m'; simp)
  obtain ⟨s,T,h,_,win⟩ := actual_window (by omega) ht budget
  obtain ⟨V,v,u⟩ := win.return_range h q (by omega) ht g rg
  have b : 0 < Forest.rejectionRate l r := by unfold Forest.rejectionRate; positivity
  refine ⟨V,_,v,b,q.2.1,?_⟩
  intro a ha
  obtain ⟨A,_,b₁⟩ := win.quote h q (by omega) ha
  obtain ⟨σ,js,b₂⟩ := center_window (by omega) ht budget ha
  obtain ⟨_,_,b₃⟩ := u a ha
  refine ⟨A,σ,js,?_⟩
  filter_upwards [b₁,b₂,b₃,rare_cap hl g V ha rg,eventually_ge_atTop p.B,
    higher 5 (show 0 < Forest.rejectionRate l r / 32 by positivity),higher m₀ ha]
    with F x y z cap f t mm
  refine ⟨f,y,?_⟩
  intro M size
  refine ⟨inside M (fun i => by exact_mod_cast mm.trans (size.1 i)),?_⟩
  intro n
  exact sample_at budget.gate ht f q.1 t (cap M size n) (fun o => x size.1 o) (z M size n)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
