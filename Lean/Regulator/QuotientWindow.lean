import QuotientReal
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

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

def AllComponents (p : Setup l τ k) (γ D σ T₀ : ℝ) :=
  ∀ T : ℝ, T₀ ≤ T → ∀ F : ℝ, F ≤ exp (σ*T/2) →
    ∀ {M N : Shape} (s : Rect M N), SideFloor 1 T M →
    ∀ n {I : Laws M} {J : Laws N},
    ReadAt p γ D M F n I → ReadAt p γ D N F n J →
      GoodLaw s p.t p.c (Forest.count N * exp (-(σ*T))) I J

theorem component_window (hl : 16 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ) :
    ∃ σ T₀ : ℝ, 0 < σ ∧ AllComponents p γ D σ T₀ := by
  have g := budget.frequency.trans_le budget.rows
  have e : 0 < rateOut p.s₂ := by linarith [budget.joint,budget.frequency]
  obtain ⟨σ,u,h⟩ := Threshold hl zero_lt_one g e decayRate_pos p.ε D (4*bill k)
  obtain ⟨B,d⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (0:ℝ)))
  refine ⟨σ,B,u,?_⟩
  intro T l₀ F r M N s X n I J l₁ l₂
  obtain ⟨A,i⟩ := l₁
  obtain ⟨A',j⟩ := l₂
  have Y := all_steps ht p.room.live p.room.strict budget (launch budget p.room.live)
    (d _ le_rfl).2 (fun _ e => (d _ e).1) i j s rfl l₀ r X
  exact Y.law

lemma AllComponents.real (h : AllComponents p γ D σ T₀)
    (l₀ : T₀ ≤ T) (r : F ≤ exp (σ*T/2)) (g : SideFloor 1 T M)
    (s : Rect M N) (x : ReadAt p γ D M F n J) (y : ReadAt p γ D N F n J')
    {X : OutputSeries M} {Y : OutputSeries N} {i : LawIndex}
    (q : QuantumRow p F J i X) (w : QuantumRow p F J' i Y)
    (u : AngleBox M p.c) :
    ‖realCost X u.val - realCost Y (pulled s u.val)‖ ≤ 8*exp (-(σ*T)) :=
  compare_rows q w (h T l₀ F r s g n x y)
    (h T l₀ F r s g 0 ⟨_,.start _ _⟩ ⟨_,.start _ _⟩) u

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
