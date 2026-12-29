import TwinGood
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

/-- A lower witness for paying integration errors. The coefficient C
precedes the lower physical side. It is not chosen after fixing a. -/
def Witnesses (p : Setup l τ k) (γ D V d C : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ A, 0 ≤ A ∧ ∀ᶠ F in atTop, ∀ M, WindowSize a V F M →
    ∀ n, ∃ J, Backed p γ D d A C F M n J

def Usable (p : Setup l τ k) (γ D : ℝ) :=
  (∀ {M F n J}, ReadAt p γ D M F n J → Anchor p J (anchoredLog p J)) ∧
  ∃ σ T V d C, 0 < σ ∧ 0 < V ∧ 0 < d ∧
    ComplexWindow p γ D σ T ∧ Witnesses p γ D V d C

lemma usable (hl : 32 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    {K' : ℝ} (q : ReadyAlong p (p.dataAt γ D) m D' C E K') :
    Usable p γ D := by
  have ready : Equipped p γ D := q.2.1
  let m' : ℕ+ := ⟨p.m+58,by omega⟩
  obtain ⟨r,g,rg,_⟩ := ready.calibrate (m := m') hl ht budget
    (by unfold m'; simp) (by unfold m'; simp)
  obtain ⟨s,T,h,_,win⟩ := actual_window (by omega) ht budget
  obtain ⟨V,v,u⟩ := win.return_range h q (by omega) ht g rg
  have b : 0 < Forest.rejectionRate l r := by unfold Forest.rejectionRate; positivity
  obtain ⟨σ,T₀,hσ,log⟩ := log_window (by omega) ht budget
  refine ⟨fun h => h.anchored budget,σ,T₀,V,_,p.rate D',hσ,v,b,log,?_⟩
  intro a ha
  obtain ⟨A,u₁,u₂⟩ := u a ha
  refine ⟨A,u₁,?_⟩
  filter_upwards [u₂,rare_cap hl g V ha rg,eventually_ge_atTop p.B,
    higher 5 (show 0 < Forest.rejectionRate l r / 32 by positivity)]
    with F z cap f t
  exact fun M w n => (z M w n).back ht f t (cap M w n)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
