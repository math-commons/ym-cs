import RectQuote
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
variable {C E K₀ : ℝ}

/-- An extensive mass estimate. Only the lower bound on physical periods
enters the threshold. An observed scalar and the variation are produced
on one stopped regulator history. -/
def Extensive (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop) (R : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ A : ℝ, 0 ≤ A ∧
    ∀ᶠ F : ℝ in atTop, ∀ M, SideFloor a F M → ∀ n,
      ∃ x y, Stopped p M F n x y ∧ Observed p Q M F n x ∧
        relativeMass l k M F n y ≤ exp (A*(count M/F^3) + R*(count M/F^3)*F)

theorem PressureWindow.extensive (s : PressureWindow p Q σ T₀) (j₀ : 0 < σ)
    (ready : ReadyAlong p Q m D C E K₀) (hl : 2 ≤ l.val) : Extensive p Q (p.rate D) := by
  intro a ha
  obtain ⟨A,b,t⟩ := s.quote j₀ ready hl ha
  refine ⟨A+2,by positivity,?_⟩
  filter_upwards [full_room p ha,small_tilt p,eventually_ge_atTop p.B,
    t,direct_price (D := D) p ha] with F w t' f q cost M size n
  have e := zero_lt_one.trans_le t'.1
  have shape := native_size e size
  have pos := div_pos (Forest.count_pos M) (pow_pos e 3)
  have win := w _ pos _ shape
  obtain ⟨x,y,ob,xq⟩ := stop_direct ready.2.1 ready.1 f t'.2 win.1 win.2 n
  have v : Observed p Q M F n (x n) := ⟨x,ob.end_point,rfl⟩
  refine ⟨x n,y,xq.1,v,(xq.returned e).trans (exp_le_exp.mpr ?_)⟩
  unfold Setup.rate
  linarith only [q size v,cost M size]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
