import RectDiscrepancy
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

theorem PressureWindow.quote (s : PressureWindow p Q σ T₀) (j₀ : 0 < σ)
    (ready : ReadyAlong p Q m D C E K₀) (hl : 2 ≤ l.val) (ha : 0 < a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ F : ℝ in atTop, ∀ {M n x}, SideFloor a F M →
      Observed p Q M F n x →
      discrepancy (source l k M F n) x ≤ A*(count M/F^3) + 15*p.transport*(count M/F^3)*F := by
  obtain ⟨_,run,q⟩ := ready
  obtain ⟨T,r⟩ := eventually_atTop.mp (q.and ((eventually_ge_atTop (1:ℝ)).and
    (eventually_ge_atTop (2*(m.val:ℝ)/a))))
  obtain ⟨_,v,g⟩ := r T le_rfl
  have b := zero_lt_one.trans_le v
  have sm := s.small run j₀ (show 0 < m.val/(T*l.val) by positivity)
  refine ⟨1 + allowance m 1 (T*l.val) C E K₀,?_,?_⟩
  · have := Forest.count_pos (doubled m)
    unfold allowance
    positivity
  filter_upwards [eventually_ge_atTop T,sm] with F y₀ z M n x size ob
  have e := b.trans_le y₀
  have shape := native_size e size
  have pos := div_pos (Forest.count_pos M) (pow_pos e 3)
  have lo := v.trans y₀
  obtain ⟨j,B,q₀,h,U,t₀⟩ := scale_choice hl y₀ b ((div_le_iff₀' ha).mp g) ha shape
  subst F
  obtain ⟨⟨d,co,x₁⟩,⟨i,ho,x₂⟩,i₀⟩ := (r B q₀).1 (n+j)
  have p₀ := b.trans_le q₀
  have a₀ := z.apply shape t₀ p₀ h ob co ho
  exact raw_discrepancy p₀ h pos shape t₀ x₁ x₂ i₀ a₀ rfl lo

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
