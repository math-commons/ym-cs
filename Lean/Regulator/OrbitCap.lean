import OrbitComparison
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

open ObservationGrid (common_radius)

theorem common_with_cap (h : TestedCoupled l τ k) (hl : 32 ≤ l.val) (ht : 0 < τ) :
    ∃ (r : ObservationGrid.Recipe l τ k) (V R : ℝ), 0 < V ∧ 0 < R ∧
      54*R^3 ≤ r.V ∧ 54*R^3 ≤ V*fraction R ∧ CommonPeriod r.setup r.γ r.D V := by
  obtain ⟨q,γ,A,C,μ,w,ready⟩ := setup_both h
  obtain ⟨p,m,f,b,r⟩ := choose_inner w ready
  obtain ⟨_,_,_,_,_,s⟩ := r.ready_along hl ht b
  obtain ⟨V,x,y⟩ := shared hl ht b s f
  obtain ⟨U,d,c⟩ := control hl ht b s f
  obtain ⟨H,z⟩ := c.charges
  let t : ObservationGrid.Recipe l τ k := ⟨p,γ,A,_,U,d,H,physical hl ht b s,z⟩
  obtain ⟨R,v,j,k⟩ := common_radius x c.1
  exact ⟨t,V,R,x,v,j,k,y⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
