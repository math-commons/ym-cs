import TowerEquiv
import TowerResult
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

open ObservationGrid (common_radius Certified CanonicalPrices PartitionLimit)

theorem all_pair_grids (h : TestedCoupled l τ k) (hl : 32 ≤ l.val) (ht : 0 < τ)
    (s₀ : CanonicalPrices k) :
    ∃ (r : ObservationGrid.Recipe l τ k) (P : ℝ → Shape) (V R b : ℝ), 0 < V ∧ 0 < R ∧ 0 < b ∧
      54*R^3 ≤ r.V ∧ 54*R^3 ≤ V*fraction R ∧
      Certified r P R V b ∧ (PartitionLimit k ↔ r.gridTest R P) := by
  obtain ⟨q,γ,A,C,μ,w,ready⟩ := setup_both h
  obtain ⟨p,m,f,b,r⟩ := choose_inner w ready
  obtain ⟨_,_,_,_,_,s⟩ := r.ready_along hl ht b
  obtain ⟨b₀,V,hb,x,y⟩ := one_grid hl ht b s f
  obtain ⟨U,d,c⟩ := control hl ht b s f
  obtain ⟨H,z⟩ := c.charges
  let t : ObservationGrid.Recipe l τ k := ⟨p,γ,A,_,U,d,H,physical hl ht b s,z⟩
  obtain ⟨R,v,j,k⟩ := common_radius x c.1
  obtain ⟨P,z₁⟩ := ObservationGrid.grid_choice (r := t) (y _ v)
  obtain ⟨σ,g,u⟩ := center_window (by omega) ht b v
  exact ⟨t,P,V,R,b₀,x,v,hb,j,k,z₁,z₁.iff (by omega) hb v j k s₀ g u⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
