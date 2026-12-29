import TowerRead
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

open Torus.ObservationGrid (SurfaceBound)

/-- Use one upper grid for a whole bounded interval of stopping
couplings. It can be chosen independently of every depth and test. -/
def AllBands (p : Setup l τ k) (γ D : ℝ) :=
  ∃ X Y Z b, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ 0 < b ∧ ∀ R, 0 < R →
    SingleGrid p γ D R Z b ∧
    (8*R^3 ≤ X → 8*R^3 ≤ min Y Z*fraction R →
      ∀ L, 0 < L → BandRecovery p γ D R L)

theorem single_selection (h : TestedCoupled l τ k) (hl : 32 ≤ l.val) (ht : 0 < τ)
    (t : SurfaceBound k) :
    ∃ p : Setup l τ k, ∃ γ D V, 0 < V ∧ JointResult p γ D V ∧ AnyPhysical p γ D ∧ AllBands p γ D := by
  obtain ⟨q,γ,A,C,μ,w,ready⟩ := setup_both h
  obtain ⟨p,m,f,b,r⟩ := choose_inner w ready
  obtain ⟨_,_,_,_,_,s⟩ := r.ready_along hl ht b
  obtain ⟨V,x,y⟩ := shared hl ht b s f
  obtain ⟨U,d,caps⟩ := control hl ht b s f
  obtain ⟨σ,T₀,cen,u,c⟩ := exact_centers (by omega) ht b s.2.1
  have v := c.surface u t
  have j := (physical hl ht b s).cube_price (by omega) s
  have all : JointResult p γ A V :=
    ⟨quantum_result (by omega) ht b s.2.1,y,σ,T₀,cen,u,c,v,v.three j,c.integrated u y⟩
  have ph := physical_reconstruction t caps x all
  obtain ⟨w,Z,g,z,u⟩ := one_grid hl ht b s f
  refine ⟨p,γ,A,V,x,all,ph,?_⟩
  obtain ⟨X,Y,x₀,y₀,v₀⟩ := ph
  refine ⟨X,Y,Z,w,x₀,y₀,z,g,?_⟩
  intro R hR
  have r := fraction_pos hR
  refine ⟨u R hR,?_⟩
  intro h₁ h₂ L hL
  have e := h₂.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) r.le)
  have d := h₂.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) r.le)
  exact (u R hR).recover d ((v₀ R hR h₁ e).2.2 L _ hL (by positivity))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
