import ScalarBand
import ScalarCube
import ScalarKeeper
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

def OnePrice (p : Setup l τ k) (γ D : ℝ) :=
  ∃ a B : ℝ, 0 < a ∧ ∀ᶠ F in atTop, ∀ n, ∃ (M : Shape) (J : Laws M),
    SideFloor a F M ∧ ReadAt p γ D M F n J ∧
      |log ‖removed l k F n J‖/Forest.count M - 3*log F| ≤ B

set_option maxHeartbeats 500000 in
lemma PhysicalResult.cube_price (x : PhysicalResult p γ D) (hl : 2 ≤ l.val)
    (ready : ReadyAlong p (p.dataAt γ D) m D' C E K) : OnePrice p γ D := by
  obtain ⟨σ,T,R,V,d,h,_,v,g,_,win,_,_,f⟩ := x
  obtain ⟨a,s,y⟩ := fitting v
  obtain ⟨A,z,c⟩ := win.quote h ready hl s
  obtain ⟨E,_,u⟩ := f a s
  refine ⟨a,chargePrice p D' A,s,?_⟩
  filter_upwards [c,u,window_room p s v,calibration_box s y,eventually_ge_atTop p.B,
    higher 8 g,small_tilt p] with F b r w i f t j n
  obtain ⟨M,l,q⟩ := i
  obtain ⟨J,read,compare⟩ := (r _ l n).certificate ready.1 f t j.2 (w _ l).2 (fun o => b l.1 o)
  exact ⟨M,J,l.1,read,compare.leading ready.1 j.1 z q⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
