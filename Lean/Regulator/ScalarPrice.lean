import ScalarMeet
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

open Torus.ObservationGrid (bare trim SurfaceBound)
open Torus.Bridge.Chart (bulkPrice extra area reciprocal)

/-- A single intensive counterterm. The definition involves all shapes
and all eligible recorded prefixes. -/
def centerPrice (p : Setup l τ k) (γ D : ℝ)
    (σ T₀ F : ℝ) (n : ℕ) :=
  sSup {z | ∃ T x : ℝ, AdmissibleCenter p γ D σ T₀ F n T x ∧ z = x-exp (-(σ*T))}

theorem CenteredRange.bulk (s : CenteredRange p γ D σ T₀) (r : Along p (p.dataAt γ D))
    (f : p.B ≤ F) (u : AdmissibleCenter p γ D σ T₀ F n T x) :
    |x - centerPrice p γ D σ T₀ F n| ≤ exp (-(σ*T)) := by
  let S := {z | ∃ T x : ℝ, AdmissibleCenter p γ D σ T₀ F n T x ∧ z = x-exp (-(σ*T))}
  have b : x+exp (-(σ*T)) ∈ upperBounds S := by
    rintro _ ⟨_,_,v,rfl⟩
    exact s.meet r f v u
  have a : x-exp (-(σ*T)) ∈ S := ⟨T,x,u,rfl⟩
  have w := le_csSup (show BddAbove S from ⟨_,b⟩) a
  have y := csSup_le (show S.Nonempty from ⟨_,a⟩) b
  change |x - sSup S| ≤ _
  exact abs_le.mpr ⟨by linarith only [y],by linarith only [w]⟩

/-- Absolute error on one grid, measured in its own sites. -/
theorem CenteredRange.absolute (s : CenteredRange p γ D σ T₀) (r : Along p (p.dataAt γ D))
    (f : p.B ≤ F) (a : T₀ ≤ T) (b : F ≤ exp (σ*T/2))
    (size : SideFloor 1 T M) (w : AtCenter p γ D M F n x) :
    |x - Forest.count M*centerPrice p γ D σ T₀ F n| ≤ Forest.count M*(exp (-(σ*T))) := by
  have u := Forest.count_pos M
  have e := s.bulk r f (n := n) (x := x/Forest.count M) (T := T) ⟨a,b,M,x,size,w,rfl⟩
  have h := mul_le_mul_of_nonneg_left e u.le
  rwa [← abs_of_pos u,← abs_mul,abs_of_pos u,mul_sub,mul_div_cancel₀ _ u.ne'] at h

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
