import UnitMeasure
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

variable {α β δ ζ : ℂ} {S h : ℝ}

variable {W : Shape → ℂ} {i : LawIndex} {j₀ : ℕ}

variable {cen : ℝ → ℕ → LawIndex → ℂ}
open Torus.ObservationGrid (SurfaceBound)
open Torus.Bridge.Chart (area)
lemma separate_charge (a : 0 < σ) (b : 0 < d) (V : ℝ) :
    ∃ j : ℝ, 0 < j ∧ ∀ᶠ F : ℝ in atTop, ∀ M : Shape, Forest.count M ≤ V*F^3 →
      Forest.count M * exp (-(σ*F)) + 4*exp (-(4*(d*F))) ≤ exp (-(j*F)) := by
  let j := min (σ/2) (2*d)
  have e : 0 < j := by unfold j; positivity
  have t : 0 < σ-j := by linarith only [show j ≤ σ/2 from min_le_left _ _,a]
  have w : 0 < 4*d-j := by linarith only [show j ≤ 2*d from min_le_right _ _,b]
  refine ⟨j,e,?_⟩
  filter_upwards [polynomial t (2*V) 3,polynomial w 8 0] with F u v M h
  have y := mul_le_mul_of_nonneg_right
    ((show 2*Forest.count M ≤ 2*V*F^3 by linarith only [h]).trans u) (exp_pos (-(σ*F))).le
  have z := mul_le_mul_of_nonneg_right v (exp_pos (-(4*(d*F)))).le
  rw [← exp_add,show (σ-j)*F+ -(σ*F) = -(j*F) by ring] at y
  rw [pow_zero,mul_one,← exp_add,show (4*d-j)*F+ -(4*(d*F)) = -(j*F) by ring] at z
  linarith only [y,z]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
