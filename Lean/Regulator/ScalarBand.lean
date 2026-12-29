import ScalarVolume
import ScalarHaar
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

def chargePrice (p : Setup l τ k) (D A : ℝ) :=
  max ((|p.base|+p.slope D)+2+(p.C+2*D+3)) (A+15*p.transport+(p.C+3*D+2))

lemma Band.leading (e : Band p D A M F x) (v : Forest.Prices p.c₀ D)
    (f : 1 ≤ F) (z : 0 ≤ A) (q : log F ≤ Forest.count M) :
    |x/Forest.count M - 3*log F| ≤ chargePrice p D A := by
  have g := Forest.count_pos M
  have h := center_tilt v M f
  have y := center_fee p M f z
  obtain ⟨i,j⟩ := widths (C := p.C) M v.price f q
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ g,sub_le_iff_le_add,div_le_iff₀ g]
  rw [chargePrice]
  constructor
  · have t := mul_le_mul_of_nonneg_right
      (le_max_left ((|p.base|+p.slope D)+2+(p.C+2*D+3)) (A+15*p.transport+(p.C+3*D+2))) g.le
    linarith only [t,h,fixed_log M,i,e.1]
  · exact (show x ≤ ((A+15*p.transport+(p.C+3*D+2))+3*log F)*Forest.count M by
      linarith only [e.2,j,y]).trans
        (mul_le_mul_of_nonneg_right (add_le_add_left (le_max_right _ _) _) g.le)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
