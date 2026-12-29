import RectStop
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

lemma floor_count (f : 0 < F) (g : 0 < a) (s : SideFloor a F M) :
    a^3 ≤ count M/F^3 := by
  rw [le_div_iff₀ (by positivity),← mul_pow,Rect.count_map]
  have h := prod_le_prod (s := univ) (f := fun _ : Axis => a*F)
    (g := fun i => ((M i).val:ℝ)) (fun _ _ => (mul_pos g f).le) (fun i _ => s i)
  simpa [Axis] using h

lemma native_size (f : 0 < F) (s : SideFloor a F M) :
    WindowSize a (count M/F^3) F M :=
  ⟨s,le_of_eq (div_mul_cancel₀ _ (by positivity)).symm⟩

lemma direct_price (p : Setup l τ k) (h : 0 < a) :
    ∀ᶠ F : ℝ in atTop, ∀ M, SideFloor a F M →
      directPrice p D (count M/F^3) F ≤
        2*(count M/F^3) + p.slope D * (count M/F^3) * F := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    higher (p.response/p.t₀*(9/2)) (show 0 < a^3 by positivity)]
    with F f g M s
  have y := zero_lt_one.trans_le f
  have q := floor_count y h s
  have c : 0 ≤ count M/F^3 := div_nonneg (Forest.count_pos M).le (by positivity)
  unfold directPrice fixedPart
  apply add_le_add_left
  rw [div_le_iff₀ y]
  linarith only [g,mul_le_mul_of_nonneg_right q y.le,le_mul_of_one_le_right c f]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
