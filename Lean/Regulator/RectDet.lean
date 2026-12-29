import RectOperators
import PhysicalDeterminant
import DeckChart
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
variable {N : Shape} {t b c β ε δ : ℝ}
  {P : Field (fine l M) → ℝ} {E : Branch l M β τ P}
  {u : AngleSlot M → ℝ} {W₀ : Comparison.Window l M}
open YMCS.HighForm

def pulledBox (a₀ : Rect M N) (x : AngleBox M c) : AngleBox N c :=
  ⟨pulled a₀ x.val,(pull_norm a₀ _).trans x.property⟩

lemma pulled_cont (a₀ : Rect M N) : Continuous (pulledBox (c := c) a₀) :=
  ((pulled a₀).continuous.comp continuous_subtype_val).subtype_mk _

def logHess (E : Branch l M β τ P) (t : ℝ) (x : AngleBox M c) :=
  log (LinearMap.det (localOp E t x.val))

theorem logHess_cont (s : SmoothBranch E t c) (w : Returns E W₀ t c ε δ) :
    Continuous (logHess (c := c) E t) := by
  obtain ⟨_,_,h,e⟩ := s
  have y : Continuous (fun x : AngleBox M c => mat (localOp E t x.val)) := by
    apply continuous_matrix
    intro i j
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((e _ (x.property.trans_lt h)).2.1 i j).continuousAt.comp
      continuous_subtype_val.continuousAt
  have r := Complex.continuous_re.comp y.matrix_det
  simp only [Function.comp_def,actual_det,Complex.ofRealHom_eq_coe,Complex.ofReal_re] at r
  refine r.log fun x => ?_
  obtain ⟨F⟩ := w.forms _ x.property
  rw [← (e _ (x.property.trans_lt h)).2.2 F]
  exact (Angular.determinant_pos _).ne'

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
