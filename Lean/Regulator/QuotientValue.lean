import QuotientReal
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

variable {X : OutputSeries M} {Y : OutputSeries N} {i : LawIndex}

def complexCost (X : OutputSeries M) (z : AngleSlot M → ℂ) :=
  (complexValue X z - complexValue X 0)/(Forest.count M:ℂ)

def upValue (s : Rect M N) (z : AngleSlot M → ℂ) :=
  fun j : AngleSlot N => z ((s.project j.1.1,j.1.2),j.2)

def analyticDifference (s : Rect M N) (X : OutputSeries M) (Y : OutputSeries N)
    (z : AngleSlot M → ℂ) :=
  complexCost X z - complexCost Y (upValue s z)

lemma complex_budget (q : QuantumRow p F J i X) {z : AngleSlot M → ℂ}
    (h : ∀ j, ‖z j‖ ≤ 1) : ‖complexCost X z‖ ≤ 4*p.T := by
  have e := Forest.count_pos M
  rw [complexCost,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos e,div_le_iff₀ e]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((complex_bounded _ h).trans q.1)
    ((complex_bounded _ (fun j => by simp)).trans q.1)).trans
  exact le_of_eq (by ring)

lemma complex_as_real (X : OutputSeries M) (v : AngleSlot M → ℝ) :
    complexCost X (fun j => (v j:ℂ)) = realCost X v := by
  simp only [complexCost,realCost,complexValue,Scalar.value,Pi.zero_apply,Complex.ofReal_zero]

lemma difference_on_real (s : Rect M N) (X : OutputSeries M) (Y : OutputSeries N)
    (v : AngleSlot M → ℝ) :
    analyticDifference s X Y (fun j => (v j:ℂ)) =
      realCost X v - realCost Y (pulled s v) := by
  rw [analyticDifference,complex_as_real,← complex_as_real Y]
  rfl

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
