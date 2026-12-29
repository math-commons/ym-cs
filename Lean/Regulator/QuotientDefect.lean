import QuotientFold
import PhaseBound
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


open YMCS.Occurrence

def rawTerms (s : Rect M N) (X : OutputSeries M) (Y : OutputSeries N) : OutputSeries M :=
  (Forest.count M)⁻¹ • X - (Forest.count N)⁻¹ • compress s Y

def scalarPart (X : OutputSeries M) (Y : OutputSeries N) :=
  complexValue X 0 / (Forest.count M:ℂ) - complexValue Y 0 / (Forest.count N:ℂ)

def defectTerms (s : Rect M N) (X : OutputSeries M) (Y : OutputSeries N) : OutputSeries M :=
  rawTerms s X Y - atom 0 (scalarPart X Y)

lemma defect_test (s : Rect M N) (X : OutputSeries M) (Y : OutputSeries N)
    (z : AngleSlot M → ℂ) (h : ∀ i, ‖z i‖ ≤ 1) :
    YMCS.Evaluation.test (character _ h) (defectTerms s X Y) = analyticDifference s X Y z := by
  rw [defectTerms,rawTerms,map_sub,map_sub,map_smul,map_smul,basis_eval,
    as_test,fold_test,(character _ h).zero,one_mul]
  simp only [scalarPart,analyticDifference,complexCost,Complex.real_smul,Complex.ofReal_inv,
    div_eq_mul_inv]
  ring

lemma averaged_paid (q : QuantumRow p F J i X) {Z : OutputSeries N} (a : ‖Z‖ ≤ ‖X‖) :
    ‖(Forest.count M)⁻¹ • Z‖ ≤ 2*p.T := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Forest.count_pos M).le),
    inv_mul_le_iff₀ (Forest.count_pos M)]
  exact (a.trans q.1).trans_eq (by ring)

lemma defect_paid (q : QuantumRow p F J i X) (w : QuantumRow p F J' i Y)
    (s : Rect M N) : ‖defectTerms s X Y‖ ≤ capPrice p := by
  have d (M : Shape) (X : OutputSeries M) (I : Laws M) (h : QuantumRow p F I i X) :
      ‖complexValue X 0 / (Forest.count M:ℂ)‖ ≤ 2*p.T := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Forest.count_pos M),
      div_le_iff₀ (Forest.count_pos M)]
    exact (complex_bounded _ (fun _ => by simp)).trans (h.1.trans_eq (by ring))
  unfold defectTerms rawTerms scalarPart
  apply (norm_sub_le _ _).trans
  rw [norm_atom]
  apply (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (averaged_paid q le_rfl) (averaged_paid w (fold_paid s Y))))
    ((norm_sub_le _ _).trans (add_le_add (d _ _ _ q) (d _ _ _ w)))).trans
  linarith only [(cap_large p).2]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
