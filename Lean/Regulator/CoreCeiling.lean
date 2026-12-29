import CoreGauge
import CoreSize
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

lemma ValidAt.ceiling (valid : ValidAt p γ D D' A V d a σ F) (v : WindowSize a V F M)
    (q : 0 < n) (t : |F| ≤ K) (u : 0 ≤ T)
    (b : ∀ U : Field M, ‖determinant k U/determinant k (1 : Field M)‖ ≤ T)
    (U : Field M) :
    ‖reducedAt p (selected p γ D D' A d F M n) U‖ ≤ exp (2*fee p M D K)*T := by
  by_cases r : Forest.flat p.r₀ U
  · obtain ⟨z,g,x,e⟩ := in_chart ((valid.2.2 M v).1 U r)
    have h := valid.selected_data v n
    have w := h.chosen q
    have m := w.fee_bound h.2.2.2.1 g t
    have j := w.fee_bound h.2.2.2.1
      (w := (0 : AngleSlot M → ℝ)) (by rw [norm_zero]; exact p.room.live.le) t
    rw [h.1.inside r e,w.ratio g,norm_mul,Complex.norm_exp]
    exact mul_le_mul (exp_le_exp.mpr ((Complex.re_le_norm _).trans
      ((norm_sub_le ..).trans ((add_le_add m j).trans_eq (two_mul _).symm)))) (b _)
        (norm_nonneg _) (exp_pos _).le
  rw [reducedAt,Set.indicator_of_notMem (show U ∉ Laws.flatSet M p.r₀ from r),norm_zero]
  exact mul_nonneg (exp_pos _).le u

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
