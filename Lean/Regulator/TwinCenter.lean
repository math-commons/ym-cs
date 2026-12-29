import TwinRun
import SheetBoth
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

lemma signed_center_price (v : ReadAt p γ D M F n J)
    (w : ReadAt p γ D N F n J') (j : J.a 1 ≠ 0) (i : J'.a 1 ≠ 0)
    (b : Forest.count N = 2*Forest.count M) (f : 0 < F)
    (q : CenterWindow p γ D a σ F) (h : SideFloor a F M) (s : Rect M N) :
    |(rawLog l k N F n + log ‖removed l k F n J'‖) -
      2*(rawLog l k M F n + log ‖removed l k F n J‖)| ≤
        Forest.count N * exp (-(σ*F)) := by
  have j₁ (M : Shape) (J : Laws M) (j : J.a 1 ≠ 0) :
      rawLog l k M F n + log ‖removed l k F n J‖ = log ‖J.a 1‖ := by
    have u : (Z (inputGrid l n M) (F*l.val^n) k).re = ‖(source l k M F n).trace‖ :=
      (Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n) k _).symm
    rw [rawLog,u,removed,norm_div,log_div (norm_ne_zero_iff.mpr j)
      (source_pos l k _ f n).ne']
    ring
  rw [j₁ _ J j,j₁ _ J' i,abs_sub_comm]
  have y := mul_le_mul_of_nonneg_left (q s h n v w) (Forest.count_pos N).le
  rw [← abs_of_pos (Forest.count_pos N),← abs_mul,abs_of_pos (Forest.count_pos N),
    mul_sub,mul_div_cancel₀ _ (Forest.count_pos N).ne',b,mul_assoc,
    mul_div_cancel₀ _ (Forest.count_pos M).ne'] at y
  rwa [b]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
