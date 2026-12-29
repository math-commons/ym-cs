import UnitCharge
import UnitReference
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
open YMCS.Torus.ShortTrace
variable {R : ℝ} {Qhist : ℝ → ℕ → Shape → ℂ}
variable {Q₀ : Shape → ℂ} {f₀ : Shape → ℝ}

variable {δ₁ B₀ : ℝ}

variable {j₁ L : ℝ}
lemma ReadingRange.initial (h : ReadingRange l k Qhist R j₁ cen)
    (a : 0 < R) (v : 0 < j₁) (s : SurfaceBound k) :
    ∀ᶠ F in atTop, ∀ n W, Reads R F (exp (-(j₁*F))) (centerAt l k cen F n) (excess l k F n) W →
      ShortTrace.Matches R (2*R) (2*R) (2*R) F (j₁/2/2)
      (corrected l k (payment l k Qhist R cen) F n) (samples R F W) := by
  have z : 0 < 2*R := by positivity
  obtain ⟨B₀,_,b⟩ := (h.shift s a v).control l s a z z z
  filter_upwards [h,b,eventually_gt_atTop (0:ℝ),price_fades v (8*R^3),
    reduce_rate (half_pos v) B₀] with F d y f g r n W e₀ i j x u m w
  have t := dim_window a f x u w (le_refl _)
  have e := (d.2 n).2.sample (d.2 n).1 d.1 e₀ (exp_pos _).le t
  have l₁ : exp (-(j₁/2*F)) ≤ 1 := exp_le_one_iff.mpr (by linarith only [mul_pos v f])
  have l₂ := (le_abs_self _).trans (y n i j m x u w)
  exact (ShortTrace.read_real (e.weaken g) l₁ l₂).trans r

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
