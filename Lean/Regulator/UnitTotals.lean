import UnitEstimate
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
variable {R : ℝ}
variable {Q₀ : Shape → ℂ} {f₀ : Shape → ℝ}

variable {δ₁ B₀ : ℝ}

variable {j₁ L : ℝ}
lemma three_losses (u : 0 < σ) (v : 0 < j₁) (g : 0 < δ₁) (L : ℝ) :
    ∃ η, 0 < η ∧ ∀ᶠ F in atTop, ∀ M, Forest.count M ≤ L^3*F^3 →
      Forest.count M*exp (-(σ*F)) + Forest.count M*(10*exp (-(j₁*F))) + exp (-(δ₁*F)) ≤
        exp (-(η*F)) := by
  let c := min σ (min j₁ δ₁)
  have p : 0 < c := lt_min u (lt_min v g)
  refine ⟨c/2,half_pos p,?_⟩
  filter_upwards [polynomial (half_pos p) (11*L^3+1) 3,eventually_ge_atTop (1:ℝ)]
    with F a f M m
  have w {x : ℝ} (h : c ≤ x) : exp (-(x*F)) ≤ exp (-(c*F)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h (by linarith)))
  have b₁ := mul_le_mul_of_nonneg_left (w (show c ≤ σ from min_le_left _ _)) (Forest.count_pos M).le
  have b₂ := mul_le_mul_of_nonneg_left (w (show c ≤ j₁ from
    (min_le_right _ _).trans (min_le_left _ _))) (Forest.count_pos M).le
  have b₃ := w (show c ≤ δ₁ from (min_le_right _ _).trans (min_le_right _ _))
  have x := mul_le_mul_of_nonneg_right
    ((show 11*Forest.count M+1 ≤ (11*L^3+1)*F^3 by
      linarith only [m,one_le_pow₀ f (n := 3)]).trans a) (exp_pos (-(c*F))).le
  rw [← exp_add,show c/2*F+ -(c*F) = -(c/2*F) by ring] at x
  linarith only [x,b₁,b₂,b₃]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
