import UnitCalm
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
def smallError (V j F : ℝ) := exp (-(j*F)) + V*F^3*(10*exp (-(j*F)))

lemma price_fades (v : 0 < j₁) (V : ℝ) :
    ∀ᶠ F in atTop, smallError V j₁ F ≤ exp (-(j₁/2*F)) := by
  filter_upwards [polynomial (half_pos v) (1+10*V) 3,eventually_ge_atTop (1:ℝ)] with F t f
  have q := mul_le_mul_of_nonneg_right
    ((show 1+10*V*F^3 ≤ (1+10*V)*F^3 by linarith only [one_le_pow₀ f (n := 3)]).trans t)
    (exp_pos (-(j₁*F))).le
  rw [← exp_add,show j₁/2*F+ -(j₁*F)= -(j₁/2*F) by ring] at q
  unfold smallError
  exact le_trans (le_of_eq (by ring)) q

lemma Reads.sample (r : Reads R F A α f₀ Q₀) (q : α ≠ 0)
    (v : FitsIndex R F) (s : Reads R F A α f₀ W) (b : 0 ≤ A) (m : WindowSize R (8*R^3) F M) :
    Adjacent (A+8*R^3*F^3*(10*A)) (inlet R F W M/siteFactor R F W ^ volumeNat M)
      (Complex.exp ((f₀ M-Forest.count M*displace R F Q₀ α:ℝ):ℂ)) := by
  have x := (r.noisy q v s).rescale (s.restricted _ m)
  rw [cast_vol] at x
  exact x.weaken (add_le_add le_rfl (mul_le_mul_of_nonneg_right m.2 (by positivity)))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
