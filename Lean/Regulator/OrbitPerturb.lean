import OrbitLarge
import OrbitOne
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

lemma small_waves (M : Shape) (q : 0 < σ) {X : ℕ → ℂ}
    (e : ∀ᶠ n : ℕ in atTop,
      ‖X n‖ ≤ 2*(2*exp (-(σ*((n:ℝ)+1))))) :
    Tendsto (fun n => (Forest.count (expand M n) : ℂ)*X n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((cover_decay (Forest.count M) q).comp next_height)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [e] with n h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Forest.count_pos _),
    expand_units,Function.comp_apply,coverCost]
  exact (mul_le_mul_of_nonneg_left h (by have := Forest.count_pos M; positivity)).trans_eq
    (by ring)

lemma from_waves (M : Shape) (q : 0 < σ) {Z : ℂ} {Y : ℕ → ℂ}
    (g : ∀ n, Complex.exp ((Forest.count (expand M n):ℂ)*Y n) = 1)
    (e : ∀ᶠ n : ℕ in atTop,
      ‖Z-Y n‖ ≤ 2*(2*exp (-(σ*((n:ℝ)+1))))) :
    Complex.exp ((Forest.count M:ℂ)*Z) = 1 := by
  have u := (small_waves (X := fun n => Z-Y n) M q e).cexp
  rw [Complex.exp_zero] at u
  refine cubic_identity (u.congr ?_)
  intro n
  rw [mul_sub,Complex.exp_sub,g n,div_one,cubeWave,expand_units]
  push_cast
  congr 1
  ring

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
