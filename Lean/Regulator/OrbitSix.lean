import TwinRoot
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

variable {Z : ℂ}

def cubeWave (Z : ℂ) (n : ℕ) := Complex.exp (((n:ℂ)+1)^3 * Z)

lemma third_shift (Z : ℂ) (n : ℕ) :
    cubeWave Z (n+3) * cubeWave Z (n+1)^3 =
    Complex.exp (6*Z) * cubeWave Z (n+2)^3 * cubeWave Z n := by
  simp only [cubeWave,pow_succ,pow_zero,one_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma six_wave (u : Tendsto (cubeWave Z) atTop (𝓝 1)) :
    Complex.exp (6*Z) = 1 := by
  have v (m : ℕ) : Tendsto (fun j => cubeWave Z (j+m)) atTop (𝓝 1) :=
    u.comp (tendsto_atTop_mono (fun j => Nat.le_add_right j m) tendsto_id)
  have j := (v 3).mul ((v 1).pow 3)
  have z := (((v 2).pow 3).const_mul (Complex.exp (6*Z))).mul u
  simpa using tendsto_nhds_unique z (j.congr (third_shift Z))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
