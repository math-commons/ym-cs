import OrbitSix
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

lemma six_row {Z : ℂ} (v : Complex.exp (6*Z) = 1) (n : ℕ) :
    cubeWave Z (6*n) = Complex.exp Z := by
  let m := 36*n^3+18*n^2+3*n
  have e : (((↑(6*n):ℂ)+1)^3)*Z = (m:ℂ)*(6*Z)+Z := by
    unfold m
    push_cast
    ring
  rw [cubeWave,e,Complex.exp_add,Complex.exp_nat_mul,v,one_pow,one_mul]

theorem cubic_identity {Z : ℂ} (v : Tendsto (cubeWave Z) atTop (𝓝 1)) :
    Complex.exp Z = 1 := by
  have b : Tendsto (fun n : ℕ => 6*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 6)) tendsto_id
  have t : Tendsto (fun _ : ℕ => Complex.exp Z) atTop (𝓝 1) :=
    (v.comp b).congr (six_row (six_wave v))
  exact tendsto_nhds_unique tendsto_const_nhds t

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
