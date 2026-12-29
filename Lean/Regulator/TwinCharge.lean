import TwinScale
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

def localCost (M : Shape) (σ F : ℝ) :=
  2*(Forest.count M*(2*exp (-(σ*F))))

lemma local_cap (b : Forest.count M ≤ V*F^3) (σ : ℝ) :
    localCost M σ F ≤ coverCost V σ F :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (by positivity)) (by norm_num)

lemma paying (b : Forest.count M ≤ V*F^3) (f : 0 < F) (q : 0 ≤ A)
    (e : |C| * V ≤ σ/2) (B : ℝ) :
    localCost M σ F * exp (B + A*(Forest.count M/F^3) + C*(Forest.count M/F^3)*F) ≤
      coverCost V (σ/2) F * exp (B + A*V) := by
  let v := Forest.count M/F^3
  have u : 0 ≤ v := div_nonneg (Forest.count_pos M).le (by positivity)
  have y : v ≤ V := (div_le_iff₀ (by positivity)).mpr b
  have z : C*v ≤ σ/2 := (mul_le_mul (le_abs_self C) y u (abs_nonneg _)).trans e
  have t : -(σ*F) + (B+A*v+C*v*F) ≤ -(σ/2*F) + (B+A*V) := by
    linarith only [mul_le_mul_of_nonneg_right z f.le,mul_le_mul_of_nonneg_left y q]
  have a := mul_le_mul (show 4*Forest.count M ≤ 4*(V*F^3) by linarith)
    (Real.exp_le_exp.mpr t) (exp_pos _).le
    (show 0 ≤ 4*(V*F^3) by linarith [Forest.count_pos M])
  rw [exp_add,exp_add (-(σ/2*F))] at a
  unfold localCost coverCost
  unfold v at a
  convert a using 1 <;> first | rfl | ring

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
