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

def fraction (a : ℝ) := min 1 a

lemma fraction_pos (ha : 0 < a) : 0 < fraction a := lt_min zero_lt_one ha

lemma budget_for (a : ℝ) (ha : 0 < a) (q : 0 < b)
    (g : 2* |C| *V ≤ b) (v : 0 < V) (i : 0 ≤ A) (B : ℝ) :
    ∀ᶠ F in atTop, ∀ M : Shape, WindowSize a (V*fraction a) F M →
      B + A*(Forest.count M/F^3) + C*(Forest.count M/F^3)*F ≤ b*fraction a*F := by
  have c := fraction_pos ha
  filter_upwards [higher (B + A*V) (show 0 < b*fraction a/2 by positivity),
    eventually_gt_atTop (0:ℝ)] with F u f M m
  have t := Forest.count_pos M
  have x : 0 ≤ Forest.count M/F^3 := by positivity
  have y := (div_le_iff₀ (by positivity : 0 < F^3)).mpr m.2
  have j : A*(Forest.count M/F^3) ≤ A*V :=
    mul_le_mul_of_nonneg_left
      (y.trans (mul_le_of_le_one_right v.le (min_le_left _ _))) i
  have w := mul_le_mul (le_abs_self C) y x (abs_nonneg C)
  have z : C*(Forest.count M/F^3) ≤ b*fraction a/2 := by
    linarith only [w,mul_le_mul_of_nonneg_right g c.le]
  linarith only [j,u,mul_le_mul_of_nonneg_right z f.le]

lemma smaller_exp (y : 0 < σ) (V : ℝ) :
    ∀ᶠ F in atTop, coverCost V σ F ≤ exp (-(σ/2*F)) := by
  filter_upwards [(cover_decay V (half_pos y)).eventually (ge_mem_nhds zero_lt_one)] with F u
  have g := mul_le_mul_of_nonneg_right u (exp_pos (-(σ/2*F))).le
  rw [one_mul] at g
  apply le_trans (le_of_eq ?_) g
  unfold coverCost
  rw [show -(σ*F) = -(σ/2*F) + -(σ/2*F) by ring,exp_add]
  ring

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
