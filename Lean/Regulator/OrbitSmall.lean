import OrbitRates
import TwinCharge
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

lemma rate_local (ha : 0 < a) (h : 16*b ≤ σ) (v : 0 < b)
    (m : WindowSize a V F M) (f : 0 < F)
    (s : coverCost V (σ*a) F ≤ exp (-(σ*a/2*F))) :
    localCost M (σ*a) F ≤ exp (-(8*(b*fraction a*F))) := by
  apply ((local_cap m.2 _).trans s).trans
  apply Real.exp_le_exp.mpr
  have c : b*fraction a ≤ b*a := mul_le_mul_of_nonneg_left (min_le_right _ _) v.le
  have e : 8*(b*fraction a) ≤ σ*a/2 :=
    by linarith only [c,mul_le_mul_of_nonneg_right h ha.le]
  linarith only [mul_le_mul_of_nonneg_right e f.le]

lemma rate_saved (ha : 0 < a) (h : 64*b ≤ d) (v : 0 < b) (f : 0 < F) :
    exp (-(d/8*F)) ≤ exp (-(8*(b*fraction a*F))) := by
  apply Real.exp_le_exp.mpr
  have c : b*fraction a ≤ b := mul_le_of_le_one_right v.le (min_le_left _ _)
  have e : 8*(b*fraction a) ≤ d/8 := by linarith
  have : 0 < fraction a := fraction_pos ha
  linarith only [mul_le_mul_of_nonneg_right e f.le]

lemma ledger_radius (v : 0 < V) (g : 0 < b) (C : ℝ) :
    ∃ W, 0 < W ∧ W ≤ V ∧ 2* |C| *W ≤ b := by
  let W := min V (b/(2*(|C|+1)))
  have j : 0 < W := by unfold W; positivity
  have t : W ≤ b/(2*(|C|+1)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at t
  exact ⟨W,j,min_le_left _ _,by linarith⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
