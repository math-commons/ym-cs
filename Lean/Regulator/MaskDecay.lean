import MaskGrid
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

variable {ι : Type*} {L : Filter ι} {s : ι → ℝ} {depth : ι → ℕ} {h : ℕ}

def stepError (l : ℕ+) (M : Shape) (b d σ : ℝ) (h : ℕ) :=
  2*exp (-(d/8*(b*l.val^h))) + count (inputGrid l h M)*(2*exp (-(σ*(b*l.val^h))))

theorem goes (hl : 2 ≤ l.val) (M : Shape)
    (u : 0 < b) (v : 0 < d) (w : 0 < σ) :
    Tendsto (stepError l M b d σ) atTop (𝓝 0) := by
  have r : Tendsto (fun h : ℕ => (l.val:ℝ)^h) atTop atTop := by
    simpa using (grow zero_lt_one hl)
  have x := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (d/8*b)
    (by positivity)).comp r
  have y := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (σ*b)
    (by positivity)).comp r
  simp only [Function.comp_def,rpow_zero,one_mul,neg_mul] at x y
  have e := (x.const_mul 2).add (y.const_mul (count M*2))
  rw [mul_zero,mul_zero,add_zero] at e
  refine e.congr (fun h => ?_)
  rw [stepError,input_count,show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]
  simp only [mul_assoc]
  ring

theorem step_error (l : ℕ+) (M : Shape)
    (v : 0 < d) (w : 0 < σ) (q : b ≤ B) (h : ℕ) :
    2*exp (-(d/8*(B*l.val^h))) ≤ stepError l M b d σ h ∧
    count (inputGrid l h M)*(2*exp (-(σ*(B*l.val^h)))) ≤ stepError l M b d σ h := by
  have p := Forest.count_pos (inputGrid l h M)
  unfold stepError
  constructor
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    gcongr
  refine le_add_of_nonneg_of_le (by positivity) ?_
  gcongr

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
