import MaskRead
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

lemma input_window_at (l : ℕ+) (h : ℕ) (q : WindowSize a V B M) :
    WindowSize a V (B*l.val^h) (inputGrid l h M) := by
  constructor
  · intro i
    rw [input_size,Nat.cast_mul,Nat.cast_pow,mul_comm B,← mul_assoc,mul_comm a,mul_assoc]
    exact mul_le_mul_of_nonneg_left (q.1 i) (by positivity)
  rw [input_count,mul_pow,mul_comm (B^3),← mul_assoc,mul_comm V,mul_assoc]
  exact mul_le_mul_of_nonneg_left q.2 (by positivity)

lemma same_ratio (l : ℕ+) (h : ℕ) (M N : Shape) :
    count (inputGrid l h M) / count (inputGrid l h N) = count M/count N := by
  rw [input_count,input_count,mul_div_mul_left _ _ (by positivity)]

lemma raw_start (M : Shape) (l : ℕ+) (k : ℤ) (B : ℝ) (i : h ≤ n) :
    rawLog l k (inputGrid l h M) (B*l.val^h) (n-h) = rawLog l k M B n := by
  have x : inputGrid l (n-h) (inputGrid l h M) = inputGrid l n M := by
    rw [inputGrid,inputGrid,inputGrid,← Function.iterate_add_apply,Nat.sub_add_cancel i]
  rw [rawLog,rawLog,x,mul_assoc,← pow_add,Nat.add_sub_of_le i]

lemma grow (b : 0 < B) (hl : 2 ≤ l.val) :
    Tendsto (fun h : ℕ => B*l.val^h) atTop atTop := by
  have z : (1:ℝ) < l.val := by exact_mod_cast (show 1 < l.val by omega)
  exact (tendsto_pow_atTop_atTop_of_one_lt z).const_mul_atTop b

lemma charge_limit (p : Setup l τ k) (M : Shape)
    (D' A : ℝ) (q : 0 < B) (z : Tendsto s L (𝓝 B)) :
    Tendsto (fun i => chargeAt p D' A (s i) M) L (𝓝 (chargeAt p D' A B M)) := by
  have w : ContinuousAt (fun x => chargeAt p D' A x M) B := by
    unfold chargeAt Forest.floorLog
    fun_prop (disch := positivity)
  exact w.tendsto.comp z

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
