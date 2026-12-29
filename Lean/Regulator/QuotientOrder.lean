import QuotientMass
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

variable {X : OutputSeries M} {Y : OutputSeries N} {i : LawIndex}


def orderExponent (σ T S : ℝ) := σ*T/(4*(1+log S))

lemma high_price (p : Setup l τ k) {S : ℝ} :
    (p.c/6)^cutoffOrder σ T S ≤ exp 1 * exp (-orderExponent σ T S) := by
  have a : p.c/6 ≤ exp (-1) := by
    rw [exp_neg,← one_div]
    apply (le_div_iff₀ (exp_pos 1)).mpr
    have v : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith [smaller p,p.room.live]
  have j : orderExponent σ T S < (cutoffOrder σ T S:ℝ)+1 :=
    Nat.lt_floor_add_one _
  apply (pow_le_pow_left₀ (div_nonneg p.room.live.le (by norm_num)) a _).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [j]

lemma order_bound {S : ℝ} (a : 1 ≤ S) (b : 0 ≤ σ*T) :
    orderExponent σ T S ≤ σ*T/4 := by
  apply div_le_div_of_nonneg_left b (by norm_num)
  linarith [log_nonneg a]

def totalPrice (p : Setup l τ k) (σ T S : ℝ) :=
  (1+exp 1)*capPrice p * exp (-orderExponent σ T S)

lemma combine_orders {S : ℝ} (a : 1 ≤ S) (b : 0 ≤ σ*T) :
    S^cutoffOrder σ T S * charged p σ T + (p.c/6)^cutoffOrder σ T S * capPrice p ≤
      totalPrice p σ T S := by
  apply (add_le_add ((low_price a b).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (order_bound a b)))
      (price_pos p).le)) (mul_le_mul_of_nonneg_right (high_price p) (price_pos p).le)).trans_eq
  unfold totalPrice
  ring

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
